"""Stage 2 Exact Shortening + Two-Stage (Pure-Y + Full-BX CEGAR) SAT + CaDiCaL 3.1.0 / lrat-check Engine
for Qutrit Stabilizer Codes (q=3).

Given parameters (n, k, d) with r = n - k, a stabilizer weight u = w_min(S) with
u - ceil(u / 3) < d (which forces m = dim(phi_Z) = u - 1 and r_T = r - u),
and a canonical LC-representative G0 of S_bar_0 on T (|T| = t = n - u):

Canonical generator matrix G_S (shape r x 2n):
  Row 0:           [ 1_u  0_t  |  0_u          0_t ]
  Block 1 (r_T):   [ A_X  X_0  |  0_u          Z_0 ]   (col u-1 of A_X is 0)
  Block 2 (u-1):   [ B_X  X_1  |  I_{u-1} -1   Z_1 ]   (col u-1 and diag of B_X are 0)

Two-Stage Exact Certification:
  - Stage 2A (Pure-Y Relaxation):
      * Analytic check: d(G0) >= ceil(u / 3) (forced by u = w_min(S)).
      * Linear trit CNF on Y ONLY (zero BX variables, zero quadratic products):
          - S_{u-1} row lex-order symmetry breaking on Y (sound; see paper, Lemma 2)
          - For every projective w_T in S_bar_0^perp:
              req_wt = u if w_T in S_bar_0 else d
              forbid coset weight(<-w_T, Y>, 0) < req_wt - wt(w_T).
      * If Stage 2A is UNSAT -> immediately run cadical --lrat + lrat-check on the tiny
        pure-Y CNF. Since Stage 2A is a relaxation of the full problem, UNSAT here refutes
        class G0, assuming the CNF encoder (Python, unverified) is correct; the LRAT proof is
        checked by lrat-check (unverified C), not by a formally verified checker.
  - Stage 2B (Full Y + BX with shared-variable eager wt-2/wt-3 + CEGAR wt-4):
      * Adds upper-triangular BX[b, b'], linear AX[a, b], quadratic lower-triangular BX[b', b].
      * Uses zero-variable constant-offset shifting and canonical lincomb caching so
        shared inner-product subexpressions are reused across all words on the same support.
      * On UNSAT -> exports full CNF and certifies independently via cadical --lrat + lrat-check.
      * On SAT -> independently verifies symplectic commutation, rank r, and exact d >= d_target.
"""
from __future__ import annotations

import itertools
import math
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from pysat.solvers import Cadical195

from qecc_bounds.qutrit_lc import (
    NZ_VECS,
    all_codewords,
    gf3_rref,
    symplectic_dual_basis,
)

CADICAL_BIN = shutil.which("cadical") or str(Path.home() / ".local/bin/cadical")
LRAT_CHECK_BIN = shutil.which("lrat-check") or str(Path.home() / ".local/bin/lrat-check")

Trit = tuple[int, int, int]
PROJ_IDX = (0, 2, 3, 4)


class F3CNFBuilder:
    """Exact F_3 trit-level CNF builder using 1-hot triples (v==0, v==1, v==2)
    with full subexpression sharing (canonicalized add, mul, and lincomb caches).
    """

    def __init__(self) -> None:
        self.n_vars: int = 0
        self.clauses: list[list[int]] = []
        self.CONST: list[Trit] = [self._new_const_trit(c) for c in range(3)]
        self._add_cache: dict[tuple[Trit, Trit], Trit] = {}
        self._mul_cache: dict[tuple[Trit, Trit], Trit] = {}
        self._lin_cache: dict[tuple[tuple[Trit, int], ...], Trit] = {}

    def new_var(self) -> int:
        self.n_vars += 1
        return self.n_vars

    def add_clause(self, lits: list[int]) -> None:
        self.clauses.append(lits)

    def _new_const_trit(self, val: int) -> Trit:
        t = (self.new_var(), self.new_var(), self.new_var())
        for c in range(3):
            self.add_clause([t[c] if c == val else -t[c]])
        return t

    def new_trit(self) -> Trit:
        t = (self.new_var(), self.new_var(), self.new_var())
        self.add_clause([t[0], t[1], t[2]])
        self.add_clause([-t[0], -t[1]])
        self.add_clause([-t[0], -t[2]])
        self.add_clause([-t[1], -t[2]])
        return t

    def neg(self, a: Trit) -> Trit:
        return (a[0], a[2], a[1])

    def scale(self, coeff: int, a: Trit) -> Trit:
        c = coeff % 3
        if c == 0:
            return self.CONST[0]
        if c == 1:
            return a
        return self.neg(a)

    def add(self, a: Trit, b: Trit) -> Trit:
        if a == self.CONST[0]:
            return b
        if b == self.CONST[0]:
            return a
        key = (a, b) if a <= b else (b, a)
        if key in self._add_cache:
            return self._add_cache[key]
        out = self.new_trit()
        for i in range(3):
            for j in range(3):
                self.add_clause([-a[i], -b[j], out[(i + j) % 3]])
        self._add_cache[key] = out
        return out

    def mul(self, a: Trit, b: Trit) -> Trit:
        if a == self.CONST[0] or b == self.CONST[0]:
            return self.CONST[0]
        if a == self.CONST[1]:
            return b
        if b == self.CONST[1]:
            return a
        if a == self.CONST[2]:
            return self.neg(b)
        if b == self.CONST[2]:
            return self.neg(a)
        key = (a, b) if a <= b else (b, a)
        if key in self._mul_cache:
            return self._mul_cache[key]
        out = self.new_trit()
        for i in range(3):
            for j in range(3):
                self.add_clause([-a[i], -b[j], out[(i * j) % 3]])
        self._mul_cache[key] = out
        return out

    def lincomb_zero(self, terms: list[tuple[int, Trit]]) -> tuple[Trit | None, int]:
        """Return (trit_var, const_part) for sum(c_i * t_i) mod 3 with ZERO constant-offset vars!
        If purely constant, trit_var is None.
        """
        acc_map: dict[Trit, int] = {}
        c_off = 0
        for coeff, tr in terms:
            c = coeff % 3
            if c == 0 or tr == self.CONST[0]:
                continue
            if tr == self.CONST[1]:
                c_off = (c_off + c) % 3
                continue
            if tr == self.CONST[2]:
                c_off = (c_off + 2 * c) % 3
                continue
            # Normalize negated trits to their canonical positive form (smallest var id at pos 1)
            if tr[1] > tr[2]:
                tr = self.neg(tr)
                c = (2 * c) % 3
            acc_map[tr] = (acc_map.get(tr, 0) + c) % 3
        items = sorted((tr, c) for tr, c in acc_map.items() if c != 0)
        if not items:
            return None, c_off
        if len(items) == 1:
            tr, c = items[0]
            return self.scale(c, tr), c_off
        # Projective canonicalization: make first coefficient == 1
        flip = items[0][1] == 2
        canon = tuple((tr, (2 * c) % 3 if flip else c) for tr, c in items)
        if canon in self._lin_cache:
            res = self._lin_cache[canon]
        else:
            active = [self.scale(c, tr) for tr, c in canon]
            while len(active) > 1:
                nxt: list[Trit] = []
                for i in range(0, len(active), 2):
                    if i + 1 < len(active):
                        nxt.append(self.add(active[i], active[i + 1]))
                    else:
                        nxt.append(active[i])
                active = nxt
            res = active[0]
            self._lin_cache[canon] = res
        return (self.neg(res) if flip else res), c_off

    def lincomb(self, terms: list[tuple[int, Trit]], const_offset: int = 0) -> Trit:
        tr, c_off = self.lincomb_zero(terms)
        tot_off = (c_off + const_offset) % 3
        if tr is None:
            return self.CONST[tot_off]
        if tot_off == 0:
            return tr
        return self.add(tr, self.CONST[tot_off])

    def add_lex_leq(self, seq_a: list[Trit], seq_b: list[Trit]) -> None:
        assert len(seq_a) == len(seq_b)
        if not seq_a:
            return
        prev_eq: int | None = None
        for idx, (ta, tb) in enumerate(zip(seq_a, seq_b)):
            if prev_eq is None:
                self.add_clause([-ta[1], -tb[0]])
                self.add_clause([-ta[2], -tb[0]])
                self.add_clause([-ta[2], -tb[1]])
            else:
                self.add_clause([-prev_eq, -ta[1], -tb[0]])
                self.add_clause([-prev_eq, -ta[2], -tb[0]])
                self.add_clause([-prev_eq, -ta[2], -tb[1]])
            if idx + 1 < len(seq_a):
                cur_eq = self.new_var()
                for v in range(3):
                    if prev_eq is None:
                        self.add_clause([-ta[v], -tb[v], cur_eq])
                    else:
                        self.add_clause([-prev_eq, -ta[v], -tb[v], cur_eq])
                prev_eq = cur_eq

    def write_dimacs(self, path: str | Path) -> None:
        with open(path, "w") as f:
            f.write(f"p cnf {self.n_vars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def read_trit_val(model_set: set[int], tr: Trit) -> int:
    for v in range(3):
        if tr[v] in model_set:
            return v
    raise ValueError(f"Trit {tr} has no true literal in model")


def certify_cnf_lrat(
    cnf: F3CNFBuilder,
    lrat_out_dir: str | Path | None = None,
    case_tag: str = "inst",
) -> tuple[bool, float]:
    """Run external CaDiCaL 3.1.0 --lrat --no-binary + lrat-check on cnf."""
    t0 = time.time()
    if lrat_out_dir is not None:
        out_d = Path(lrat_out_dir)
        out_d.mkdir(parents=True, exist_ok=True)
        cnf_p = out_d / f"{case_tag}.cnf"
        lrat_p = out_d / f"{case_tag}.lrat"
        cnf.write_dimacs(cnf_p)
        r1 = subprocess.run(
            [CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
            capture_output=True,
            text=True,
        )
        assert r1.returncode == 20, f"CaDiCaL expected exit 20 (UNSAT), got {r1.returncode}: {r1.stderr}"
        r2 = subprocess.run(
            [LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)],
            capture_output=True,
            text=True,
        )
        ok = (r2.returncode == 0 and "c VERIFIED" in r2.stdout)
        if not ok:
            raise RuntimeError(f"lrat-check FAILED: rc={r2.returncode} out={r2.stdout} err={r2.stderr}")
        return True, time.time() - t0
    with tempfile.TemporaryDirectory() as td:
        cnf_p = Path(td) / "inst.cnf"
        lrat_p = Path(td) / "inst.lrat"
        cnf.write_dimacs(cnf_p)
        r1 = subprocess.run(
            [CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
            capture_output=True,
            text=True,
        )
        assert r1.returncode == 20, f"CaDiCaL expected exit 20 (UNSAT), got {r1.returncode}: {r1.stderr}"
        r2 = subprocess.run(
            [LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)],
            capture_output=True,
            text=True,
        )
        ok = (r2.returncode == 0 and "c VERIFIED" in r2.stdout)
        if not ok:
            raise RuntimeError(f"lrat-check FAILED: rc={r2.returncode} out={r2.stdout} err={r2.stderr}")
        return True, time.time() - t0


@dataclass
class ExtensionSolveResult:
    status: str  # "SAT", "UNSAT_ANALYTIC", "UNSAT_2A_VERIFIED", "UNSAT_2B_VERIFIED", "UNSAT_UNVERIFIED", "TIMEOUT"
    cegar_rounds: int
    n_vars: int
    n_clauses: int
    elapsed_s: float
    lrat_verified: bool = False
    lrat_elapsed_s: float = 0.0
    X: np.ndarray | None = None
    Z: np.ndarray | None = None


def find_low_weight_dual_words(
    X: np.ndarray,
    Z: np.ndarray,
    d: int,
    max_words: int = 300,
) -> list[tuple[int, np.ndarray, np.ndarray]]:
    """Find nonzero dual words w = (w_X, w_Z) in S^perp of weight 1 .. d-1."""
    r, n = X.shape
    Xi = X.astype(np.int16)
    Zi = Z.astype(np.int16)
    pows3 = (3 ** np.arange(r, dtype=np.int64))

    syn_vec = np.zeros((n, 8, r), dtype=np.int16)
    for j in range(n):
        for pi, (wx, wz) in enumerate(NZ_VECS):
            syn_vec[j, pi] = (wx * Zi[:, j] - wz * Xi[:, j]) % 3

    found: list[tuple[int, np.ndarray, np.ndarray]] = []

    def emit(cols: tuple[int, ...], pis: tuple[int, ...]) -> None:
        wx = np.zeros(n, dtype=np.uint8)
        wz = np.zeros(n, dtype=np.uint8)
        for col, pi in zip(cols, pis):
            vx, vz = NZ_VECS[pi]
            wx[col] = vx
            wz[col] = vz
        found.append((len(cols), wx, wz))

    if d > 1:
        for j in range(n):
            for pi in PROJ_IDX:
                if not syn_vec[j, pi].any():
                    emit((j,), (pi,))
                    if len(found) >= max_words:
                        return found

    if d > 2 and len(found) < max_words:
        for i in range(n):
            for j in range(i + 1, n):
                for p1 in PROJ_IDX:
                    s1 = syn_vec[i, p1]
                    for p2 in range(8):
                        if not ((s1 + syn_vec[j, p2]) % 3).any():
                            emit((i, j), (p1, p2))
                            if len(found) >= max_words:
                                return found

    if d > 3 and len(found) < max_words:
        s1_map: dict[int, list[tuple[int, int]]] = {}
        for k in range(n):
            for p3 in range(8):
                key = int(syn_vec[k, p3] @ pows3)
                s1_map.setdefault(key, []).append((k, p3))
        for i in range(n):
            for j in range(i + 1, n):
                for p1 in PROJ_IDX:
                    s1 = syn_vec[i, p1]
                    for p2 in range(8):
                        need = (-(s1 + syn_vec[j, p2])) % 3
                        key = int(need @ pows3)
                        hits = s1_map.get(key)
                        if hits:
                            for k, p3 in hits:
                                if k > j:
                                    emit((i, j, k), (p1, p2, p3))
                                    if len(found) >= max_words:
                                        return found

    if d > 4 and len(found) < max_words:
        pair_map: dict[int, list[tuple[int, int, int, int]]] = {}
        for k in range(n):
            for l in range(k + 1, n):
                for p3 in range(8):
                    s3 = syn_vec[k, p3]
                    for p4 in range(8):
                        key = int(((s3 + syn_vec[l, p4]) % 3) @ pows3)
                        pair_map.setdefault(key, []).append((k, l, p3, p4))
        for i in range(n):
            for j in range(i + 1, n):
                for p1 in PROJ_IDX:
                    s1 = syn_vec[i, p1]
                    for p2 in range(8):
                        need = (-(s1 + syn_vec[j, p2])) % 3
                        key = int(need @ pows3)
                        hits = pair_map.get(key)
                        if hits:
                            for k, l, p3, p4 in hits:
                                if k > j:
                                    emit((i, j, k, l), (p1, p2, p3, p4))
                                    if len(found) >= max_words:
                                        return found

    if d > 5:
        raise NotImplementedError("find_low_weight_dual_words supports d <= 5")
    return found


def solve_qutrit_extension_exact(
    n: int,
    k: int,
    d: int,
    u: int,
    G0: np.ndarray,
    *,
    sym_break_u: bool = True,
    eager_wt3: bool = True,
    verify_lrat: bool = True,
    max_cegar_rounds: int = 1000,
    lrat_out_dir: str | Path | None = None,
    case_tag: str = "inst",
    verbose: bool = False,
) -> ExtensionSolveResult:
    """Two-stage exact SAT + CaDiCaL 3.1.0 / lrat-check solver for pure [[n, k, d]]_3
    extending canonical S_bar_0 = G0 on T (|T| = t = n - u) with m = u - 1.
    """
    t0 = time.time()
    r = n - k
    t = n - u
    m = u - 1
    r_T = r - u
    assert u - math.ceil(u / 3) < d, (
        f"m = u - 1 is only guaranteed when u - ceil(u/3) < d; got u={u}, d={d}"
    )
    assert G0.shape == (r_T, 2 * t), f"Expected G0 shape {(r_T, 2*t)}, got {G0.shape}"
    G0_rref, piv_cols = gf3_rref(G0)
    assert G0_rref.shape[0] == r_T

    # Analytic check 1: d(G0) >= ceil(u/3)
    cws_G0 = all_codewords(G0_rref)
    min_g0_req = (u + 2) // 3
    if len(cws_G0) > 1:
        wts_G0 = np.count_nonzero(cws_G0[1:, :t] | cws_G0[1:, t:], axis=1)
        if int(wts_G0.min()) < min_g0_req:
            return ExtensionSolveResult(
                status="UNSAT_ANALYTIC",
                cegar_rounds=0,
                n_vars=0,
                n_clauses=0,
                elapsed_s=time.time() - t0,
                lrat_verified=True,
            )

    piv_set = set(piv_cols)
    free_cols = [c for c in range(2 * t) if c not in piv_set]
    X0 = G0_rref[:, :t].astype(np.int16)
    Z0 = G0_rref[:, t:].astype(np.int16)

    # =========================================================================
    # STAGE 2A: PURE-Y LINEAR CNF (ZERO BX, ZERO QUADRATIC PRODUCTS!)
    # =========================================================================
    cnf = F3CNFBuilder()
    Y: list[list[Trit]] = []
    Y_free_rows: list[list[Trit]] = []
    for b in range(m):
        row_t: list[Trit] = [cnf.CONST[0]] * (2 * t)
        free_t: list[Trit] = []
        for c in free_cols:
            tr = cnf.new_trit()
            row_t[c] = tr
            free_t.append(tr)
        Y.append(row_t)
        Y_free_rows.append(free_t)

    if sym_break_u:
        for b in range(m - 1):
            cnf.add_lex_leq(Y_free_rows[b], Y_free_rows[b + 1])

    G0_set = set()
    for row in cws_G0[1:]:
        nz = np.flatnonzero(row)
        if row[nz[0]] == 1:
            G0_set.add(row.tobytes())

    D0 = symplectic_dual_basis(G0_rref)
    cws_D0 = all_codewords(D0)
    for row in cws_D0[1:]:
        nz_pos = np.flatnonzero(row)
        if row[nz_pos[0]] != 1:
            continue
        wX_T = row[:t]
        wZ_T = row[t:]
        wt_T = int(np.count_nonzero(wX_T | wZ_T))
        req_wt = u if row.tobytes() in G0_set else d
        if wt_T >= req_wt:
            continue
        max_eq = u - (req_wt - wt_T)
        if max_eq < 0:
            return ExtensionSolveResult(
                status="UNSAT_ANALYTIC",
                cegar_rounds=0,
                n_vars=0,
                n_clauses=0,
                elapsed_s=time.time() - t0,
                lrat_verified=True,
            )
        s_trits: list[Trit] = []
        for b in range(m):
            terms_w: list[tuple[int, Trit]] = []
            for j in range(t):
                if wX_T[j] != 0:
                    terms_w.append((int(wX_T[j]), Y[b][t + j]))
                if wZ_T[j] != 0:
                    terms_w.append(((-int(wZ_T[j])) % 3, Y[b][j]))
            s_trits.append(cnf.lincomb(terms_w))
        s_trits.append(cnf.CONST[0])
        forb_k = max_eq + 1
        if forb_k <= u:
            for sub in itertools.combinations(range(u), forb_k):
                for c_val in (0, 1, 2):
                    if (u - 1) in sub and c_val != 0:
                        continue
                    cnf.add_clause([-s_trits[idx][c_val] for idx in sub if idx != u - 1])

    # Solve Stage 2A pure-Y immediately!
    s2a = Cadical195(bootstrap_with=cnf.clauses)
    sat_2a = s2a.solve()
    s2a.delete()
    if not sat_2a:
        lrat_ok, lrat_t = (True, 0.0)
        if verify_lrat:
            lrat_ok, lrat_t = certify_cnf_lrat(cnf, lrat_out_dir=lrat_out_dir, case_tag=f"{case_tag}_2a")
        if verbose:
            print(f"  UNSAT_2A ({cnf.n_vars} vars, {len(cnf.clauses)} cls, {time.time()-t0:.3f}s, lrat={lrat_t:.3f}s)", flush=True)
        return ExtensionSolveResult(
            status="UNSAT_2A_VERIFIED" if verify_lrat else "UNSAT_UNVERIFIED",
            cegar_rounds=0,
            n_vars=cnf.n_vars,
            n_clauses=len(cnf.clauses),
            elapsed_s=time.time() - t0,
            lrat_verified=lrat_ok if verify_lrat else False,
            lrat_elapsed_s=lrat_t,
        )

    # =========================================================================
    # STAGE 2B: FULL Y + BX + SHARED EAGER WT-2/WT-3 + CEGAR WT-4
    # =========================================================================
    BX: list[list[Trit]] = [[cnf.CONST[0]] * u for _ in range(m)]
    for b in range(m):
        for bp in range(b + 1, m):
            BX[b][bp] = cnf.new_trit()

    AX: list[list[Trit]] = [[cnf.CONST[0]] * u for _ in range(r_T)]
    for a in range(r_T):
        for b in range(m):
            terms: list[tuple[int, Trit]] = []
            for j in range(t):
                if Z0[a, j] != 0:
                    terms.append((int(Z0[a, j]), Y[b][j]))
                if X0[a, j] != 0:
                    terms.append(((-int(X0[a, j])) % 3, Y[b][t + j]))
            AX[a][b] = cnf.lincomb(terms)

    for b in range(m):
        for bp in range(b + 1, m):
            terms_bb: list[tuple[int, Trit]] = [(1, BX[b][bp])]
            for j in range(t):
                p1 = cnf.mul(Y[b][j], Y[bp][t + j])
                p2 = cnf.mul(Y[b][t + j], Y[bp][j])
                terms_bb.append((1, p1))
                terms_bb.append((2, p2))
            BX[bp][b] = cnf.lincomb(terms_bb)

    added_words: set[bytes] = set()

    def add_forbid_word(wX: np.ndarray, wZ: np.ndarray) -> bool:
        """Exact blocking clause for w not in S^perp using ZERO-variable constant-offset shifting!"""
        key = wX.tobytes() + wZ.tobytes()
        if key in added_words:
            return False
        added_words.add(key)
        if int(np.sum(wZ[:u])) % 3 != 0:
            return False
        row_lits: list[int] = []
        # Block 1 rows
        for a in range(r_T):
            c_part = 0
            for j in range(t):
                c_part = (c_part + int(wX[u + j]) * int(Z0[a, j]) - int(wZ[u + j]) * int(X0[a, j])) % 3
            terms_a: list[tuple[int, Trit]] = []
            for i in range(m):
                if wZ[i] != 0:
                    terms_a.append(((-int(wZ[i])) % 3, AX[a][i]))
            tr_a, c_in = cnf.lincomb_zero(terms_a)
            tot_c = (c_part + c_in) % 3
            if tr_a is None:
                if tot_c != 0:
                    return False  # Unconditionally nonzero!
            else:
                # Row inner product == 0 iff tr_a == (-tot_c) mod 3!
                row_lits.append(-tr_a[(-tot_c) % 3])
        # Block 2 rows
        for b in range(m):
            c_part = (int(wX[b]) - int(wX[u - 1])) % 3
            terms_b: list[tuple[int, Trit]] = []
            for i in range(m):
                if i != b and wZ[i] != 0:
                    terms_b.append(((-int(wZ[i])) % 3, BX[b][i]))
            for j in range(t):
                if wX[u + j] != 0:
                    terms_b.append((int(wX[u + j]), Y[b][t + j]))
                if wZ[u + j] != 0:
                    terms_b.append(((-int(wZ[u + j])) % 3, Y[b][j]))
            tr_b, c_in = cnf.lincomb_zero(terms_b)
            tot_c = (c_part + c_in) % 3
            if tr_b is None:
                if tot_c != 0:
                    return False  # Unconditionally nonzero!
            else:
                row_lits.append(-tr_b[(-tot_c) % 3])
        cnf.add_clause(row_lits)
        return True

    # Eager wt-2 touching U with wZ|_U != 0
    if d > 2:
        for i1 in range(u):
            for i2 in range(i1 + 1, u):
                for x1 in range(3):
                    for x2 in range(3):
                        # Projective fix: wZ[i1]=1, wZ[i2]=2
                        wX = np.zeros(n, dtype=np.uint8)
                        wZ = np.zeros(n, dtype=np.uint8)
                        wX[i1], wZ[i1] = x1, 1
                        wX[i2], wZ[i2] = x2, 2
                        add_forbid_word(wX, wZ)

    # Eager wt-3 touching U with wZ|_U != 0 (heavily shares lincomb trits!)
    if eager_wt3 and d > 3:
        # Type 3a: 2 coords in U (wZ=(1,2)) + 1 coord in T
        for i1 in range(u):
            for i2 in range(i1 + 1, u):
                for j in range(t):
                    for pT in range(8):
                        tx, tz = NZ_VECS[pT]
                        for x1 in range(3):
                            for x2 in range(3):
                                wX = np.zeros(n, dtype=np.uint8)
                                wZ = np.zeros(n, dtype=np.uint8)
                                wX[i1], wZ[i1] = x1, 1
                                wX[i2], wZ[i2] = x2, 2
                                wX[u + j], wZ[u + j] = tx, tz
                                add_forbid_word(wX, wZ)
        # Type 3b: 3 coords in U with sum(wZ)=0, wZ != 0
        for i1, i2, i3 in itertools.combinations(range(u), 3):
            # (1,1,1)
            for x1 in range(3):
                for x2 in range(3):
                    for x3 in range(3):
                        wX = np.zeros(n, dtype=np.uint8)
                        wZ = np.zeros(n, dtype=np.uint8)
                        wX[i1], wZ[i1] = x1, 1
                        wX[i2], wZ[i2] = x2, 1
                        wX[i3], wZ[i3] = x3, 1
                        add_forbid_word(wX, wZ)
            # permutations of (1, 2, 0)
            for z0_pos, z1_pos, z2_pos in ((i1, i2, i3), (i2, i1, i3), (i3, i1, i2)):
                for x0 in (1, 2):  # must be nonzero on z=0 coord
                    for x1 in range(3):
                        for x2 in range(3):
                            wX = np.zeros(n, dtype=np.uint8)
                            wZ = np.zeros(n, dtype=np.uint8)
                            wX[z0_pos], wZ[z0_pos] = x0, 0
                            wX[z1_pos], wZ[z1_pos] = x1, 1
                            wX[z2_pos], wZ[z2_pos] = x2, 2
                            add_forbid_word(wX, wZ)

    solver = Cadical195()
    flushed_idx = 0

    def flush_clauses() -> None:
        nonlocal flushed_idx
        for cl in cnf.clauses[flushed_idx:]:
            solver.add_clause(cl)
        flushed_idx = len(cnf.clauses)

    for rnd in range(1, max_cegar_rounds + 1):
        flush_clauses()
        sat = solver.solve()
        if not sat:
            solver.delete()
            lrat_ok, lrat_t = (False, 0.0)
            if verify_lrat:
                lrat_ok, lrat_t = certify_cnf_lrat(cnf, lrat_out_dir=lrat_out_dir, case_tag=f"{case_tag}_2b")
            if verbose:
                print(
                    f"  UNSAT_2B in {rnd} CEGAR rounds ({cnf.n_vars} vars, {len(cnf.clauses)} cls, "
                    f"total {time.time()-t0:.2f}s, lrat={lrat_t:.2f}s)",
                    flush=True,
                )
            return ExtensionSolveResult(
                status="UNSAT_2B_VERIFIED" if verify_lrat else "UNSAT_UNVERIFIED",
                cegar_rounds=rnd,
                n_vars=cnf.n_vars,
                n_clauses=len(cnf.clauses),
                elapsed_s=time.time() - t0,
                lrat_verified=lrat_ok,
                lrat_elapsed_s=lrat_t,
            )

        model_set = {lit for lit in solver.get_model() if lit > 0}
        X_mat = np.zeros((r, n), dtype=np.uint8)
        Z_mat = np.zeros((r, n), dtype=np.uint8)
        X_mat[0, :u] = 1
        for a in range(r_T):
            for i in range(m):
                X_mat[1 + a, i] = read_trit_val(model_set, AX[a][i])
            X_mat[1 + a, u:] = X0[a]
            Z_mat[1 + a, u:] = Z0[a]
        for b in range(m):
            row_i = 1 + r_T + b
            for i in range(m):
                if i != b:
                    X_mat[row_i, i] = read_trit_val(model_set, BX[b][i])
            Z_mat[row_i, b] = 1
            Z_mat[row_i, u - 1] = 2
            for j in range(t):
                X_mat[row_i, u + j] = read_trit_val(model_set, Y[b][j])
                Z_mat[row_i, u + j] = read_trit_val(model_set, Y[b][t + j])

        comm = (X_mat.astype(np.int32) @ Z_mat.T.astype(np.int32) - Z_mat.astype(np.int32) @ X_mat.T.astype(np.int32)) % 3
        assert not comm.any(), "BUG: reconstructed stabilizer does not commute!"
        rref_chk, _ = gf3_rref(np.hstack([X_mat, Z_mat]))
        assert rref_chk.shape[0] == r, f"BUG: reconstructed rank {rref_chk.shape[0]} != {r}"

        violators = find_low_weight_dual_words(X_mat, Z_mat, d=d, max_words=300)
        if not violators:
            solver.delete()
            if verbose:
                print(f"  !!! SAT: FOUND PURE [[{n}, {k}, {d}]]_3 in {rnd} CEGAR rounds ({time.time()-t0:.3f}s) !!!", flush=True)
            return ExtensionSolveResult(
                status="SAT",
                cegar_rounds=rnd,
                n_vars=cnf.n_vars,
                n_clauses=len(cnf.clauses),
                elapsed_s=time.time() - t0,
                X=X_mat,
                Z=Z_mat,
            )
        added = 0
        for _wt, wX, wZ in violators:
            if add_forbid_word(wX, wZ):
                added += 1
        assert added > 0, "BUG: violator was already blocked or unconditionally nonzero!"
        if verbose and rnd % 25 == 0:
            print(f"    round {rnd}: {len(violators)} viols (min wt={violators[0][0]}), vars={cnf.n_vars}, cls={len(cnf.clauses)}", flush=True)

    solver.delete()
    return ExtensionSolveResult(
        status="TIMEOUT",
        cegar_rounds=max_cegar_rounds,
        n_vars=cnf.n_vars,
        n_clauses=len(cnf.clauses),
        elapsed_s=time.time() - t0,
    )


def _iter_wz_u(u: int, max_wt: int):
    """Yield all projective canonical wZ_U in H_0 \\ {0} of weight 2..max_wt
    (sum == 0 mod 3, first nonzero entry == 1).
    """
    for sz in range(2, min(u, max_wt) + 1):
        for cols in itertools.combinations(range(u), sz):
            # First nonzero entry fixed to 1; remaining sz-1 entries in {1, 2} summing to 2 mod 3
            for rest in itertools.product((1, 2), repeat=sz - 1):
                if (1 + sum(rest)) % 3 != 0:
                    continue
                wz = [0] * u
                wz[cols[0]] = 1
                for c, val in zip(cols[1:], rest):
                    wz[c] = val
                yield sz, cols, wz


def _iter_w_t(t: int, wt: int):
    """Yield all (non-projective!) vectors (wX_T, wZ_T) in F_3^{2t} of exact Hamming weight wt."""
    if wt == 0:
        yield (), ()
        return
    for cols in itertools.combinations(range(t), wt):
        for p_idxs in itertools.product(range(8), repeat=wt):
            yield cols, p_idxs


def _trie_forbid_cubes(forb_mask: np.ndarray) -> list[list[tuple[int, int]]]:
    """Compress a boolean mask over F_3^d (big-endian lex order) into exact minimal forbidden cubes."""
    cubes: list[list[tuple[int, int]]] = []

    def rec(arr: np.ndarray, depth: int, prefix: list[tuple[int, int]]) -> None:
        if arr.all():
            cubes.append(list(prefix))
            return
        if not arr.any():
            return
        step = arr.size // 3
        for v in range(3):
            rec(arr[v * step : (v + 1) * step], depth + 1, prefix + [(depth, v)])

    rec(forb_mask, 0, [])
    return cubes


def solve_qutrit_extension_projected(
    n: int,
    k: int,
    d: int,
    u: int,
    G0: np.ndarray,
    *,
    sym_break_u: bool = True,
    sym_break_neg: bool = False,
    sym_break_full_su: bool = False,
    sym_break_bx01: bool = True,
    sym_break_ax_distinct: bool = True,
    try_2b_light: bool = True,
    fixed_Y0: list[int] | tuple[int, ...] | np.ndarray | None = None,
    fixed_Y0_prefix: list[int] | tuple[int, ...] | None = None,
    orbit_min_img: np.ndarray | None = None,
    stage2a_only: bool = False,
    use_external_cadical_2a: bool = False,
    use_external_cadical_2b: bool = False,
    verify_lrat: bool = True,
    lrat_out_dir: str | Path | None = None,
    case_tag: str = "inst",
    verbose: bool = False,
) -> ExtensionSolveResult:
    """1-SHOT ZERO-CEGAR exact SAT + CaDiCaL 3.1.0 / lrat-check solver using exact w_X|_U
    projection elimination!

    Optional `fixed_Y0` pins row 0 of Y_free_rows to a concrete orbit representative v*
    (from Aut(G0) x {-I} acting on F_3^{2t}/rowspace(G0)), collapsing all Y[0]*Y[b']
    quadratic products to linear expressions and enforcing v* <=_lex Y[1] <=_lex ... <=_lex Y[m-1].
    """
    t0 = time.time()
    r = n - k
    t = n - u
    m = u - 1
    r_T = r - u
    assert u - math.ceil(u / 3) < d
    assert G0.shape == (r_T, 2 * t)
    G0_rref, piv_cols = gf3_rref(G0)
    assert G0_rref.shape[0] == r_T

    cws_G0 = all_codewords(G0_rref)
    if len(cws_G0) > 1:
        wts_G0 = np.count_nonzero(cws_G0[1:, :t] | cws_G0[1:, t:], axis=1)
        if int(wts_G0.min()) < (u + 2) // 3:
            return ExtensionSolveResult(
                status="UNSAT_ANALYTIC",
                cegar_rounds=0,
                n_vars=0,
                n_clauses=0,
                elapsed_s=time.time() - t0,
                lrat_verified=True,
            )

    piv_set = set(piv_cols)
    free_cols = [c for c in range(2 * t) if c not in piv_set]
    X0 = G0_rref[:, :t].astype(np.int16)
    Z0 = G0_rref[:, t:].astype(np.int16)

    # =========================================================================
    # STAGE 2A: PURE-Y LINEAR CNF (INCLUDING AX-ONLY w_X-ELIMINATED CLAUSES!)
    # =========================================================================
    cnf = F3CNFBuilder()
    Y: list[list[Trit]] = []
    Y_free_rows: list[list[Trit]] = []
    for b in range(m):
        row_t: list[Trit] = [cnf.CONST[0]] * (2 * t)
        free_t: list[Trit] = []
        for idx_c, c in enumerate(free_cols):
            if b == 0 and fixed_Y0 is not None:
                tr = cnf.CONST[int(fixed_Y0[idx_c]) % 3]
            elif b == 0 and fixed_Y0_prefix is not None and idx_c < len(fixed_Y0_prefix):
                tr = cnf.CONST[int(fixed_Y0_prefix[idx_c]) % 3]
            else:
                tr = cnf.new_trit()
            row_t[c] = tr
            free_t.append(tr)
        Y.append(row_t)
        Y_free_rows.append(free_t)

    if sym_break_u:
        for b in range(m - 1):
            cnf.add_lex_leq(Y_free_rows[b], Y_free_rows[b + 1])
    if sym_break_neg or sym_break_full_su:
        # Global -I on U maps Y[b] -> -Y[b] simultaneously for all b (sound together with S_{u-1})
        # Choose Y[0] = min_lex_{b, eps in {+1,-1}} eps*Y[b] => Y[0] <=_lex -Y[b] for all b!
        for b in range(m):
            cnf.add_lex_leq(Y_free_rows[0], [cnf.neg(tr) for tr in Y_free_rows[b]])
    if sym_break_full_su:
        # Full S_u x {-I} on U translates origin 0 to any coordinate j in U, mapping rows to
        # {Y[i] - Y[j] : i != j}. Choosing Y[0] as the global lex-min over all ordered pairs
        # (i, j) and Aut(G0) x {-I} enforces:
        #   1. Y[0] <=_lex +-(Y[j] - Y[i]) for all 0 <= i < j < m, AND
        #   2. when fixed_Y0 + orbit_min_img are provided, neither Y[b] nor (Y[j] - Y[i]) may
        #      land in any Aut(G0) x {-I} orbit with canonical rep strictly <_lex fixed_Y0.
        dim_free = len(free_cols)
        forb_cubes: list[list[tuple[int, int]]] = []
        if fixed_Y0 is not None and orbit_min_img is not None:
            pows_be = 3 ** np.arange(dim_free - 1, -1, -1, dtype=np.int32)
            rep_id = int(np.asarray(fixed_Y0, dtype=np.int32) @ pows_be)
            forb_cubes = _trie_forbid_cubes(orbit_min_img < rep_id)
            for b in range(1, m):
                for cube in forb_cubes:
                    cnf.add_clause([-Y_free_rows[b][c][v] for c, v in cube])
        for i_row in range(m):
            for j_row in range(i_row + 1, m):
                diff_ji = [
                    cnf.add(Y_free_rows[j_row][c], cnf.neg(Y_free_rows[i_row][c]))
                    for c in range(dim_free)
                ]
                cnf.add_lex_leq(Y_free_rows[0], diff_ji)
                cnf.add_lex_leq(Y_free_rows[0], [cnf.neg(tr) for tr in diff_ji])
                for cube in forb_cubes:
                    cnf.add_clause([-diff_ji[c][v] for c, v in cube])

    # AX[a][b] is PURELY LINEAR IN Y!
    AX: list[list[Trit]] = [[cnf.CONST[0]] * u for _ in range(r_T)]
    for a in range(r_T):
        for b in range(m):
            terms: list[tuple[int, Trit]] = []
            for j in range(t):
                if Z0[a, j] != 0:
                    terms.append((int(Z0[a, j]), Y[b][j]))
                if X0[a, j] != 0:
                    terms.append(((-int(X0[a, j])) % 3, Y[b][t + j]))
            AX[a][b] = cnf.lincomb(terms)

    # Exact pigeonhole cut for u = d + 1 >= 6 (e.g. u = 6, d = 5):
    # If AX[:, i1] == AX[:, i2] (including i2 = u-1 where AX[:, u-1] == 0), then a weight-2
    # w_Z on {i1, i2} with w_T = 0 requires m-2 >= 3 pairwise-distinct values in {1, 2}
    # (when u-1 not in {i1, i2}) or m-1 >= 4 pairwise-distinct values in {0, 1, 2}
    # (when u-1 in {i1, i2}), both impossible by pigeonhole. Thus all u columns of AX are distinct!
    if sym_break_ax_distinct and u == d + 1 and u >= 6:
        for i in range(m):
            cnf.add_clause([-AX[a][i][0] for a in range(r_T)])
        for i in range(m):
            for j in range(i + 1, m):
                diff_ij = [cnf.add(AX[a][i], cnf.neg(AX[a][j])) for a in range(r_T)]
                cnf.add_clause([-diff_ij[a][0] for a in range(r_T)])

    G0_set = set()
    for row in cws_G0[1:]:
        nz = np.flatnonzero(row)
        if row[nz[0]] == 1:
            G0_set.add(row.tobytes())

    D0 = symplectic_dual_basis(G0_rref)
    cws_D0 = all_codewords(D0)
    for row in cws_D0[1:]:
        nz_pos = np.flatnonzero(row)
        if row[nz_pos[0]] != 1:
            continue
        wX_T, wZ_T = row[:t], row[t:]
        wt_T = int(np.count_nonzero(wX_T | wZ_T))
        req_wt = u if row.tobytes() in G0_set else d
        if wt_T >= req_wt:
            continue
        max_eq = u - (req_wt - wt_T)
        if max_eq < 0:
            return ExtensionSolveResult(
                status="UNSAT_ANALYTIC",
                cegar_rounds=0,
                n_vars=0,
                n_clauses=0,
                elapsed_s=time.time() - t0,
                lrat_verified=True,
            )
        s_trits: list[Trit] = []
        for b in range(m):
            terms_w: list[tuple[int, Trit]] = []
            for j in range(t):
                if wX_T[j] != 0:
                    terms_w.append((int(wX_T[j]), Y[b][t + j]))
                if wZ_T[j] != 0:
                    terms_w.append(((-int(wZ_T[j])) % 3, Y[b][j]))
            s_trits.append(cnf.lincomb(terms_w))
        s_trits.append(cnf.CONST[0])
        forb_k = max_eq + 1
        if forb_k <= u:
            for sub in itertools.combinations(range(u), forb_k):
                for c_val in (0, 1, 2):
                    if (u - 1) in sub and c_val != 0:
                        continue
                    cnf.add_clause([-s_trits[idx][c_val] for idx in sub if idx != u - 1])

    # Pure-Y AX-only projected clauses (when f_sz >= m and (u-1 not in F or len(rem_b) <= 1)!)
    # Specifically, whenever d - 1 - wt_T >= m (e.g. u=5, d=5, wt_T=0 -> f_sz=4=m!), ALL Block-2 rows vanish!
    for sz, s_z_cols, wz in _iter_wz_u(u, d - 1):
        max_wt_t = d - 1 - sz
        for wt_t in range(max_wt_t + 1):
            f_sz = min(u, d - 1 - wt_t)
            if f_sz < m:
                continue
            # Check if there exists F superset of S_Z of size f_sz eliminating all Block-2 rows!
            # Either u-1 not in F and |F| == m (i.e. u-1 not in S_Z and f_sz == m),
            # OR u-1 in F and len(rem_b) <= 1 (i.e. f_sz >= m)!
            # In fact, whenever f_sz >= m, EVERY S_Z of size <= f_sz extends to some F of size f_sz >= m
            # which ALWAYS eliminates all m Block-2 rows!
            ax_terms = [
                [((-wz[i]) % 3, AX[a][i]) for i in s_z_cols if i != u - 1]
                for a in range(r_T)
            ]
            ax_res = [cnf.lincomb_zero(ax_terms[a]) for a in range(r_T)]
            for t_cols, t_pis in _iter_w_t(t, wt_t):
                b1_lits: list[int] = []
                uncond = False
                for a in range(r_T):
                    c_part = 0
                    for col, pi in zip(t_cols, t_pis):
                        wx_j, wz_j = NZ_VECS[pi]
                        c_part = (c_part + wx_j * int(Z0[a, col]) - wz_j * int(X0[a, col])) % 3
                    tr_a, c_in = ax_res[a]
                    tot_c = (c_part + c_in) % 3
                    if tr_a is None:
                        if tot_c != 0:
                            uncond = True
                            break
                    else:
                        b1_lits.append(-tr_a[(-tot_c) % 3])
                if not uncond:
                    cnf.add_clause(b1_lits)

    # Check if an empty clause was already derived analytically (e.g., fixed_Y0 = 0 violates 4-in-U)
    if any(len(cl) == 0 for cl in cnf.clauses):
        return ExtensionSolveResult(
            status="UNSAT_ANALYTIC",
            cegar_rounds=0,
            n_vars=cnf.n_vars,
            n_clauses=len(cnf.clauses),
            elapsed_s=time.time() - t0,
            lrat_verified=True,
        )

    # Solve Stage 2A pure-Y!
    if use_external_cadical_2a and verify_lrat:
        with tempfile.TemporaryDirectory() as td:
            cnf_p = Path(td) / "inst2a.cnf"
            lrat_p = Path(td) / "inst2a.lrat"
            if lrat_out_dir is not None:
                out_d = Path(lrat_out_dir)
                out_d.mkdir(parents=True, exist_ok=True)
                cnf_p = out_d / f"{case_tag}_2a.cnf"
                lrat_p = out_d / f"{case_tag}_2a.lrat"
            cnf.write_dimacs(cnf_p)
            r1 = subprocess.run(
                [CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
                capture_output=True,
                text=True,
            )
            if r1.returncode == 20:
                tl0 = time.time()
                r2 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
                lrat_t = time.time() - tl0
                if not (r2.returncode == 0 and "c VERIFIED" in r2.stdout):
                    raise RuntimeError(f"lrat-check FAILED: {r2.stdout} {r2.stderr}")
                return ExtensionSolveResult(
                    status="UNSAT_2A_VERIFIED",
                    cegar_rounds=0,
                    n_vars=cnf.n_vars,
                    n_clauses=len(cnf.clauses),
                    elapsed_s=time.time() - t0,
                    lrat_verified=True,
                    lrat_elapsed_s=lrat_t,
                )
            assert r1.returncode == 10, f"CaDiCaL 2A unexpected rc={r1.returncode}: {r1.stderr}"
            if lrat_out_dir is not None:
                cnf_p.unlink(missing_ok=True)
                lrat_p.unlink(missing_ok=True)
            sat_2a = True
    else:
        s2a = Cadical195(bootstrap_with=cnf.clauses)
        sat_2a = s2a.solve()
        s2a.delete()
        if not sat_2a:
            lrat_ok, lrat_t = (True, 0.0)
            if verify_lrat:
                lrat_ok, lrat_t = certify_cnf_lrat(cnf, lrat_out_dir=lrat_out_dir, case_tag=f"{case_tag}_2a")
            if verbose:
                print(f"  UNSAT_2A ({cnf.n_vars} vars, {len(cnf.clauses)} cls, {time.time()-t0:.3f}s, lrat={lrat_t:.3f}s)", flush=True)
            return ExtensionSolveResult(
                status="UNSAT_2A_VERIFIED" if verify_lrat else "UNSAT_UNVERIFIED",
                cegar_rounds=0,
                n_vars=cnf.n_vars,
                n_clauses=len(cnf.clauses),
                elapsed_s=time.time() - t0,
                lrat_verified=lrat_ok if verify_lrat else False,
                lrat_elapsed_s=lrat_t,
            )

    if stage2a_only:
        return ExtensionSolveResult(
            status="SAT_2A",
            cegar_rounds=0,
            n_vars=cnf.n_vars,
            n_clauses=len(cnf.clauses),
            elapsed_s=time.time() - t0,
            lrat_verified=False,
        )

    # =========================================================================
    # STAGE 2B: FULL Y + BX + complete one-shot w_X|_U projected clauses
    # =========================================================================
    BX: list[list[Trit]] = [[cnf.CONST[0]] * u for _ in range(m)]
    for b in range(m):
        for bp in range(b + 1, m):
            # Exact 3x local-Clifford symmetry break on U:
            # Applying shear P_j(2*alpha) on j in {0..u-2}, P_{u-1}(alpha) on u-1,
            # plus adding alpha * Row_0 to every Block-2 row leaves Row_0, G0, AX, and Y
            # pointwise unchanged while shifting every off-diagonal BX[b][bp] -> BX[b][bp] + alpha mod 3.
            # Choosing alpha = -BX[0][1] mod 3 sets BX[0][1] = 0 with zero loss of generality.
            if sym_break_bx01 and b == 0 and bp == 1:
                BX[b][bp] = cnf.CONST[0]
            else:
                BX[b][bp] = cnf.new_trit()

    for b in range(m):
        for bp in range(b + 1, m):
            terms_bb: list[tuple[int, Trit]] = [(1, BX[b][bp])]
            for j in range(t):
                p1 = cnf.mul(Y[b][j], Y[bp][t + j])
                p2 = cnf.mul(Y[b][t + j], Y[bp][j])
                terms_bb.append((1, p1))
                terms_bb.append((2, p2))
            BX[bp][b] = cnf.lincomb(terms_bb)

    wz_u_list = list(_iter_wz_u(u, d - 1))
    wz_u_precomp = []
    for sz, s_z_cols, wz in wz_u_list:
        s_z_set = set(s_z_cols)
        other_u = [i for i in range(u) if i not in s_z_set]
        ax_terms = [
            [((-wz[i]) % 3, AX[a][i]) for i in s_z_cols if i != u - 1]
            for a in range(r_T)
        ]
        ax_res = [cnf.lincomb_zero(ax_terms[a]) for a in range(r_T)]
        bx_terms = [
            [((-wz[i]) % 3, BX[b][i]) for i in s_z_cols if i != u - 1 and i != b]
            for b in range(m)
        ]
        wz_u_precomp.append((sz, s_z_set, other_u, ax_res, bx_terms))

    wt_Y_cache: dict[tuple[tuple[int, ...], tuple[int, ...]], list[tuple[Trit | None, int]]] = {}

    def _emit_stage2b_wt_t(wt_t: int) -> None:
        f_sz = min(u, d - 1 - wt_t)
        if f_sz >= m:
            return  # already fully handled in Stage 2A
        # Populate wt_Y_cache for this wt_t
        for t_cols, t_pis in _iter_w_t(t, wt_t):
            res_b = []
            for b in range(m):
                terms_y: list[tuple[int, Trit]] = []
                for col, pi in zip(t_cols, t_pis):
                    wx_j, wz_j = NZ_VECS[pi]
                    if wx_j != 0:
                        terms_y.append((wx_j, Y[b][t + col]))
                    if wz_j != 0:
                        terms_y.append(((-wz_j) % 3, Y[b][col]))
                res_b.append(cnf.lincomb_zero(terms_y))
            wt_Y_cache[(t_cols, t_pis)] = res_b

        for sz, s_z_set, other_u, ax_res, bx_terms in wz_u_precomp:
            if wt_t > d - 1 - sz:
                continue
            extra_k = f_sz - sz
            F_list = [s_z_set | set(ex) for ex in itertools.combinations(other_u, extra_k)]
            needed_bs = set()
            for F_set in F_list:
                for b in range(m):
                    if b not in F_set:
                        needed_bs.add(b)
            for t_cols, t_pis in _iter_w_t(t, wt_t):
                b1_lits: list[int] = []
                uncond_b1 = False
                for a in range(r_T):
                    c_part = 0
                    for col, pi in zip(t_cols, t_pis):
                        wx_j, wz_j = NZ_VECS[pi]
                        c_part = (c_part + wx_j * int(Z0[a, col]) - wz_j * int(X0[a, col])) % 3
                    tr_a, c_in = ax_res[a]
                    tot_c = (c_part + c_in) % 3
                    if tr_a is None:
                        if tot_c != 0:
                            uncond_b1 = True
                            break
                    else:
                        b1_lits.append(-tr_a[(-tot_c) % 3])
                if uncond_b1:
                    continue
                y_res_list = wt_Y_cache[(t_cols, t_pis)]
                R_res: dict[int, tuple[Trit | None, int]] = {}
                for b in needed_bs:
                    tr_y, cy = y_res_list[b]
                    terms_r = list(bx_terms[b])
                    if tr_y is not None:
                        terms_r.append((1, tr_y))
                    tr_r, cr = cnf.lincomb_zero(terms_r)
                    R_res[b] = (tr_r, (cr + cy) % 3)
                for F_set in F_list:
                    rem_b = [b for b in range(m) if b not in F_set]
                    if (u - 1) not in F_set:
                        cl = list(b1_lits)
                        skip = False
                        for b in rem_b:
                            tr_r, cr = R_res[b]
                            if tr_r is None:
                                if cr != 0:
                                    skip = True
                                    break
                            else:
                                cl.append(-tr_r[(-cr) % 3])
                        if not skip:
                            cnf.add_clause(cl)
                    else:
                        if len(rem_b) <= 1:
                            cnf.add_clause(list(b1_lits))
                        else:
                            for c_val in (0, 1, 2):
                                cl = list(b1_lits)
                                skip = False
                                for b in rem_b:
                                    tr_r, cr = R_res[b]
                                    if tr_r is None:
                                        if cr != c_val:
                                            skip = True
                                            break
                                    else:
                                        cl.append(-tr_r[(c_val - cr) % 3])
                                if not skip:
                                    cnf.add_clause(cl)

    max_wt_t_all = d - 3
    # Optional Stage 2B-Light fast path: emit wt_t <= 1 first (strict sound relaxation of full 2B!)
    if try_2b_light and max_wt_t_all >= 2:
        for wt_t in range(min(2, max_wt_t_all + 1)):
            _emit_stage2b_wt_t(wt_t)
        if any(len(cl) == 0 for cl in cnf.clauses):
            return ExtensionSolveResult(
                status="UNSAT_ANALYTIC",
                cegar_rounds=1,
                n_vars=cnf.n_vars,
                n_clauses=len(cnf.clauses),
                elapsed_s=time.time() - t0,
                lrat_verified=True,
            )
        if use_external_cadical_2b and verify_lrat:
            with tempfile.TemporaryDirectory() as td:
                cnf_p = Path(td) / "inst2bl.cnf"
                lrat_p = Path(td) / "inst2bl.lrat"
                if lrat_out_dir is not None:
                    out_d = Path(lrat_out_dir)
                    out_d.mkdir(parents=True, exist_ok=True)
                    cnf_p = out_d / f"{case_tag}_2bl.cnf"
                    lrat_p = out_d / f"{case_tag}_2bl.lrat"
                cnf.write_dimacs(cnf_p)
                r1 = subprocess.run(
                    [CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
                    capture_output=True,
                    text=True,
                )
                if r1.returncode == 20:
                    tl0 = time.time()
                    r2 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
                    lrat_t = time.time() - tl0
                    if not (r2.returncode == 0 and "c VERIFIED" in r2.stdout):
                        raise RuntimeError(f"lrat-check FAILED: {r2.stdout} {r2.stderr}")
                    return ExtensionSolveResult(
                        status="UNSAT_2B_VERIFIED",
                        cegar_rounds=1,
                        n_vars=cnf.n_vars,
                        n_clauses=len(cnf.clauses),
                        elapsed_s=time.time() - t0,
                        lrat_verified=True,
                        lrat_elapsed_s=lrat_t,
                    )
                assert r1.returncode == 10, f"CaDiCaL 2B-Light unexpected rc={r1.returncode}: {r1.stderr}"
                if lrat_out_dir is not None:
                    cnf_p.unlink(missing_ok=True)
                    lrat_p.unlink(missing_ok=True)
        else:
            s2bl = Cadical195(bootstrap_with=cnf.clauses)
            sat_2bl = s2bl.solve()
            s2bl.delete()
            if not sat_2bl:
                lrat_ok, lrat_t = (False, 0.0)
                if verify_lrat:
                    lrat_ok, lrat_t = certify_cnf_lrat(cnf, lrat_out_dir=lrat_out_dir, case_tag=f"{case_tag}_2bl")
                return ExtensionSolveResult(
                    status="UNSAT_2B_VERIFIED" if verify_lrat else "UNSAT_UNVERIFIED",
                    cegar_rounds=1,
                    n_vars=cnf.n_vars,
                    n_clauses=len(cnf.clauses),
                    elapsed_s=time.time() - t0,
                    lrat_verified=lrat_ok,
                    lrat_elapsed_s=lrat_t,
                )
        for wt_t in range(2, max_wt_t_all + 1):
            _emit_stage2b_wt_t(wt_t)
    else:
        for wt_t in range(max_wt_t_all + 1):
            _emit_stage2b_wt_t(wt_t)

    if verbose:
        print(f"  Built 1-shot projected CNF: {cnf.n_vars} vars, {len(cnf.clauses)} cls in {time.time()-t0:.2f}s", flush=True)

    if any(len(cl) == 0 for cl in cnf.clauses):
        return ExtensionSolveResult(
            status="UNSAT_ANALYTIC",
            cegar_rounds=1,
            n_vars=cnf.n_vars,
            n_clauses=len(cnf.clauses),
            elapsed_s=time.time() - t0,
            lrat_verified=True,
        )

    if use_external_cadical_2b and verify_lrat:
        with tempfile.TemporaryDirectory() as td:
            cnf_p = Path(td) / "inst2b.cnf"
            lrat_p = Path(td) / "inst2b.lrat"
            if lrat_out_dir is not None:
                out_d = Path(lrat_out_dir)
                out_d.mkdir(parents=True, exist_ok=True)
                cnf_p = out_d / f"{case_tag}_2b.cnf"
                lrat_p = out_d / f"{case_tag}_2b.lrat"
            cnf.write_dimacs(cnf_p)
            r1 = subprocess.run(
                [CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
                capture_output=True,
                text=True,
            )
            if r1.returncode == 20:
                tl0 = time.time()
                r2 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
                lrat_t = time.time() - tl0
                if not (r2.returncode == 0 and "c VERIFIED" in r2.stdout):
                    raise RuntimeError(f"lrat-check FAILED: {r2.stdout} {r2.stderr}")
                return ExtensionSolveResult(
                    status="UNSAT_2B_VERIFIED",
                    cegar_rounds=1,
                    n_vars=cnf.n_vars,
                    n_clauses=len(cnf.clauses),
                    elapsed_s=time.time() - t0,
                    lrat_verified=True,
                    lrat_elapsed_s=lrat_t,
                )
            assert r1.returncode == 10, f"CaDiCaL 2B unexpected rc={r1.returncode}: {r1.stderr}"
            model_set = set()
            for line in r1.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line[2:].split():
                        val = int(tok)
                        if val > 0:
                            model_set.add(val)
    else:
        solver = Cadical195(bootstrap_with=cnf.clauses)
        sat = solver.solve()
        if not sat:
            solver.delete()
            lrat_ok, lrat_t = (False, 0.0)
            if verify_lrat:
                lrat_ok, lrat_t = certify_cnf_lrat(cnf, lrat_out_dir=lrat_out_dir, case_tag=f"{case_tag}_2b")
            return ExtensionSolveResult(
                status="UNSAT_2B_VERIFIED" if verify_lrat else "UNSAT_UNVERIFIED",
                cegar_rounds=1,
                n_vars=cnf.n_vars,
                n_clauses=len(cnf.clauses),
                elapsed_s=time.time() - t0,
                lrat_verified=lrat_ok,
                lrat_elapsed_s=lrat_t,
            )
        model_set = {lit for lit in solver.get_model() if lit > 0}
        solver.delete()
    X_mat = np.zeros((r, n), dtype=np.uint8)
    Z_mat = np.zeros((r, n), dtype=np.uint8)
    X_mat[0, :u] = 1
    for a in range(r_T):
        for i in range(m):
            X_mat[1 + a, i] = read_trit_val(model_set, AX[a][i])
        X_mat[1 + a, u:] = X0[a]
        Z_mat[1 + a, u:] = Z0[a]
    for b in range(m):
        row_i = 1 + r_T + b
        for i in range(m):
            if i != b:
                X_mat[row_i, i] = read_trit_val(model_set, BX[b][i])
        Z_mat[row_i, b] = 1
        Z_mat[row_i, u - 1] = 2
        for j in range(t):
            X_mat[row_i, u + j] = read_trit_val(model_set, Y[b][j])
            Z_mat[row_i, u + j] = read_trit_val(model_set, Y[b][t + j])

    comm = (X_mat.astype(np.int32) @ Z_mat.T.astype(np.int32) - Z_mat.astype(np.int32) @ X_mat.T.astype(np.int32)) % 3
    assert not comm.any(), "BUG: reconstructed stabilizer does not commute!"
    rref_chk, _ = gf3_rref(np.hstack([X_mat, Z_mat]))
    assert rref_chk.shape[0] == r, f"BUG: reconstructed rank {rref_chk.shape[0]} != {r}"
    viols = find_low_weight_dual_words(X_mat, Z_mat, d=d, max_words=5)
    assert len(viols) == 0, f"BUG: 1-shot projected model had {len(viols)} weight<{d} dual words (min wt={viols[0][0]})!"
    return ExtensionSolveResult(
        status="SAT",
        cegar_rounds=1,
        n_vars=cnf.n_vars,
        n_clauses=len(cnf.clauses),
        elapsed_s=time.time() - t0,
        X=X_mat,
        Z=Z_mat,
    )


