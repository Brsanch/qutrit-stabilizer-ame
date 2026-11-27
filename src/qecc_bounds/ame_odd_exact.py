r"""Exact solver and certifier for odd-length qutrit stabilizer AME states
[[2d - 1, 0, d]]_3 (d in {5, 6, 8}, i.e. AME(9,3), AME(11,3), AME(15,3)).

Proof architecture for [[2d - 1, 0, d]]_3 (k = 0, self-dual S = S^\perp):
  1. Pure-code forced: k = 0 implies S = S^\perp, so w_min(S) >= d automatically (zero impure cases).
  2. Unique weight enumerator (exact Fraction Gaussian elimination on B_j = A_j for j = 0..d-1):
     verifies A_d = 2 * C(2d - 1, d) (so every d-subset supports a unique projective wt-d stabilizer)
     and certifies u >= d + 1 infeasible via exact integer Farkas certificate.
  3. Exact self-dual G_0 classification on t = d - 1 qutrits with d(G_0) >= ceil(d / 3):
     every stabilizer AME(2d - 1, 3) shortens on U (|U| = d) with m_Z = d - 1 forced
     (since floor(2d / 3) < d) to a self-dual [[d - 1, 0, >= ceil(d / 3)]]_3 code G_0.
  4. Exact C bitset d-clique zero-sum weight-(d - 1) dual-basis enumerator (ame_odd_exact_c.c):
     finds ALL valid dual bases {w^{(0)}, ..., w^{(d-1)}} subset G_0 up to Aut(G_0) x {-I} x S_d,
     recovering the exact unique dual matrix Y_free for every survivor.
  5. Exact z-coset filter (wt_T(c . Y) >= d - floor((2d + z)/3)) + exact BX SAT with
     CaDiCaL 3.1.0 --lrat + lrat-check ('c VERIFIED') on every surviving Y!
"""

from __future__ import annotations

import ctypes
from fractions import Fraction
import itertools
from math import comb
import os
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Any

import numpy as np
from pysat.solvers import Cadical195

from qecc_bounds.enumerators import hamming_macwilliams_matrix, hamming_shadow_matrix
from qecc_bounds.farkas import find_farkas_certificate, verify_farkas_exact
from qecc_bounds.qutrit_lc import (
    all_codewords,
    dual_min_distance,
    enumerate_self_orthogonal_qutrit_classes,
    gf3_rref,
    lc_certificate,
    quotient_aut_group,
    symplectic_dual_basis,
)
from qecc_bounds.qutrit_shorten_sat import (
    CADICAL_BIN,
    LRAT_CHECK_BIN,
    F3CNFBuilder,
    read_trit_val,
)

_LIB: ctypes.CDLL | None = None
_F3_TAB_CACHE: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = {}


def load_ame_odd_lib() -> ctypes.CDLL:
    """Compile (if needed) and load libame_odd_exact.dylib."""
    global _LIB
    if _LIB is not None:
        return _LIB
    here = Path(__file__).resolve().parent
    src = here / "ame_odd_exact_c.c"
    lib_path = here / "libame_odd_exact.dylib"
    if not lib_path.exists() or src.stat().st_mtime > lib_path.stat().st_mtime:
        tmp_lib = here / f".libame_odd_exact.{os.getpid()}.dylib"
        subprocess.run(
            ["clang", "-O3", "-shared", "-fPIC", str(src), "-o", str(tmp_lib)],
            check=True,
        )
        os.replace(tmp_lib, lib_path)
    lib = ctypes.CDLL(str(lib_path))
    lib.ame_odd_solve_class.argtypes = [
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int8),
        ctypes.POINTER(ctypes.c_int16),
        ctypes.POINTER(ctypes.c_int16),
        ctypes.POINTER(ctypes.c_int16),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int,
    ]
    lib.ame_odd_solve_class.restype = None
    _LIB = lib
    return lib


def _f3_tables(t: int):
    if t in _F3_TAB_CACHE:
        return _F3_TAB_CACHE[t]
    g0_size = 3 ** t
    pows = (3 ** np.arange(t, dtype=np.int32))
    coords = np.empty((g0_size, t), dtype=np.int8)
    tmp = np.arange(g0_size, dtype=np.int32)
    for j in range(t):
        coords[:, j] = tmp % 3
        tmp //= 3
    add_tab = (((coords[:, None, :] + coords[None, :, :]) % 3).astype(np.int32) @ pows).astype(np.int16)
    sub_tab = (((coords[:, None, :] - coords[None, :, :]) % 3).astype(np.int32) @ pows).astype(np.int16)
    neg_tab = (((-coords) % 3).astype(np.int32) @ pows).astype(np.int16)
    res = (pows, coords, add_tab, sub_tab, neg_tab)
    _F3_TAB_CACHE[t] = res
    return res


def _inv_f3(M: np.ndarray) -> np.ndarray:
    n = M.shape[0]
    A = np.hstack([M.astype(np.int16).copy() % 3, np.eye(n, dtype=np.int16)])
    for c in range(n):
        p = next(r for r in range(c, n) if A[r, c] != 0)
        if p != c:
            A[[c, p]] = A[[p, c]]
        if A[c, c] == 2:
            A[c] = (2 * A[c]) % 3
        for r in range(n):
            if r != c and A[r, c] != 0:
                A[r] = (A[r] - A[r, c] * A[c]) % 3
    return A[:, n:]


def verify_unique_odd_ame_enumerator(d: int) -> dict[str, Any]:
    """Exact Fraction verification of the unique self-dual weight enumerator of [[2d-1, 0, d]]_3,
    plus exact integer Farkas certificate ruling out u >= d + 1 (A_d == 0).
    """
    n = 2 * d - 1
    K = hamming_macwilliams_matrix(n, 3)
    S_mat = hamming_shadow_matrix(n, 3)
    scale = Fraction(1, 3 ** n)

    # Exact linear solve of B_j = A_j for j = 0..d-1
    M = [[K[j][d + c] * scale for c in range(d)] for j in range(d)]
    rhs = [(Fraction(1) if j == 0 else Fraction(0)) - K[j][0] * scale for j in range(d)]
    aug = [list(M[i]) + [rhs[i]] for i in range(d)]
    for col in range(d):
        piv = next(r for r in range(col, d) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(d + 1)]
    A = [Fraction(1)] + [Fraction(0)] * (d - 1) + [aug[i][d] for i in range(d)]
    B = [sum(K[j][r] * A[r] for r in range(n + 1)) * scale for j in range(n + 1)]
    assert B == A, "Unique solution failed full MacWilliams check"
    assert all(x.denominator == 1 and x >= 0 for x in A), "Unique enumerator not nonnegative integer"
    A_int = [int(x) for x in A]
    assert A_int[d] == 2 * comb(n, d), f"Expected A_d = 2*C({n},{d}) = {2*comb(n,d)}, got {A_int[d]}"

    # Exact integer Farkas certificate for A_d == 0 (u >= d + 1):
    # Simply overdetermined system B_j = A_j (j=0..d-1) + A_0=1 + A_1..A_d=0!
    A_eq: list[list[Fraction]] = []
    b_eq: list[Fraction] = []
    A_ub: list[list[Fraction]] = []
    b_ub: list[Fraction] = []
    def add_eq(row: list[Fraction], val: Fraction) -> None:
        m = max([abs(v) for v in row] + [abs(val)])
        if m > 0:
            row = [v / m for v in row]
            val = val / m
        A_eq.append(row)
        b_eq.append(val)

    r0 = [Fraction(0)] * (n + 1)
    r0[0] = Fraction(1)
    add_eq(r0, Fraction(1))
    add_eq([Fraction(1)] * (n + 1), Fraction(3 ** n))
    for j in range(1, d + 1):
        rj = [Fraction(0)] * (n + 1)
        rj[j] = Fraction(1)
        add_eq(rj, Fraction(0))
    for j in range(n + 1):
        br = [K[j][r] * scale for r in range(n + 1)]
        br[j] -= Fraction(1)
        add_eq(br, Fraction(0))
        sr = [-S_mat[j][r] * scale for r in range(n + 1)]
        ms = max(abs(v) for v in sr) or Fraction(1)
        A_ub.append([v / ms for v in sr])
        b_ub.append(Fraction(0))

    st, cert = find_farkas_certificate(A_eq, b_eq, A_ub, b_ub, n + 1)
    assert st == "INFEASIBLE_CERTIFIED" and cert is not None, f"Failed Farkas for u>=d+1: {st}"
    ok, rhs_dot, min_col = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, cert.y_eq, cert.y_ub, n + 1)
    assert ok and rhs_dot < 0 and min_col >= 0

    return {
        "n": n,
        "d": d,
        "A_unique": A_int,
        "A_d_equals_2_comb": True,
        "u_ge_dplus1_farkas": "FARKAS_VERIFIED",
        "farkas_rhs_neg": rhs_dot < 0,
        "farkas_nnz": cert.nnz_eq + cert.nnz_ub,
    }


def enumerate_self_dual_g0_classes(t: int, min_dist: int) -> list[tuple[np.ndarray, int]]:
    """Enumerate ALL LC-inequivalent self-dual [[t, 0, >= min_dist]]_3 codes.

    For t <= 6, enumerates directly via enumerate_self_orthogonal_qutrit_classes(t, t).
    For t == 7, uses the exact unique-gluing theorem from all (t=6, r=5, d_perp >= 2)
    classes: every [[7, 0, >= 3]]_3 code shortens on coord 7 to a (6, 5) code with
    d_perp >= 2, and each (6, 5) code has a unique LC extension to a 7-qutrit self-dual code
    because Sp(2, F_3) acts transitively on anti-symplectic pairs on coord 7.
    """
    if t <= 6:
        d_all = enumerate_self_orthogonal_qutrit_classes(t, t)
        out = []
        for G in d_all[t]:
            cws = all_codewords(G)
            dist = int(np.count_nonzero(cws[1:, :t] | cws[1:, t:], axis=1).min())
            if dist >= min_dist:
                out.append((G, dist))
        return out
    if t == 7:
        d6 = enumerate_self_orthogonal_qutrit_classes(6, 5)
        r5_d2 = [G for G in d6[5] if dual_min_distance(G) >= max(2, min_dist - 1)]
        seen: dict[bytes, tuple[np.ndarray, int]] = {}
        for G5 in r5_d2:
            D5 = symplectic_dual_basis(G5)
            cur, _ = gf3_rref(G5)
            q_rows = []
            for row in D5:
                tr, _ = gf3_rref(np.vstack([cur, row[None, :]]))
                if tr.shape[0] > cur.shape[0]:
                    cur = tr
                    q_rows.append(row)
                    if len(q_rows) == 2:
                        break
            assert len(q_rows) == 2
            e1, e2 = q_rows[0], q_rows[1]
            sp = int((np.dot(e1[:6].astype(int), e2[6:].astype(int)) - np.dot(e1[6:].astype(int), e2[:6].astype(int))) % 3)
            assert sp in (1, 2)
            if sp == 2:
                e2 = (2 * e2) % 3
            G7 = np.zeros((7, 14), dtype=np.uint8)
            G7[:5, :6] = G5[:, :6]
            G7[:5, 7:13] = G5[:, 6:12]
            G7[5, :6] = e1[:6]
            G7[5, 7:13] = e1[6:12]
            G7[5, 6] = 1
            G7[6, :6] = e2[:6]
            G7[6, 7:13] = e2[6:12]
            G7[6, 13] = 2
            cws = all_codewords(G7)
            dist = int(np.count_nonzero(cws[1:, :7] | cws[1:, 7:], axis=1).min())
            if dist >= min_dist:
                cert = lc_certificate(G7)
                if cert not in seen:
                    seen[cert] = (G7, dist)
        return list(seen.values())
    raise ValueError(f"Unsupported t={t}")


def _build_full_stabilizer_from_sol(
    G0_rref: np.ndarray,
    free_cols: list[int],
    Y_free: np.ndarray,
    BX: np.ndarray,
    d: int,
) -> np.ndarray:
    """Assemble the full (2d-1) x 2(2d-1) symplectic generator matrix [X | Z] on (T, U)."""
    t = d - 1
    u = d
    n = 2 * d - 1
    Y_full = np.zeros((t, 2 * t), dtype=np.int16)
    for b in range(t):
        for ic, col in enumerate(free_cols):
            Y_full[b, col] = int(Y_free[b, ic])
    # AX[a, b] = -symp(G0_rref[a], Y_full[b]) mod 3 for b=0..t-1, 0 for b=t
    AX = np.zeros((t, u), dtype=np.int16)
    AX[:, :t] = (-(G0_rref[:, :t].astype(np.int16) @ Y_full[:, t:].T - G0_rref[:, t:].astype(np.int16) @ Y_full[:, :t].T)) % 3

    G_full = np.zeros((n, 2 * n), dtype=np.uint8)
    # Row 0: (0_T | 1_U, 0_U)
    G_full[0, t:n] = 1
    # Block 1 (t rows): (G0_X, AX | G0_Z, 0)
    for a in range(t):
        G_full[1 + a, :t] = G0_rref[a, :t]
        G_full[1 + a, t:n] = AX[a]
        G_full[1 + a, n : n + t] = G0_rref[a, t:]
    # Block 2 (t rows): (Y_X, BX | Y_Z, e_b - e_{u-1})
    for b in range(t):
        G_full[1 + t + b, :t] = Y_full[b, :t]
        G_full[1 + t + b, t:n] = BX[b]
        G_full[1 + t + b, n : n + t] = Y_full[b, t:]
        G_full[1 + t + b, n + t + b] = 1
        G_full[1 + t + b, n + n - 1] = 2
    return G_full


def verify_ame_witness(G_full: np.ndarray, d: int) -> bool:
    """Independently verify that G_full generates a self-dual [[2d-1, 0, d]]_3 code."""
    n = 2 * d - 1
    assert G_full.shape == (n, 2 * n)
    rr, _ = gf3_rref(G_full)
    if rr.shape[0] != n:
        return False
    X = G_full[:, :n].astype(np.int16)
    Z = G_full[:, n:].astype(np.int16)
    om = (X @ Z.T - Z @ X.T) % 3
    if not np.all(om == 0):
        return False
    # Exact codeword minimum weight (for d <= 5: 3^9 = 19,683; for d=6: 3^11 = 177k)
    cws = all_codewords(G_full)
    min_wt = int(np.count_nonzero(cws[1:, :n] | cws[1:, n:], axis=1).min())
    return min_wt == d


def build_ame_bx_cnf(
    G0_rref: np.ndarray,
    free_cols: list[int],
    Y_free: np.ndarray,
    d: int,
    *,
    cws: np.ndarray | None = None,
    proj_c_all: list[tuple[tuple[int, ...], tuple[int, ...], int, list[int]]] | None = None,
) -> tuple[F3CNFBuilder, list[list[Any]], bool]:
    """Build the exact B_X SAT CNF for fixed (G0_rref, Y_free) of [[2d - 1, 0, d]]_3.

    Returns (cnf, BX_trits, dead_analytic).
    """
    t = d - 1
    u = d
    g0_size = 3 ** t
    if cws is None:
        _, coords, _, _, _ = _f3_tables(t)
        cws = (coords.astype(np.int16) @ G0_rref.astype(np.int16)) % 3
    if proj_c_all is None:
        proj_c_all = []
        for c in itertools.product((0, 1, 2), repeat=t):
            if not any(c) or next(x for x in c if x != 0) != 1:
                continue
            cu = (-sum(c)) % 3
            zv = c + (cu,)
            zw = sum(1 for x in zv if x != 0)
            z0_idx = [j for j in range(u) if zv[j] == 0]
            proj_c_all.append((c, zv, zw, z0_idx))

    Y_full = np.zeros((t, 2 * t), dtype=np.int16)
    for b in range(t):
        for ic, col in enumerate(free_cols):
            Y_full[b, col] = int(Y_free[b, ic])
    Y_gram = (Y_full[:, :t] @ Y_full[:, t:].T - Y_full[:, t:] @ Y_full[:, :t].T) % 3
    AX_all = np.zeros((g0_size, u), dtype=np.int8)
    AX_all[:, :t] = (-(cws[:, :t] @ Y_full[:, t:].T - cws[:, t:] @ Y_full[:, :t].T)) % 3

    cnf = F3CNFBuilder()
    BX = [[cnf.CONST[0]] * u for _ in range(t)]
    for a in range(t):
        for b in range(a + 1, t):
            tr = cnf.CONST[0] if (a == 0 and b == 1) else cnf.new_trit()
            BX[a][b] = tr
            sh = int(Y_gram[a, b])
            BX[b][a] = cnf.add(tr, cnf.CONST[sh]) if sh else tr

    dead_analytic = False
    for c, zv, zw, z0_idx in proj_c_all:
        max_wt_t = d - 1 - zw
        if max_wt_t <= 0:
            continue
        cy_f = np.zeros(2 * t, dtype=np.int16)
        for b in range(t):
            if c[b]:
                cy_f = (cy_f + c[b] * Y_full[b]) % 3
        sum_c = (cws + cy_f[None, :]) % 3
        wts = np.count_nonzero(sum_c[:, :t] | sum_c[:, t:], axis=1)
        low_idxs = np.flatnonzero(wts <= max_wt_t)
        if len(low_idxs) == 0:
            continue
        cBX = {
            j: (
                cnf.CONST[0]
                if j == u - 1
                else cnf.lincomb([(c[b], BX[b][j]) for b in range(t) if c[b] and b != j])
            )
            for j in z0_idx
        }
        for gi in low_idxs:
            wt_t = int(wts[gi])
            forb_k = wt_t + 1
            if forb_k > len(z0_idx):
                continue
            if forb_k == 1:
                dead_analytic = True
                break
            for sub in itertools.combinations(z0_idx, forb_k):
                for val in (0, 1, 2):
                    cl = []
                    skip = False
                    for j in sub:
                        need = (val - int(AX_all[gi, j])) % 3
                        if j == u - 1:
                            if need != 0:
                                skip = True
                                break
                        else:
                            cl.append(-cBX[j][need])
                    if not skip:
                        cnf.add_clause(cl)
        if dead_analytic:
            break

    return cnf, BX, dead_analytic


def solve_ame_odd_class(
    G0: np.ndarray,
    d: int,
    *,
    use_aut: bool = True,
    verify_lrat: bool = True,
    stop_on_sat: bool = True,
    max_sols: int = 250_000,
    dump_lrat_dir: Path | None = None,
    dump_prefix: str = "",
    collect_surviving: bool = False,
    skip_sat: bool = False,
) -> dict[str, Any]:
    """Solve one self-dual [[d-1, 0, >=ceil(d/3)]]_3 LC class G0 for [[2d-1, 0, d]]_3.

    Returns a detailed dict with node counts, exact Y survivor counts, z-coset filter count,
    lrat-verified BX refutation count, and (if SAT) an independently verified witness G_full.
    """
    t0 = time.time()
    t = d - 1
    u = d
    assert G0.shape == (t, 2 * t)
    g0_size = 3 ** t
    pows, coords, add_tab, sub_tab, neg_tab = _f3_tables(t)
    pows_be = (3 ** np.arange(t - 1, -1, -1, dtype=np.int32))

    G0_rref, pivs = gf3_rref(G0)
    assert G0_rref.shape[0] == t
    free_cols = [c for c in range(2 * t) if c not in set(pivs)]
    cws = (coords.astype(np.int16) @ G0_rref.astype(np.int16)) % 3
    wt_tab = np.count_nonzero(cws[:, :t] | cws[:, t:], axis=1).astype(np.int8)
    w_ids = np.flatnonzero(wt_tab == t).astype(np.int32)
    N = len(w_ids)

    W_om = np.zeros((t, t), dtype=np.int16)
    for i in range(t):
        for j, col in enumerate(free_cols):
            if col < t:
                W_om[i, j] = (-int(G0_rref[i, t + col])) % 3
            else:
                W_om[i, j] = int(G0_rref[i, col - t]) % 3
    W_om_inv = _inv_f3(W_om)

    id_to_w = np.full(g0_size, -1, dtype=np.int32)
    id_to_w[w_ids] = np.arange(N, dtype=np.int32)

    if use_aut and N > 0:
        mats_q, _ = quotient_aut_group(G0)
        aut_ms = []
        for Mq in mats_q:
            Mg = (W_om @ _inv_f3(Mq.astype(np.int16)) @ W_om_inv) % 3
            img_ids = ((coords.astype(np.int16) @ Mg) % 3).astype(np.int32) @ pows
            assert np.array_equal(wt_tab[img_ids], wt_tab), "Aut(G0) row action verification failed"
            aut_ms.append(Mg.astype(np.int8))
        w_coords = coords[w_ids].astype(np.int16)
        orbit_min = np.arange(N, dtype=np.int32)
        for Mg in aut_ms:
            imgs = id_to_w[((w_coords @ Mg.astype(np.int16)) % 3).astype(np.int32) @ pows]
            assert np.all(imgs >= 0)
            orbit_min = np.minimum(orbit_min, imgs)
        reps = np.flatnonzero(orbit_min == np.arange(N)).astype(np.int32)
    else:
        orbit_min = np.arange(N, dtype=np.int32)
        reps = np.arange(N, dtype=np.int32)

    lib = load_ame_odd_lib()
    stats = np.zeros(4, dtype=np.int64)
    sols = np.zeros(max_sols * d, dtype=np.int32)
    if N > 0:
        lib.ame_odd_solve_class(
            d,
            g0_size,
            N,
            w_ids.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            wt_tab.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            add_tab.ctypes.data_as(ctypes.POINTER(ctypes.c_int16)),
            sub_tab.ctypes.data_as(ctypes.POINTER(ctypes.c_int16)),
            neg_tab.ctypes.data_as(ctypes.POINTER(ctypes.c_int16)),
            reps.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            len(reps),
            orbit_min.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            stats.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            sols.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            max_sols,
        )

    n_y_g0 = int(stats[2])
    assert n_y_g0 == int(stats[3])

    # Precompute wt<=1 forbidden cosets in free_cols coords
    def red_id(v: np.ndarray) -> int:
        w = v.astype(np.int16).copy()
        for i, p in enumerate(pivs):
            if w[p]:
                w = (w - w[p] * G0_rref[i].astype(np.int16)) % 3
        return int(w[free_cols].astype(np.int32) @ pows_be)

    forb_wt1 = np.zeros(g0_size, dtype=bool)
    forb_wt1[0] = True
    for j in range(t):
        for x in range(3):
            for z in range(3):
                if x or z:
                    v = np.zeros(2 * t, dtype=np.int8)
                    v[j] = x
                    v[t + j] = z
                    forb_wt1[red_id(v)] = True

    # Projective c in F_3^t \ {0}: z_wt(c) = wt(c_0..c_{t-1}, -sum c)
    # w_{U, max}(z) = z + floor(2*(u - z)/3) = floor((2*u + z)/3)
    # If d - w_{U, max}(z) >= 2 -> must avoid forb_wt1!
    # If d - w_{U, max}(z) == 1 -> must avoid 0! (already guaranteed since rank(Y) = t!)
    proj_c_all = []
    c_forb1_list = []
    for c in itertools.product((0, 1, 2), repeat=t):
        if not any(c) or next(x for x in c if x != 0) != 1:
            continue
        cu = (-sum(c)) % 3
        zv = c + (cu,)
        zw = sum(1 for x in zv if x != 0)
        z0_idx = [j for j in range(u) if zv[j] == 0]
        proj_c_all.append((c, zv, zw, z0_idx))
        w_u_max = (2 * u + zw) // 3
        if d - w_u_max >= 2:
            c_forb1_list.append(c)
    C_forb1 = np.array(c_forb1_list, dtype=np.int16) if c_forb1_list else np.zeros((0, t), dtype=np.int16)

    n_pass_coset = 0
    n_bx_checked = 0
    n_bx_lrat_verified = 0
    lrat_time_s = 0.0
    sat_witnesses: list[np.ndarray] = []
    surviving_records: list[dict[str, Any]] = []

    for s_i in range(n_y_g0):
        sel = sols[s_i * d : (s_i + 1) * d]
        A_mat = coords[w_ids[sel[:t]]].astype(np.int16)
        M_aw = (A_mat @ W_om) % 3
        Y_free = (-_inv_f3(M_aw).T) % 3
        assert np.array_equal((-(A_mat @ W_om @ Y_free.T)) % 3, np.eye(t, dtype=np.int16))

        if C_forb1.shape[0] > 0:
            cy_ids = ((C_forb1 @ Y_free) % 3).astype(np.int32) @ pows_be
            if np.any(forb_wt1[cy_ids]):
                continue
        n_pass_coset += 1

        cnf, BX, dead_analytic = build_ame_bx_cnf(
            G0_rref, free_cols, Y_free, d, cws=cws, proj_c_all=proj_c_all
        )
        if dead_analytic:
            continue

        n_bx_checked += 1
        if collect_surviving:
            surviving_records.append(
                {
                    "sol_idx": int(s_i),
                    "w_dual_basis": cws[w_ids[sel]].astype(int).tolist(),
                    "Y_free": Y_free.astype(int).tolist(),
                }
            )
        if skip_sat:
            continue
        if verify_lrat:
            with tempfile.TemporaryDirectory() as td:
                cnf_p = Path(td) / "bx.cnf"
                lrat_p = Path(td) / "bx.lrat"
                cnf.write_dimacs(cnf_p)
                r1 = subprocess.run(
                    [CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)],
                    capture_output=True,
                    text=True,
                )
                if r1.returncode == 20:
                    tl0 = time.time()
                    r2 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
                    lrat_time_s += time.time() - tl0
                    assert r2.returncode == 0 and "c VERIFIED" in r2.stdout, f"lrat-check FAILED: {r2.stdout} {r2.stderr}"
                    if dump_lrat_dir is not None:
                        dump_lrat_dir.mkdir(parents=True, exist_ok=True)
                        stem = f"{dump_prefix}y{s_i:03d}"
                        (dump_lrat_dir / f"{stem}.cnf").write_bytes(cnf_p.read_bytes())
                        (dump_lrat_dir / f"{stem}.lrat").write_bytes(lrat_p.read_bytes())
                    n_bx_lrat_verified += 1
                elif r1.returncode == 10:
                    # Extract model with PySAT for clean witness recovery
                    with Cadical195(bootstrap_with=cnf.clauses) as slv:
                        assert slv.solve()
                        mset = set(slv.get_model())
                        bx_mat = np.array([[read_trit_val(mset, BX[a][b]) for b in range(u)] for a in range(t)], dtype=np.int8)
                    G_full = _build_full_stabilizer_from_sol(G0_rref, free_cols, Y_free, bx_mat, d)
                    assert verify_ame_witness(G_full, d), "SAT witness failed independent verification!"
                    sat_witnesses.append(G_full)
                    if stop_on_sat:
                        break
                else:
                    raise RuntimeError(f"Unexpected CaDiCaL exit code {r1.returncode}")
        else:
            with Cadical195(bootstrap_with=cnf.clauses) as slv:
                if slv.solve():
                    mset = set(slv.get_model())
                    bx_mat = np.array([[read_trit_val(mset, BX[a][b]) for b in range(u)] for a in range(t)], dtype=np.int8)
                    G_full = _build_full_stabilizer_from_sol(G0_rref, free_cols, Y_free, bx_mat, d)
                    assert verify_ame_witness(G_full, d), "SAT witness failed independent verification!"
                    sat_witnesses.append(G_full)
                    if stop_on_sat:
                        break

    status = "SAT" if sat_witnesses else ("UNSAT_VERIFIED" if verify_lrat else "UNSAT")
    out: dict[str, Any] = {
        "status": status,
        "d": d,
        "n_w": N,
        "n_reps": int(len(reps)),
        "nodes": int(stats[0]),
        "cliques_zerosum": int(stats[1]),
        "y_g0_valid": n_y_g0,
        "y_pass_coset": n_pass_coset,
        "bx_checked": n_bx_checked,
        "bx_lrat_verified": n_bx_lrat_verified,
        "lrat_time_s": round(lrat_time_s, 3),
        "n_sat": len(sat_witnesses),
        "witness": sat_witnesses[0].tolist() if sat_witnesses else None,
        "elapsed_s": round(time.time() - t0, 3),
    }
    if collect_surviving:
        out["surviving_y"] = surviving_records
    return out
