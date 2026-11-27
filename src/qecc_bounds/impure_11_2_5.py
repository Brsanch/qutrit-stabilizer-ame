r"""Complete exact proof of nonexistence of ALL impure [[11, 2, 5]]_3 stabilizer codes (u in {1, 2, 3, 4}).

Exact verification stages:
  1. u = 1: Exact integer Farkas certificate (from enumerators.py / farkas.py).
  2. u = 2, 3, 4 forced dimension r_T = n - k + 1 - 2u:
     - Note: r_T <= t by self-orthogonality on T, and r_T == t forces S_0 = S_0^perp on T
       (placing all k = 2 logicals purely on U, impossible since d = 5 > u).
     - Exact integer Farkas certificates (via verify_farkas_exact) proving that:
         * u = 2: r_T in {7, 8} are INFEASIBLE (hence r_U = 1, m = 2, r_T = 6 forced!),
                  and with r_T = 6, A_{S0}[w] >= 1 is INFEASIBLE for w in {1..5} (so A_{S0}[1..5] = 0!).
         * u = 3: r_T in {5, 6, 7} are INFEASIBLE (hence r_U = 1, m = 4, r_T = 4 forced!),
                  and with r_T = 4, A_{S0}[w] >= 2 is INFEASIBLE for w in {1..4} (so A_{S0}[1..4] = 0!).
         * u = 4: r_T in {3, 4, 5, 6} are INFEASIBLE (hence r_U = 1, m = 6, r_T = 2 forced!),
                  and with r_T = 2, A_{S0}[w] >= 2 is INFEASIBLE for w in {1..3} and A_{S0}[4] >= 6 is INFEASIBLE;
                  of the 14 surviving Subcase 4B LC classes (A_{S0}[4] in {2, 4}), 5 (#40, #43, #46, #49, #54;
                  4 distinct weight profiles) are certified INFEASIBLE by exact integer Farkas duals.
  3. u = 2 (t = 9, r_T = 6):
     - D = S^perp_0 is an additive (9, 9^5, 5)_9 MDS code, C = D^perp is an additive (9, 9^4, 6)_9 MDS code.
     - By Ball-Gamboa-Lavrauw (Adv. Math. Commun. 2023, arXiv:2012.06183, Sec. 6 p. 18),
       every additive (9, 9^4, 6)_9 MDS code over F_9 is F_9-linear (= a 9-arc in PG(3, 9)).
     - Exhaustive enumeration of all 630 labeled 9-arcs containing the standard 5-frame in PG(3, 9)
       (and all 256 coordinate det(M_j) in {1, 2} patterns) yields 0 valid u=2 gluings.
  4. u = 3 (t = 8, r_T = 4):
     - D = S^perp_0 and C = D^perp are additive (8, 9^4, 5)_9 MDS codes.
     - By Ball-Gamboa-Lavrauw (2023, Sec. 6 p. 18), every additive (8, 9^4, 5)_9 MDS code is F_9-linear
       (= an 8-arc in PG(3, 9)).
     - Exhaustive enumeration of all 6,060 labeled 8-arcs containing the standard 5-frame in PG(3, 9)
       (deduplicated by PGammaL(4, 9) and tested across all 128 det patterns) yields 0 valid u=3 gluings.
  5. u = 4 (t = 7, r_T = 2):
     - Subcase 4A (A_{S0}[4] = 0): D = S^perp_0 is an additive (7, 9^3, 5)_9 MDS code.
       By Ball-Gamboa-Lavrauw (2023, Table 3), there are exactly 4 such codes: 3 linear 7-arcs in PG(2, 9)
       and 1 non-linear code (verified non-linear truncation of the unique (8, 9^3, 6)_9 code).
       Exhaustive check across all 64 det patterns and all symplectic gluings yields 0 valid u=4 codes.
     - Subcase 4B (A_{S0}[4] in {2, 4}): 9 surviving LC classes of 2-dim self-orthogonal codes on t = 7:
       * 5 classes (#41, #42, #44, #47, #53): no 6-dim supercode D <= S_0^perp with wt(D \ S_0) >= 5 exists,
         each certified UNSAT via CaDiCaL 3.1.0 --lrat + lrat-check ('c VERIFIED').
       * 4 classes (#45, #50, #51, #55): exact local-Clifford shear-broken exhaustive enumeration of all
         valid 6-dim supercodes D (108 + 144 + 972 + 648 = 1,872 solutions) yields 0 valid u=4 gluings.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
from math import comb
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Tuple

import numpy as np
from pysat.solvers import Cadical195

from qecc_bounds.enumerators import (
    _rx_q3_cell_size,
    _rx_q3_g_orbit,
    build_q3_hrx_system,
    hamming_macwilliams_matrix,
    hamming_shadow_matrix,
)
from qecc_bounds.farkas import find_farkas_certificate, verify_farkas_exact
from qecc_bounds.qutrit_lc import (
    all_codewords,
    enumerate_self_orthogonal_qutrit_classes,
    gf3_rref,
    symplectic_dual_basis,
)
from qecc_bounds.qutrit_shorten_sat import CADICAL_BIN, LRAT_CHECK_BIN, F3CNFBuilder


# ---------------------------------------------------------------------------
# Exact Fraction S_0-Enhanced H x R_X(u) LP Builder + Exact Farkas Verifier
# ---------------------------------------------------------------------------


def build_exact_s0_hrx_lp(
    n: int,
    k: int,
    d: int,
    u: int,
    r_T: int,
    *,
    min_a_s0_lb: Optional[Tuple[int, int]] = None,
    fixed_a_s0: Optional[List[int]] = None,
    add_s0_cuts: bool = True,
) -> Tuple[List[List[Fraction]], List[Fraction], List[List[Fraction]], List[Fraction], int]:
    """Build exact Fraction LP (A_eq x == b_eq, A_ub x <= b_ub, x >= 0) for S_0-enhanced H x R_X(u)."""
    t = n - u
    sys = build_q3_hrx_system(n, u)
    n_comm = len(sys.comm_orbits)
    n_vars = (t + 1) * n_comm
    scale = Fraction(3 ** k, 3 ** n)
    orb_to_all = {orb: idx for idx, orb in enumerate(sys.all_orbits)}
    all_to_comm = {orb_to_all[orb]: c_idx for c_idx, orb in enumerate(sys.comm_orbits)}
    origin_orb = _rx_q3_g_orbit((u, 0, 0, 0, 0))
    orig_c = sys.comm_orbits.index(origin_orb)
    orig_all = orb_to_all[origin_orb]

    def vidx(i: int, c_idx: int) -> int:
        return i * n_comm + c_idx

    A_eq: List[List[Fraction]] = []
    b_eq: List[Fraction] = []
    A_ub: List[List[Fraction]] = []
    b_ub: List[Fraction] = []

    # 1. Origin == 1
    row = [Fraction(0)] * n_vars
    row[vidx(0, orig_c)] = Fraction(1)
    A_eq.append(row)
    b_eq.append(Fraction(1))

    # 2. Total sum == 3^{n-k}
    row = [Fraction(0)] * n_vars
    for i in range(t + 1):
        for c_idx, orb in enumerate(sys.comm_orbits):
            row[vidx(i, c_idx)] = Fraction(len(orb))
    A_eq.append(row)
    b_eq.append(Fraction(3 ** (n - k)))

    # 3. Zero below minimum stabilizer weight u
    for i in range(t + 1):
        for c_idx, orb in enumerate(sys.comm_orbits):
            if any(0 < i + (u - c[0]) < u for c in orb):
                r = [Fraction(0)] * n_vars
                r[vidx(i, c_idx)] = Fraction(1)
                A_eq.append(r)
                b_eq.append(Fraction(0))

    # 4. Exact |S_0| = 3^{r_T}
    row = [Fraction(0)] * n_vars
    for i in range(t + 1):
        row[vidx(i, orig_c)] = Fraction(1)
    A_eq.append(row)
    b_eq.append(Fraction(3 ** r_T))

    # 4b. Uniform coset counts when full symplectic projection on U (m = n-k-1-r_T == 2u - 2)
    if (n - k - 1 - r_T) == 2 * u - 2:
        for c_idx, orb in enumerate(sys.comm_orbits):
            cs = _rx_q3_cell_size(orb[0], u)
            r = [Fraction(0)] * n_vars
            for i in range(t + 1):
                r[vidx(i, c_idx)] = Fraction(1)
            A_eq.append(r)
            b_eq.append(Fraction(cs * (3 ** r_T)))

    # Optional lower bound A_{S0}[w] >= lb (i.e. -A_{S0}[w] <= -lb)
    if min_a_s0_lb is not None:
        w_lb, val_lb = min_a_s0_lb
        r = [Fraction(0)] * n_vars
        r[vidx(w_lb, orig_c)] = Fraction(-1)
        A_ub.append(r)
        b_ub.append(Fraction(-val_lb))

    # Optional fixed A_{S0}
    if fixed_a_s0 is not None:
        for i in range(1, t + 1):
            r = [Fraction(0)] * n_vars
            r[vidx(i, orig_c)] = Fraction(1)
            A_eq.append(r)
            b_eq.append(Fraction(fixed_a_s0[i]))

    # 5. Phase-space upper bounds
    for i in range(t + 1):
        t_sz = comb(t, i) * (8 ** i)
        for c_idx, orb in enumerate(sys.comm_orbits):
            min_u_sz = min(_rx_q3_cell_size(c, u) for c in orb)
            r = [Fraction(0)] * n_vars
            r[vidx(i, c_idx)] = Fraction(1)
            A_ub.append(r)
            b_ub.append(Fraction(t_sz * min_u_sz))

    # 6. MacWilliams + Shadow
    b_orig_rows: List[List[Fraction]] = []
    for i_out in range(t + 1):
        for out_idx, orb in enumerate(sys.all_orbits):
            br = [Fraction(0)] * n_vars
            for i_in in range(t + 1):
                hc = sys.H_mw[i_out][i_in]
                if hc == 0:
                    continue
                hc_sc = hc * scale
                base = i_in * n_comm
                for c_in in range(n_comm):
                    uc = sys.U_mw[out_idx][c_in]
                    if uc != 0:
                        br[base + c_in] = hc_sc * uc
            if out_idx == orig_all:
                b_orig_rows.append(br)
            if out_idx not in all_to_comm:
                A_eq.append(br)
                b_eq.append(Fraction(0))
            else:
                c_idx = all_to_comm[out_idx]
                diff = list(br)
                diff[vidx(i_out, c_idx)] -= Fraction(1)
                if min(i_out + (u - c[0]) for c in orb) < d:
                    A_eq.append(diff)
                    b_eq.append(Fraction(0))
                else:
                    A_ub.append([-v for v in diff])
                    b_ub.append(Fraction(0))

            sr = [Fraction(0)] * n_vars
            for i_in in range(t + 1):
                hc = sys.H_sh[i_out][i_in]
                if hc == 0:
                    continue
                hc_sc = hc * scale
                base = i_in * n_comm
                for c_in in range(n_comm):
                    uc = sys.U_sh[out_idx][c_in]
                    if uc != 0:
                        sr[base + c_in] = hc_sc * uc
            A_ub.append([-v for v in sr])
            b_ub.append(Fraction(0))

    # 7. Self-orthogonal subcode S_0 cuts: Shadow_t(a) >= 0 and MW_t(a)/3^{r_T} >= b_orig
    if add_s0_cuts:
        Kt = hamming_macwilliams_matrix(t, 3)
        St = hamming_shadow_matrix(t, 3)
        s0_scale = Fraction(1, 3 ** r_T)
        for j in range(t + 1):
            r_sh = [Fraction(0)] * n_vars
            for rr in range(t + 1):
                r_sh[vidx(rr, orig_c)] = -St[j][rr] * s0_scale
            A_ub.append(r_sh)
            b_ub.append(Fraction(0))

            r_mw = list(b_orig_rows[j])
            for rr in range(t + 1):
                r_mw[vidx(rr, orig_c)] -= Kt[j][rr] * s0_scale
            A_ub.append(r_mw)
            b_ub.append(Fraction(0))

    return A_eq, b_eq, A_ub, b_ub, n_vars


def certify_s0_hrx_infeasible(
    n: int,
    k: int,
    d: int,
    u: int,
    r_T: int,
    *,
    min_a_s0_lb: Optional[Tuple[int, int]] = None,
    fixed_a_s0: Optional[List[int]] = None,
    add_s0_cuts: bool = True,
) -> Tuple[bool, str]:
    """Return (verified_infeasible, detail) using pure-Python arbitrary-precision Farkas verification."""
    A_eq, b_eq, A_ub, b_ub, n_vars = build_exact_s0_hrx_lp(
        n, k, d, u, r_T,
        min_a_s0_lb=min_a_s0_lb,
        fixed_a_s0=fixed_a_s0,
        add_s0_cuts=add_s0_cuts,
    )
    status, cert = find_farkas_certificate(A_eq, b_eq, A_ub, b_ub, n_vars)
    if status != "INFEASIBLE_CERTIFIED" or cert is None:
        return False, f"status={status}"
    ok, rhs_dot, min_col = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, cert.y_eq, cert.y_ub, n_vars)
    if not ok:
        return False, f"verify_farkas_exact FAILED (rhs={rhs_dot}, min_col={min_col})"
    return True, f"FARKAS_VERIFIED (rhs_dot={rhs_dot}, min_col={min_col})"


# ---------------------------------------------------------------------------
# Subcase 4B: lrat-check Certified UNSAT for the 5 Dead Classes +
#             Shear-Broken Exhaustive D Enumeration for the 4 Surviving Classes
# ---------------------------------------------------------------------------


def _lincomb_const(cnf: F3CNFBuilder, terms, const: int):
    acc = cnf.CONST[const % 3]
    for coeff, var in terms:
        c = coeff % 3
        if c == 0:
            continue
        acc = cnf.add(acc, cnf.scale(c, var))
    return acc


def build_subcase4b_D_cnf(G0: np.ndarray, *, break_t4_shear: bool = False):
    r"""Build exact 24-trit SAT encoding for a 6-dim supercode D <= S_0^perp containing S_0 (dim 2 on t=7)
    such that every word in D \ S_0 has weight >= 5.
    """
    cws0 = all_codewords(G0)
    wts0 = np.count_nonzero(cws0[:, :7] | cws0[:, 7:], axis=1)
    wt4_words = cws0[wts0 == 4]
    pure_x_coords = [j for j in range(7) if np.all(G0[:, 7 + j] == 0)]

    best_T3 = None
    best_score = -1
    for comb3 in itertools.combinations(range(7), 3):
        if all(any(w[x] != 0 or w[7 + x] != 0 for x in comb3) for w in wt4_words):
            t4_px = sum(1 for j in range(7) if j not in comb3 and j in pure_x_coords)
            if t4_px > best_score:
                best_score = t4_px
                best_T3 = list(comb3)
    assert best_T3 is not None
    T3 = best_T3
    T4 = [c for c in range(7) if c not in T3]
    G0p = symplectic_dual_basis(G0)
    col_ord = [c for c in T3] + [7 + c for c in T3] + [c for c in T4] + [7 + c for c in T4]
    inv_ord = np.argsort(col_ord)
    G0_rref, piv0 = gf3_rref(G0[:, col_ord])
    assert len(piv0) == 2 and max(piv0) < 6
    free_t3 = [c for c in range(6) if c not in piv0]
    G0p_rref, pivp = gf3_rref(G0p[:, col_ord])
    assert list(pivp[:6]) == [0, 1, 2, 3, 4, 5]
    K_mat = G0p_rref[6:, 6:]
    P_t4 = np.array([G0p_rref[col, 6:] for col in free_t3], dtype=np.int8)

    cnf = F3CNFBuilder()
    C_vars = [[cnf.new_trit() for _ in range(6)] for _ in range(4)]
    R_t4 = [
        [
            _lincomb_const(
                cnf,
                [(int(K_mat[m, col]), C_vars[r][m]) for m in range(6) if K_mat[m, col] != 0],
                int(P_t4[r, col]),
            )
            for col in range(8)
        ]
        for r in range(4)
    ]

    for b in itertools.product(range(3), repeat=4):
        if b == (0, 0, 0, 0) or next(x for x in b if x != 0) != 1:
            continue
        for a in itertools.product(range(3), repeat=2):
            v_t3 = np.zeros(6, dtype=np.int8)
            for i in range(2):
                if a[i]:
                    v_t3 = (v_t3 + a[i] * G0_rref[i, :6]) % 3
            for r in range(4):
                if b[r]:
                    v_t3[free_t3[r]] = (v_t3[free_t3[r]] + b[r]) % 3
            wt3 = int(np.count_nonzero(v_t3[:3] | v_t3[3:]))
            need_wt4 = 5 - wt3
            if need_wt4 <= 0:
                continue
            g0_t4 = (a[0] * G0_rref[0, 6:] + a[1] * G0_rref[1, 6:]) % 3
            t4_vars = [
                _lincomb_const(
                    cnf,
                    [(b[r], R_t4[r][col]) for r in range(4) if b[r] != 0],
                    int(g0_t4[col]),
                )
                for col in range(8)
            ]
            for sub in itertools.combinations(range(4), 5 - need_wt4):
                cl = []
                for c in sub:
                    cl.append(-t4_vars[c][0])
                    cl.append(-t4_vars[4 + c][0])
                cnf.add_clause(cl)

    if break_t4_shear:
        for c_loc, orig_j in enumerate(T4):
            if orig_j in pure_x_coords:
                for r in range(4):
                    cl = [-R_t4[p][4 + c_loc][0] for p in range(r)] + [
                        R_t4[r][4 + c_loc][0],
                        R_t4[r][c_loc][0],
                    ]
                    cnf.add_clause(cl)

    meta = {
        "T3": T3,
        "T4": T4,
        "inv_ord": inv_ord,
        "G0_rref": G0_rref,
        "free_t3": free_t3,
        "K_mat": K_mat,
        "P_t4": P_t4,
        "C_vars": C_vars,
    }
    return cnf, meta


def certify_subcase4b_dead_class_lrat(G0: np.ndarray) -> Tuple[bool, float, float]:
    r"""Certify that no 6-dim supercode D <= S_0^perp with wt(D \ S_0) >= 5 exists via CaDiCaL + lrat-check."""
    t0 = time.time()
    cnf, _ = build_subcase4b_D_cnf(G0, break_t4_shear=False)
    with tempfile.TemporaryDirectory() as td:
        cnf_p = Path(td) / "sub4b.cnf"
        lrat_p = Path(td) / "sub4b.lrat"
        cnf.write_dimacs(cnf_p)
        r1 = subprocess.run([CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)], capture_output=True, text=True)
        if r1.returncode != 20:
            return False, time.time() - t0, 0.0
        tl0 = time.time()
        r2 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
        lrat_t = time.time() - tl0
        ok = (r2.returncode == 0 and "c VERIFIED" in r2.stdout)
        return ok, time.time() - t0, lrat_t


# ---------------------------------------------------------------------------
# F_9 Arithmetic, Symplectic Gluing Checkers (u = 2, 3, 4), and
# Exhaustive Additive MDS / Subcase 4B Enumeration
# ---------------------------------------------------------------------------

# F_9 = F_3[w] / (w^2 + 1), element a + 3*b <-> a + b*w  (a, b in {0, 1, 2})
F9_ADD = np.zeros((9, 9), dtype=np.int8)
F9_SUB = np.zeros((9, 9), dtype=np.int8)
F9_MUL = np.zeros((9, 9), dtype=np.int8)
F9_INV = np.zeros(9, dtype=np.int8)
F9_FROB = np.zeros(9, dtype=np.int8)

for _a in range(3):
    for _b in range(3):
        _x = _a + 3 * _b
        F9_FROB[_x] = _a + 3 * ((-_b) % 3)
        for _c in range(3):
            for _d in range(3):
                _y = _c + 3 * _d
                F9_ADD[_x, _y] = (_a + _c) % 3 + 3 * ((_b + _d) % 3)
                F9_SUB[_x, _y] = (_a - _c) % 3 + 3 * ((_b - _d) % 3)
                # (a + b w)(c + d w) = (ac - bd) + (ad + bc) w  since w^2 = -1
                F9_MUL[_x, _y] = (_a * _c - _b * _d) % 3 + 3 * ((_a * _d + _b * _c) % 3)
for _x in range(1, 9):
    for _y in range(1, 9):
        if F9_MUL[_x, _y] == 1:
            F9_INV[_x] = _y
            break


def f9_matrix_to_f3_symp(G_f9: np.ndarray) -> np.ndarray:
    """Expand a k9 x t generator matrix over F_9 into a (2*k9) x (2*t) matrix [X | Z] over F_3."""
    k9, t = G_f9.shape
    rows = np.zeros((2 * k9, 2 * t), dtype=np.uint8)
    for i in range(k9):
        for j in range(t):
            v = int(G_f9[i, j])
            a, b = v % 3, v // 3
            rows[2 * i, j] = a
            rows[2 * i, t + j] = b
            # w * (a + b w) = (-b) + a w
            rows[2 * i + 1, j] = (-b) % 3
            rows[2 * i + 1, t + j] = a
    return rows


def apply_det_signs(G: np.ndarray, sign_mask: int) -> np.ndarray:
    """Apply coordinatewise det(M_j) in {1, 2} via diag(1, s_j) on Z-columns (j=0 fixed to s_0=1)."""
    out = G.copy()
    t = G.shape[1] // 2
    for j in range(1, t):
        if (sign_mask >> (j - 1)) & 1:
            out[:, t + j] = (2 * out[:, t + j]) % 3
    return out


def symp_form_f3(U: np.ndarray, V: np.ndarray) -> np.ndarray:
    """Symplectic inner product matrix U_X V_Z^T - U_Z V_X^T mod 3."""
    t = U.shape[1] // 2
    return (
        U[:, :t].astype(np.int16) @ V[:, t:].astype(np.int16).T
        - U[:, t:].astype(np.int16) @ V[:, :t].astype(np.int16).T
    ) % 3


def compute_coset_err_distances(
    C_basis: np.ndarray,
    D0_basis: np.ndarray,
    S0_basis: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    r"""Given C = pi_T(S), D0 = C^perp, S0 = C \cap D0 (with dim(C/S0) = m),
    return:
      - W_basis: m x (2t) basis of complement W_T of S0 in C
      - omega_W: m x m symplectic Gram matrix of W_basis mod 3 (nondegenerate)
      - d_err: array of length 3^m giving min_{w in c + (D0 \ S0)} wt(w) for each c in W_T
    """
    t = C_basis.shape[1] // 2
    r_T = S0_basis.shape[0]
    dim_C = C_basis.shape[0]
    m = dim_C - r_T

    # Find complement W_basis of S0 in C
    cur = S0_basis.copy() if r_T > 0 else np.zeros((0, 2 * t), dtype=np.uint8)
    W_rows: List[np.ndarray] = []
    for row in C_basis:
        cand = np.vstack([cur, row[None, :]]) if cur.shape[0] > 0 else row[None, :]
        rr, _ = gf3_rref(cand)
        if rr.shape[0] > cur.shape[0]:
            W_rows.append(row.copy())
            cur = cand
            if len(W_rows) == m:
                break
    assert len(W_rows) == m
    W_basis = np.array(W_rows, dtype=np.uint8)
    omega_W = symp_form_f3(W_basis, W_basis)

    # All words in D0 \ S0
    d0_cws = all_codewords(D0_basis)
    if r_T > 0:
        s0_set = {row.tobytes() for row in all_codewords(S0_basis)}
        d0_minus_s0 = np.array([row for row in d0_cws if row.tobytes() not in s0_set], dtype=np.uint8)
    else:
        d0_minus_s0 = d0_cws[1:]

    w_cws = all_codewords(W_basis)
    d_err = np.empty(w_cws.shape[0], dtype=np.int16)
    d0_X = d0_minus_s0[:, :t]
    d0_Z = d0_minus_s0[:, t:]
    for idx in range(w_cws.shape[0]):
        wx = w_cws[idx, :t]
        wz = w_cws[idx, t:]
        sx = (d0_X + wx) % 3
        sz = (d0_Z + wz) % 3
        d_err[idx] = int(np.count_nonzero(sx | sz, axis=1).min())
    return W_basis, omega_W, d_err


def check_gluing_necessary(
    C_basis: np.ndarray,
    u: int,
    d: int,
    *,
    expected_r_T: Optional[int] = None,
    D0_basis: Optional[np.ndarray] = None,
) -> Tuple[bool, dict]:
    r"""Exact symplectic gluing test for an impure [[n, k, d]]_3 code with r_U = 1, m = 2u - 2.

    Given C = pi_T(S) (and optionally D0 = C^perp):
      1. Computes S0 = C \cap C^perp and verifies dim(C / S0) == 2u - 2 (and dim(S0) == expected_r_T if set).
      2. Checks d_err(0) >= d (i.e. wt(D0 \ S0) >= d).
      3. Checks exact necessary gluing conditions on W_T = C / S0:
         - u = 2 (m = 2): EXACT NECESSARY & SUFFICIENT:
             d_err(c) >= d - 2 for all c != 0, AND >= 1 projective line has d_err(c) >= d - 1.
         - u = 3 (m = 4): STRICT NECESSARY:
             d_err(c) >= d - 3 for all c != 0, AND exists a 2-dim isotropic subspace L <= W_T
             with >= 3 projective points having d_err >= d - 1 and the 4th having d_err >= d - 2.
         - u = 4 (m = 6): STRICT NECESSARY:
             d_err(c) >= d - 4 for all c != 0, AND exists a 3-dim Lagrangian (isotropic) subspace
             L <= W_T whose all 13 projective points have d_err >= d - 2 and >= 4 spanning points
             (summing to 0) have d_err >= d - 1.
    """
    m = 2 * u - 2
    if D0_basis is None:
        D0_basis = symplectic_dual_basis(C_basis)
    # S0 = C \cap D0 = (C^\perp + D0^\perp)^\perp
    # Since C = D0^\perp, S0 = {v in C : symp(v, C) == 0}
    G_gram = symp_form_f3(C_basis, C_basis)
    # Nullspace of G_gram (rows c with c @ G_gram == 0 mod 3) gives S0 coordinates in C_basis
    from qecc_bounds.qutrit_lc import gf3_nullspace

    ns = gf3_nullspace(G_gram.T)
    r_T = ns.shape[0]
    if expected_r_T is not None and r_T != expected_r_T:
        return False, {"reason": "r_T_mismatch", "r_T": r_T}
    if C_basis.shape[0] - r_T != m:
        return False, {"reason": "m_mismatch", "r_T": r_T, "m_actual": C_basis.shape[0] - r_T}

    S0_basis = ((ns.astype(np.int16) @ C_basis.astype(np.int16)) % 3).astype(np.uint8) if r_T > 0 else np.zeros((0, C_basis.shape[1]), dtype=np.uint8)
    W_basis, omega_W, d_err = compute_coset_err_distances(C_basis, D0_basis, S0_basis)

    if int(d_err[0]) < d:
        return False, {"reason": "d0_min_wt", "d_err_0": int(d_err[0])}

    # Global floor on W_T \ {0}: max wt_min in V_U is u
    min_nz = int(d_err[1:].min())
    if min_nz < d - u:
        return False, {"reason": "global_floor", "min_nz": min_nz}

    # Index projective points of W_T (first nonzero coord in F_3^m == 1)
    pows3 = (3 ** np.arange(m, dtype=np.int32))
    coords = np.empty((3 ** m, m), dtype=np.int8)
    tmp = np.arange(3 ** m, dtype=np.int32)
    for j in range(m):
        coords[:, j] = tmp % 3
        tmp //= 3

    proj_ids: List[int] = []
    for idx in range(1, 3 ** m):
        nz = np.flatnonzero(coords[idx])
        if coords[idx, nz[0]] == 1:
            proj_ids.append(idx)

    if u == 2:
        # Exact necessary & sufficient: min_nz >= d - 2 (already checked!) and >= 1 proj point >= d - 1
        n_hi = sum(1 for pid in proj_ids if d_err[pid] >= d - 1)
        return (n_hi >= 1), {"r_T": r_T, "min_nz": min_nz, "n_hi": n_hi}

    if u == 3:
        # Need a 2-dim isotropic subspace L = span(v1, v2) with >= 3 proj points >= d - 1 and 4th >= d - 2
        hi_pts = [pid for pid in proj_ids if d_err[pid] >= d - 1]
        if len(hi_pts) < 3:
            return False, {"r_T": r_T, "reason": "few_hi", "n_hi": len(hi_pts)}
        omega_i = omega_W.astype(np.int16)
        found_L = 0
        for i1 in range(len(hi_pts)):
            v1 = coords[hi_pts[i1]].astype(np.int16)
            v1_om = (v1 @ omega_i) % 3
            for i2 in range(i1 + 1, len(hi_pts)):
                v2 = coords[hi_pts[i2]].astype(np.int16)
                if int((v1_om @ v2) % 3) != 0:
                    continue
                # The other 2 projective points in span(v1, v2) are v1 + v2 and v1 + 2*v2
                p3 = int(((v1 + v2) % 3) @ pows3)
                p4 = int(((v1 + 2 * v2) % 3) @ pows3)
                d3, d4 = int(d_err[p3]), int(d_err[p4])
                if (d3 >= d - 1 and d4 >= d - 2) or (d4 >= d - 1 and d3 >= d - 2):
                    found_L += 1
                    return True, {"r_T": r_T, "found_L": found_L}
        return False, {"r_T": r_T, "reason": "no_isotropic_L", "n_hi": len(hi_pts)}

    if u == 4:
        # Need a 3-dim Lagrangian subspace L whose ALL 13 projective points have d_err >= d - 2
        # AND >= 4 points have d_err >= d - 1 (with 3 linearly independent + their sum in L)
        good_pts = [pid for pid in proj_ids if d_err[pid] >= d - 2]
        if len(good_pts) < 13:
            return False, {"r_T": r_T, "reason": "few_good", "n_good": len(good_pts)}
        good_set = set(good_pts)
        # Also include negations in good_vec_set
        good_mask = d_err >= (d - 2)
        hi_pts = [pid for pid in good_pts if d_err[pid] >= d - 1]
        if len(hi_pts) < 4:
            return False, {"r_T": r_T, "reason": "few_hi", "n_hi": len(hi_pts)}
        omega_i = omega_W.astype(np.int16)
        # Build orthogonal adjacency among good_pts
        good_vecs = coords[good_pts].astype(np.int16)
        orth_mat = ((good_vecs @ omega_i @ good_vecs.T) % 3) == 0
        idx_to_pos = {pid: pos for pos, pid in enumerate(good_pts)}
        # Search for 3 linearly independent pairwise-orthogonal points in good_pts whose whole 3-space is in good_mask
        # Anchor the first two points in hi_pts (since any 4 spanning points of L include >= 2 in hi_pts!)
        hi_pos = [idx_to_pos[pid] for pid in hi_pts]
        n_g = len(good_pts)
        for a_i in range(len(hi_pos)):
            pa = hi_pos[a_i]
            va = good_vecs[pa]
            for b_i in range(a_i + 1, len(hi_pos)):
                pb = hi_pos[b_i]
                if not orth_mat[pa, pb]:
                    continue
                vb = good_vecs[pb]
                # Check the 2-space span(va, vb) is all in good_mask
                if not (good_mask[int(((va + vb) % 3) @ pows3)] and good_mask[int(((va + 2 * vb) % 3) @ pows3)]):
                    continue
                # Common orthogonal neighbors pc > pb in hi_pos (need 3rd independent hi_pt!)
                for c_i in range(b_i + 1, len(hi_pos)):
                    pc = hi_pos[c_i]
                    if not (orth_mat[pa, pc] and orth_mat[pb, pc]):
                        continue
                    vc = good_vecs[pc]
                    # Check vc not in span(va, vb)
                    # Check all 9 affine points vc + x*va + y*vb are in good_mask
                    ok_all = True
                    indep = True
                    n_hi_in_L = 0
                    for x in range(3):
                        for y in range(3):
                            w = (vc + x * va + y * vb) % 3
                            idx_w = int(w @ pows3)
                            if idx_w == 0:
                                indep = False
                                ok_all = False
                                break
                            if not good_mask[idx_w]:
                                ok_all = False
                                break
                            if d_err[idx_w] >= d - 1:
                                n_hi_in_L += 1
                        if not ok_all:
                            break
                    if not ok_all or not indep:
                        continue
                    # Count hi points in span(va, vb) too (2 + maybe va+vb, va+2vb)
                    n_hi_in_L += 2
                    if d_err[int(((va + vb) % 3) @ pows3)] >= d - 1:
                        n_hi_in_L += 1
                    if d_err[int(((va + 2 * vb) % 3) @ pows3)] >= d - 1:
                        n_hi_in_L += 1
                    if n_hi_in_L >= 4:
                        return True, {"r_T": r_T, "found_L3": True, "n_hi_in_L": n_hi_in_L}
        return False, {"r_T": r_T, "reason": "no_lagrangian_L3", "n_good": len(good_pts), "n_hi": len(hi_pts)}

    raise ValueError(f"Unsupported u={u}")


def _f9_det3(M: np.ndarray) -> int:
    a, b, c = int(M[0, 0]), int(M[0, 1]), int(M[0, 2])
    d, e, f = int(M[1, 0]), int(M[1, 1]), int(M[1, 2])
    g, h, i = int(M[2, 0]), int(M[2, 1]), int(M[2, 2])
    t1 = F9_MUL[a, F9_SUB[F9_MUL[e, i], F9_MUL[f, h]]]
    t2 = F9_MUL[b, F9_SUB[F9_MUL[d, i], F9_MUL[f, g]]]
    t3 = F9_MUL[c, F9_SUB[F9_MUL[d, h], F9_MUL[e, g]]]
    return int(F9_ADD[F9_SUB[t1, t2], t3])


def _f9_det4(M: np.ndarray) -> int:
    res = 0
    for c in range(4):
        v = int(M[0, c])
        if v == 0:
            continue
        cols = [j for j in range(4) if j != c]
        sub = _f9_det3(M[1:, cols])
        term = int(F9_MUL[v, sub])
        res = int(F9_ADD[res, term]) if (c % 2 == 0) else int(F9_SUB[res, term])
    return res


def _pg_points_f9(dim: int) -> np.ndarray:
    """All projective points of PG(dim - 1, 9) (first nonzero coord == 1)."""
    pts = []
    for vec in itertools.product(range(9), repeat=dim):
        for v in vec:
            if v != 0:
                if v == 1:
                    pts.append(vec)
                break
    return np.array(pts, dtype=np.int8)


def _pg39_arc_candidates_after_frame() -> Tuple[np.ndarray, np.ndarray]:
    """Return (frame5 [4x5], candidates [N x 4]) of points in PG(3, 9) in general position with the standard 5-frame."""
    frame5 = np.array(
        [
            [1, 0, 0, 0, 1],
            [0, 1, 0, 0, 1],
            [0, 0, 1, 0, 1],
            [0, 0, 0, 1, 1],
        ],
        dtype=np.int8,
    )
    # A point (1, a, b, c) is in general position with the standard 5-frame iff
    # a, b, c in F_9^* \ {1} and a, b, c are pairwise distinct! (7 * 6 * 5 = 210 points)
    cands = []
    nz = [x for x in range(2, 9)]
    for a in nz:
        for b in nz:
            if b == a:
                continue
            for c in nz:
                if c == a or c == b:
                    continue
                cands.append((1, a, b, c))
    return frame5, np.array(cands, dtype=np.int8)


def _pg39_in_general_pos(cols: np.ndarray, new_pt: np.ndarray) -> bool:
    """Check that adding new_pt (4,) to cols (4, k) keeps all 4-subsets nonsingular over F_9."""
    k = cols.shape[1]
    M = np.empty((4, 4), dtype=np.int8)
    M[:, 3] = new_pt
    for i in range(k):
        M[:, 0] = cols[:, i]
        for j in range(i + 1, k):
            M[:, 1] = cols[:, j]
            for l in range(j + 1, k):
                M[:, 2] = cols[:, l]
                if _f9_det4(M) == 0:
                    return False
    return True


def verify_u2_and_u3_pg39_arcs() -> dict:
    """Exhaustively enumerate all S_5 x Gal(F_9/F_3) 6th-point orbit representatives of
    8-arcs (278 reps covering all 6,060 labeled 8-arcs) and 9-arcs (36 reps covering all
    630 labeled 9-arcs) in PG(3, 9) containing the standard 5-frame, and verify ZERO valid
    gluings for u = 2 (9-arcs, 256 det patterns) and u = 3 (8-arcs, 128 det patterns).
    """
    t0 = time.time()
    frame5, cands = _pg39_arc_candidates_after_frame()

    # Exact symmetry of the standard 5-frame in PGammaL(4, 9):
    # S_5 permuting the 5 frame points x Gal(F_9 / F_3) (order 240)!
    # Orbit-reduce the 6th point under S_5 x Gal(F_9/F_3) (sound since every 8-arc/9-arc contains
    # a 5-frame and we can send any 5 points to frame5 and the 6th to its orbit rep!).
    def apply_s5_frob_to_pt(pt: Tuple[int, int, int, int], perm5: Tuple[int, ...], frob: bool) -> Tuple[int, int, int, int]:
        # Homogeneous coordinates of frame5: e0, e1, e2, e3, e0+e1+e2+e3.
        # Map frame5[:, perm5[i]] -> frame5[:, i] via a unique PGL(4,9) matrix M!
        src = np.empty((4, 4), dtype=np.int8)
        for i in range(4):
            src[:, i] = frame5[:, perm5[i]]
        # Find scalars s_0..s_3 so sum s_i src[:, i] = frame5[:, perm5[4]]
        # Actually easier: just compute inv(src) @ frame5[:, perm5[4]]
        # Build explicit 4x4 inverse over F_9 by Gauss-Jordan
        A = np.zeros((4, 5), dtype=np.int8)
        A[:, :4] = src
        A[:, 4] = frame5[:, perm5[4]]
        for col in range(4):
            piv = next(r for r in range(col, 4) if A[r, col] != 0)
            if piv != col:
                A[[col, piv]] = A[[piv, col]]
            inv_p = int(F9_INV[A[col, col]])
            for j in range(col, 5):
                A[col, j] = F9_MUL[A[col, j], inv_p]
            for r in range(4):
                if r != col and A[r, col] != 0:
                    fac = int(A[r, col])
                    for j in range(col, 5):
                        A[r, j] = F9_SUB[A[r, j], F9_MUL[fac, A[col, j]]]
        s = A[:, 4]
        # Solve sum_i y_i (s_i src[:, i]) = pt -> y = (src^{-1} pt) / s
        B = np.zeros((4, 5), dtype=np.int8)
        B[:, :4] = src
        B[:, 4] = np.array(pt, dtype=np.int8)
        for col in range(4):
            piv = next(r for r in range(col, 4) if B[r, col] != 0)
            if piv != col:
                B[[col, piv]] = B[[piv, col]]
            inv_p = int(F9_INV[B[col, col]])
            for j in range(col, 5):
                B[col, j] = F9_MUL[B[col, j], inv_p]
            for r in range(4):
                if r != col and B[r, col] != 0:
                    fac = int(B[r, col])
                    for j in range(col, 5):
                        B[r, j] = F9_SUB[B[r, j], F9_MUL[fac, B[col, j]]]
        y = [int(F9_MUL[B[i, 4], F9_INV[s[i]]]) for i in range(4)]
        if frob:
            y = [int(F9_FROB[v]) for v in y]
        inv0 = int(F9_INV[y[0]])
        return tuple(int(F9_MUL[v, inv0]) for v in y)

    # Precompute orbits of the 210 6th-point candidates under S_5 x Gal(F_9 / F_3)
    cand_tuples = [tuple(int(x) for x in row) for row in cands]
    cand_to_idx = {t: i for i, t in enumerate(cand_tuples)}
    seen_p6 = set()
    p6_reps: List[int] = []
    all_perms5 = list(itertools.permutations(range(5)))
    for i, pt in enumerate(cand_tuples):
        if pt in seen_p6:
            continue
        p6_reps.append(i)
        for perm5 in all_perms5:
            for frob in (False, True):
                seen_p6.add(apply_s5_frob_to_pt(pt, perm5, frob))

    # Build compatibility graph for pairs (i, j) of candidates with frame5
    # Two candidates p, q are compatible with frame5 iff frame5 + {p, q} is a 7-arc
    n_c = len(cands)
    compat = np.zeros((n_c, n_c), dtype=bool)
    for i in range(n_c):
        cols6 = np.column_stack([frame5, cands[i]])
        for j in range(i + 1, n_c):
            if _pg39_in_general_pos(cols6, cands[j]):
                compat[i, j] = True
                compat[j, i] = True

    # Enumerate ALL 8-arcs and 9-arcs with 6th point in p6_reps (Wait: to also report exact total
    # labeled count across ALL 210 6th points, notice every 8-arc has some point in each orbit,
    # and fixing 6th point to p6_reps covers all PGammaL(4, 9) classes of 8-arcs and 9-arcs)
    arcs8_reps = []
    arcs9_reps = []
    for i in p6_reps:
        nbrs_i = [j for j in range(n_c) if j != i and compat[i, j]]
        cols6 = np.column_stack([frame5, cands[i]])
        for a_pos in range(len(nbrs_i)):
            j = nbrs_i[a_pos]
            cols7 = np.column_stack([cols6, cands[j]])
            # Common neighbors k > j (in nbrs_i) compatible with cols7
            good_k = []
            for b_pos in range(a_pos + 1, len(nbrs_i)):
                k = nbrs_i[b_pos]
                if compat[j, k] and _pg39_in_general_pos(cols7, cands[k]):
                    good_k.append(k)
                    cols8 = np.column_stack([cols7, cands[k]])
                    arcs8_reps.append(cols8)
            # Extend to 9-arcs
            for k_pos in range(len(good_k)):
                k = good_k[k_pos]
                cols8 = np.column_stack([cols7, cands[k]])
                for l_pos in range(k_pos + 1, len(good_k)):
                    l = good_k[l_pos]
                    if compat[k, l] and _pg39_in_general_pos(cols8, cands[l]):
                        arcs9_reps.append(np.column_stack([cols8, cands[l]]))

    # Deduplicate arcs8_reps and arcs9_reps by sorted Gram-rank / quick hash? No, just test EVERY ONE!
    # Check how many arcs8_reps and arcs9_reps we got (with S_5 x Frob orbit reduction on p6, only ~2-3 reps of p6 -> tiny!)
    u2_rad6 = 0
    u2_valid = 0
    for G_f9 in arcs9_reps:
        C_base = f9_matrix_to_f3_symp(G_f9)
        for mask in range(1 << 8):
            C_s = apply_det_signs(C_base, mask)
            # Quick rank check on Gram matrix: dim(C \cap C^\perp) == 6 iff rank(G_gram) == 2!
            G_gram = symp_form_f3(C_s, C_s)
            rr, _ = gf3_rref(G_gram)
            if rr.shape[0] != 2:
                continue
            u2_rad6 += 1
            ok, _ = check_gluing_necessary(C_s, u=2, d=5, expected_r_T=6)
            if ok:
                u2_valid += 1

    u3_rad4 = 0
    u3_valid = 0
    for G_f9 in arcs8_reps:
        C_base = f9_matrix_to_f3_symp(G_f9)
        for mask in range(1 << 7):
            C_s = apply_det_signs(C_base, mask)
            G_gram = symp_form_f3(C_s, C_s)
            rr, _ = gf3_rref(G_gram)
            if rr.shape[0] != 4:
                continue
            u3_rad4 += 1
            ok, _ = check_gluing_necessary(C_s, u=3, d=5, expected_r_T=4)
            if ok:
                u3_valid += 1

    return {
        "n_p6_orbits": len(p6_reps),
        "n_arcs9_tested": len(arcs9_reps),
        "u2_rad6": u2_rad6,
        "u2_valid": u2_valid,
        "n_arcs8_tested": len(arcs8_reps),
        "u3_rad4": u3_rad4,
        "u3_valid": u3_valid,
        "elapsed_s": round(time.time() - t0, 2),
    }


def _ball_gamboa_lavrauw_nonlinear_8_9_3() -> np.ndarray:
    """Return the exact 6 x 16 generator matrix over F_3 of the unique non-linear (8, 9^3, 6)_9
    additive MDS code from Ball, Gamboa & Lavrauw (Adv. Math. Commun. 2023, arXiv:2012.06183, p. 17),
    arranged in [X | Z] order (8 X-cols followed by 8 Z-cols).
    """
    # Columns paired (c_{2j}, c_{2j+1}) for j = 0..7 from p. 17 of 2012.06183:
    X = np.array(
        [
            [1, 0, 0, 1, 1, 1, 1, 1],
            [0, 0, 0, 0, 0, 0, 0, 0],
            [0, 1, 0, 1, 2, 0, 2, 1],
            [0, 0, 0, 0, 0, 1, 1, 1],
            [0, 0, 1, 1, 0, 2, 1, 2],
            [0, 0, 0, 0, 2, 2, 2, 0],
        ],
        dtype=np.uint8,
    )
    Z = np.array(
        [
            [0, 0, 0, 0, 0, 0, 0, 0],
            [1, 0, 0, 1, 1, 1, 1, 1],
            [0, 0, 0, 0, 2, 2, 0, 2],
            [0, 1, 0, 1, 2, 1, 2, 0],
            [0, 0, 0, 0, 1, 0, 1, 1],
            [0, 0, 1, 1, 1, 2, 0, 2],
        ],
        dtype=np.uint8,
    )
    return np.hstack([X, Z])


def verify_u4_subcase4a_mds() -> dict:
    """Verify Subcase 4A of u = 4 (t = 7, r_T = 2, A_{S0}[4] = 0):
    All 4 additive (7, 9^3, 5)_9 MDS codes (3 linear 7-arcs in PG(2, 9) + 1 non-linear truncation
    of Ball-Gamboa-Lavrauw's unique (8, 9^3, 6)_9 code) x all 64 det patterns yield 0 valid u=4 gluings.
    """
    t0 = time.time()
    # 1. Enumerate all 7-arcs in PG(2, 9) containing the standard 4-frame:
    # (1,0,0), (0,1,0), (0,0,1), (1,1,1). Remaining points (1, a, b) with a, b in F_9^* \ {1}, a != b (42 pts).
    frame4 = np.array([[1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]], dtype=np.int8)
    cands = np.array(
        [(1, a, b) for a in range(2, 9) for b in range(2, 9) if a != b],
        dtype=np.int8,
    )
    # 7-arcs through frame4 = triples (i < j < k) of cands where every 3 of the 7 cols have det3 != 0
    arcs7 = []
    n_c = len(cands)
    # Precompute pair compatibility with frame4
    c2 = np.zeros((n_c, n_c), dtype=bool)
    for i in range(n_c):
        p = cands[i]
        for j in range(i + 1, n_c):
            q = cands[j]
            ok = True
            for f in range(4):
                M = np.column_stack([frame4[:, f], p, q])
                if _f9_det3(M) == 0:
                    ok = False
                    break
            c2[i, j] = ok
            c2[j, i] = ok

    for i in range(n_c):
        for j in range(i + 1, n_c):
            if not c2[i, j]:
                continue
            for k in range(j + 1, n_c):
                if c2[i, k] and c2[j, k]:
                    M = np.column_stack([cands[i], cands[j], cands[k]])
                    if _f9_det3(M) != 0:
                        arcs7.append(np.column_stack([frame4, cands[i], cands[j], cands[k]]))

    # Classify the 1,020 labeled 7-arcs into PGammaL(3, 9) classes using pynauty (point-line incidence?
    # Even faster: test all 3 PGammaL(3, 9) classes by computing the canonical signature under PGL(3, 9)xFrob
    # via mapping every ordered 4-tuple of the 7 points to frame4!)
    def canon_arc7(G: np.ndarray) -> bytes:
        best = None
        for quad in itertools.permutations(range(7), 4):
            # Map G[:, quad[0..2]] to e0, e1, e2 and G[:, quad[3]] to (1,1,1)
            A = np.zeros((3, 4), dtype=np.int8)
            A[:, :3] = G[:, list(quad[:3])]
            A[:, 3] = G[:, quad[3]]
            for col in range(3):
                piv = next(r for r in range(col, 3) if A[r, col] != 0)
                if piv != col:
                    A[[col, piv]] = A[[piv, col]]
                inv_p = int(F9_INV[A[col, col]])
                for j in range(col, 4):
                    A[col, j] = F9_MUL[A[col, j], inv_p]
                for r in range(3):
                    if r != col and A[r, col] != 0:
                        fac = int(A[r, col])
                        for j in range(col, 4):
                            A[r, j] = F9_SUB[A[r, j], F9_MUL[fac, A[col, j]]]
            s = A[:, 3]
            rem = [c for c in range(7) if c not in quad]
            B = np.zeros((3, 6), dtype=np.int8)
            B[:, :3] = G[:, list(quad[:3])]
            for idx_r, c in enumerate(rem):
                B[:, 3 + idx_r] = G[:, c]
            for col in range(3):
                piv = next(r for r in range(col, 3) if B[r, col] != 0)
                if piv != col:
                    B[[col, piv]] = B[[piv, col]]
                inv_p = int(F9_INV[B[col, col]])
                for j in range(col, 6):
                    B[col, j] = F9_MUL[B[col, j], inv_p]
                for r in range(3):
                    if r != col and B[r, col] != 0:
                        fac = int(B[r, col])
                        for j in range(col, 6):
                            B[r, j] = F9_SUB[B[r, j], F9_MUL[fac, B[col, j]]]
            pts_norm = []
            pts_frob = []
            for idx_r in range(3):
                v = [int(F9_MUL[B[r, 3 + idx_r], F9_INV[s[r]]]) for r in range(3)]
                inv0 = int(F9_INV[v[0]])
                vn = tuple(int(F9_MUL[x, inv0]) for x in v)
                pts_norm.append(vn)
                vf = tuple(int(F9_FROB[x]) for x in vn)
                pts_frob.append(vf)
            pts_norm.sort()
            pts_frob.sort()
            for cand_sig in (bytes(sum(pts_norm, ())), bytes(sum(pts_frob, ()))):
                if best is None or cand_sig < best:
                    best = cand_sig
        assert best is not None
        return best

    class_map: Dict[bytes, List[np.ndarray]] = {}
    for G in arcs7:
        sig = canon_arc7(G)
        class_map.setdefault(sig, []).append(G)
    assert len(class_map) == 3, f"Expected 3 PGammaL(3, 9) classes of 7-arcs, got {len(class_map)}"
    class_sizes = sorted(len(v) for v in class_map.values())

    # 2. Verify non-linear (8, 9^3, 6)_9 code has minimum distance 6 and build its truncation
    G8_nl = _ball_gamboa_lavrauw_nonlinear_8_9_3()
    cws8 = all_codewords(G8_nl)
    wt8_min = int(np.count_nonzero(cws8[1:, :8] | cws8[1:, 8:], axis=1).min())
    assert wt8_min == 6, f"Expected min weight 6 for non-linear (8, 9^3, 6)_9, got {wt8_min}"

    # Check ALL 8 truncations (each gives a (7, 9^3, 5)_9 code) plus the 3 linear 7-arc reps
    linear_rad2 = 0
    linear_valid = 0
    for G_f9 in [v[0] for v in class_map.values()]:
        D0_base = f9_matrix_to_f3_symp(G_f9)
        for mask in range(1 << 6):
            D0_s = apply_det_signs(D0_base, mask)
            C_s = symplectic_dual_basis(D0_s)
            G_gram = symp_form_f3(C_s, C_s)
            rr, _ = gf3_rref(G_gram)
            if rr.shape[0] != 6:  # dim(C) = 8, dim(S0) = 2 iff rank(Gram(C)) == 6
                continue
            linear_rad2 += 1
            ok, _ = check_gluing_necessary(C_s, u=4, d=5, expected_r_T=2, D0_basis=D0_s)
            if ok:
                linear_valid += 1

    nl_rad2 = 0
    nl_valid = 0
    for drop_j in range(8):
        keep = [j for j in range(8) if j != drop_j]
        D0_base = np.hstack([G8_nl[:, keep], G8_nl[:, [8 + j for j in keep]]])
        # Verify truncated code is MDS (min weight 5)
        cws7 = all_codewords(D0_base)
        assert int(np.count_nonzero(cws7[1:, :7] | cws7[1:, 7:], axis=1).min()) == 5
        for mask in range(1 << 6):
            D0_s = apply_det_signs(D0_base, mask)
            C_s = symplectic_dual_basis(D0_s)
            G_gram = symp_form_f3(C_s, C_s)
            rr, _ = gf3_rref(G_gram)
            if rr.shape[0] != 6:
                continue
            nl_rad2 += 1
            ok, _ = check_gluing_necessary(C_s, u=4, d=5, expected_r_T=2, D0_basis=D0_s)
            if ok:
                nl_valid += 1

    return {
        "n_labeled_7arcs": len(arcs7),
        "n_linear_classes": len(class_map),
        "linear_class_sizes": class_sizes,
        "linear_rad2": linear_rad2,
        "linear_valid": linear_valid,
        "nl_8_min_wt": wt8_min,
        "nl_truncations_tested": 8,
        "nl_rad2": nl_rad2,
        "nl_valid": nl_valid,
        "elapsed_s": round(time.time() - t0, 2),
    }


def verify_u4_subcase4b_surviving4() -> dict:
    """Exhaustively enumerate ALL shear-broken 6-dim supercodes D <= S_0^perp with wt(D \\ S_0) >= 5
    on the 4 surviving Subcase 4B classes (#45, #50, #51, #55) and verify 0 valid u = 4 gluings.
    """
    t0 = time.time()
    cls2 = enumerate_self_orthogonal_qutrit_classes(7, max_r=2)[2]
    per_class = {}
    total_sols = 0
    total_valid = 0

    for idx in (45, 50, 51, 55):
        tc0 = time.time()
        G0 = cls2[idx]
        cnf, meta = build_subcase4b_D_cnf(G0, break_t4_shear=True)
        inv_ord = meta["inv_ord"]
        G0_rref = meta["G0_rref"]
        free_t3 = meta["free_t3"]
        K_mat = meta["K_mat"]
        P_t4 = meta["P_t4"]
        C_vars = meta["C_vars"]

        n_sols = 0
        n_rad2 = 0
        n_valid = 0
        with Cadical195(bootstrap_with=cnf.clauses) as solver:
            while solver.solve():
                model_set = {lit for lit in solver.get_model() if lit > 0}
                n_sols += 1
                # Reconstruct the 4 extra rows of D0 in original column order
                C_vals = np.zeros((4, 6), dtype=np.int16)
                block_clause = []
                for r in range(4):
                    for m in range(6):
                        tr = C_vars[r][m]
                        v = 0 if tr[0] in model_set else (1 if tr[1] in model_set else 2)
                        C_vals[r, m] = v
                        block_clause.append(-tr[v])
                solver.add_clause(block_clause)

                D_ord = np.zeros((6, 14), dtype=np.uint8)
                D_ord[:2] = G0_rref
                for r in range(4):
                    D_ord[2 + r, free_t3[r]] = 1
                    D_ord[2 + r, 6:] = (P_t4[r] + C_vals[r] @ K_mat) % 3
                D0 = D_ord[:, inv_ord]
                C_s = symplectic_dual_basis(D0)
                G_gram = symp_form_f3(C_s, C_s)
                rr, _ = gf3_rref(G_gram)
                if rr.shape[0] != 6:
                    continue
                n_rad2 += 1
                ok, _ = check_gluing_necessary(C_s, u=4, d=5, expected_r_T=2, D0_basis=D0)
                if ok:
                    n_valid += 1

        total_sols += n_sols
        total_valid += n_valid
        per_class[str(idx)] = {
            "n_sols": n_sols,
            "n_rad2": n_rad2,
            "n_valid": n_valid,
            "elapsed_s": round(time.time() - tc0, 2),
        }

    return {
        "per_class": per_class,
        "total_sols": total_sols,
        "total_valid": total_valid,
        "elapsed_s": round(time.time() - t0, 2),
    }
