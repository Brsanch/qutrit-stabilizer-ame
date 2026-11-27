r"""Nonbinary Terwilliger algebra SDP bounds on qutrit (q = 3, Q = q^2 = 9) stabilizer codes.

Implements the Gijswijt-Schrijver-Tanaka (2006) / Munne-Nemec-Huber (2024, arXiv:2408.10323)
Terwilliger algebra block-diagonalization on H(n, Q) for Q = q^2, generalized to coupled
stabilizer + dual stabilizer (S, S^perp) and joint 2x2 block (S, S^perp \ S) PSD cones.

Key numerical hygiene for Clarabel / SCS at n = 11, Q = 9 (where gamma_{i,j}^{t,p} spans 10^19):
  - Rescale every orbit variable by its exact scale factor so all decision variables are O(1).
  - Deduplicate linearly dependent equality constraints via column-pivoted QR (keeping full row rank)
    and check consistency before solving.
  - Apply positive diagonal congruence scaling D_a,k M D_a,k >> 0 to every Terwilliger PSD block
    so all matrix entries are O(1) while preserving the exact PSD cone.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import comb, factorial
from typing import Dict, List, Optional, Tuple

import cvxpy as cp
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp

from qecc_bounds.enumerators import hamming_macwilliams_matrix, hamming_shadow_matrix


Index4 = Tuple[int, int, int, int]


def valid_indices(n: int) -> List[Index4]:
    out: List[Index4] = []
    for i in range(n + 1):
        for j in range(n + 1):
            for t in range(min(i, j) + 1):
                if i + j > t + n:
                    continue
                for p in range(t + 1):
                    out.append((i, j, t, p))
    return out


def gamma_coeff(n: int, Q: int, i: int, j: int, t: int, p: int) -> int:
    """Exact integer gamma_{i,j}^{t,p} = <M_{i,j}^{t,p}, M_{i,j}^{t,p}> (GST Prop 9 / Eq 78)."""
    a1, a2, a3, a4 = p, t - p, i - t, j - t
    a5 = n - (a1 + a2 + a3 + a4)
    if min(a1, a2, a3, a4, a5) < 0:
        return 0
    mult = factorial(n) // (
        factorial(a1) * factorial(a2) * factorial(a3) * factorial(a4) * factorial(a5)
    )
    return mult * ((Q - 1) ** (i + j - t)) * ((Q - 2) ** (t - p))


def beta_coeff(i: int, j: int, k: int, m: int, t: int) -> int:
    s = 0
    for u in range(0, m + 1):
        if u < t or u < k or u > m - k:
            continue
        if i < u or j < u:
            continue
        if m - k - u < i - u or m - k - u < j - u:
            continue
        s += (
            ((-1) ** (t - u))
            * comb(u, t)
            * comb(m - 2 * k, m - k - u)
            * comb(m - k - u, i - u)
            * comb(m - k - u, j - u)
        )
    return s


def alpha_coeff(n: int, Q: int, i: int, j: int, t: int, p: int, a: int, k: int) -> float:
    """Block-diagonalization coefficient alpha(i, j, t, p, a, k) (GST Eq 20,27 / MNH Eq 85)."""
    if a > t or a > i or a > j or a > k:
        return 0.0
    b = beta_coeff(i - a, j - a, k - a, n - a, t - a)
    if b == 0:
        return 0.0
    s = 0
    for g in range(0, p + 1):
        if g > a or p - g > t - a:
            continue
        exp2 = t - a - p + g
        if exp2 < 0:
            continue
        s += ((-1) ** (a - g)) * comb(a, g) * comb(t - a, p - g) * ((Q - 2) ** exp2)
    if s == 0:
        return 0.0
    return float(b * s) * ((Q - 1) ** (0.5 * (i + j) - t))


def canonical_additive_orbit(i: int, j: int, t: int, p: int) -> Tuple[int, int, int, int]:
    """Canonical key for the 6-permutation orbit of (i, j, k=i+j-t-p) with invariant r = t - p."""
    k = i + j - t - p
    r = t - p
    w0, w1, w2 = sorted((i, j, k))
    return (w0, w1, w2, r)


def canonical_sd_orbit(i: int, j: int, t: int, p: int) -> Tuple[int, int, int, int]:
    r"""Canonical key for S x D where x in S, y in D = S^perp \ S (j <-> i+j-t-p symmetry)."""
    k = i + j - t - p
    r = t - p
    j0, k0 = (j, k) if j <= k else (k, j)
    return (i, j0, k0, r)


def empirical_terwilliger_vars(
    S_words: np.ndarray,
    Sp_words: np.ndarray,
    n: int,
    Q: int = 9,
) -> Tuple[Dict[Index4, float], Dict[Index4, float], Dict[Index4, float], Dict[Index4, float]]:
    """Compute exact empirical (x_SS, y_SpSp, w_SD, z_DD) from explicit codewords in {0..Q-1}^n."""
    S_set = {tuple(row.tolist()) for row in S_words}
    D_words = np.array([row for row in Sp_words if tuple(row.tolist()) not in S_set], dtype=np.int8)

    def count_pairs(A: np.ndarray, B: np.ndarray) -> Dict[Index4, float]:
        counts: Dict[Index4, int] = {idx: 0 for idx in valid_indices(n)}
        wtA = np.count_nonzero(A, axis=1)
        wtB = np.count_nonzero(B, axis=1)
        for r in range(len(A)):
            wr = A[r]
            i = int(wtA[r])
            both_nz = (wr[None, :] != 0) & (B != 0)
            ts = np.count_nonzero(both_nz, axis=1)
            ps = np.count_nonzero(both_nz & (B == wr[None, :]), axis=1)
            for j, t, p in zip(wtB.tolist(), ts.tolist(), ps.tolist()):
                counts[(i, j, t, p)] += 1
        out: Dict[Index4, float] = {}
        for idx, cnt in counts.items():
            g = gamma_coeff(n, Q, *idx)
            out[idx] = cnt / g
        return out

    x_SS = count_pairs(S_words, S_words)
    y_Sp = count_pairs(Sp_words, Sp_words)
    w_SD = count_pairs(S_words, D_words) if len(D_words) > 0 else {idx: 0.0 for idx in valid_indices(n)}
    z_DD = count_pairs(D_words, D_words) if len(D_words) > 0 else {idx: 0.0 for idx in valid_indices(n)}
    return x_SS, y_Sp, w_SD, z_DD


def check_blocks_psd(
    n: int,
    Q: int,
    x: Dict[Index4, float],
    comp: bool = False,
) -> float:
    """Return minimum eigenvalue across all Terwilliger blocks of R_tilde (or R_tilde^c if comp)."""
    min_eig = float("inf")
    for a in range(n + 1):
        for k in range(a, n + 1):
            hi = n + a - k
            if k > hi:
                continue
            sz = hi - k + 1
            B = np.zeros((sz, sz), dtype=np.float64)
            for ii in range(k, hi + 1):
                for jj in range(k, hi + 1):
                    val = 0.0
                    for t in range(min(ii, jj) + 1):
                        if ii + jj > t + n:
                            continue
                        for p in range(t + 1):
                            al = alpha_coeff(n, Q, ii, jj, t, p, a, k)
                            if al == 0.0:
                                continue
                            if comp:
                                w = ii + jj - t - p
                                val += al * (x[(w, 0, 0, 0)] - x[(ii, jj, t, p)])
                            else:
                                val += al * x[(ii, jj, t, p)]
                    B[ii - k, jj - k] = val
            eigs = np.linalg.eigvalsh(0.5 * (B + B.T))
            min_eig = min(min_eig, float(eigs.min()))
    return min_eig


def check_joint_2x2_psd(
    n: int,
    Q: int,
    x_SS: Dict[Index4, float],
    w_SD: Dict[Index4, float],
    z_DD: Dict[Index4, float],
) -> float:
    """Return minimum eigenvalue across all 2x2 joint blocks [[R_SS, R_SD], [R_DS, R_DD]]."""
    min_eig = float("inf")
    for a in range(n + 1):
        for k in range(a, n + 1):
            hi = n + a - k
            if k > hi:
                continue
            sz = hi - k + 1
            B11 = np.zeros((sz, sz), dtype=np.float64)
            B12 = np.zeros((sz, sz), dtype=np.float64)
            B22 = np.zeros((sz, sz), dtype=np.float64)
            for ii in range(k, hi + 1):
                for jj in range(k, hi + 1):
                    v11 = v12 = v22 = 0.0
                    for t in range(min(ii, jj) + 1):
                        if ii + jj > t + n:
                            continue
                        for p in range(t + 1):
                            al = alpha_coeff(n, Q, ii, jj, t, p, a, k)
                            if al == 0.0:
                                continue
                            v11 += al * x_SS[(ii, jj, t, p)]
                            v12 += al * w_SD[(ii, jj, t, p)]
                            v22 += al * z_DD[(ii, jj, t, p)]
                    B11[ii - k, jj - k] = v11
                    B12[ii - k, jj - k] = v12
                    B22[ii - k, jj - k] = v22
            M = np.block([[B11, B12], [B12.T, B22]])
            eigs = np.linalg.eigvalsh(0.5 * (M + M.T))
            min_eig = min(min_eig, float(eigs.min()))
    return min_eig


@dataclass
class QutritSDPResult:
    status: str
    feasible: Optional[bool]
    A: Optional[np.ndarray]
    B: Optional[np.ndarray]
    S: Optional[np.ndarray]
    solver_name: str
    objective_value: Optional[float] = None


def _build_block_maps(n: int, Q: int):
    """Precompute non-zero alpha(i,j,t,p,a,k) entries per (a,k) block with exact diagonal congruence."""
    blocks = []
    for a in range(n + 1):
        for kk in range(a, n + 1):
            hi = n + a - kk
            if kk > hi:
                continue
            sz = hi - kk + 1
            # Natural GST congruence scaling: D_i = (C(n+a-2k, i-k) * (Q-1)^{i-k})^{-1/2}
            # Wait: let's use exact combinatorial scaling D_i = 1 / sqrt(C(n-k, i-k) * (Q-1)^i) or
            # empirical row scaling! Even cleaner: scale by exact 1 / sqrt(C(n, i) * (Q-1)^i) = 1/sqrt(gamma_{i,0})!
            # Wait: in alpha(i,j,t,p,a,k), the factor (Q-1)^{(i+j)/2 - t} grows like (Q-1)^{(i+j)/2}.
            # Dividing row i and col j by sqrt(gamma_{i,0}) * sqrt(gamma_{j,0}) makes diagonal entries O(1)!
            D = np.array(
                [1.0 / np.sqrt(float(gamma_coeff(n, Q, ii, 0, 0, 0))) for ii in range(kk, hi + 1)],
                dtype=np.float64,
            )
            entries = []
            for ii in range(kk, hi + 1):
                r = ii - kk
                for jj in range(kk, hi + 1):
                    c = jj - kk
                    scale_rc = D[r] * D[c]
                    for t in range(min(ii, jj) + 1):
                        if ii + jj > t + n:
                            continue
                        for p in range(t + 1):
                            al = alpha_coeff(n, Q, ii, jj, t, p, a, kk)
                            if al != 0.0:
                                entries.append((r, c, ii, jj, t, p, al * scale_rc))
            blocks.append((a, kk, sz, entries))
    return blocks


def _prune_dependent_equalities(A_eq: np.ndarray, b_eq: np.ndarray, tol: float = 1e-11):
    """Row-normalize and keep a full-row-rank subset of A_eq @ v == b_eq via pivoted QR."""
    if A_eq.shape[0] == 0:
        return A_eq, b_eq, True
    # Normalize each row by its infinity norm
    norms = np.max(np.abs(A_eq), axis=1)
    keep = norms > 0
    if np.any((~keep) & (np.abs(b_eq) > tol)):
        return A_eq[:0], b_eq[:0], False
    A = A_eq[keep] / norms[keep, None]
    b = b_eq[keep] / norms[keep]
    # QR on A.T with column pivoting picks linearly independent rows of A!
    _, R, piv = la.qr(A.T, pivoting=True, mode="economic")
    diag = np.abs(np.diag(R))
    if len(diag) == 0:
        return A[:0], b[:0], True
    rank = int(np.sum(diag > tol * diag[0]))
    indep = np.sort(piv[:rank])
    return A[indep], b[indep], True


def solve_qutrit_terwilliger_sdp(
    n: int,
    k: int,
    d: int,
    q: int = 3,
    min_stab_wt: Optional[int] = None,
    pure: bool = False,
    use_dual_block: bool = True,
    use_joint_2x2: bool = True,
    use_q3_self_orth: bool = True,
    fixed_A: Optional[List[int]] = None,
    solver: str = "CLARABEL",
    verbose: bool = False,
) -> QutritSDPResult:
    """Test feasibility of a q-ary stabilizer code [[n, k, d]]_q via Terwilliger algebra SDP.

    Variables are rescaled as:
      u_x[orb] = (gamma_orb / |S|^2) * x[orb]   (so sum u_x = 1, EVERY u_x in [0, 1]!)
      u_y[orb] = (gamma_orb / |S^p|^2) * y[orb] (so sum u_y = 1, EVERY u_y in [0, 1]!)
      u_w[orb] = (gamma_orb / (|S|*|S^p|)) * w[orb] (every u_w in [0, 1]!)
    giving O(1) variables, O(1) linear rows, and O(1) PSD blocks!
    """
    Q = q * q
    S_size = float(q ** (n - k))
    Sp_size = float(q ** (n + k))
    indices = valid_indices(n)
    gammas = {idx: float(gamma_coeff(n, Q, *idx)) for idx in indices}
    blocks = _build_block_maps(n, Q)

    # Note: gamma_{i,j}^{t,p} is IDENTICAL across all members of canonical_additive_orbit
    # and across all members of canonical_sd_orbit!
    x_orbits: Dict[Tuple[int, int, int, int], int] = {}
    x_map: Dict[Index4, int] = {}
    x_gamma: List[float] = []
    for idx in indices:
        key = canonical_additive_orbit(*idx)
        if key not in x_orbits:
            x_orbits[key] = len(x_orbits)
            x_gamma.append(gammas[idx])
        x_map[idx] = x_orbits[key]
    nx = len(x_orbits)
    # Scaling factor: actual x[idx] = col_scale[col] * v[col]
    # Choose u = (gamma / S_size^2) * x => x = (S_size^2 / gamma) * u!
    # Wait: for x_{i,0}^{0,0}, gamma_{i,0} * x_{i,0} = A_i <= S_size, so (gamma / S_size) * x_{i,0} = A_i / S_size in [0, 1].
    # For general (i,j,t,p), gamma * x = lambda <= S_size^2, so u = (gamma / S_size^2) * x in [0, 1] (or for i=0/j=0, u = A_i / S_size^2).
    # Even better: use S_size * sqrt(...) or simply scale x[col] = (S_size / gamma_orb) * v[col] if i==0 or j==0 else (S_size^2 / gamma_orb) * v[col]!
    col_scale: List[float] = []
    for key, cid in sorted(x_orbits.items(), key=lambda kv: kv[1]):
        w0, w1, w2, r = key
        if w0 == 0:
            col_scale.append(S_size / x_gamma[cid])
        else:
            col_scale.append((S_size * S_size) / x_gamma[cid])

    if use_dual_block:
        y_orbits: Dict[Tuple[int, int, int, int], int] = {}
        y_map: Dict[Index4, int] = {}
        y_gamma: List[float] = []
        for idx in indices:
            key = canonical_additive_orbit(*idx)
            if key not in y_orbits:
                y_orbits[key] = len(y_orbits)
                y_gamma.append(gammas[idx])
            y_map[idx] = nx + y_orbits[key]
        ny = len(y_orbits)
        for key, cid in sorted(y_orbits.items(), key=lambda kv: kv[1]):
            w0, w1, w2, r = key
            if w0 == 0:
                col_scale.append(Sp_size / y_gamma[cid])
            else:
                col_scale.append((Sp_size * Sp_size) / y_gamma[cid])
    else:
        y_map = {}
        ny = 0

    if use_dual_block and use_joint_2x2:
        w_orbits: Dict[Tuple[int, int, int, int], int] = {}
        w_map: Dict[Index4, int] = {}
        w_gamma: List[float] = []
        for idx in indices:
            key = canonical_sd_orbit(*idx)
            if key not in w_orbits:
                w_orbits[key] = len(w_orbits)
                w_gamma.append(gammas[idx])
            w_map[idx] = nx + ny + w_orbits[key]
        nw = len(w_orbits)
        for key, cid in sorted(w_orbits.items(), key=lambda kv: kv[1]):
            i_w, j0, k0, r = key
            if i_w == 0:
                col_scale.append(Sp_size / w_gamma[cid])
            else:
                col_scale.append((S_size * Sp_size) / w_gamma[cid])
    else:
        w_map = {}
        nw = 0

    n_total = nx + ny + nw

    # Pre-identify strictly-zero columns so we eliminate them cleanly before building the SDP!
    # For S (x_map): zero on 0 < wt < u_zero_hi.
    # For S^perp (y_map): zero ONLY on 0 < wt < min(d, u_zero_hi) (since S^perp \ S can have weight >= d!).
    if pure and min_stab_wt is not None and min_stab_wt < d:
        raise ValueError(f"Contradictory options: pure=True requires min_stab_wt >= d={d}, got {min_stab_wt}")
    if pure and min_stab_wt is not None:
        u_zero_hi = max(d, min_stab_wt)
    elif pure:
        u_zero_hi = d
    else:
        u_zero_hi = min_stab_wt if min_stab_wt is not None else 1
    y_zero_hi = min(d, u_zero_hi)
    zero_cols = set()
    for idx in indices:
        i, j, t, p = idx
        w = i + j - t - p
        if (0 < i < u_zero_hi) or (0 < j < u_zero_hi) or (0 < w < u_zero_hi):
            zero_cols.add(x_map[idx])
        if use_dual_block:
            if (0 < i < y_zero_hi) or (0 < j < y_zero_hi) or (0 < w < y_zero_hi):
                zero_cols.add(y_map[idx])
        if use_dual_block and use_joint_2x2:
            if j < d or w < d or (0 < i < u_zero_hi):
                zero_cols.add(w_map[idx])

    active_cols = [c for c in range(n_total) if c not in zero_cols]
    col_remap = {c: new_i for new_i, c in enumerate(active_cols)}
    n_act = len(active_cols)

    # Helper to accumulate scaled coefficient of original col into active dict
    eq_rows: List[Tuple[Dict[int, float], float]] = []
    ub_rows: List[Tuple[Dict[int, float], float]] = []

    def add_eq_raw(terms: List[Tuple[int, float]], rhs: float):
        acc: Dict[int, float] = {}
        for c, coef in terms:
            if c in col_remap:
                nc = col_remap[c]
                acc[nc] = acc.get(nc, 0.0) + coef * col_scale[c]
        acc = {k_: v_ for k_, v_ in acc.items() if abs(v_) > 0.0}
        if acc or abs(rhs) > 0.0:
            eq_rows.append((acc, float(rhs)))

    def add_ub_raw(terms: List[Tuple[int, float]], rhs: float):
        acc: Dict[int, float] = {}
        for c, coef in terms:
            if c in col_remap:
                nc = col_remap[c]
                acc[nc] = acc.get(nc, 0.0) + coef * col_scale[c]
        acc = {k_: v_ for k_, v_ in acc.items() if abs(v_) > 0.0}
        if acc:
            # Normalize row by max abs coef
            m = max(abs(v_) for v_ in acc.values())
            ub_rows.append(({k_: v_ / m for k_, v_ in acc.items()}, float(rhs) / m))

    # x_{0,0}^{0,0} = 1
    add_eq_raw([(x_map[(0, 0, 0, 0)], 1.0)], 1.0)

    # 0 <= x_{i,j}^{t,p} <= x_{i,0}^{0,0}
    seen_x_ub = set()
    for idx in indices:
        i, j, t, p = idx
        xi, xi0 = x_map[idx], x_map[(i, 0, 0, 0)]
        if xi != xi0 and xi not in zero_cols and (xi, xi0) not in seen_x_ub:
            seen_x_ub.add((xi, xi0))
            add_ub_raw([(xi, 1.0), (xi0, -1.0)], 0.0)

    # A_i = gamma_{i,0} * x_{i,0}
    A_terms = [(x_map[(i, 0, 0, 0)], gammas[(i, 0, 0, 0)]) for i in range(n + 1)]
    add_eq_raw(A_terms, S_size)

    # Row sums on S
    for i in range(1, n + 1):
        if x_map[(i, 0, 0, 0)] in zero_cols:
            continue
        terms = [(x_map[(i, 0, 0, 0)], -S_size * gammas[(i, 0, 0, 0)])]
        for j in range(n + 1):
            for t in range(min(i, j) + 1):
                if i + j > t + n:
                    continue
                for p in range(t + 1):
                    terms.append((x_map[(i, j, t, p)], gammas[(i, j, t, p)]))
        add_eq_raw(terms, 0.0)

    if fixed_A is not None:
        for i in range(n + 1):
            add_eq_raw([(x_map[(i, 0, 0, 0)], gammas[(i, 0, 0, 0)])], float(fixed_A[i]))

    # MacWilliams & Shadow
    M_mw = hamming_macwilliams_matrix(n, q)
    M_sh = hamming_shadow_matrix(n, q)
    M_mw_f = np.array([[float(M_mw[j][r]) / S_size for r in range(n + 1)] for j in range(n + 1)])
    M_sh_f = np.array([[float(M_sh[j][r]) / S_size for r in range(n + 1)] for j in range(n + 1)])

    for j in range(n + 1):
        # Shadow >= 0
        add_ub_raw([(x_map[(r, 0, 0, 0)], -M_sh_f[j, r] * gammas[(r, 0, 0, 0)]) for r in range(n + 1)], 0.0)
        # B_j - A_j == 0 (j < d) or >= 0 (j >= d)
        terms = [(x_map[(r, 0, 0, 0)], M_mw_f[j, r] * gammas[(r, 0, 0, 0)]) for r in range(n + 1)]
        terms.append((x_map[(j, 0, 0, 0)], -gammas[(j, 0, 0, 0)]))
        if j < d:
            add_eq_raw(terms, 0.0)
        else:
            add_ub_raw([(c, -val) for c, val in terms], 0.0)

    if min_stab_wt is not None:
        add_ub_raw([(x_map[(min_stab_wt, 0, 0, 0)], -gammas[(min_stab_wt, 0, 0, 0)])], -float(q - 1))

    # Exact q = 3 self-orthogonality on S
    if use_q3_self_orth and q == 3:
        seen_eq1 = set()
        seen_le1 = set()
        for idx in indices:
            i, j, t, p = idx
            if t == 1 and p == 0:
                a_id, b_id = x_map[(i, j, 1, 0)], x_map[(i, j, 1, 1)]
                if (a_id, b_id) not in seen_eq1:
                    seen_eq1.add((a_id, b_id))
                    add_eq_raw([(a_id, gammas[(i, j, 1, 0)]), (b_id, -gammas[(i, j, 1, 1)])], 0.0)
            elif t >= 2 and p == t - 1:
                a_id, b_id = x_map[(i, j, t, t - 1)], x_map[(i, j, t, 1)]
                if a_id != b_id and (a_id, b_id) not in seen_le1:
                    seen_le1.add((a_id, b_id))
                    add_ub_raw([(a_id, gammas[(i, j, t, t - 1)]), (b_id, -gammas[(i, j, t, 1)])], 0.0)

    # Dual S^perp constraints
    if use_dual_block:
        add_eq_raw([(y_map[(0, 0, 0, 0)], 1.0)], 1.0)
        seen_y_ub = set()
        for idx in indices:
            i, j, t, p = idx
            yi, yi0 = y_map[idx], y_map[(i, 0, 0, 0)]
            if yi != yi0 and yi not in zero_cols and (yi, yi0) not in seen_y_ub:
                seen_y_ub.add((yi, yi0))
                add_ub_raw([(yi, 1.0), (yi0, -1.0)], 0.0)

        for j in range(n + 1):
            terms = [(y_map[(j, 0, 0, 0)], gammas[(j, 0, 0, 0)])]
            terms += [(x_map[(r, 0, 0, 0)], -M_mw_f[j, r] * gammas[(r, 0, 0, 0)]) for r in range(n + 1)]
            add_eq_raw(terms, 0.0)

        for i in range(1, n + 1):
            if y_map[(i, 0, 0, 0)] in zero_cols:
                continue
            terms = [(y_map[(i, 0, 0, 0)], -Sp_size * gammas[(i, 0, 0, 0)])]
            for j in range(n + 1):
                for t in range(min(i, j) + 1):
                    if i + j > t + n:
                        continue
                    for p in range(t + 1):
                        terms.append((y_map[(i, j, t, p)], gammas[(i, j, t, p)]))
            add_eq_raw(terms, 0.0)

        seen_xy = set()
        for idx in indices:
            i, j, t, p = idx
            w = i + j - t - p
            xi, yi = x_map[idx], y_map[idx]
            if (xi, yi) in seen_xy:
                continue
            seen_xy.add((xi, yi))
            if int(i < d) + int(j < d) + int(w < d) >= 2:
                add_eq_raw([(yi, 1.0), (xi, -1.0)], 0.0)
            else:
                add_ub_raw([(xi, 1.0), (yi, -1.0)], 0.0)

        if use_joint_2x2:
            for i in range(n + 1):
                if x_map[(i, 0, 0, 0)] in zero_cols:
                    continue
                terms = [(x_map[(i, 0, 0, 0)], -(Sp_size - S_size) * gammas[(i, 0, 0, 0)])]
                for j in range(n + 1):
                    for t in range(min(i, j) + 1):
                        if i + j > t + n:
                            continue
                        for p in range(t + 1):
                            terms.append((w_map[(i, j, t, p)], gammas[(i, j, t, p)]))
                add_eq_raw(terms, 0.0)

            for j in range(d, n + 1):
                terms = [
                    (y_map[(j, 0, 0, 0)], -S_size * gammas[(j, 0, 0, 0)]),
                    (x_map[(j, 0, 0, 0)], S_size * gammas[(j, 0, 0, 0)]),
                ]
                for i in range(n + 1):
                    for t in range(min(i, j) + 1):
                        if i + j > t + n:
                            continue
                        for p in range(t + 1):
                            terms.append((w_map[(i, j, t, p)], gammas[(i, j, t, p)]))
                add_eq_raw(terms, 0.0)

            if use_q3_self_orth and q == 3:
                seen_weq1 = set()
                seen_wle1 = set()
                for idx in indices:
                    i, j, t, p = idx
                    if t == 1 and p == 0:
                        a_id, b_id = w_map[(i, j, 1, 0)], w_map[(i, j, 1, 1)]
                        if (a_id, b_id) not in seen_weq1:
                            seen_weq1.add((a_id, b_id))
                            add_eq_raw([(a_id, gammas[(i, j, 1, 0)]), (b_id, -gammas[(i, j, 1, 1)])], 0.0)
                    elif t >= 2 and p == t - 1:
                        a_id, b_id = w_map[(i, j, t, t - 1)], w_map[(i, j, t, 1)]
                        if a_id != b_id and (a_id, b_id) not in seen_wle1:
                            seen_wle1.add((a_id, b_id))
                            add_ub_raw([(a_id, gammas[(i, j, t, t - 1)]), (b_id, -gammas[(i, j, t, 1)])], 0.0)

            for idx in indices:
                i, j, t, p = idx
                if i <= j:
                    terms = [
                        (y_map[idx], 1.0),
                        (x_map[idx], -1.0),
                        (w_map[idx], -1.0),
                        (w_map[(j, i, t, p)], -1.0),
                    ]
                    if i < d or j < d:
                        add_eq_raw(terms, 0.0)
                    else:
                        add_ub_raw([(c, -val) for c, val in terms], 0.0)

    # Convert equalities to dense, prune linearly dependent rows!
    A_eq_dense = np.zeros((len(eq_rows), n_act), dtype=np.float64)
    b_eq_dense = np.zeros(len(eq_rows), dtype=np.float64)
    for r_idx, (acc, rhs) in enumerate(eq_rows):
        for c, val in acc.items():
            A_eq_dense[r_idx, c] = val
        b_eq_dense[r_idx] = rhs

    A_eq_pruned, b_eq_pruned, eq_consistent = _prune_dependent_equalities(A_eq_dense, b_eq_dense)
    if not eq_consistent:
        return QutritSDPResult("infeasible_eq", False, None, None, None, "QR_PRUNE", None)

    rr, cc, dd, b_ub_list = [], [], [], []
    for r_idx, (acc, rhs) in enumerate(ub_rows):
        for c, val in acc.items():
            rr.append(r_idx); cc.append(c); dd.append(val)
        b_ub_list.append(rhs)
    A_ub_sp = sp.csc_matrix((dd, (rr, cc)), shape=(len(ub_rows), n_act)) if ub_rows else None
    b_ub = np.array(b_ub_list, dtype=np.float64) if ub_rows else None

    v = cp.Variable(n_act, nonneg=True)
    constraints = []
    if A_eq_pruned.shape[0] > 0:
        constraints.append(sp.csc_matrix(A_eq_pruned) @ v == b_eq_pruned)
    if A_ub_sp is not None:
        constraints.append(A_ub_sp @ v <= b_ub)

    # Sparse Terwilliger PSD blocks (also scaled so max entry of P is O(1)!)
    def add_sparse_psd(var_map: Dict[Index4, int], comp: bool = False):
        for a, kk, sz, entries in blocks:
            rr, cc, dd = [], [], []
            for r, c, ii, jj, t, p, al in entries:
                flat_idx = c * sz + r
                if comp:
                    w = ii + jj - t - p
                    c1 = var_map[(w, 0, 0, 0)]
                    c2 = var_map[(ii, jj, t, p)]
                    if c1 in col_remap:
                        rr.append(flat_idx); cc.append(col_remap[c1]); dd.append(al * col_scale[c1])
                    if c2 in col_remap:
                        rr.append(flat_idx); cc.append(col_remap[c2]); dd.append(-al * col_scale[c2])
                else:
                    c1 = var_map[(ii, jj, t, p)]
                    if c1 in col_remap:
                        rr.append(flat_idx); cc.append(col_remap[c1]); dd.append(al * col_scale[c1])
            if not dd:
                continue
            P = sp.csc_matrix((dd, (rr, cc)), shape=(sz * sz, n_act))
            max_abs = float(np.max(np.abs(P.data)))
            if max_abs > 0:
                P = P / max_abs
            M = cp.reshape(P @ v, (sz, sz), order="F")
            constraints.append(0.5 * (M + M.T) >> 0)

    if not (use_dual_block and use_joint_2x2):
        add_sparse_psd(x_map, comp=False)
    add_sparse_psd(x_map, comp=True)
    if use_dual_block:
        if not use_joint_2x2:
            add_sparse_psd(y_map, comp=False)
        add_sparse_psd(y_map, comp=True)
        if use_joint_2x2:
            for a, kk, sz, entries in blocks:
                sz2 = 2 * sz
                rr, cc, dd = [], [], []
                # Scale B11 by 1/S_size, B12 by 1/sqrt(S_size*Sp_size), B22 by 1/Sp_size
                # (exact congruence by diag(S_size^{-1/2} I, Sp_size^{-1/2} I)!)
                s1 = 1.0 / np.sqrt(S_size)
                s2 = 1.0 / np.sqrt(Sp_size)
                for r, c, ii, jj, t, p, al in entries:
                    cx = x_map[(ii, jj, t, p)]
                    cw = w_map[(ii, jj, t, p)]
                    cwt = w_map[(jj, ii, t, p)]
                    cy = y_map[(ii, jj, t, p)]
                    # B11
                    if cx in col_remap:
                        rr.append(c * sz2 + r); cc.append(col_remap[cx]); dd.append(al * s1 * s1 * col_scale[cx])
                    # B12
                    if cw in col_remap:
                        rr.append((sz + c) * sz2 + r); cc.append(col_remap[cw]); dd.append(al * s1 * s2 * col_scale[cw])
                    # B21
                    if cwt in col_remap:
                        rr.append(c * sz2 + (sz + r)); cc.append(col_remap[cwt]); dd.append(al * s1 * s2 * col_scale[cwt])
                    # B22 = y - x - w - w^T
                    f22 = (sz + c) * sz2 + (sz + r)
                    for col_o, sgn in ((cy, 1.0), (cx, -1.0), (cw, -1.0), (cwt, -1.0)):
                        if col_o in col_remap:
                            rr.append(f22); cc.append(col_remap[col_o]); dd.append(sgn * al * s2 * s2 * col_scale[col_o])
                if not dd:
                    continue
                P = sp.csc_matrix((dd, (rr, cc)), shape=(sz2 * sz2, n_act))
                max_abs = float(np.max(np.abs(P.data)))
                if max_abs > 0:
                    P = P / max_abs
                M = cp.reshape(P @ v, (sz2, sz2), order="F")
                constraints.append(0.5 * (M + M.T) >> 0)

    prob = cp.Problem(cp.Minimize(0), constraints)
    solve_kwargs = {}
    if solver == "CLARABEL":
        solve_kwargs = {"tol_gap_abs": 1e-8, "tol_gap_rel": 1e-8, "tol_feas": 1e-8}
    try:
        prob.solve(solver=getattr(cp, solver), verbose=verbose, **solve_kwargs)
        used = solver
    except cp.SolverError:
        prob.solve(solver=cp.SCS, verbose=verbose, eps=1e-6, max_iters=20000)
        used = "SCS"

    st = str(prob.status)
    if st in ("optimal", "optimal_inaccurate"):
        v_val = np.array(v.value, dtype=float)
        A_val = np.zeros(n + 1, dtype=float)
        for i in range(n + 1):
            c = x_map[(i, 0, 0, 0)]
            if c in col_remap:
                A_val[i] = v_val[col_remap[c]] * col_scale[c] * gammas[(i, 0, 0, 0)]
        B_val = M_mw_f @ A_val
        S_val = M_sh_f @ A_val
        return QutritSDPResult(st, True, A_val, B_val, S_val, used, float(prob.value))
    if st in ("infeasible", "infeasible_inaccurate"):
        return QutritSDPResult(st, False, None, None, None, used, None)
    return QutritSDPResult(st, None, None, None, None, used, None)
