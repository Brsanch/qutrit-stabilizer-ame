"""Exact Shor-Laflamme, Rains/qudit Shadow, and Lai H x R_X refined enumerators.

All transform matrices are built in exact arbitrary-precision Fraction arithmetic
(using exact cyclotomic arithmetic in Q(omega_3) for q=3) with zero floating-point
approximation.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial
from typing import Sequence

from ortools.sat.python import cp_model


# ---------------------------------------------------------------------------
# Exact polynomial expansion helpers for Hamming-level MacWilliams & Shadow
# ---------------------------------------------------------------------------


def _poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return out


def _poly_pow(base: list[Fraction], exp: int) -> list[Fraction]:
    res = [Fraction(1)]
    b = list(base)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly_mul(res, b)
        b = _poly_mul(b, b)
        e >>= 1
    return res


def hamming_macwilliams_matrix(n: int, q: int) -> list[list[Fraction]]:
    """Return unnormalized Krawtchouk matrix K[j][r] = coeff of x^{n-j} y^j in
    (x + (q^2 - 1) y)^{n - r} (x - y)^r.

    Then B_j = (q^k / q^n) * sum_r K[j][r] * A_r.
    """
    p_id = [Fraction(1), Fraction(q * q - 1)]
    p_nz = [Fraction(1), Fraction(-1)]
    pows_id = [_poly_pow(p_id, e) for e in range(n + 1)]
    pows_nz = [_poly_pow(p_nz, e) for e in range(n + 1)]
    K = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for r in range(n + 1):
        poly = _poly_mul(pows_id[n - r], pows_nz[r])
        for j in range(n + 1):
            K[j][r] = poly[j]
    return K


def hamming_shadow_matrix(n: int, q: int) -> list[list[Fraction]]:
    """Return unnormalized qudit shadow matrix S_mat[j][r] = coeff of x^{n-j} y^j in
    (x + (q^2 - 1) y)^{n - r} ((y - x) / (q - 1))^r   (Lai 2610.37894 Eq. 47).

    Then S_j = (q^k / q^n) * sum_r S_mat[j][r] * A_r >= 0.
    """
    p_id = [Fraction(1), Fraction(q * q - 1)]
    p_sh = [Fraction(-1, q - 1), Fraction(1, q - 1)]
    pows_id = [_poly_pow(p_id, e) for e in range(n + 1)]
    pows_sh = [_poly_pow(p_sh, e) for e in range(n + 1)]
    S = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for r in range(n + 1):
        poly = _poly_mul(pows_id[n - r], pows_sh[r])
        for j in range(n + 1):
            S[j][r] = poly[j]
    return S


def mds_weight_enumerators(n: int, k: int, d: int, q: int) -> tuple[list[int], list[int]]:
    """Exact unique (A, B) for a quantum MDS code [[n, k, d]]_q (k = n - 2d + 2)."""
    if k != n - 2 * d + 2:
        raise ValueError(f"[[{n},{k},{d}]]_{q} is not MDS (expected k={n - 2 * d + 2})")
    q2 = q * q
    A = [0] * (n + 1)
    B = [0] * (n + 1)
    A[0] = 1
    B[0] = 1
    d_perp = n - d + 2
    for j in range(d_perp, n + 1):
        s = 0
        for ell in range(j - d_perp + 1):
            s += ((-1) ** ell) * comb(j - 1, ell) * (q2 ** (j - d_perp - ell))
        A[j] = comb(n, j) * (q2 - 1) * s
    for j in range(d, n + 1):
        s = 0
        for ell in range(j - d + 1):
            s += ((-1) ** ell) * comb(j - 1, ell) * (q2 ** (j - d - ell))
        B[j] = comb(n, j) * (q2 - 1) * s
    return A, B


# ---------------------------------------------------------------------------
# Integer SLR / SLR3 Enumerator Enumeration via OR-Tools CP-SAT
# ---------------------------------------------------------------------------


def enumerate_slr_integer_candidates(
    n: int,
    k: int,
    d: int,
    q: int,
    *,
    pure_only: bool = False,
    forbid_weights: Sequence[int] = (),
    divisibility: int | None = None,
    max_solutions: int = 10_000,
    case_q2: int | None = None,
) -> list[tuple[tuple[int, ...], tuple[int, ...], tuple[Fraction, ...]]]:
    """Enumerate all integer (A, B, S) satisfying Shor-Laflamme + Shadow (+ SLR3 for q=2).

    For prime q, every stabilizer code is F_q-linear, so (q - 1) divides A_j and B_j
    for all j >= 1 (default divisibility = q - 1 if q is prime, else 1).
    """
    if divisibility is None:
        divisibility = q - 1 if q in (2, 3, 5, 7, 11, 13) else 1

    K_mat = hamming_macwilliams_matrix(n, q)
    S_mat = hamming_shadow_matrix(n, q)

    scale = q ** (n - k)  # B_j * scale == sum_r K[j][r] * A_r
    q_n_minus_k = q ** (n - k)
    q_n_plus_k = q ** (n + k)

    # Clear denominators on S_mat rows
    S_int_rows: list[list[int]] = []
    for j in range(n + 1):
        den = 1
        for f in S_mat[j]:
            # lcm
            from math import gcd

            den = den * f.denominator // gcd(den, f.denominator)
        S_int_rows.append([int(f * den) for f in S_mat[j]])

    model = cp_model.CpModel()
    A_vars: list[cp_model.IntVar] = []
    B_vars: list[cp_model.IntVar] = []

    for j in range(n + 1):
        ub_a = min(q_n_minus_k, comb(n, j) * ((q * q - 1) ** j))
        ub_b = min(q_n_plus_k, comb(n, j) * ((q * q - 1) ** j))
        if j == 0:
            A_vars.append(model.NewConstant(1))
            B_vars.append(model.NewConstant(1))
        else:
            if (pure_only and j < d) or (j in forbid_weights):
                A_vars.append(model.NewConstant(0))
            else:
                if divisibility > 1:
                    q_var = model.NewIntVar(0, ub_a // divisibility, f"a_{j}")
                    A_vars.append(q_var * divisibility)
                else:
                    A_vars.append(model.NewIntVar(0, ub_a, f"a_{j}"))
            if j < d:
                B_vars.append(A_vars[j])
            else:
                if divisibility > 1:
                    qb_var = model.NewIntVar(0, ub_b // divisibility, f"b_{j}")
                    B_vars.append(qb_var * divisibility)
                else:
                    B_vars.append(model.NewIntVar(0, ub_b, f"b_{j}"))

    # Total sums
    model.Add(sum(A_vars) == q_n_minus_k)
    model.Add(sum(B_vars) == q_n_plus_k)

    # 0 <= A_j <= B_j and MacWilliams
    for j in range(n + 1):
        if j >= d:
            model.Add(B_vars[j] >= A_vars[j])
        k_ints = [int(K_mat[j][r]) for r in range(n + 1)]
        model.Add(scale * B_vars[j] == sum(k_ints[r] * A_vars[r] for r in range(n + 1)))
        # Shadow nonnegativity
        model.Add(sum(S_int_rows[j][r] * A_vars[r] for r in range(n + 1)) >= 0)

    # For q = 2, optional three-type counting (Lai Lemma 19)
    if q == 2 and case_q2 is not None:
        even_A = sum(A_vars[j] for j in range(0, n + 1, 2))
        even_B = sum(B_vars[j] for j in range(0, n + 1, 2))
        if case_q2 == 1:
            model.Add(even_A == 2 ** (n - k - 1))
            model.Add(even_B == 2 ** (n + k - 1))
        elif case_q2 == 2:
            model.Add(even_A == 2 ** (n - k))
            model.Add(even_B == (2 ** (n - k - 1)) * (4 ** k + 2 ** k))
        elif case_q2 == 3:
            model.Add(even_A == 2 ** (n - k))
            model.Add(even_B == (2 ** (n - k - 1)) * (4 ** k - 2 ** k))
        else:
            raise ValueError(f"Unknown q=2 case: {case_q2}")

    # Collect all integer solutions
    raw_a_vars = [v for v in model.Proto().variables]
    solutions: list[tuple[tuple[int, ...], tuple[int, ...], tuple[Fraction, ...]]] = []

    class Collector(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self) -> None:
            A_sol = tuple(int(self.Value(v)) for v in A_vars)
            B_sol = tuple(int(self.Value(v)) for v in B_vars)
            S_sol = tuple(
                sum(S_mat[j][r] * A_sol[r] for r in range(n + 1)) / Fraction(scale)
                for j in range(n + 1)
            )
            solutions.append((A_sol, B_sol, S_sol))
            if len(solutions) >= max_solutions:
                self.StopSearch()

    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_search_workers = 1  # required for enumerate_all_solutions
    solver.Solve(model, Collector())
    return solutions


# ---------------------------------------------------------------------------
# Exact Q(omega_3) Arithmetic for q = 3 Refined H x R_X Transform
# ---------------------------------------------------------------------------


class Cyc3:
    """Exact element a + b*omega of Q(omega_3) where omega^2 + omega + 1 = 0."""

    __slots__ = ("a", "b")

    def __init__(self, a: int | Fraction, b: int | Fraction = 0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, other: Cyc3) -> Cyc3:
        return Cyc3(self.a + other.a, self.b + other.b)

    def __sub__(self, other: Cyc3) -> Cyc3:
        return Cyc3(self.a - other.a, self.b - other.b)

    def __mul__(self, other: Cyc3) -> Cyc3:
        # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w
        ac = self.a * other.a
        bd = self.b * other.b
        ad_bc = self.a * other.b + self.b * other.a
        return Cyc3(ac - bd, ad_bc - bd)

    def scale(self, c: Fraction | int) -> Cyc3:
        fc = c if isinstance(c, Fraction) else Fraction(c)
        return Cyc3(self.a * fc, self.b * fc)

    def conj(self) -> Cyc3:
        # conj(a + b w) = a + b(-1 - w) = (a - b) - b w
        return Cyc3(self.a - self.b, -self.b)

    def real_part(self) -> Fraction:
        # Re(a + b w) = a - b/2
        return self.a - self.b / 2

    def imag_coeff(self) -> Fraction:
        # Im(a + b w) = b * sqrt(3)/2 -> zero iff b == 0
        return self.b

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0


C3_ZERO = Cyc3(0, 0)
C3_ONE = Cyc3(1, 0)
C3_W = Cyc3(0, 1)
C3_W2 = Cyc3(-1, -1)


def _cyc3_poly5_mul(
    p: dict[tuple[int, int, int, int, int], Cyc3],
    q: dict[tuple[int, int, int, int, int], Cyc3],
) -> dict[tuple[int, int, int, int, int], Cyc3]:
    out: dict[tuple[int, int, int, int, int], Cyc3] = {}
    for k1, v1 in p.items():
        if v1.is_zero():
            continue
        for k2, v2 in q.items():
            if v2.is_zero():
                continue
            key = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3], k1[4] + k2[4])
            prod = v1 * v2
            if key in out:
                out[key] = out[key] + prod
            else:
                out[key] = prod
    return {k: v for k, v in out.items() if not v.is_zero()}


def _cyc3_poly5_pow(
    base: dict[tuple[int, int, int, int, int], Cyc3],
    exp: int,
) -> dict[tuple[int, int, int, int, int], Cyc3]:
    res: dict[tuple[int, int, int, int, int], Cyc3] = {(0, 0, 0, 0, 0): C3_ONE}
    b = dict(base)
    e = exp
    while e > 0:
        if e & 1:
            res = _cyc3_poly5_mul(res, b)
        e >>= 1
        if e > 0:
            b = _cyc3_poly5_mul(b, b)
    return res


# ---------------------------------------------------------------------------
# Exact H x R_X Split Enumerator LP Builder for q = 3 and q = 2
# ---------------------------------------------------------------------------


def _rx_q3_compositions(u: int) -> list[tuple[int, int, int, int, int]]:
    """All 5-tuples (j0, j1, j2, l1, l2) with sum == u."""
    out = []
    for j0 in range(u + 1):
        for j1 in range(u - j0 + 1):
            for j2 in range(u - j0 - j1 + 1):
                for l1 in range(u - j0 - j1 - j2 + 1):
                    l2 = u - j0 - j1 - j2 - l1
                    out.append((j0, j1, j2, l1, l2))
    return out


def _rx_q3_conj(c: tuple[int, int, int, int, int]) -> tuple[int, int, int, int, int]:
    j0, j1, j2, l1, l2 = c
    return (j0, j2, j1, l2, l1)


def _rx_q3_g_orbit(c: tuple[int, int, int, int, int]) -> tuple[tuple[int, int, int, int, int], ...]:
    """Orbit of (j0, j1, j2, l1, l2) under <g> (cyclic shifts of j0,j1,j2) and scalar *2 (conj)."""
    j0, j1, j2, l1, l2 = c
    pts = {
        (j0, j1, j2, l1, l2),
        (j2, j0, j1, l1, l2),
        (j1, j2, j0, l1, l2),
        (j0, j2, j1, l2, l1),
        (j1, j0, j2, l2, l1),
        (j2, j1, j0, l2, l1),
    }
    return tuple(sorted(pts))


def _rx_q3_cell_size(c: tuple[int, int, int, int, int], u: int) -> int:
    j0, j1, j2, l1, l2 = c
    multinom = factorial(u) // (
        factorial(j0) * factorial(j1) * factorial(j2) * factorial(l1) * factorial(l2)
    )
    return multinom * (3 ** (l1 + l2))


@dataclass
class Q3HRxSystem:
    """Cached exact rational H x R_X MacWilliams and Shadow transform matrices for (n, u, q=3)."""

    n: int
    u: int
    t: int
    # All 5-tuples on U grouped into (A-variable) orbits (commuting only) and (all) shadow/dual orbits
    comm_orbits: list[tuple[tuple[int, int, int, int, int], ...]]
    all_orbits: list[tuple[tuple[int, int, int, int, int], ...]]
    # Matrices on U: M_mw[out_orb][in_orb] and M_sh[out_orb][in_orb] (exact Fractions!)
    # Semantics: for output orbit O_out (taking ANY single representative c_out in O_out),
    #   B_{c_out} = 3^{k-n} * sum_{in_orb} M_mw[out_orb][in_orb] * A_{c_in}
    # where A_{c_in} is the EQUAL value shared by all c_in in in_orb!
    U_mw: list[list[Fraction]]
    U_sh: list[list[Fraction]]
    H_mw: list[list[Fraction]]
    H_sh: list[list[Fraction]]


_Q3_HRX_CACHE: dict[tuple[int, int], Q3HRxSystem] = {}


def build_q3_hrx_system(n: int, u: int) -> Q3HRxSystem:
    """Build (and cache) exact rational H x R_X transform matrices for q=3, reference weight u."""
    key = (n, u)
    if key in _Q3_HRX_CACHE:
        return _Q3_HRX_CACHE[key]

    t = n - u
    H_mw = hamming_macwilliams_matrix(t, 3)
    H_sh = hamming_shadow_matrix(t, 3)

    # Single-qutrit transformed linear forms in (y0, y1, y2, y1p, y2p):
    # Basis keys: 0=(1,0,0,0,0), 1=(0,1,0,0,0), 2=(0,0,1,0,0), 3=(0,0,0,1,0), 4=(0,0,0,0,1)
    k0 = (1, 0, 0, 0, 0)
    k1 = (0, 1, 0, 0, 0)
    k2 = (0, 0, 1, 0, 0)
    k3 = (0, 0, 0, 1, 0)
    k4 = (0, 0, 0, 0, 1)

    # F_3 action on R_X functional:
    #   v = 0:    y0 + y1 + y2 + 3 y1p + 3 y2p
    #   v = (1,0): y0 + y1 + y2 + 3 w y1p + 3 w^2 y2p
    #   v = (2,0): y0 + y1 + y2 + 3 w^2 y1p + 3 w y2p
    #   v in C_1: y0 + w^2 y1 + w y2
    #   v in C_2: y0 + w y1 + w^2 y2
    f_0 = {k0: C3_ONE, k1: C3_ONE, k2: C3_ONE, k3: Cyc3(3), k4: Cyc3(3)}
    f_1 = {k0: C3_ONE, k1: C3_ONE, k2: C3_ONE, k3: Cyc3(0, 3), k4: Cyc3(-3, -3)}
    f_2 = {k0: C3_ONE, k1: C3_ONE, k2: C3_ONE, k3: Cyc3(-3, -3), k4: Cyc3(0, 3)}
    f_l1 = {k0: C3_ONE, k1: C3_W2, k2: C3_W}
    f_l2 = {k0: C3_ONE, k1: C3_W, k2: C3_W2}

    # Precompute powers up to u
    p_f0 = [_cyc3_poly5_pow(f_0, e) for e in range(u + 1)]
    p_f1 = [_cyc3_poly5_pow(f_1, e) for e in range(u + 1)]
    p_f2 = [_cyc3_poly5_pow(f_2, e) for e in range(u + 1)]
    p_fl1 = [_cyc3_poly5_pow(f_l1, e) for e in range(u + 1)]
    p_fl2 = [_cyc3_poly5_pow(f_l2, e) for e in range(u + 1)]

    comps = _rx_q3_compositions(u)
    orb_set_all: dict[tuple[tuple[int, int, int, int, int], ...], int] = {}
    all_orbits: list[tuple[tuple[int, int, int, int, int], ...]] = []
    for c in comps:
        orb = _rx_q3_g_orbit(c)
        if orb not in orb_set_all:
            orb_set_all[orb] = len(all_orbits)
            all_orbits.append(orb)

    # Commuting orbits: l1 == l2 (mod 3)
    comm_orbits = [orb for orb in all_orbits if (orb[0][3] - orb[0][4]) % 3 == 0]

    n_in = len(comm_orbits)
    n_out = len(all_orbits)
    U_mw = [[Fraction(0)] * n_in for _ in range(n_out)]
    U_sh = [[Fraction(0)] * n_in for _ in range(n_out)]

    # For each commuting input orbit, sum the transformed polynomial over all c in the orbit.
    # Because the orbit is closed under conjugation, the summed polynomial has purely rational
    # coefficients (b == 0 for every Cyc3 coefficient)!
    for in_idx, in_orb in enumerate(comm_orbits):
        poly_sum_mw: dict[tuple[int, int, int, int, int], Cyc3] = {}
        poly_sum_sh: dict[tuple[int, int, int, int, int], Cyc3] = {}
        for j0, j1, j2, l1, l2 in in_orb:
            p = _cyc3_poly5_mul(p_f0[j0], p_f1[j1])
            p = _cyc3_poly5_mul(p, p_f2[j2])
            p = _cyc3_poly5_mul(p, p_fl1[l1])
            p = _cyc3_poly5_mul(p, p_fl2[l2])
            sh_factor = Fraction(-1, 2) ** (u - j0)
            for mon, val in p.items():
                if mon in poly_sum_mw:
                    poly_sum_mw[mon] = poly_sum_mw[mon] + val
                else:
                    poly_sum_mw[mon] = val
                sval = val.scale(sh_factor)
                if mon in poly_sum_sh:
                    poly_sum_sh[mon] = poly_sum_sh[mon] + sval
                else:
                    poly_sum_sh[mon] = sval

        for out_idx, out_orb in enumerate(all_orbits):
            rep = out_orb[0]
            vmw = poly_sum_mw.get(rep, C3_ZERO)
            vsh = poly_sum_sh.get(rep, C3_ZERO)
            assert vmw.imag_coeff() == 0, f"Non-real MW coeff {vmw} at {rep} from {in_orb}"
            assert vsh.imag_coeff() == 0, f"Non-real SH coeff {vsh} at {rep} from {in_orb}"
            U_mw[out_idx][in_idx] = vmw.a
            U_sh[out_idx][in_idx] = vsh.a

    sys = Q3HRxSystem(
        n=n,
        u=u,
        t=t,
        comm_orbits=comm_orbits,
        all_orbits=all_orbits,
        U_mw=U_mw,
        U_sh=U_sh,
        H_mw=H_mw,
        H_sh=H_sh,
    )
    _Q3_HRX_CACHE[key] = sys
    return sys


def build_q3_hrx_lp(
    n: int,
    k: int,
    d: int,
    u: int,
    A_target: Sequence[int],
    B_target: Sequence[int] | None = None,
    *,
    mds_partition_pin: bool = False,
) -> tuple[list[list[Fraction]], list[Fraction], list[list[Fraction]], list[Fraction], int]:
    """Build exact Fraction LP (A_eq x == b_eq, A_ub x <= b_ub, x >= 0) for q=3 H x R_X.

    Variables x correspond to A_{i, orb} >= 0 for 0 <= i <= t and orb in comm_orbits,
    where A_{i, orb} is the value of A_{i, c} for EACH c in orb (so total contribution
    of the orbit to Hamming weight w is |orb| * A_{i, orb}).
    """
    sys = build_q3_hrx_system(n, u)
    t = sys.t
    n_comm = len(sys.comm_orbits)
    n_all = len(sys.all_orbits)
    n_vars = (t + 1) * n_comm
    scale = Fraction(3 ** (k - n))

    def var_idx(i: int, o_idx: int) -> int:
        return i * n_comm + o_idx

    # Map commuting orbit -> index in all_orbits
    orb_to_all = {orb: idx for idx, orb in enumerate(sys.all_orbits)}
    comm_to_all = [orb_to_all[orb] for orb in sys.comm_orbits]

    A_eq: list[list[Fraction]] = []
    b_eq: list[Fraction] = []
    A_ub: list[list[Fraction]] = []
    b_ub: list[Fraction] = []

    # Helper to compute exact row vector for B_{i_out, out_idx} in terms of A_vars
    def b_row(i_out: int, out_idx: int) -> list[Fraction]:
        row = [Fraction(0)] * n_vars
        for i_in in range(t + 1):
            hc = sys.H_mw[i_out][i_in]
            if hc == 0:
                continue
            hc_sc = hc * scale
            base = i_in * n_comm
            for c_in in range(n_comm):
                uc = sys.U_mw[out_idx][c_in]
                if uc != 0:
                    row[base + c_in] = hc_sc * uc
        return row

    def sh_row(i_out: int, out_idx: int) -> list[Fraction]:
        row = [Fraction(0)] * n_vars
        for i_in in range(t + 1):
            hc = sys.H_sh[i_out][i_in]
            if hc == 0:
                continue
            hc_sc = hc * scale
            base = i_in * n_comm
            for c_in in range(n_comm):
                uc = sys.U_sh[out_idx][c_in]
                if uc != 0:
                    row[base + c_in] = hc_sc * uc
        return row

    # 1. Origin orbit: (u,0,0,0,0), (0,u,0,0,0), (0,0,u,0,0) has A_{0, orb} == 1
    origin_orb = _rx_q3_g_orbit((u, 0, 0, 0, 0))
    for c_idx, orb in enumerate(sys.comm_orbits):
        if orb == origin_orb:
            row = [Fraction(0)] * n_vars
            row[var_idx(0, c_idx)] = Fraction(1)
            A_eq.append(row)
            b_eq.append(Fraction(1))
            break

    # 2. Hamming projection constraints: sum_{i + wt(c) = w} A_{i, c} == A_target[w]
    for w in range(n + 1):
        row = [Fraction(0)] * n_vars
        for i in range(t + 1):
            for c_idx, orb in enumerate(sys.comm_orbits):
                for c in orb:
                    if i + (u - c[0]) == w:
                        row[var_idx(i, c_idx)] += Fraction(1)
        if any(v != 0 for v in row):
            A_eq.append(row)
            b_eq.append(Fraction(A_target[w]))

    # 2b. Optional MDS exact partition weight pin (Lai Eq. 50)
    if mds_partition_pin:
        for i in range(t + 1):
            for j in range(u + 1):
                w = i + j
                target_ij = Fraction(comb(t, i) * comb(u, j), comb(n, w)) * Fraction(A_target[w])
                row = [Fraction(0)] * n_vars
                for c_idx, orb in enumerate(sys.comm_orbits):
                    for c in orb:
                        if u - c[0] == j:
                            row[var_idx(i, c_idx)] += Fraction(1)
                if any(v != 0 for v in row):
                    A_eq.append(row)
                    b_eq.append(target_ij)

    # 3. Phase-space upper bounds on A_{i, c}: A_{i, c} <= cell_size(i, c)
    #    (For each orbit, take the minimum cell size over c in orb.)
    for i in range(t + 1):
        t_size = comb(t, i) * (8 ** i)
        for c_idx, orb in enumerate(sys.comm_orbits):
            min_u_size = min(_rx_q3_cell_size(c, u) for c in orb)
            row = [Fraction(0)] * n_vars
            row[var_idx(i, c_idx)] = Fraction(1)
            A_ub.append(row)
            b_ub.append(Fraction(t_size * min_u_size))

    # 4. MacWilliams constraints on ALL output orbits:
    #    - Non-commuting (l1 != l2 mod 3): B_{i, orb} == 0  (since g in S, all v in S^perp commute!)
    #    - Commuting: B_{i, orb} >= A_{i, orb}, with equality whenever ANY c in orb has i + (u - c[0]) < d!
    #      Wait: careful! In a commuting orbit, different c in orb have different j0 = c[0] (weights differ!).
    #      The exact B value for a SPECIFIC representative c in orb is computed directly if needed,
    #      HOWEVER since S^perp is ALSO invariant under <g> and scalar *2, B_{i, c} is CONSTANT across c in orb!
    #      So if ANY c in orb has weight i + (u - c[0]) < d, then for that c we have B_{i, c} == A_{i, c},
    #      and since both A and B are constant on the orbit, B_{i, orb} == A_{i, orb}!!
    all_to_comm = {orb_to_all[orb]: c_idx for c_idx, orb in enumerate(sys.comm_orbits)}

    for i_out in range(t + 1):
        for out_idx, orb in enumerate(sys.all_orbits):
            br = b_row(i_out, out_idx)
            if out_idx not in all_to_comm:
                # Non-commuting with g -> B == 0!
                A_eq.append(br)
                b_eq.append(Fraction(0))
            else:
                c_idx = all_to_comm[out_idx]
                min_wt = min(i_out + (u - c[0]) for c in orb)
                # B_{i, orb} - A_{i, orb}
                diff = list(br)
                diff[var_idx(i_out, c_idx)] -= Fraction(1)
                if min_wt < d:
                    A_eq.append(diff)
                    b_eq.append(Fraction(0))
                else:
                    # B >= A  <=>  A - B <= 0
                    A_ub.append([-v for v in diff])
                    b_ub.append(Fraction(0))

    # 5. Shadow nonnegativity on ALL output orbits: S_{i, orb} >= 0 <=> -S <= 0
    for i_out in range(t + 1):
        for out_idx in range(n_all):
            sr = sh_row(i_out, out_idx)
            A_ub.append([-v for v in sr])
            b_ub.append(Fraction(0))

    return A_eq, b_eq, A_ub, b_ub, n_vars


# ---------------------------------------------------------------------------
# Exact H x R_X Split Enumerator LP Builder for q = 2
# ---------------------------------------------------------------------------


def _rx_q2_compositions(u: int) -> list[tuple[int, int, int]]:
    """All 3-tuples (j0, j1, l) with sum == u (counts of I, X, {Y,Z} on U)."""
    out = []
    for j0 in range(u + 1):
        for j1 in range(u - j0 + 1):
            out.append((j0, j1, u - j0 - j1))
    return out


def _rx_q2_g_orbit(c: tuple[int, int, int]) -> tuple[tuple[int, int, int], ...]:
    """Orbit of (j0, j1, l) under multiplication by g = X^u: swaps j0 <-> j1."""
    j0, j1, l = c
    return tuple(sorted({(j0, j1, l), (j1, j0, l)}))


def _poly3_mul(
    p: dict[tuple[int, int, int], Fraction],
    q: dict[tuple[int, int, int], Fraction],
) -> dict[tuple[int, int, int], Fraction]:
    out: dict[tuple[int, int, int], Fraction] = {}
    for k1, v1 in p.items():
        if v1 == 0:
            continue
        for k2, v2 in q.items():
            if v2 == 0:
                continue
            key = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2])
            out[key] = out.get(key, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def _poly3_pow(
    base: dict[tuple[int, int, int], Fraction],
    exp: int,
) -> dict[tuple[int, int, int], Fraction]:
    res: dict[tuple[int, int, int], Fraction] = {(0, 0, 0): Fraction(1)}
    b = dict(base)
    e = exp
    while e > 0:
        if e & 1:
            res = _poly3_mul(res, b)
        e >>= 1
        if e > 0:
            b = _poly3_mul(b, b)
    return res


@dataclass
class Q2HRxSystem:
    n: int
    u: int
    t: int
    comm_orbits: list[tuple[tuple[int, int, int], ...]]
    all_orbits: list[tuple[tuple[int, int, int], ...]]
    U_mw: list[list[Fraction]]
    U_sh: list[list[Fraction]]
    H_mw: list[list[Fraction]]
    H_sh: list[list[Fraction]]


_Q2_HRX_CACHE: dict[tuple[int, int], Q2HRxSystem] = {}


def build_q2_hrx_system(n: int, u: int) -> Q2HRxSystem:
    key = (n, u)
    if key in _Q2_HRX_CACHE:
        return _Q2_HRX_CACHE[key]
    t = n - u
    H_mw = hamming_macwilliams_matrix(t, 2)
    H_sh = hamming_shadow_matrix(t, 2)

    k0, k1, kl = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    # MW: I -> y0+y1+2yl, X -> y0+y1-2yl, {Y,Z} -> y0-y1
    f_0 = {k0: Fraction(1), k1: Fraction(1), kl: Fraction(2)}
    f_1 = {k0: Fraction(1), k1: Fraction(1), kl: Fraction(-2)}
    f_l = {k0: Fraction(1), k1: Fraction(-1)}

    p0 = [_poly3_pow(f_0, e) for e in range(u + 1)]
    p1 = [_poly3_pow(f_1, e) for e in range(u + 1)]
    pl = [_poly3_pow(f_l, e) for e in range(u + 1)]

    comps = _rx_q2_compositions(u)
    orb_map: dict[tuple[tuple[int, int, int], ...], int] = {}
    all_orbits: list[tuple[tuple[int, int, int], ...]] = []
    for c in comps:
        orb = _rx_q2_g_orbit(c)
        if orb not in orb_map:
            orb_map[orb] = len(all_orbits)
            all_orbits.append(orb)
    comm_orbits = [orb for orb in all_orbits if orb[0][2] % 2 == 0]

    n_in = len(comm_orbits)
    n_out = len(all_orbits)
    U_mw = [[Fraction(0)] * n_in for _ in range(n_out)]
    U_sh = [[Fraction(0)] * n_in for _ in range(n_out)]

    for in_idx, in_orb in enumerate(comm_orbits):
        poly_mw: dict[tuple[int, int, int], Fraction] = {}
        poly_sh: dict[tuple[int, int, int], Fraction] = {}
        for j0, j1, l in in_orb:
            p = _poly3_mul(_poly3_mul(p0[j0], p1[j1]), pl[l])
            s_sign = Fraction(-1) ** (j1 + l)
            for mon, val in p.items():
                poly_mw[mon] = poly_mw.get(mon, Fraction(0)) + val
                poly_sh[mon] = poly_sh.get(mon, Fraction(0)) + val * s_sign
        for out_idx, out_orb in enumerate(all_orbits):
            rep = out_orb[0]
            U_mw[out_idx][in_idx] = poly_mw.get(rep, Fraction(0))
            U_sh[out_idx][in_idx] = poly_sh.get(rep, Fraction(0))

    sys = Q2HRxSystem(n, u, t, comm_orbits, all_orbits, U_mw, U_sh, H_mw, H_sh)
    _Q2_HRX_CACHE[key] = sys
    return sys


def build_q2_hrx_lp(
    n: int,
    k: int,
    d: int,
    u: int,
    A_target: Sequence[int],
) -> tuple[list[list[Fraction]], list[Fraction], list[list[Fraction]], list[Fraction], int]:
    """Build exact Fraction LP for q=2 H x R_X with reference stabilizer of weight u."""
    sys = build_q2_hrx_system(n, u)
    t = sys.t
    n_comm = len(sys.comm_orbits)
    n_all = len(sys.all_orbits)
    n_vars = (t + 1) * n_comm
    scale = Fraction(2 ** (k - n))

    def var_idx(i: int, c_idx: int) -> int:
        return i * n_comm + c_idx

    orb_to_all = {orb: idx for idx, orb in enumerate(sys.all_orbits)}
    all_to_comm = {orb_to_all[orb]: c_idx for c_idx, orb in enumerate(sys.comm_orbits)}

    A_eq: list[list[Fraction]] = []
    b_eq: list[Fraction] = []
    A_ub: list[list[Fraction]] = []
    b_ub: list[Fraction] = []

    def b_row(i_out: int, out_idx: int) -> list[Fraction]:
        row = [Fraction(0)] * n_vars
        for i_in in range(t + 1):
            hc = sys.H_mw[i_out][i_in]
            if hc == 0:
                continue
            hc_sc = hc * scale
            base = i_in * n_comm
            for c_in in range(n_comm):
                uc = sys.U_mw[out_idx][c_in]
                if uc != 0:
                    row[base + c_in] = hc_sc * uc
        return row

    def sh_row(i_out: int, out_idx: int) -> list[Fraction]:
        row = [Fraction(0)] * n_vars
        for i_in in range(t + 1):
            hc = sys.H_sh[i_out][i_in]
            if hc == 0:
                continue
            hc_sc = hc * scale
            base = i_in * n_comm
            for c_in in range(n_comm):
                uc = sys.U_sh[out_idx][c_in]
                if uc != 0:
                    row[base + c_in] = hc_sc * uc
        return row

    origin_orb = _rx_q2_g_orbit((u, 0, 0))
    for c_idx, orb in enumerate(sys.comm_orbits):
        if orb == origin_orb:
            row = [Fraction(0)] * n_vars
            row[var_idx(0, c_idx)] = Fraction(1)
            A_eq.append(row)
            b_eq.append(Fraction(1))
            break

    # Hamming projection
    for w in range(n + 1):
        row = [Fraction(0)] * n_vars
        for i in range(t + 1):
            for c_idx, orb in enumerate(sys.comm_orbits):
                for j0, j1, l in orb:
                    if i + j1 + l == w:
                        row[var_idx(i, c_idx)] += Fraction(1)
        if any(v != 0 for v in row):
            A_eq.append(row)
            b_eq.append(Fraction(A_target[w]))

    # Phase-space upper bounds
    for i in range(t + 1):
        t_size = comb(t, i) * (3 ** i)
        for c_idx, orb in enumerate(sys.comm_orbits):
            min_u = min(
                (factorial(u) // (factorial(j0) * factorial(j1) * factorial(l))) * (2 ** l)
                for j0, j1, l in orb
            )
            row = [Fraction(0)] * n_vars
            row[var_idx(i, c_idx)] = Fraction(1)
            A_ub.append(row)
            b_ub.append(Fraction(t_size * min_u))

    # MacWilliams
    for i_out in range(t + 1):
        for out_idx, orb in enumerate(sys.all_orbits):
            br = b_row(i_out, out_idx)
            if out_idx not in all_to_comm:
                A_eq.append(br)
                b_eq.append(Fraction(0))
            else:
                c_idx = all_to_comm[out_idx]
                min_wt = min(i_out + j1 + l for j0, j1, l in orb)
                diff = list(br)
                diff[var_idx(i_out, c_idx)] -= Fraction(1)
                if min_wt < d:
                    A_eq.append(diff)
                    b_eq.append(Fraction(0))
                else:
                    A_ub.append([-v for v in diff])
                    b_ub.append(Fraction(0))

    # Shadow >= 0
    for i_out in range(t + 1):
        for out_idx in range(n_all):
            sr = sh_row(i_out, out_idx)
            A_ub.append([-v for v in sr])
            b_ub.append(Fraction(0))

    return A_eq, b_eq, A_ub, b_ub, n_vars
