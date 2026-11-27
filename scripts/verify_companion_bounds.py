"""Reproduce Table 4: exact rational RREF + Rains & HESG generalized shadow intervals
and nonbinary H(n, 9) Terwilliger algebra SDP feasibility across 11 <= n <= 17.

Run:
  PYTHONPATH=src python3 scripts/verify_companion_bounds.py
"""
from __future__ import annotations

from fractions import Fraction
from math import comb
import time

from qecc_bounds.enumerators import hamming_macwilliams_matrix, hamming_shadow_matrix
from qecc_bounds.terwilliger_q3 import solve_qutrit_terwilliger_sdp


def hesg_shadow_matrix(n: int, q: int = 3) -> list[list[Fraction]]:
    """Exact Huber-Eltschka-Siewert-Guhne (2018) generalized shadow matrix S_m^H."""
    M = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for m in range(n + 1):
        for r in range(n + 1):
            k_mr = sum(((-1) ** s) * comb(r, s) * comb(n - r, m - s) for s in range(m + 1))
            if k_mr == 0:
                continue
            qr = Fraction(1, q ** r)
            for j in range(r + 1):
                M[m][j] += Fraction(k_mr * comb(n - j, r - j)) * qr
    return M


def exact_k0_1d_line(n: int, d: int, q: int = 3):
    """Exact rational RREF for self-dual [[n, 0, d]]_q weight enumerator A(A_d) = base + A_d * slope."""
    K = hamming_macwilliams_matrix(n, q)
    S_rains = hamming_shadow_matrix(n, q)
    S_hesg = hesg_shadow_matrix(n, q)
    scale = Fraction(q ** n)

    rows, rhs = [], []
    r0 = [Fraction(0)] * (n + 1)
    r0[0] = Fraction(1)
    rows.append(r0)
    rhs.append(Fraction(1))
    for j in range(1, d):
        rj = [Fraction(0)] * (n + 1)
        rj[j] = Fraction(1)
        rows.append(rj)
        rhs.append(Fraction(0))
    rows.append([Fraction(1)] * (n + 1))
    rhs.append(scale)
    for j in range(n + 1):
        rj = [K[j][r] / scale for r in range(n + 1)]
        rj[j] -= Fraction(1)
        rows.append(rj)
        rhs.append(Fraction(0))

    m, nc = len(rows), n + 1
    M = [list(rows[i]) + [rhs[i]] for i in range(m)]
    pivs = []
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1) / M[r][c]
        M[r] = [v * inv for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(nc + 1)]
        pivs.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivs}
    free = [c for c in range(nc) if c not in piv_cols]
    x0 = [Fraction(0)] * nc
    for pr, pc in pivs:
        x0[pc] = M[pr][nc]
    if not free:
        return x0, None, x0[d], x0[d]
    assert len(free) == 1
    fc = free[0]
    b = [Fraction(0)] * nc
    b[fc] = Fraction(1)
    for pr, pc in pivs:
        b[pc] = -M[pr][fc]
    base = [x0[j] - (x0[d] / b[d]) * b[j] for j in range(nc)]
    slope = [b[j] / b[d] for j in range(nc)]
    lo, hi = Fraction(-10**50), Fraction(10**50)
    ineqs = (
        [(base[j], slope[j]) for j in range(nc)]
        + [
            (
                sum(S_rains[j][r] * base[r] for r in range(nc)) / scale,
                sum(S_rains[j][r] * slope[r] for r in range(nc)) / scale,
            )
            for j in range(nc)
        ]
        + [
            (
                sum(S_hesg[m_][r] * base[r] for r in range(nc)),
                sum(S_hesg[m_][r] * slope[r] for r in range(nc)),
            )
            for m_ in range(nc)
        ]
    )
    for c0, c1 in ineqs:
        if c1 > 0:
            lo = max(lo, -c0 / c1)
        elif c1 < 0:
            hi = min(hi, -c0 / c1)
    return base, slope, lo, hi


def main() -> None:
    t0 = time.time()
    print("=== Table 4: Exact Rational RREF + Rains/HESG + H(n, 9) Terwilliger SDP ===")
    for n, k, d in [(11, 5, 4), (11, 3, 5), (11, 2, 5), (12, 5, 4)]:
        res = solve_qutrit_terwilliger_sdp(
            n, k, d, q=3, pure=True, use_dual_block=True, use_joint_2x2=True, use_q3_self_orth=True
        )
        assert res.feasible is True, f"Expected feasible SDP on [[{n},{k},{d}]]_3"
        print(
            f"  [[{n:2d}, {k}, {d}]]_3 (5-block H({n},9) SDP): "
            f"solver={res.solver_name} status={res.status} feasible={res.feasible}",
            flush=True,
        )

    for n, d in [(14, 7), (15, 8), (15, 7), (16, 8), (17, 8)]:
        base, slope, lo, hi = exact_k0_1d_line(n, d, q=3)
        pts = [lo] if slope is None else [lo, (lo + hi) / 2, hi]
        ok_all = True
        for a_d in pts:
            A_ex = [float(base[j]) if slope is None else float(base[j] + a_d * slope[j]) for j in range(n + 1)]
            res = solve_qutrit_terwilliger_sdp(
                n,
                0,
                d,
                q=3,
                pure=True,
                use_dual_block=False,
                use_joint_2x2=False,
                use_q3_self_orth=True,
                fixed_A=A_ex,
            )
            ok_all = ok_all and (res.feasible is True)
        assert ok_all
        print(
            f"  [[{n:2d}, 0, {d}]]_3: exact Rains+HESG A_{d} in [{lo}, {hi}] | "
            f"Terwilliger SDP feasible across line",
            flush=True,
        )

    print(f"\nAll 9 Table 4 cells verified in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
