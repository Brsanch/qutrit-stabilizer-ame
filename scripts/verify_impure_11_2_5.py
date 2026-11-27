"""Standalone end-to-end exact verification script for ALL IMPURE [[11, 2, 5]]_3
stabilizer codes (u in {1, 2, 3, 4}).

Re-runs and independently verifies:
  1. u = 1: Exact arbitrary-precision integer Farkas certificate (enumerators.py / farkas.py).
  2. u = 2, 3, 4: All 26 exact integer Farkas certificates forcing r_T = 10 - 2u and A_{S0} bounds.
  3. u = 2 & u = 3: Exhaustive PG(3, 9) 9-arc and 8-arc enumeration x all det(M_j) in {1, 2}
     sign patterns -> 0 valid gluings (via Ball-Gamboa-Lavrauw 2023 additive MDS classification).
  4. u = 4, Subcase 4A: All 4 additive (7, 9^3, 5)_9 MDS codes (3 linear 7-arcs in PG(2, 9) +
     all 8 truncations of the unique non-linear (8, 9^3, 6)_9 code) x 64 det patterns -> 0 valid gluings.
  5. u = 4, Subcase 4B:
     - 5 dead LC classes (#41, #42, #44, #47, #53): CaDiCaL 3.1.0 --lrat + lrat-check ('c VERIFIED').
     - 4 surviving LC classes (#45, #50, #51, #55): Exact local-Clifford shear-broken exhaustive
       enumeration of all 1,872 supercodes D -> 0 valid gluings.

Writes complete verified summary to results/proof_impure_11_2_5_full.json.
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import time

from qecc_bounds.enumerators import hamming_macwilliams_matrix, hamming_shadow_matrix
from qecc_bounds.farkas import find_farkas_certificate, verify_farkas_exact
from qecc_bounds.impure_11_2_5 import (
    certify_s0_hrx_infeasible,
    certify_subcase4b_dead_class_lrat,
    verify_u2_and_u3_pg39_arcs,
    verify_u4_subcase4a_mds,
    verify_u4_subcase4b_surviving4,
)
from qecc_bounds.qutrit_lc import all_codewords, enumerate_self_orthogonal_qutrit_classes


def certify_slr_1d(n: int, k: int, d: int, q: int, *, zero_weights: list[int], min_w_lb: tuple[int, int] | None = None) -> tuple[bool, str]:
    """Exact 1D Shor-Laflamme-Rains LP Farkas certification over Q."""
    n_vars = n + 1
    K = hamming_macwilliams_matrix(n, q)
    S = hamming_shadow_matrix(n, q)
    scale = Fraction(q ** k, q ** n)
    A_eq: list[list[Fraction]] = []
    b_eq: list[Fraction] = []
    A_ub: list[list[Fraction]] = []
    b_ub: list[Fraction] = []

    # A_0 = 1
    r0 = [Fraction(0)] * n_vars
    r0[0] = Fraction(1)
    A_eq.append(r0)
    b_eq.append(Fraction(1))
    # sum A_i = q^{n-k}
    A_eq.append([Fraction(1)] * n_vars)
    b_eq.append(Fraction(q ** (n - k)))
    # Zero weights
    for w in zero_weights:
        rw = [Fraction(0)] * n_vars
        rw[w] = Fraction(1)
        A_eq.append(rw)
        b_eq.append(Fraction(0))
    if min_w_lb is not None:
        w_lb, val_lb = min_w_lb
        rw = [Fraction(0)] * n_vars
        rw[w_lb] = Fraction(-1)
        A_ub.append(rw)
        b_ub.append(Fraction(-val_lb))
    # B_j = A_j for j < d; B_j >= A_j for j >= d; S_j >= 0 for all j
    for j in range(n + 1):
        br = [K[j][i] * scale for i in range(n + 1)]
        br[j] -= Fraction(1)
        if j < d:
            A_eq.append(br)
            b_eq.append(Fraction(0))
        else:
            A_ub.append([-v for v in br])
            b_ub.append(Fraction(0))
        sr = [-S[j][i] * scale for i in range(n + 1)]
        A_ub.append(sr)
        b_ub.append(Fraction(0))

    st, cert = find_farkas_certificate(A_eq, b_eq, A_ub, b_ub, n_vars)
    if st != "INFEASIBLE_CERTIFIED" or cert is None:
        return False, f"status={st}"
    ok, rhs_dot, min_col = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, cert.y_eq, cert.y_ub, n_vars)
    return ok, f"FARKAS_VERIFIED (rhs_dot={rhs_dot}, min_col={min_col})"


def main() -> None:
    t_all = time.time()
    out: dict = {}

    # 1. u = 1 (r_T = 8 forced since V_U = {0}, i.e., [[10, 2, 5]]_3 shadow < 0!) and u >= 7 (A_1..A_6 = 0)
    print("=== [1/5] Exact Farkas for u = 1 (r_T=8 / [[10,2,5]]_3) and u >= 7 ===", flush=True)
    ok_u1, det_u1 = certify_s0_hrx_infeasible(11, 2, 5, u=1, r_T=8)
    assert ok_u1, f"u=1 failed: {det_u1}"
    ok_10, det_10 = certify_slr_1d(10, 2, 5, 3, zero_weights=[])
    assert ok_10, f"[[10,2,5]]_3 1D SLR failed: {det_10}"
    ok_ge7, det_ge7 = certify_slr_1d(11, 2, 5, 3, zero_weights=[1, 2, 3, 4, 5, 6])
    assert ok_ge7, f"u>=7 failed: {det_ge7}"
    out["stage1_farkas"] = {
        "u1_rT8_s0_hrx": {"verified": True, "detail": det_u1},
        "u1_truncated_10_2_5_slr": {"verified": True, "detail": det_10},
        "u_ge7_A1_to_A6_zero": {"verified": True, "detail": det_ge7},
    }
    print(f"  Verified u = 1 ({det_u1}; [[10,2,5]]_3: {det_10}) and u >= 7 ({det_ge7})!", flush=True)

    # 2. All 26 exact Farkas certificates for u = 2, 3, 4
    #    (Note: r_T > t is impossible by self-orthogonality on T, and r_T == t forces S_0 = S_0^perp
    #     on T, placing all k = 2 logical operators purely on U of weight <= u < 5, impossible.)
    print("=== [2/5] Exact S0-Enhanced H x R_X(u) Farkas Certificates (u = 2, 3, 4) ===", flush=True)
    cls2 = enumerate_self_orthogonal_qutrit_classes(7, max_r=2)[2]
    wt_profiles: dict[int, list[int]] = {}
    for idx in (49, 40, 46, 43, 54):
        cws = all_codewords(cls2[idx])
        wts = [int(c) for c in np.bincount(np.count_nonzero(cws[:, :7] | cws[:, 7:], axis=1), minlength=8)]
        wt_profiles[idx] = wts
    assert wt_profiles[43] == wt_profiles[54]

    farkas_jobs = [
        ("u2_rT7", dict(n=11, k=2, d=5, u=2, r_T=7, add_s0_cuts=False)),
        ("u2_rT8", dict(n=11, k=2, d=5, u=2, r_T=8, add_s0_cuts=False)),
        ("u2_rT6_aS0_w1", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=(1, 1))),
        ("u2_rT6_aS0_w2", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=(2, 1))),
        ("u2_rT6_aS0_w3", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=(3, 1))),
        ("u2_rT6_aS0_w4", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=(4, 1))),
        ("u2_rT6_aS0_w5", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=(5, 1))),
        ("u3_rT5", dict(n=11, k=2, d=5, u=3, r_T=5, add_s0_cuts=False)),
        ("u3_rT6", dict(n=11, k=2, d=5, u=3, r_T=6, add_s0_cuts=False)),
        ("u3_rT7", dict(n=11, k=2, d=5, u=3, r_T=7, add_s0_cuts=False)),
        ("u3_rT4_aS0_w1", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=(1, 1))),
        ("u3_rT4_aS0_w2", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=(2, 1))),
        ("u3_rT4_aS0_w3_ge2", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=(3, 2))),
        ("u3_rT4_aS0_w4_ge2", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=(4, 2))),
        ("u4_rT3", dict(n=11, k=2, d=5, u=4, r_T=3, add_s0_cuts=False)),
        ("u4_rT4", dict(n=11, k=2, d=5, u=4, r_T=4, add_s0_cuts=False)),
        ("u4_rT5", dict(n=11, k=2, d=5, u=4, r_T=5, add_s0_cuts=False)),
        ("u4_rT6", dict(n=11, k=2, d=5, u=4, r_T=6, add_s0_cuts=False)),
        ("u4_rT2_aS0_w1", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=(1, 1))),
        ("u4_rT2_aS0_w2", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=(2, 1))),
        ("u4_rT2_aS0_w3", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=(3, 1))),
        ("u4_rT2_aS0_w4_ge6", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=(4, 6))),
        ("u4_4b_cls49", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[49])),
        ("u4_4b_cls40", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[40])),
        ("u4_4b_cls46", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[46])),
        ("u4_4b_cls43_54", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[43])),
    ]
    farkas_out = {}
    for name, kw in farkas_jobs:
        ok, detail = certify_s0_hrx_infeasible(**kw)
        assert ok, f"Farkas failed on {name}: {detail}"
        farkas_out[name] = {"verified": True, "detail": detail}
    out["s0_farkas"] = farkas_out
    print(f"  Verified {len(farkas_out)}/26 exact integer Farkas certificates!", flush=True)

    # 3. u = 2 (9-arcs) & u = 3 (8-arcs) in PG(3, 9)
    print("=== [3/5] Exhaustive PG(3, 9) 9-Arcs (u = 2) & 8-Arcs (u = 3) ===", flush=True)
    pg39 = verify_u2_and_u3_pg39_arcs()
    assert pg39["u2_valid"] == 0 and pg39["u3_valid"] == 0, f"Unexpected valid gluing: {pg39}"
    out["u2_u3_pg39"] = pg39
    print(f"  {pg39}", flush=True)

    # 4. u = 4 Subcase 4A (all 4 additive (7, 9^3, 5)_9 MDS codes)
    print("=== [4/5] u = 4 Subcase 4A: All 4 Additive (7, 9^3, 5)_9 MDS Codes ===", flush=True)
    sub4a = verify_u4_subcase4a_mds()
    assert sub4a["linear_valid"] == 0 and sub4a["nl_valid"] == 0, f"Unexpected valid 4A: {sub4a}"
    out["u4_subcase4a"] = sub4a
    print(f"  {sub4a}", flush=True)

    # 5. u = 4 Subcase 4B (5 lrat-check dead classes + 4 shear-broken surviving classes)
    print("=== [5/5] u = 4 Subcase 4B: 5 lrat-check + 4 Shear-Broken Exhaustive D Enumerations ===", flush=True)
    sub4b_lrat = {}
    for idx in (41, 42, 44, 47, 53):
        ok, dt, lrat_t = certify_subcase4b_dead_class_lrat(cls2[idx])
        assert ok, f"Subcase 4B lrat failed on #{idx}"
        sub4b_lrat[str(idx)] = {"verified": True, "elapsed_s": round(dt, 2), "lrat_s": round(lrat_t, 2)}
        print(f"  Class #{idx}: lrat-check c VERIFIED ({dt:.2f}s, lrat={lrat_t:.2f}s)", flush=True)
    out["u4_subcase4b_lrat"] = sub4b_lrat

    sub4b_surv = verify_u4_subcase4b_surviving4()
    assert sub4b_surv["total_valid"] == 0, f"Unexpected valid 4B: {sub4b_surv}"
    out["u4_subcase4b_surviving4"] = sub4b_surv
    print(f"  Surviving 4 classes: {sub4b_surv}", flush=True)

    out["total_elapsed_s"] = round(time.time() - t_all, 2)
    out["impure_all_verified_unsat"] = True
    out_p = Path("results/proof_impure_11_2_5_full.json")
    out_p.write_text(json.dumps(out, indent=2))
    print(f"\n*** ALL IMPURE [[11, 2, 5]]_3 CASES (u=1,2,3,4) VERIFIED UNSAT in {out['total_elapsed_s']}s -> {out_p} ***")


if __name__ == "__main__":
    import numpy as np

    main()
