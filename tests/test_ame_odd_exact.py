"""Automated soundness, Known-SAT, Known-UNSAT, and differential tests for odd-length
qutrit stabilizer AME solver (AME(9,3), AME(11,3), AME(15,3)).
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np

from qecc_bounds.ame_odd_exact import (
    enumerate_self_dual_g0_classes,
    solve_ame_odd_class,
    verify_ame_witness,
    verify_unique_odd_ame_enumerator,
)


def test_ame_odd_stage1_unique_enumerator_and_farkas() -> None:
    """Verify exact unique self-dual enumerator A_d = 2*C(2d-1, d) and exact Farkas for u >= d+1."""
    for d in (5, 6, 8):
        res = verify_unique_odd_ame_enumerator(d)
        assert res["A_d_equals_2_comb"] is True
        assert res["u_ge_dplus1_farkas"] == "FARKAS_VERIFIED"
        assert res["farkas_rhs_neg"] is True


def test_ame_9_3_known_sat_and_aut_crosscheck() -> None:
    """Known-SAT AME(9, 3) ([[9, 0, 5]]_3): recover verified stabilizer codes, cross-check
    use_aut=True vs use_aut=False, and cross-check raw C 5-clique count against an independent
    pure-Python brute-force dual-basis counter on all 4 [[4, 0, >=2]]_3 classes.
    """
    import itertools
    from qecc_bounds.qutrit_lc import all_codewords

    classes = enumerate_self_dual_g0_classes(4, 2)
    assert len(classes) == 4
    sat_cnt = 0
    for G0, _ in classes:
        r_aut = solve_ame_odd_class(G0, 5, use_aut=True, verify_lrat=True, stop_on_sat=True)
        r_raw = solve_ame_odd_class(G0, 5, use_aut=False, verify_lrat=False, stop_on_sat=True)
        assert (r_aut["status"] == "SAT") == (r_raw["status"] == "SAT")
        if r_aut["status"] == "SAT":
            sat_cnt += 1
            G_full = np.array(r_aut["witness"], dtype=np.uint8)
            assert verify_ame_witness(G_full, 5)

        # Independent pure-Python brute-force count of unordered zero-sum 5-tuples of wt-4 words
        # satisfying wt_T(sum a_m w^{(m)}) >= max_c |{m : a_m = c}|, compared to C engine (stop_on_sat=False).
        r_full = solve_ame_odd_class(G0, 5, use_aut=False, verify_lrat=False, stop_on_sat=False)
        cws = all_codewords(G0).astype(np.int16)
        wts = np.count_nonzero(cws[:, :4] | cws[:, 4:], axis=1)
        w4_idx = [i for i in range(1, len(cws)) if wts[i] == 4]
        cw_to_wt = {cws[i].tobytes(): int(wts[i]) for i in range(len(cws))}
        cw_to_idx = {cws[i].tobytes(): i for i in w4_idx}
        py_valid = 0
        # All nonconstant a in F_3^5 with a_4 = 0 (projective half: first nonzero == 1)
        a_checks = []
        for a in itertools.product((0, 1, 2), repeat=4):
            if not any(a):
                continue
            if a[next(j for j, v in enumerate(a) if v != 0)] != 1:
                continue
            full_a = a + (0,)
            req = max(full_a.count(0), full_a.count(1), full_a.count(2))
            a_checks.append((a, req))
        for comb4 in itertools.combinations(w4_idx, 4):
            w0, w1, w2, w3 = (cws[i] for i in comb4)
            w4 = (-(w0 + w1 + w2 + w3)) % 3
            i4 = cw_to_idx.get(w4.tobytes(), -1)
            if i4 <= comb4[3]:
                continue
            ok = True
            for a, req in a_checks:
                v = (a[0] * w0 + a[1] * w1 + a[2] * w2 + a[3] * w3) % 3
                if cw_to_wt[v.tobytes()] < req:
                    ok = False
                    break
            if ok:
                py_valid += 1
        assert py_valid == r_full["y_g0_valid"], f"Pure-Python {py_valid} != C {r_full['y_g0_valid']}"
    assert sat_cnt == 3


def test_ame_11_3_known_unsat_aut_crosscheck() -> None:
    """Known-UNSAT AME(11, 3) ([[11, 0, 6]]_3): differential cross-check use_aut=True
    (with full lrat-check) vs use_aut=False on nontrivial [[5, 0, 2]]_3 classes.
    """
    classes = enumerate_self_dual_g0_classes(5, 2)
    assert len(classes) == 6
    # Cross-check classes with manageable raw counts (fast < 2s in pytest, nontrivial BX LRAT checks)
    checked = 0
    for G0, d5 in classes:
        if d5 != 2:
            continue
        r_aut = solve_ame_odd_class(G0, 6, use_aut=True, verify_lrat=True)
        assert r_aut["status"] == "UNSAT_VERIFIED"
        assert r_aut["bx_lrat_verified"] == r_aut["bx_checked"]
        if 0 < r_aut["y_g0_valid"] <= 400:
            r_raw = solve_ame_odd_class(G0, 6, use_aut=False, verify_lrat=False)
            assert r_raw["status"] == "UNSAT"
            checked += 1
    assert checked >= 2


def test_ame_15_3_checkpoints_verified() -> None:
    """Verify all 22 saved AME(15, 3) JSON proof checkpoints and summary consistency."""
    proof_dir = Path("results/proof_ame_15_3")
    summary_p = proof_dir / "summary.json"
    assert summary_p.exists(), "Run scripts/prove_ame_15_3.py first"
    summary = json.loads(summary_p.read_text())
    assert summary["total_classes"] == 22
    assert summary["all_unsat_verified"] is True
    assert summary["total_bx_checked"] == summary["total_bx_lrat_verified"] == 155

    tot_y = 0
    tot_coset = 0
    tot_lrat = 0
    for idx in range(22):
        rec = json.loads((proof_dir / f"cls_{idx:02d}.json").read_text())
        assert rec["status"] == "UNSAT_VERIFIED"
        assert rec["n_sat"] == 0
        assert rec["bx_lrat_verified"] == rec["bx_checked"]
        tot_y += rec["y_g0_valid"]
        tot_coset += rec["y_pass_coset"]
        tot_lrat += rec["bx_lrat_verified"]
    assert tot_y == summary["total_y_g0_valid"] == 379
    assert tot_coset == summary["total_y_pass_coset"] == 155
    assert tot_lrat == 155
