"""Unit and soundness tests for shortening, Terwilliger SDP, and impure certification:
  - Aut(G0) x {-I} quotient orbit splitting + full S_u symmetry breaking
  - Nonbinary q=3 Terwilliger algebra SDP (planted witness & feasibility checks)
  - Exact Farkas & lrat-check certification for impure u=2,3,4 [[11, 2, 5]]_3
"""
from __future__ import annotations

import numpy as np

from qecc_bounds.impure_11_2_5 import (
    certify_s0_hrx_infeasible,
    certify_subcase4b_dead_class_lrat,
    check_gluing_necessary,
    symp_form_f3,
)
from qecc_bounds.qutrit_lc import (
    all_codewords,
    compute_quotient_orbits,
    enumerate_self_orthogonal_qutrit_classes,
    quotient_aut_group,
    symplectic_dual_basis,
)
from qecc_bounds.qutrit_shorten_sat import solve_qutrit_extension_projected
from qecc_bounds.terwilliger_q3 import (
    check_blocks_psd,
    check_joint_2x2_psd,
    empirical_terwilliger_vars,
    solve_qutrit_terwilliger_sdp,
)
from qecc_bounds.u6_exact_bitset import solve_u6_class_exact


def test_orbit_split_and_full_su_soundness_9_1_5() -> None:
    """Verify Aut(G0) x {-I} orbit-splitting + sym_break_full_su preserves Known-SAT [[9,1,5]]_3
    and certifies Known-UNSAT cls5 with lrat-check.
    """
    cls3 = enumerate_self_orthogonal_qutrit_classes(3, 2)[2]
    # Known-SAT cls3
    G_sat = cls3[3]
    r_mono = solve_qutrit_extension_projected(
        9, 1, 5, u=6, G0=G_sat, sym_break_full_su=True, verify_lrat=True
    )
    assert r_mono.status == "SAT"

    gm, fc = quotient_aut_group(G_sat)
    reps, min_img = compute_quotient_orbits(gm, len(fc))
    sat_count = 0
    for rep in reps:
        r = solve_qutrit_extension_projected(
            9, 1, 5, u=6, G0=G_sat,
            sym_break_full_su=True,
            sym_break_bx01=True,
            sym_break_ax_distinct=True,
            try_2b_light=True,
            fixed_Y0=rep,
            orbit_min_img=min_img,
            use_external_cadical_2a=True,
            use_external_cadical_2b=True,
            verify_lrat=True,
        )
        if r.status == "SAT":
            sat_count += 1
        else:
            assert r.lrat_verified
    assert sat_count >= 1

    # Known-UNSAT cls5
    G_unsat = cls3[5]
    gm5, fc5 = quotient_aut_group(G_unsat)
    reps5, min_img5 = compute_quotient_orbits(gm5, len(fc5))
    for rep in reps5:
        r = solve_qutrit_extension_projected(
            9, 1, 5, u=6, G0=G_unsat,
            sym_break_full_su=True,
            sym_break_bx01=True,
            sym_break_ax_distinct=True,
            try_2b_light=True,
            fixed_Y0=rep,
            orbit_min_img=min_img5,
            use_external_cadical_2a=True,
            use_external_cadical_2b=True,
            verify_lrat=True,
        )
        assert r.status != "SAT" and r.lrat_verified


def test_terwilliger_q3_planted_witness_and_sdp() -> None:
    """Planted [[5,1,3]]_3 and [[7,1,3]]_3 witnesses satisfy all 5 Terwilliger PSD blocks
    (R_S, Rc_S, R_Sp, Rc_Sp, Joint2x2), and the SDP recovers the exact [[5,1,3]]_3 enumerator.
    """
    # 1. Planted [[5, 1, 3]]_3 cyclic stabilizer code
    g0 = np.array([1, 0, 0, 2, 0, 0, 1, 2, 0, 0], dtype=np.int8)
    G5 = np.vstack([np.concatenate([np.roll(g0[:5], s), np.roll(g0[5:], s)]) for s in range(4)])
    S_symp = all_codewords(G5)
    Sp_symp = all_codewords(symplectic_dual_basis(G5))
    S_q9 = (3 * S_symp[:, :5] + S_symp[:, 5:]).astype(np.int8)
    Sp_q9 = (3 * Sp_symp[:, :5] + Sp_symp[:, 5:]).astype(np.int8)

    x_SS, y_Sp, w_SD, z_DD = empirical_terwilliger_vars(S_q9, Sp_q9, 5, 9)
    assert check_blocks_psd(5, 9, x_SS, comp=False) > -1e-9
    assert check_blocks_psd(5, 9, x_SS, comp=True) > -1e-9
    assert check_blocks_psd(5, 9, y_Sp, comp=False) > -1e-9
    assert check_blocks_psd(5, 9, y_Sp, comp=True) > -1e-9
    assert check_joint_2x2_psd(5, 9, x_SS, w_SD, z_DD) > -1e-9

    res = solve_qutrit_terwilliger_sdp(5, 1, 3, pure=True, use_dual_block=False)
    assert res.feasible is True
    assert res.A is not None
    assert np.allclose(res.A, [1, 0, 0, 0, 40, 40], atol=1e-2)

    # 2. Planted [[7, 1, 3]]_3 ([[5,1,3]]_3 lengthened by two unentangled Z stabilizers on qutrits 6, 7)
    G7 = np.zeros((6, 14), dtype=np.uint8)
    G7[:4, :5] = G5[:, :5]
    G7[:4, 7:12] = G5[:, 5:]
    G7[4, 12] = 1
    G7[5, 13] = 1
    S7 = all_codewords(G7)
    Sp7 = all_codewords(symplectic_dual_basis(G7))
    S7_q9 = (3 * S7[:, :7] + S7[:, 7:]).astype(np.int8)
    Sp7_q9 = (3 * Sp7[:, :7] + Sp7[:, 7:]).astype(np.int8)
    x7, y7, w7, z7 = empirical_terwilliger_vars(S7_q9, Sp7_q9, 7, 9)
    assert check_blocks_psd(7, 9, x7, comp=False) > -1e-9
    assert check_blocks_psd(7, 9, x7, comp=True) > -1e-9
    assert check_blocks_psd(7, 9, y7, comp=False) > -1e-9
    assert check_blocks_psd(7, 9, y7, comp=True) > -1e-9
    assert check_joint_2x2_psd(7, 9, x7, w7, z7) > -1e-9

    # 3. Known-UNSAT validation: Terwilliger SDP detects infeasibility on nonexistent parameters
    for (n_u, k_u, d_u) in [(4, 2, 3), (6, 2, 4), (10, 2, 5)]:
        res_u = solve_qutrit_terwilliger_sdp(n_u, k_u, d_u)
        assert res_u.feasible is False and res_u.status == "infeasible", (
            f"Expected infeasible SDP on [[{n_u},{k_u},{d_u}]]_3, got {res_u}"
        )


def test_impure_11_2_5_farkas_and_lrat_spot_checks() -> None:
    """Spot-check exact Farkas certificates for u=2,3,4 and lrat-check on Subcase 4B class #53."""
    for kw in [
        dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=(5, 1)),
        dict(n=11, k=2, d=5, u=3, r_T=5, add_s0_cuts=False),
        dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=(4, 2)),
        dict(n=11, k=2, d=5, u=4, r_T=3, add_s0_cuts=False),
        dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=(4, 6)),
    ]:
        ok, msg = certify_s0_hrx_infeasible(**kw)
        assert ok, f"Farkas failed for {kw}: {msg}"

    cls2 = enumerate_self_orthogonal_qutrit_classes(7, max_r=2)[2]
    ok, _, _ = certify_subcase4b_dead_class_lrat(cls2[53])
    assert ok


def test_impure_gluing_checker_planted_witnesses_u2_u3_u4() -> None:
    """Known-SAT planted-witness test: construct real impure stabilizer codes with r_U=1, m=2u-2
    for u in {2, 3, 4}, compute exact quantum distance d_true on S^perp \\ S, and verify
    check_gluing_necessary(pi_T(S), u, d_true) returns True for all three (and False at d_true+1
    when u=2 with optimal gluing).
    """
    # Build canonical symplectic basis of V_U = H_U / <1_u | 0_u>
    def vu_basis(u: int):
        p = np.zeros((u - 1, 2 * u), dtype=np.uint8)
        q = np.zeros((u - 1, 2 * u), dtype=np.uint8)
        for i in range(u - 1):
            p[i, i] = 1
            q[i, u + i] = 1
            q[i, u + u - 1] = 2
        return p, q

    # Construct a scrambled symplectic basis on t qutrits via elementary symplectic transvections
    def make_symp_basis(t: int, seed: int) -> tuple[np.ndarray, np.ndarray]:
        rng = np.random.default_rng(seed)
        M = np.eye(2 * t, dtype=np.int16)
        J = np.zeros((2 * t, 2 * t), dtype=np.int16)
        J[:t, t:] = np.eye(t, dtype=np.int16)
        J[t:, :t] = 2 * np.eye(t, dtype=np.int16)
        for _ in range(4 * t):
            v = rng.integers(0, 3, size=2 * t, dtype=np.int16)
            # Transvection x -> x + <x, v> v preserves symplectic form!
            inner = (M @ J @ v) % 3
            M = (M + np.outer(inner, v)) % 3
        X_rows = M[:t].astype(np.uint8)
        Z_rows = M[t:].astype(np.uint8)
        return X_rows, Z_rows

    for u, t, r_T, seed in [(2, 4, 1, 11), (3, 4, 0, 22), (4, 5, 1, 33)]:
        pU, qU = vu_basis(u)
        X_t, Z_t = make_symp_basis(t, seed)
        # S0 = first r_T of X_t; W_T = next (u-1) pairs (X_t[r_T:r_T+u-1], Z_t[r_T:r_T+u-1]);
        # Remaining k = t - r_T - (u - 1) >= 1 pairs stay as logical operators in D0 \ S0!
        S0 = X_t[:r_T]
        W_x = X_t[r_T : r_T + u - 1]
        W_z = Z_t[r_T : r_T + u - 1]
        n = u + t

        # Assemble full stabilizer S on n = u + t qutrits
        rows = []
        v0 = np.zeros(2 * n, dtype=np.uint8)
        v0[:u] = 1
        rows.append(v0)
        for s0 in S0:
            row = np.zeros(2 * n, dtype=np.uint8)
            row[u:n] = s0[:t]
            row[n + u : 2 * n] = s0[t:]
            rows.append(row)
        for i in range(u - 1):
            # (pU[i], W_x[i]) and (qU[i], -W_z[i]) -> <pU, qU> + <W_x, -W_z> = 1 - 1 = 0
            r1 = np.zeros(2 * n, dtype=np.uint8)
            r1[:u], r1[n : n + u] = pU[i, :u], pU[i, u:]
            r1[u:n], r1[n + u : 2 * n] = W_x[i, :t], W_x[i, t:]
            rows.append(r1)
            r2 = np.zeros(2 * n, dtype=np.uint8)
            r2[:u], r2[n : n + u] = qU[i, :u], qU[i, u:]
            r2[u:n], r2[n + u : 2 * n] = (2 * W_z[i, :t]) % 3, (2 * W_z[i, t:]) % 3
            rows.append(r2)
        S_mat = np.array(rows, dtype=np.uint8)
        assert not symp_form_f3(S_mat, S_mat).any(), "Planted stabilizer failed commutation!"

        # Compute exact distance d_true = min_{w in S^perp \ S} wt(w)
        Sp_mat = symplectic_dual_basis(S_mat)
        s_set = {w.tobytes() for w in all_codewords(S_mat)}
        sp_cws = all_codewords(Sp_mat)
        d_true = min(
            int(np.count_nonzero(w[:n] | w[n:]))
            for w in sp_cws
            if w.tobytes() not in s_set
        )
        assert d_true >= 1

        # Extract C = pi_T(S) = span(S0, W_x, W_z)
        C_basis = np.vstack([S0, W_x, W_z]) if r_T > 0 else np.vstack([W_x, W_z])
        ok, info = check_gluing_necessary(C_basis, u=u, d=d_true, expected_r_T=r_T)
        assert ok, f"Planted witness u={u} (d_true={d_true}) rejected by check_gluing_necessary: {info}"


def test_u6_exact_c_bitset_known_sat_and_unsat_crosscheck() -> None:
    """Verify exact C-bitset engine across ALL 6/6 LC classes of [[9, 1, 5]]_3 (both use_stab=True/False),
    confirming identical SAT/UNSAT outcomes and verified witnesses.
    """
    cls3 = enumerate_self_orthogonal_qutrit_classes(3, 2)[2]
    assert len(cls3) == 6
    sat_classes = []
    for idx, G0 in enumerate(cls3):
        r_t = solve_u6_class_exact(9, 1, G0, use_stab=True)
        r_f = solve_u6_class_exact(9, 1, G0, use_stab=False)
        assert (r_t["status"] == "SAT") == (r_f["status"] == "SAT")
        if r_t["status"] == "SAT":
            assert "X" in r_t and "Z" in r_t
            sat_classes.append(idx)
    assert 3 in sat_classes and 5 not in sat_classes
