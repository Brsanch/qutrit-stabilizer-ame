"""Unit & integration tests for Stage 1 (exact Farkas) and Stage 2 (pynauty LC + projected SAT + lrat-check)."""
from __future__ import annotations

from fractions import Fraction
import itertools
import numpy as np
import pynauty
import pytest

from qecc_bounds.enumerators import (
    build_q3_hrx_lp,
    enumerate_slr_integer_candidates,
    hamming_macwilliams_matrix,
    mds_weight_enumerators,
)
from qecc_bounds.farkas import find_farkas_certificate, verify_farkas_exact
from qecc_bounds.qutrit_lc import (
    GADGET_ADJ,
    _r1_classes,
    enumerate_self_orthogonal_qutrit_classes,
    gf3_rref,
    lc_certificate,
    symplectic_dual_basis,
)
from qecc_bounds.qutrit_shorten_sat import (
    find_low_weight_dual_words,
    solve_qutrit_extension_projected,
)


def _verify_pure_q3_macwilliams(X: np.ndarray, Z: np.ndarray, n: int, k: int, d: int) -> None:
    r = n - k
    assert X.shape == (r, n) and Z.shape == (r, n)
    comm = (X.astype(np.int32) @ Z.T.astype(np.int32) - Z.astype(np.int32) @ X.T.astype(np.int32)) % 3
    assert not comm.any()
    assert len(find_low_weight_dual_words(X, Z, d=d, max_words=5)) == 0
    idx = np.arange(3**r, dtype=np.int32)
    coeffs = np.empty((3**r, r), dtype=np.uint8)
    tmp = idx.copy()
    for j in range(r):
        coeffs[:, j] = tmp % 3
        tmp //= 3
    Xs = (coeffs.astype(np.int16) @ X.astype(np.int16)) % 3
    Zs = (coeffs.astype(np.int16) @ Z.astype(np.int16)) % 3
    A = np.bincount(np.count_nonzero(Xs | Zs, axis=1), minlength=n + 1)
    Kmat = hamming_macwilliams_matrix(n, 3)
    scale = Fraction(3**k, 3**n)
    B = [int(scale * sum(Kmat[w][j] * int(A[j]) for j in range(n + 1))) for w in range(n + 1)]
    assert all(B[w] == 0 for w in range(1, d))


def test_stage1_farkas_known_unsat_mds_q3() -> None:
    for n, k, d, u in [(11, 5, 4, 9), (11, 3, 5, 8)]:
        A_mds, _ = mds_weight_enumerators(n, k, d, 3)
        A_eq, b_eq, A_ub, b_ub, n_v = build_q3_hrx_lp(n, k, d, u=u, A_target=A_mds)
        status, cert = find_farkas_certificate(A_eq, b_eq, A_ub, b_ub, n_v)
        assert status == "INFEASIBLE_CERTIFIED"
        assert cert is not None
        ok, rhs_dot, min_col = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, cert.y_eq, cert.y_ub, n_v)
        assert ok and rhs_dot < 0 and min_col >= 0


def test_stage1_slr_10_2_5_q3_empty_and_q4_unique() -> None:
    assert len(enumerate_slr_integer_candidates(10, 2, 5, q=3, pure_only=False)) == 0
    c4 = enumerate_slr_integer_candidates(10, 2, 5, q=4, pure_only=False)
    assert len(c4) == 1
    A_mds, _ = mds_weight_enumerators(10, 2, 5, 4)
    assert list(c4[0][0]) == A_mds


def test_pynauty_sp2_f3_gadget_and_r2_crosscheck() -> None:
    adj = {i: list(GADGET_ADJ[i]) for i in range(8)}
    g = pynauty.Graph(number_of_vertices=8, directed=True, adjacency_dict=adj)
    _, grpsize1, grpsize2, _, _ = pynauty.autgrp(g)
    assert round(grpsize1 * (10**grpsize2)) == 24

    cls3 = enumerate_self_orthogonal_qutrit_classes(3, 3)
    bf_r2 = {}
    for G in _r1_classes(3):
        D = symplectic_dual_basis(G)
        cur = G.copy()
        qb = []
        for row in D:
            tr, _ = gf3_rref(np.vstack([cur, row[None, :]]))
            if tr.shape[0] > cur.shape[0]:
                cur = tr
                qb.append(row)
        Q = np.array(qb, dtype=np.uint8)
        for lead in range(len(qb)):
            for tail in itertools.product((0, 1, 2), repeat=len(qb) - 1 - lead):
                c = np.zeros(len(qb), dtype=np.int16)
                c[lead] = 1
                for j, tv in enumerate(tail):
                    c[lead + 1 + j] = tv
                v = (c @ Q.astype(np.int16)) % 3
                Gr, _ = gf3_rref(np.vstack([G, v.astype(np.uint8)[None, :]]))
                bf_r2[lc_certificate(Gr)] = Gr
    assert len(bf_r2) == len(cls3[2]) == 6


def test_stage2_projected_sat_known_sat_5_1_3_and_9_1_5() -> None:
    r5 = solve_qutrit_extension_projected(5, 1, 3, u=4, G0=np.zeros((0, 2), dtype=np.uint8))
    assert r5.status == "SAT"
    assert r5.X is not None and r5.Z is not None
    _verify_pure_q3_macwilliams(r5.X, r5.Z, 5, 1, 3)

    cls3 = enumerate_self_orthogonal_qutrit_classes(3, 2)[2]
    # class 2 is UNSAT_2A_VERIFIED, class 3 is SAT [[9, 1, 5]]_3
    r9_unsat = solve_qutrit_extension_projected(9, 1, 5, u=6, G0=cls3[2], verify_lrat=True)
    assert r9_unsat.status == "UNSAT_2A_VERIFIED"
    assert r9_unsat.lrat_verified

    r9_sat = solve_qutrit_extension_projected(9, 1, 5, u=6, G0=cls3[3], verify_lrat=True)
    assert r9_sat.status == "SAT"
    assert r9_sat.X is not None and r9_sat.Z is not None
    _verify_pure_q3_macwilliams(r9_sat.X, r9_sat.Z, 9, 1, 5)
