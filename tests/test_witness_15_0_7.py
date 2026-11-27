"""Exact exhaustive verification tests for the explicit [[15, 0, 7]]_3 qutrit graph-state witnesses."""

from __future__ import annotations

import numpy as np

from qecc_bounds.witness_15_0_7 import (
    WITNESSES_15_0_7,
    get_witness_15_0_7_matrix,
    verify_qutrit_graph_state_15,
)


def test_both_witnesses_15_0_7_exact() -> None:
    """Verify both explicit Z_5-symmetric [[15, 0, 7]]_3 graph states over all 3^15 codewords."""
    a7_vals = []
    for name, spec in WITNESSES_15_0_7.items():
        A = get_witness_15_0_7_matrix(name)
        res = verify_qutrit_graph_state_15(A)
        assert res["d"] == 7
        assert res["k_uniform"] == 6
        assert res["z5_invariant"] is True
        assert res["total_codewords_checked"] == 3**15
        assert res["macwilliams_self_dual"] is True
        assert res["shadow_nonnegative"] is True
        assert res["weight_enumerator_A"] == spec["expected_A"]
        a7_vals.append(res["weight_enumerator_A"][7])

    # Witness 2 is loopless (zero diagonal), and the two witnesses are LC-inequivalent (distinct A_7).
    assert np.all(np.diag(get_witness_15_0_7_matrix("witness_2")) == 0)
    assert len(set(a7_vals)) == 2
