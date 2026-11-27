"""Verify and save the explicit Z_5-symmetric [[15, 0, 7]]_3 qutrit stabilizer graph-state witnesses.

Writes results/witness_15_0_7_q3.json with full 15x15 adjacency matrices, compact 3x5 block-circulant
parameters, exact 3^15 = 14,348,907 codeword weight enumerators, and MacWilliams / shadow checks.
"""

from __future__ import annotations

import json
from pathlib import Path

from qecc_bounds.witness_15_0_7 import (
    WITNESSES_15_0_7,
    get_witness_15_0_7_matrix,
    verify_qutrit_graph_state_15,
)


def main() -> int:
    out_records = {}
    for name, spec in WITNESSES_15_0_7.items():
        A = get_witness_15_0_7_matrix(name)
        res = verify_qutrit_graph_state_15(A)
        assert res["d"] == 7, f"{name}: expected d=7, got {res['d']}"
        assert res["weight_enumerator_A"] == spec["expected_A"], f"{name}: weight enumerator mismatch"
        out_records[name] = {
            "description": spec["description"],
            "blocks_3x5": {
                "D0": spec["D0"],
                "D1": spec["D1"],
                "D2": spec["D2"],
                "B01": spec["B01"],
                "B02": spec["B02"],
                "B12": spec["B12"],
            },
            "adjacency_matrix": A.tolist(),
            "verification": res,
        }
        print(
            f"{name}: VERIFIED [[15, 0, {res['d']}]]_3 ({res['k_uniform']}-uniform, "
            f"loopless={res['loopless']}, Z5={res['z5_invariant']}, "
            f"A_7={res['weight_enumerator_A'][7]}, checked all {res['total_codewords_checked']} words "
            f"in {res['elapsed_s']}s)",
            flush=True,
        )

    assert (
        out_records["witness_1"]["verification"]["weight_enumerator_A"][7]
        != out_records["witness_2"]["verification"]["weight_enumerator_A"][7]
    ), "Expected two LC-inequivalent witnesses with distinct A_7"

    out_path = Path("results/witness_15_0_7_q3.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "theorem": "Explicit [[15, 0, 7]]_3 qutrit stabilizer graph states closing codetables.de [[15, 0, 6-8]]_3 -> 7 (with AME(15, 3) nonexistence)",
        "lc_inequivalent_count": len(out_records),
        "witnesses": out_records,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Wrote {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
