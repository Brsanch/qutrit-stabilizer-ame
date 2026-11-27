"""Regenerate all precomputed qutrit LC class caches and verify completeness via
the exact symplectic isotropic-subspace mass formula N_iso(t, r; 3).

Outputs:
  - results/qutrit_lc_cache_11_2_5.npz:
      cls5 (all 63 (t=5, r=3) LC classes: 14 with d=1 and 49 with d>=2)
      cls6_d2 (all 155 (t=6, r=4) LC classes with d(G_0^perp) >= 2)
  - results/qutrit_lc_cache_14_0_7.npz:
      cls7_d3 (all 22 self-dual [[7, 0, >=3]]_3 LC classes: 20 with d=3, 2 with d=4)
      d7 (exact minimum distances of those 22 classes)

Run:
  PYTHONPATH=src python3 scripts/build_and_verify_lc_caches.py
"""
from __future__ import annotations

from pathlib import Path
import time

import numpy as np

from qecc_bounds.ame_odd_exact import enumerate_self_dual_g0_classes
from qecc_bounds.qutrit_lc import (
    all_codewords,
    dual_min_distance,
    enumerate_self_orthogonal_qutrit_classes,
    exact_isotropic_subspace_count,
    verify_symplectic_mass_formula,
)


def main() -> None:
    t0 = time.time()
    out_dir = Path("results")
    out_dir.mkdir(exist_ok=True)

    print("=== 1. (t=5, r=3) LC classification & exact symplectic mass check ===")
    d5 = enumerate_self_orthogonal_qutrit_classes(5, 3)
    cls5 = d5[3]
    mass5, exp5 = verify_symplectic_mass_formula(cls5, 5, 3)
    assert mass5 == exp5, f"Mass mismatch for (5,3): {mass5} != {exp5}"
    d5_hist = {}
    for G in cls5:
        dm = int(np.count_nonzero(all_codewords(G)[1:, :5] | all_codewords(G)[1:, 5:], axis=1).min())
        d5_hist[dm] = d5_hist.get(dm, 0) + 1
    print(f"  (5, 3): {len(cls5)} classes, d(G0) hist={sorted(d5_hist.items())}, mass={mass5:,} == {exp5:,} (EXACT)")

    print("=== 2. (t=6, r=4) & (t=6, r=5) LC classification & exact symplectic mass checks ===")
    d6 = enumerate_self_orthogonal_qutrit_classes(6, 5)
    cls6_r4 = d6[4]
    mass64, exp64 = verify_symplectic_mass_formula(cls6_r4, 6, 4)
    assert mass64 == exp64, f"Mass mismatch for (6,4): {mass64} != {exp64}"
    cls6_d2 = [G for G in cls6_r4 if dual_min_distance(G) >= 2]
    assert len(cls6_d2) == 155
    print(f"  (6, 4): {len(cls6_r4)} total classes ({len(cls6_d2)} with d_perp>=2), mass={mass64:,} == {exp64:,} (EXACT)")

    cls6_r5 = d6[5]
    mass65, exp65 = verify_symplectic_mass_formula(cls6_r5, 6, 5)
    assert mass65 == exp65 == 1_488_627_212_800, f"Mass mismatch for (6,5): {mass65} != {exp65}"
    cls6_r5_d2 = [G for G in cls6_r5 if dual_min_distance(G) >= 2]
    print(f"  (6, 5): {len(cls6_r5)} total classes ({len(cls6_r5_d2)} with d_perp>=2), mass={mass65:,} == {exp65:,} (EXACT)")

    np.savez(
        out_dir / "qutrit_lc_cache_11_2_5.npz",
        cls5=np.array(cls5, dtype=np.uint8),
        cls6_d2=np.array(cls6_d2, dtype=np.uint8),
    )

    print("=== 3. Self-dual [[7, 0, >=3]]_3 LC classification (unique gluing from (6, 5)) ===")
    cls7_pairs = enumerate_self_dual_g0_classes(7, 3)
    cls7_mats = np.array([G for G, _ in cls7_pairs], dtype=np.uint8)
    d7_vals = np.array([d for _, d in cls7_pairs], dtype=np.int32)
    assert len(cls7_pairs) == 22
    assert int(np.sum(d7_vals == 3)) == 20 and int(np.sum(d7_vals == 4)) == 2
    n_iso_7 = exact_isotropic_subspace_count(7, 7, 3)
    assert n_iso_7 == 35_792_487_270_400
    print(f"  [[7, 0, >=3]]_3: 22 classes (20 with d=3, 2 with d=4; matches Danielsen 2012 Table III)")
    print(f"  Exact N_iso(7, 7; 3) = {n_iso_7:,}")

    np.savez(
        out_dir / "qutrit_lc_cache_14_0_7.npz",
        cls7_d3=cls7_mats,
        d7=d7_vals,
    )
    print("=== 4. (t=7, r=2) LC classification & exact symplectic mass check (Subcase 4B) ===")
    d7_r2 = enumerate_self_orthogonal_qutrit_classes(7, 2)
    cls7_r2 = d7_r2[2]
    mass72, exp72 = verify_symplectic_mass_formula(cls7_r2, 7, 2)
    assert mass72 == exp72 == 158_866_282_120, f"Mass mismatch for (7,2): {mass72} != {exp72}"
    sub4b_idxs = []
    for idx, G in enumerate(cls7_r2):
        cws = all_codewords(G)
        wts = np.count_nonzero(cws[1:, :7] | cws[1:, 7:], axis=1)
        if int(wts.min()) >= 4 and int(np.sum(wts == 4)) in (2, 4):
            sub4b_idxs.append(idx)
    assert sub4b_idxs == [40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 53, 54, 55], f"Unexpected 4B indices: {sub4b_idxs}"
    print(f"  (7, 2): {len(cls7_r2)} classes (14 Subcase-4B with a1=a2=a3=0, a4 in {{2,4}}), mass={mass72:,} == {exp72:,} (EXACT)")

    print(f"Saved caches and verified all exact symplectic mass formulas in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
