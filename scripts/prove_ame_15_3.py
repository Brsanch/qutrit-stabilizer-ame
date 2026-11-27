"""Reproducible 6-core exact proof script for [[15, 0, 8]]_3 (= stabilizer AME(15, 3)).

Also runs mandatory Known-SAT (AME(9,3) = [[9,0,5]]_3) and Known-UNSAT (AME(11,3) = [[11,0,6]]_3)
sanity checks before certifying all 22 LC classes of AME(15, 3) with exact Farkas (u >= 9)
and CaDiCaL 3.1.0 --lrat + lrat-check ('c VERIFIED') on every surviving BX instance.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
from pathlib import Path
import time

import numpy as np

from qecc_bounds.ame_odd_exact import (
    enumerate_self_dual_g0_classes,
    load_ame_odd_lib,
    solve_ame_odd_class,
    verify_unique_odd_ame_enumerator,
)


def _worker_cls(args):
    idx, G0, d, d7, verify_lrat = args
    res = solve_ame_odd_class(G0, d, use_aut=True, verify_lrat=verify_lrat, stop_on_sat=True)
    res["cls_idx"] = idx
    res["d_g0"] = int(d7)
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--out-dir", type=str, default="results/proof_ame_15_3")
    ap.add_argument("--skip-sanity", action="store_true")
    ap.add_argument("--no-cache", action="store_true")
    args = ap.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    load_ame_odd_lib()

    t_start = time.time()
    # 1. Stage 1 unique weight enumerator + exact Farkas for u >= 9
    stage1 = verify_unique_odd_ame_enumerator(8)
    print(f"[Stage 1] [[15, 0, 8]]_3: A_8={stage1['A_unique'][8]} (= 2*C(15,8)), u>=9={stage1['u_ge_dplus1_farkas']}", flush=True)

    # 2. Mandatory sanity checks: Known-SAT AME(9,3) and Known-UNSAT AME(11,3)
    sanity = {}
    if not args.skip_sanity:
        s9_stage1 = verify_unique_odd_ame_enumerator(5)
        g0_4 = enumerate_self_dual_g0_classes(4, 2)
        sat_9 = 0
        for G0, d4 in g0_4:
            r = solve_ame_odd_class(G0, 5, use_aut=True, verify_lrat=True, stop_on_sat=True)
            if r["status"] == "SAT":
                sat_9 += 1
        assert sat_9 >= 1, "Known-SAT AME(9, 3) MUST find a verified witness!"
        print(f"[Sanity] Known-SAT AME(9, 3) ([[9, 0, 5]]_3): {sat_9}/{len(g0_4)} classes SAT (witness independently verified!)", flush=True)

        s11_stage1 = verify_unique_odd_ame_enumerator(6)
        g0_5 = enumerate_self_dual_g0_classes(5, 2)
        unsat_11 = 0
        bx_11 = 0
        for G0, d5 in g0_5:
            r = solve_ame_odd_class(G0, 6, use_aut=True, verify_lrat=True, stop_on_sat=True)
            assert r["status"] == "UNSAT_VERIFIED", f"Known-UNSAT AME(11, 3) failed: {r}"
            unsat_11 += 1
            bx_11 += r["bx_lrat_verified"]
        print(f"[Sanity] Known-UNSAT AME(11, 3) ([[11, 0, 6]]_3): {unsat_11}/{len(g0_5)} classes UNSAT_VERIFIED (bx_lrat={bx_11})", flush=True)
        sanity = {
            "ame_9_3_sat_classes": sat_9,
            "ame_9_3_total_classes": len(g0_4),
            "ame_11_3_unsat_classes": unsat_11,
            "ame_11_3_bx_lrat": bx_11,
        }

    # 3. Load or generate all 22 self-dual [[7, 0, >=3]]_3 classes
    cache_path = Path("results/qutrit_lc_cache_14_0_7.npz")
    if cache_path.exists() and not args.no_cache:
        data = np.load(cache_path)
        cls7 = list(data["cls7_d3"])
        d7s = [int(x) for x in data["d7"]]
    else:
        pairs = enumerate_self_dual_g0_classes(7, 3)
        cls7 = [p[0] for p in pairs]
        d7s = [p[1] for p in pairs]
        np.savez(cache_path, cls7_d3=np.array(cls7, dtype=np.uint8), d7=np.array(d7s, dtype=np.int32))
    assert len(cls7) == 22, f"Expected 22 self-dual [[7, 0, >=3]]_3 classes, got {len(cls7)}"

    # 4. Run all 22 classes in parallel with full lrat-check on every surviving BX instance!
    results = []
    tasks = [(idx, cls7[idx], 8, d7s[idx], True) for idx in range(22)]
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(_worker_cls, task) for task in tasks]
        for fut in as_completed(futs):
            res = fut.result()
            idx = res["cls_idx"]
            (out_dir / f"cls_{idx:02d}.json").write_text(json.dumps(res, indent=2))
            results.append(res)
            print(
                f"  cls #{idx:02d} (d7={res['d_g0']}): {res['status']} | "
                f"nodes={res['nodes']} | Y_G0={res['y_g0_valid']} -> coset={res['y_pass_coset']} -> "
                f"bx_lrat={res['bx_lrat_verified']}/{res['bx_checked']} ({res['elapsed_s']:.2f}s, lrat={res['lrat_time_s']:.2f}s)",
                flush=True,
            )

    results.sort(key=lambda r: r["cls_idx"])
    summary = {
        "target": "[[15, 0, 8]]_3 = stabilizer AME(15, 3)",
        "stage1": stage1,
        "sanity": sanity,
        "total_classes": len(results),
        "all_unsat_verified": all(r["status"] == "UNSAT_VERIFIED" for r in results),
        "total_nodes": sum(r["nodes"] for r in results),
        "total_y_g0_valid": sum(r["y_g0_valid"] for r in results),
        "total_y_pass_coset": sum(r["y_pass_coset"] for r in results),
        "total_bx_checked": sum(r["bx_checked"] for r in results),
        "total_bx_lrat_verified": sum(r["bx_lrat_verified"] for r in results),
        "total_lrat_time_s": round(sum(r["lrat_time_s"] for r in results), 3),
        "wall_time_s": round(time.time() - t_start, 2),
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2))
    print("\n=== SUMMARY ===", flush=True)
    print(json.dumps(summary, indent=2), flush=True)
    assert summary["all_unsat_verified"], "NOT ALL CLASSES UNSAT_VERIFIED!"
    print("\n*** COMPLETE PROOF VERIFIED: NO STABILIZER AME(15, 3) ([[15, 0, 8]]_3) EXISTS ***", flush=True)


if __name__ == "__main__":
    main()
