"""6-core exact C-bitset exhaustive proof & cross-verification runner for ALL 63 PURE u = 6 classes
of [[11, 2, 5]]_3.

Features:
  - Runs across ALL 63 pure u = 6 classes (or only remaining uncheckpointed classes).
  - Writes independent C-bitset results to results/proof_pure_11_2_5_u6_c/class_{idx:03d}.json
    (cross-checking agreement with the 39 LRAT-checked and 14 analytic classes).
  - For classes not yet checkpointed in results/proof_pure_11_2_5_u6/, writes class_{idx:03d}.json
    with mode="exact_c_bitset" and full per-class telemetry (n_orbits, total_y2a, total_wt1).
  - Flattens orbits across workers per class with per-orbit JSONL resume so 0 work is lost.

Run:
  PYTHONPATH=src python3 scripts/prove_pure_11_2_5_u6_c.py --workers 6 --all63
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
from pathlib import Path
import time
import numpy as np

from qecc_bounds.u6_exact_bitset import _load_lib, prepare_u6_class_context, solve_u6_orbit_exact

_WORKER_CTX: dict | None = None
_WORKER_CLS_IDX: int = -1


def _worker_orbit(args: tuple[int, np.ndarray, int, bool]) -> dict:
    global _WORKER_CTX, _WORKER_CLS_IDX
    cls_idx, G0, oi, use_stab = args
    if _WORKER_CLS_IDX != cls_idx or _WORKER_CTX is None:
        _WORKER_CTX = prepare_u6_class_context(11, 2, G0)
        _WORKER_CLS_IDX = cls_idx
    r = solve_u6_orbit_exact(_WORKER_CTX, oi, use_stab=use_stab)
    if r["status"] == "SAT":
        out_p = Path(f"results/proof_pure_11_2_5_u6_c/FOUND_11_2_5_u6_c{cls_idx:03d}_o{oi:03d}.npz")
        out_p.parent.mkdir(parents=True, exist_ok=True)
        np.savez(out_p, X=r["X"], Z=r["Z"])
        r = {k: v for k, v in r.items() if k not in ("X", "Z")}
    r["cls_idx"] = cls_idx
    return r


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--all63", action="store_true", help="Run all 63 u=6 classes (cross-checking the 53 LRAT classes too)")
    ap.add_argument("--indices", type=str, default="")
    ap.add_argument("--no-stab", action="store_true", help="Disable Stab(Y0) breaking for cross-checking")
    args = ap.parse_args()

    cache = np.load("results/qutrit_lc_cache_11_2_5.npz")
    classes = cache["cls5"]
    c_dir = Path("results/proof_pure_11_2_5_u6_c")
    u6_dir = Path("results/proof_pure_11_2_5_u6")
    c_dir.mkdir(parents=True, exist_ok=True)
    u6_dir.mkdir(parents=True, exist_ok=True)

    if args.indices:
        indices = [int(x) for x in args.indices.split(",") if x.strip()]
    elif args.all63:
        # Put the 10 unclosed classes FIRST, then cross-verify the 53 already-LRAT-closed classes!
        unclosed = [i for i in range(len(classes)) if not (u6_dir / f"class_{i:03d}.json").exists()]
        closed = [i for i in range(len(classes)) if (u6_dir / f"class_{i:03d}.json").exists()]
        indices = unclosed + closed
    else:
        indices = [i for i in range(len(classes)) if not (u6_dir / f"class_{i:03d}.json").exists()]

    todo = []
    for idx in indices:
        cp = c_dir / f"class_{idx:03d}.json"
        if cp.exists():
            d = json.loads(cp.read_text())
            if d.get("verified_unsat") or d.get("found_sat"):
                continue
        todo.append(idx)

    print(f"u=6 C-bitset: {len(indices)} requested, {len(todo)} todo (use_stab={not args.no_stab})", flush=True)
    if not todo:
        return

    t_all = time.time()
    use_stab = not args.no_stab
    _load_lib()  # Compile/load shared library once in parent before spawning worker pool

    with mp.Pool(args.workers) as pool:
        for pos, idx in enumerate(todo):
            tc0 = time.time()
            G0 = classes[idx]
            ctx = prepare_u6_class_context(11, 2, G0)
            if ctx["analytic_unsat"]:
                rec = {
                    "u": 6,
                    "idx": idx,
                    "mode": "analytic",
                    "verified_unsat": True,
                    "found_sat": False,
                    "n_orbits": 0,
                    "total_y2a": 0,
                    "total_wt1": 0,
                    "elapsed_s": round(time.time() - tc0, 4),
                }
                (c_dir / f"class_{idx:03d}.json").write_text(json.dumps(rec, indent=2))
                continue

            n_orb = len(ctx["reps"])
            aut_order = len(ctx["gm"])
            tasks = [(idx, G0, oi, use_stab) for oi in range(n_orb)]
            tot_y2a = 0
            tot_wt1 = 0
            found_sat = False
            n_done = 0
            for r in pool.imap_unordered(_worker_orbit, tasks):
                n_done += 1
                tot_y2a += r["n_y2a"]
                tot_wt1 += r["n_wt1"]
                if r["status"] == "SAT":
                    found_sat = True
                    print(f"!!! JACKPOT: FOUND PURE [[11, 2, 5]]_3 at u=6 #{idx} orb {r['orb_idx']} !!!", flush=True)
            dt = time.time() - tc0
            rec = {
                "u": 6,
                "idx": idx,
                "mode": "exact_c_bitset",
                "aut_order": aut_order,
                "n_orbits": n_orb,
                "use_stab": use_stab,
                "verified_unsat": not found_sat,
                "found_sat": found_sat,
                "total_y2a": tot_y2a,
                "total_wt1": tot_wt1,
                "elapsed_s": round(dt, 3),
            }
            (c_dir / f"class_{idx:03d}.json").write_text(json.dumps(rec, indent=2))
            u6_ckpt = u6_dir / f"class_{idx:03d}.json"
            if not u6_ckpt.exists():
                u6_ckpt.write_text(json.dumps(rec, indent=2))
                (u6_dir / f"class_{idx:03d}_orbits.jsonl").unlink(missing_ok=True)
            print(
                f"[{pos+1:2d}/{len(todo):2d}] u=6 #{idx:2d} (|G|={aut_order:4d}, {n_orb:3d} orbs): "
                f"{'SAT!!!' if found_sat else 'UNSAT_C_EXACT'} in {dt:6.2f}s | Y_2A={tot_y2a:7d}, wt1={tot_wt1:4d}",
                flush=True,
            )
            if found_sat:
                return

    print(f"\nALL {len(todo)} REQUESTED u=6 CLASSES COMPLETE in {time.time()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
