"""Resumable 6-core exact CaDiCaL 3.1.0 + lrat-check proof runner for ALL 155 PURE u = 5 classes
of [[11, 2, 5]]_3.

Strategy (validated on u=5 #118 [|G|=2, UNSAT_2B_VERIFIED in 213s] and #154 [|G|=192, 38s on 6 cores]):
  - Pass 1 (6 workers in parallel): Run whole-class Stage 2A + Stage 2B with `sym_break_full_su=True`
    on every class with |G| < orbit_aut_threshold (default 16), and whole-class Stage 2A ONLY on high-Aut
    classes (|G| >= 16), using CaDiCaL 3.1.0 --lrat + lrat-check ('c VERIFIED').
    * ~140+ of the 155 classes die directly in Stage 2A (UNSAT_2A_VERIFIED) in 0.05s - 120s each.
    * The few low-Aut SAT_2A survivors (like #118) die monolithically in Stage 2B (UNSAT_2B_VERIFIED)
      in ~200s each thanks to full S_5 x {-I} symmetry breaking.
  - Pass 2 (6 workers across orbits): For any high-Aut class (|G| >= 16) that survived Stage 2A
    (e.g. #154 with |G|=192, #139 with |G|=36, #113/#144/#153 with |G|=24), run exact Aut(G0) x {-I}
    orbit-splitting with `sym_break_full_su=True` across 6 cores.
  - Every completed class is checkpointed immediately to results/proof_pure_11_2_5_u5/class_{idx:03d}.json.

Run:
  PYTHONPATH=src python3 scripts/prove_pure_11_2_5_u5.py --workers 6
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import time
from pathlib import Path
import numpy as np

from qecc_bounds.qutrit_lc import compute_quotient_orbits, quotient_aut_group
from qecc_bounds.qutrit_shorten_sat import solve_qutrit_extension_projected


def _solve_class_monolithic(args: tuple[int, np.ndarray, bool, str, bool]) -> dict:
    idx, G0, stage2a_only, out_dir, save_lrat = args
    tag = f"u5_c{idx:03d}"
    res = solve_qutrit_extension_projected(
        11, 2, 5, u=5, G0=G0,
        sym_break_full_su=True,
        stage2a_only=stage2a_only,
        use_external_cadical_2a=True,
        use_external_cadical_2b=True,
        verify_lrat=True,
        lrat_out_dir=out_dir if save_lrat else None,
        case_tag=tag,
        verbose=False,
    )
    if res.status == "SAT":
        np.savez(Path(out_dir) / f"FOUND_11_2_5_{tag}.npz", X=res.X, Z=res.Z)
    return {
        "idx": idx,
        "status": res.status,
        "lrat_verified": res.lrat_verified,
        "vars": res.n_vars,
        "clauses": res.n_clauses,
        "elapsed_s": res.elapsed_s,
        "lrat_s": res.lrat_elapsed_s,
    }


def _solve_orbit_u5(args: tuple[int, int, np.ndarray, np.ndarray, str, bool]) -> dict:
    cls_idx, orb_idx, G0, v0, out_dir, save_lrat = args
    tag = f"u5_c{cls_idx:03d}_o{orb_idx:03d}"
    res = solve_qutrit_extension_projected(
        11, 2, 5, u=5, G0=G0,
        sym_break_full_su=True,
        fixed_Y0=v0,
        use_external_cadical_2a=True,
        use_external_cadical_2b=True,
        verify_lrat=True,
        lrat_out_dir=out_dir if save_lrat else None,
        case_tag=tag,
        verbose=False,
    )
    if res.status == "SAT":
        np.savez(Path(out_dir) / f"FOUND_11_2_5_{tag}.npz", X=res.X, Z=res.Z)
    return {
        "cls_idx": cls_idx,
        "orb_idx": orb_idx,
        "status": res.status,
        "lrat_verified": res.lrat_verified,
        "vars": res.n_vars,
        "clauses": res.n_clauses,
        "elapsed_s": res.elapsed_s,
        "lrat_s": res.lrat_elapsed_s,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--indices", type=str, default="")
    ap.add_argument("--orbit-aut-min", type=int, default=16)
    ap.add_argument("--save-lrat", action="store_true")
    args = ap.parse_args()

    cache = np.load("results/qutrit_lc_cache_11_2_5.npz")
    classes = cache["cls6_d2"]
    indices = [int(x) for x in args.indices.split(",") if x.strip()] if args.indices else list(range(len(classes)))

    out_dir = Path("results/proof_pure_11_2_5_u5")
    out_dir.mkdir(parents=True, exist_ok=True)

    todo = []
    done_cnt = 0
    for idx in indices:
        ckpt = out_dir / f"class_{idx:03d}.json"
        if ckpt.exists():
            data = json.loads(ckpt.read_text())
            if data.get("verified_unsat") or data.get("found_sat"):
                done_cnt += 1
                continue
        todo.append(idx)

    print(f"u=5: {len(indices)} requested, {done_cnt} already checkpointed, {len(todo)} todo", flush=True)
    if not todo:
        return

    t_all = time.time()

    # Classify todo by |Aut(G0) x {-I}| so high-Aut classes try Stage 2A first then orbit-split if SAT_2A,
    # while low-Aut classes run full monolithic Stage 2A + 2B directly in parallel across 6 cores!
    tasks_pass1 = []
    aut_orders: dict[int, int] = {}
    for idx in todo:
        gm, _ = quotient_aut_group(classes[idx])
        aut_orders[idx] = len(gm)
        stage2a_only = len(gm) >= args.orbit_aut_min
        tasks_pass1.append((idx, classes[idx], stage2a_only, str(out_dir), args.save_lrat))

    need_orbit_split = []
    done_now = 0
    with mp.Pool(args.workers) as pool:
        for r in pool.imap_unordered(_solve_class_monolithic, tasks_pass1):
            idx = r["idx"]
            st = r["status"]
            if st == "SAT":
                print(f"!!! JACKPOT: FOUND PURE [[11, 2, 5]]_3 at u=5 class #{idx} !!!", flush=True)
                (out_dir / f"class_{idx:03d}.json").write_text(json.dumps({
                    "u": 5, "idx": idx, "mode": "monolithic_full_su",
                    "verified_unsat": False, "found_sat": True, "status": st,
                    "elapsed_s": r["elapsed_s"],
                }, indent=2))
                return
            if st == "SAT_2A":
                need_orbit_split.append(idx)
                print(f"  [Pass 1] u=5 #{idx:3d} (|G|={aut_orders[idx]:3d}): SAT_2A in {r['elapsed_s']:.1f}s -> queued for orbit-split", flush=True)
            else:
                assert r["lrat_verified"], f"Verification failed on u=5 #{idx}: {r}"
                done_now += 1
                (out_dir / f"class_{idx:03d}.json").write_text(json.dumps({
                    "u": 5, "idx": idx, "mode": "monolithic_full_su",
                    "aut_order": aut_orders[idx],
                    "verified_unsat": True, "found_sat": False,
                    "status": st, "elapsed_s": r["elapsed_s"], "lrat_s": r["lrat_s"],
                    "vars": r["vars"], "clauses": r["clauses"],
                }, indent=2))
                if r["elapsed_s"] >= 5.0 or done_now % 20 == 0:
                    print(
                        f"  [Pass 1: {done_now:3d}/{len(todo):3d}] u=5 #{idx:3d} (|G|={aut_orders[idx]:3d}): "
                        f"{st} in {r['elapsed_s']:.1f}s (lrat={r['lrat_s']:.1f}s)",
                        flush=True,
                    )

    print(f"\nPass 1 complete in {time.time()-t_all:.1f}s: {done_now} verified, {len(need_orbit_split)} high-Aut need orbit-split: {sorted(need_orbit_split)}", flush=True)

    # Pass 2: Orbit-split any high-Aut SAT_2A survivors!
    if need_orbit_split:
        with mp.Pool(args.workers) as pool:
            for pos, idx in enumerate(sorted(need_orbit_split)):
                tc0 = time.time()
                G0 = classes[idx]
                gm, fc = quotient_aut_group(G0)
                reps, _ = compute_quotient_orbits(gm, len(fc))
                n_orb = len(reps)
                otasks = [(idx, oi, G0, reps[oi], str(out_dir), args.save_lrat) for oi in range(n_orb)]
                counts: dict[str, int] = {}
                orb_res = []
                found_sat = False
                for r in pool.imap_unordered(_solve_orbit_u5, otasks):
                    orb_res.append(r)
                    counts[r["status"]] = counts.get(r["status"], 0) + 1
                    if r["status"] == "SAT":
                        found_sat = True
                        print(f"!!! JACKPOT: FOUND PURE [[11, 2, 5]]_3 at u=5 #{idx} orbit {r['orb_idx']} !!!", flush=True)
                all_v = (not found_sat) and all(r["lrat_verified"] for r in orb_res) and len(orb_res) == n_orb
                assert found_sat or all_v
                dt = time.time() - tc0
                (out_dir / f"class_{idx:03d}.json").write_text(json.dumps({
                    "u": 5, "idx": idx, "mode": "orbit_split_full_su",
                    "aut_order": len(gm), "n_orbits": n_orb,
                    "verified_unsat": all_v, "found_sat": found_sat,
                    "counts": counts, "elapsed_s": dt,
                    "total_lrat_s": sum(r["lrat_s"] for r in orb_res),
                }, indent=2))
                print(f"  [Pass 2: {pos+1}/{len(need_orbit_split)}] u=5 #{idx:3d} (|G|={len(gm):3d}, {n_orb} orbs): {'SAT!!!' if found_sat else 'UNSAT_VERIFIED'} in {dt:.1f}s | {counts}", flush=True)
                if found_sat:
                    return

    print(f"\nALL REQUESTED u=5 CLASSES COMPLETE in {time.time()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
