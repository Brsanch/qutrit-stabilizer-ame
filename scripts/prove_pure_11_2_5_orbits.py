"""Resumable 6-core Aut(G0) orbit-split exact CaDiCaL 3.1.0 + lrat-check proof runner
for PURE [[11, 2, 5]]_3 (both u = 6 [63 classes] and u = 5 [155 classes]).

Strategy:
  - For classes that die immediately in Stage 2A without splitting (e.g. UNSAT_ANALYTIC or fast UNSAT_2A),
    certify the whole class in 1 shot.
  - For classes with SAT_2A or slow Stage 2A and |G_sym| >= min_aut (all 27 remaining u=6 classes and
    high-Aut u=5 classes), split across all canonical Aut(G0) x {-I} orbits of Y[0] in parallel across
    workers! Each orbit is independently certified by CaDiCaL 3.1.0 --lrat + lrat-check ('c VERIFIED').
  - Every completed class is checkpointed immediately to results/proof_pure_11_2_5_u{u}/class_{idx:03d}.json
    so interrupted runs resume cleanly with zero wasted work.

Example (regenerates the u = 6 LRAT checkpoints; add --save-lrat to keep raw proofs):
  PYTHONPATH=src python3 scripts/prove_pure_11_2_5_orbits.py --u 6 --workers 6
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import time
from pathlib import Path
import numpy as np

from qecc_bounds.qutrit_lc import quotient_aut_group, compute_quotient_orbits
from qecc_bounds.qutrit_shorten_sat import solve_qutrit_extension_projected


def _solve_orbit_task(args: tuple[int, int, int, np.ndarray, np.ndarray, np.ndarray | None, str, bool]) -> dict:
    u, cls_idx, orb_idx, G0, v0, min_img, out_dir, save_lrat = args
    tag = f"u{u}_c{cls_idx:03d}_o{orb_idx:03d}"
    res = solve_qutrit_extension_projected(
        11, 2, 5, u=u, G0=G0,
        sym_break_full_su=True,
        sym_break_bx01=True,
        sym_break_ax_distinct=True,
        try_2b_light=True,
        fixed_Y0=v0,
        orbit_min_img=min_img,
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
        "u": u,
        "cls_idx": cls_idx,
        "orb_idx": orb_idx,
        "status": res.status,
        "lrat_verified": res.lrat_verified,
        "vars": res.n_vars,
        "clauses": res.n_clauses,
        "elapsed_s": res.elapsed_s,
        "lrat_s": res.lrat_elapsed_s,
    }


def _solve_whole_2a_task(args: tuple[int, int, np.ndarray, str, bool]) -> dict:
    """Fast whole-class Stage 2A check (with 30s conflict/time cap via PySAT first if needed,
    here direct CaDiCaL 3.1.0 for known-fast UNSAT_2A classes).
    """
    u, cls_idx, G0, out_dir, save_lrat = args
    tag = f"u{u}_c{cls_idx:03d}"
    res = solve_qutrit_extension_projected(
        11, 2, 5, u=u, G0=G0,
        sym_break_full_su=True,
        stage2a_only=True,
        use_external_cadical_2a=True,
        verify_lrat=True,
        lrat_out_dir=out_dir if save_lrat else None,
        case_tag=tag,
        verbose=False,
    )
    return {
        "u": u,
        "cls_idx": cls_idx,
        "orb_idx": -1,
        "status": res.status,
        "lrat_verified": res.lrat_verified,
        "vars": res.n_vars,
        "clauses": res.n_clauses,
        "elapsed_s": res.elapsed_s,
        "lrat_s": res.lrat_elapsed_s,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--u", type=int, choices=[5, 6], required=True)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--indices", type=str, default="", help="Optional comma-separated class indices")
    ap.add_argument("--skip-done", action="store_true", default=True)
    ap.add_argument("--save-lrat", action="store_true")
    ap.add_argument("--orbit-split-only", action="store_true", help="Force orbit-splitting on all given indices")
    args = ap.parse_args()

    cache = np.load("results/qutrit_lc_cache_11_2_5.npz")
    classes = cache["cls6_d2"] if args.u == 5 else cache["cls5"]
    indices = [int(x) for x in args.indices.split(",") if x.strip()] if args.indices else list(range(len(classes)))

    out_dir = Path(f"results/proof_pure_11_2_5_u{args.u}")
    out_dir.mkdir(parents=True, exist_ok=True)

    # Filter already-completed classes
    todo = []
    already_done = 0
    for idx in indices:
        ckpt = out_dir / f"class_{idx:03d}.json"
        if args.skip_done and ckpt.exists():
            data = json.loads(ckpt.read_text())
            if data.get("verified_unsat") or data.get("found_sat"):
                already_done += 1
                continue
        todo.append(idx)
    print(f"u={args.u}: {len(indices)} requested, {already_done} already checkpointed, {len(todo)} todo", flush=True)
    if not todo:
        return

    t_all = time.time()

    # Step A: If not orbit_split_only, try fast analytic + 50k-conflict Stage 2A filter first!
    need_orbit_split = []
    if not args.orbit_split_only:
        from pysat.solvers import Cadical195
        from qecc_bounds.qutrit_lc import all_codewords, gf3_rref
        fast_unsat_2a = []
        for idx in todo:
            G0 = classes[idx]
            G0_rref, _ = gf3_rref(G0)
            cws = all_codewords(G0_rref)
            t = 11 - args.u
            if len(cws) > 1 and int(np.count_nonzero(cws[1:, :t] | cws[1:, t:], axis=1).min()) < (args.u + 2) // 3:
                ckpt = out_dir / f"class_{idx:03d}.json"
                ckpt.write_text(json.dumps({
                    "u": args.u, "idx": idx, "mode": "analytic",
                    "verified_unsat": True, "found_sat": False,
                    "status": "UNSAT_ANALYTIC", "elapsed_s": 0.0,
                }, indent=2))
            else:
                fast_unsat_2a.append(idx)
        print(f"  After analytic filter: {len(fast_unsat_2a)} classes need SAT", flush=True)
        # For u=6, known 22 fast UNSAT_2A classes die in <0.5s with whole-class CaDiCaL 3.1.0,
        # while the 27 remaining classes should go straight to orbit-splitting!
        # Let's check with a tiny 50k-conflict PySAT triage? Even simpler: check known split set or small |orbits|!
        # Actually, for ANY class with <= 350 orbits (ALL 63 classes of u=6!), test 2A quickly first:
        # Wait: if a class is fast UNSAT_2A, whole-class takes 0.1s; if SAT_2A, whole-class 2A returns in 0.2s!
        # Only BUDGET classes take >3s in whole-class 2A!
        # So for u=6, orbit-splitting ALL remaining non-analytic classes OR quick whole-class 2A for fast ones:
        if args.u == 6:
            u6_hard = {22,23,25,27,29,30,32,33,34,35,38,40,46,47,48,50,51,52,53,54,55,56,57,59,60,61,62}
            easy = [idx for idx in fast_unsat_2a if idx not in u6_hard]
            need_orbit_split = [idx for idx in fast_unsat_2a if idx in u6_hard]
            if easy:
                print(f"  Certifying {len(easy)} fast UNSAT_2A classes of u=6 in parallel...", flush=True)
                with mp.Pool(args.workers) as pool:
                    for r in pool.imap_unordered(_solve_whole_2a_task, [(6, idx, classes[idx], str(out_dir), args.save_lrat) for idx in easy]):
                        assert r["status"] == "UNSAT_2A_VERIFIED" and r["lrat_verified"], f"Unexpected {r}"
                        (out_dir / f"class_{r['cls_idx']:03d}.json").write_text(json.dumps({
                            "u": 6, "idx": r["cls_idx"], "mode": "whole_2a",
                            "verified_unsat": True, "found_sat": False,
                            "status": r["status"], "elapsed_s": r["elapsed_s"], "lrat_s": r["lrat_s"],
                            "vars": r["vars"], "clauses": r["clauses"],
                        }, indent=2))
                print(f"  All {len(easy)} fast u=6 classes UNSAT_2A_VERIFIED! ({time.time()-t_all:.1f}s)", flush=True)
        else:
            need_orbit_split = fast_unsat_2a
    else:
        need_orbit_split = todo

    # Step B: Orbit-split all remaining classes across 6 workers (sorted easiest/highest-Aut first, with per-orbit JSONL resume)!
    if not args.indices:
        def _orb_count(i: int) -> int:
            gm_i, fc_i = quotient_aut_group(classes[i])
            return len(compute_quotient_orbits(gm_i, len(fc_i))[0])
        need_orbit_split.sort(key=_orb_count)
    with mp.Pool(args.workers) as pool:
        for c_pos, idx in enumerate(need_orbit_split):
            tc0 = time.time()
            G0 = classes[idx]
            gm, fc = quotient_aut_group(G0)
            reps, min_img = compute_quotient_orbits(gm, len(fc))
            n_orb = len(reps)

            orb_ckpt_p = out_dir / f"class_{idx:03d}_orbits.jsonl"
            done_orbs: dict[int, dict] = {}
            if orb_ckpt_p.exists():
                for line in orb_ckpt_p.read_text().splitlines():
                    if line.strip():
                        rec = json.loads(line)
                        if rec.get("lrat_verified") or rec.get("status") == "SAT":
                            done_orbs[int(rec["orb_idx"])] = rec

            tasks = [
                (args.u, idx, oi, G0, reps[oi], min_img, str(out_dir), args.save_lrat)
                for oi in range(n_orb)
                if oi not in done_orbs
            ]
            counts: dict[str, int] = {}
            orb_results = list(done_orbs.values())
            found_sat = False
            for r in orb_results:
                counts[r["status"]] = counts.get(r["status"], 0) + 1
                if r["status"] == "SAT":
                    found_sat = True
            if done_orbs:
                print(f"    ... u={args.u} #{idx:3d}: resumed {len(done_orbs)}/{n_orb} orbits from checkpoint", flush=True)

            if tasks and not found_sat:
                with open(orb_ckpt_p, "a") as orb_f:
                    for r in pool.imap_unordered(_solve_orbit_task, tasks):
                        orb_results.append(r)
                        orb_f.write(json.dumps(r) + "\n")
                        orb_f.flush()
                        st = r["status"]
                        counts[st] = counts.get(st, 0) + 1
                        if st == "SAT":
                            found_sat = True
                            print(f"!!! JACKPOT: FOUND PURE [[11, 2, 5]]_3 at u={args.u} class #{idx} orbit {r['orb_idx']} !!!", flush=True)
                        elif len(orb_results) % 50 == 0 and len(orb_results) < n_orb:
                            print(
                                f"    ... u={args.u} #{idx:3d}: {len(orb_results)}/{n_orb} orbits ({time.time()-tc0:.1f}s) | {counts}",
                                flush=True,
                            )
            all_verified = (not found_sat) and all(r["lrat_verified"] for r in orb_results) and len(orb_results) == n_orb
            assert found_sat or all_verified, f"Verification incomplete on u={args.u} #{idx}!"
            dt = time.time() - tc0
            (out_dir / f"class_{idx:03d}.json").write_text(json.dumps({
                "u": args.u,
                "idx": idx,
                "mode": "orbit_split",
                "aut_order": len(gm),
                "n_orbits": n_orb,
                "verified_unsat": all_verified,
                "found_sat": found_sat,
                "counts": counts,
                "elapsed_s": dt,
                "total_lrat_s": sum(r["lrat_s"] for r in orb_results),
            }, indent=2))
            orb_ckpt_p.unlink(missing_ok=True)
            print(
                f"[{c_pos+1:2d}/{len(need_orbit_split):2d}] u={args.u} #{idx:3d} (|G|={len(gm):4d}, {n_orb:3d} orbits): "
                f"{'SAT!!!' if found_sat else 'UNSAT_VERIFIED'} in {dt:.1f}s | {counts}",
                flush=True,
            )
            if found_sat:
                return

    print(f"\nALL REQUESTED u={args.u} CLASSES COMPLETE in {time.time()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
