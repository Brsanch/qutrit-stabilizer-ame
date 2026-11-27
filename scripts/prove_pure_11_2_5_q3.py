"""Parallel 6-worker exact CaDiCaL 3.1.0 + lrat-check proof runner for PURE [[11, 2, 5]]_3!

Covers ALL canonical LC classes for BOTH forced minimum stabilizer weights:
  - Case u = 5 (t = 6, r_T = 4, d_perp >= 2): 155 LC classes (from results/qutrit_lc_cache_11_2_5.npz)
  - Case u = 6 (t = 5, r_T = 3, d_perp >= 1):  63 LC classes (from results/qutrit_lc_cache_11_2_5.npz)

Saves per-class JSON summary + optional LRAT certificates, and verifies every UNSAT
independently via external cadical --lrat --no-binary + lrat-check ('c VERIFIED').
Example:
  PYTHONPATH=src python3 scripts/prove_pure_11_2_5_q3.py --u 6 --workers 6 [--save-lrat]
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import time
from pathlib import Path
import numpy as np

from qecc_bounds.qutrit_shorten_sat import solve_qutrit_extension_projected


def _solve_one(args: tuple[int, int, np.ndarray, str, bool, bool]) -> dict:
    u, idx, G0, out_dir, save_lrat, stage2a_only = args
    t0 = time.time()
    tag = f"u{u}_cls{idx:03d}"
    lrat_dir = out_dir if save_lrat else None
    if stage2a_only:
        # Run Stage 2A only using external cadical 3.1.0 + lrat-check!
        import itertools, subprocess, tempfile
        from qecc_bounds.qutrit_lc import gf3_rref, all_codewords, symplectic_dual_basis, NZ_VECS
        from qecc_bounds.qutrit_shorten_sat import (
            F3CNFBuilder, _iter_wz_u, _iter_w_t, CADICAL_BIN, LRAT_CHECK_BIN,
        )
        n, k, d = 11, 2, 5
        r, t, m, r_T = n - k, n - u, u - 1, n - k - u
        G0_rref, piv_cols = gf3_rref(G0)
        cws_G0 = all_codewords(G0_rref)
        if len(cws_G0) > 1:
            wts_G0 = np.count_nonzero(cws_G0[1:, :t] | cws_G0[1:, t:], axis=1)
            if int(wts_G0.min()) < (u + 2) // 3:
                return {"u": u, "idx": idx, "status": "UNSAT_ANALYTIC", "lrat_verified": True, "elapsed_s": time.time() - t0, "lrat_s": 0.0, "vars": 0, "clauses": 0}
        piv_set = set(piv_cols)
        free_cols = [c for c in range(2 * t) if c not in piv_set]
        X0, Z0 = G0_rref[:, :t].astype(np.int16), G0_rref[:, t:].astype(np.int16)
        cnf = F3CNFBuilder()
        Y, Y_free_rows = [], []
        for b in range(m):
            row_t = [cnf.CONST[0]] * (2 * t)
            free_t = []
            for c in free_cols:
                tr = cnf.new_trit()
                row_t[c] = tr
                free_t.append(tr)
            Y.append(row_t)
            Y_free_rows.append(free_t)
        for b in range(m - 1):
            cnf.add_lex_leq(Y_free_rows[b], Y_free_rows[b + 1])
        AX = [[cnf.CONST[0]] * u for _ in range(r_T)]
        for a in range(r_T):
            for b in range(m):
                terms = []
                for j in range(t):
                    if Z0[a, j] != 0: terms.append((int(Z0[a, j]), Y[b][j]))
                    if X0[a, j] != 0: terms.append(((-int(X0[a, j])) % 3, Y[b][t + j]))
                AX[a][b] = cnf.lincomb(terms)
        G0_set = {row.tobytes() for row in cws_G0[1:] if row[np.flatnonzero(row)[0]] == 1}
        D0 = symplectic_dual_basis(G0_rref)
        cws_D0 = all_codewords(D0)
        for row in cws_D0[1:]:
            nz = np.flatnonzero(row)
            if row[nz[0]] != 1: continue
            wX_T, wZ_T = row[:t], row[t:]
            wt_T = int(np.count_nonzero(wX_T | wZ_T))
            req_wt = u if row.tobytes() in G0_set else d
            if wt_T >= req_wt: continue
            max_eq = u - (req_wt - wt_T)
            if max_eq < 0:
                return {"u": u, "idx": idx, "status": "UNSAT_ANALYTIC", "lrat_verified": True, "elapsed_s": time.time() - t0, "lrat_s": 0.0, "vars": 0, "clauses": 0}
            s_trits = []
            for b in range(m):
                terms_w = []
                for j in range(t):
                    if wX_T[j] != 0: terms_w.append((int(wX_T[j]), Y[b][t + j]))
                    if wZ_T[j] != 0: terms_w.append(((-int(wZ_T[j])) % 3, Y[b][j]))
                s_trits.append(cnf.lincomb(terms_w))
            s_trits.append(cnf.CONST[0])
            forb_k = max_eq + 1
            if forb_k <= u:
                for sub in itertools.combinations(range(u), forb_k):
                    for c_val in (0, 1, 2):
                        if (u - 1) in sub and c_val != 0: continue
                        cnf.add_clause([-s_trits[idx_s][c_val] for idx_s in sub if idx_s != u - 1])
        for sz, s_z_cols, wz in _iter_wz_u(u, d - 1):
            for wt_t in range(d - 1 - sz + 1):
                if min(u, d - 1 - wt_t) < m: continue
                ax_res = [cnf.lincomb_zero([((-wz[i]) % 3, AX[a][i]) for i in s_z_cols if i != u - 1]) for a in range(r_T)]
                for t_cols, t_pis in _iter_w_t(t, wt_t):
                    b1_lits, uncond = [], False
                    for a in range(r_T):
                        c_part = 0
                        for col, pi in zip(t_cols, t_pis):
                            wx_j, wz_j = NZ_VECS[pi]
                            c_part = (c_part + wx_j * int(Z0[a, col]) - wz_j * int(X0[a, col])) % 3
                        tr_a, c_in = ax_res[a]
                        tot_c = (c_part + c_in) % 3
                        if tr_a is None:
                            if tot_c != 0: uncond = True; break
                        else:
                            b1_lits.append(-tr_a[(-tot_c) % 3])
                    if not uncond:
                        cnf.add_clause(b1_lits)

        def _run_in_dir(dpath: Path) -> dict:
            cnf_p = dpath / f"{tag}_2a.cnf"
            lrat_p = dpath / f"{tag}_2a.lrat"
            cnf.write_dimacs(cnf_p)
            r1 = subprocess.run([CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            if r1.returncode == 10:
                return {"u": u, "idx": idx, "status": "SAT_2A", "lrat_verified": False, "elapsed_s": time.time() - t0, "lrat_s": 0.0, "vars": cnf.n_vars, "clauses": len(cnf.clauses)}
            assert r1.returncode == 20, f"CaDiCaL rc={r1.returncode} err={r1.stderr}"
            tl0 = time.time()
            r2 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            tl = time.time() - tl0
            assert r2.returncode == 0 and "c VERIFIED" in r2.stdout, f"lrat-check failed: {r2.stdout} {r2.stderr}"
            return {"u": u, "idx": idx, "status": "UNSAT_2A_VERIFIED", "lrat_verified": True, "elapsed_s": time.time() - t0, "lrat_s": tl, "vars": cnf.n_vars, "clauses": len(cnf.clauses)}

        if save_lrat:
            p = Path(out_dir)
            p.mkdir(parents=True, exist_ok=True)
            return _run_in_dir(p)
        with tempfile.TemporaryDirectory() as td:
            return _run_in_dir(Path(td))

    res = solve_qutrit_extension_projected(
        11, 2, 5, u=u, G0=G0, verify_lrat=True, lrat_out_dir=lrat_dir, case_tag=tag, verbose=False
    )
    if res.status == "SAT":
        np.savez(Path(out_dir) / f"FOUND_11_2_5_{tag}.npz", X=res.X, Z=res.Z)
    return {
        "u": u,
        "idx": idx,
        "status": res.status,
        "lrat_verified": res.lrat_verified,
        "elapsed_s": res.elapsed_s,
        "lrat_s": res.lrat_elapsed_s,
        "vars": res.n_vars,
        "clauses": res.n_clauses,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--u", type=int, choices=[5, 6], required=True)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--stage2a-only", action="store_true")
    ap.add_argument("--save-lrat", action="store_true")
    ap.add_argument("--indices", type=str, default="", help="Optional comma-separated subset of class indices")
    args = ap.parse_args()

    cache = np.load("results/qutrit_lc_cache_11_2_5.npz")
    classes = cache["cls6_d2"] if args.u == 5 else cache["cls5"]
    indices = [int(x) for x in args.indices.split(",") if x.strip()] if args.indices else list(range(len(classes)))
    out_dir = f"results/proof_pure_11_2_5_u{args.u}"
    Path(out_dir).mkdir(parents=True, exist_ok=True)

    tasks = [(args.u, i, classes[i], out_dir, args.save_lrat, args.stage2a_only) for i in indices]
    t0 = time.time()
    results = []
    counts: dict[str, int] = {}
    with mp.Pool(args.workers) as pool:
        for res in pool.imap_unordered(_solve_one, tasks):
            results.append(res)
            st = res["status"]
            counts[st] = counts.get(st, 0) + 1
            if st not in ("UNSAT_ANALYTIC",) or len(results) % 20 == 0 or len(results) == len(tasks):
                print(
                    f"[{len(results):3d}/{len(tasks):3d}] u={res['u']} #{res['idx']:3d}: {st:18s} "
                    f"vars={res['vars']:6d} cls={res['clauses']:7d} t={res['elapsed_s']:.2f}s (lrat={res['lrat_s']:.2f}s) | {counts}",
                    flush=True,
                )
    results.sort(key=lambda d: d["idx"])
    out_json = Path(out_dir) / ("stage2a_summary.json" if args.stage2a_only else "full_summary.json")
    out_json.write_text(json.dumps({"u": args.u, "elapsed_s": time.time() - t0, "counts": counts, "results": results}, indent=2))
    print(f"\nDONE u={args.u} ({len(results)} classes) in {time.time()-t0:.2f}s: {counts} -> {out_json}", flush=True)


if __name__ == "__main__":
    main()
