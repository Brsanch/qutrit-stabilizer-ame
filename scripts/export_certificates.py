"""Export and independently verify all archivable exact certificates for Theorems 1 and 2:
  1. results/certificates/farkas_11_2_5.json.gz:
       All 29 exact arbitrary-precision integer Farkas duals (y_eq, y_ub) for Theorem 1
       (3 for u = 1 and u >= 7, 22 for Lemma 1, 4 for Subcase 4B), verified via pure-Python verify_farkas_exact.
  2. results/certificates/subcase4b_lrat.tar.xz:
       All 9 Subcase 4B CNF+LRAT proofs (5 unsatisfiable classes + 4 exhaustion-completeness
       proofs certifying that no supercodes exist beyond the 1,872 enumerated solutions).
  3. results/certificates/ame_15_3_bx_lrat.tar.xz:
       All 155 B_X CNF+LRAT proofs for Theorem 2 (stabilizer AME(15, 3)), across all 11
       surviving LC classes of [[7, 0, >=3]]_3.

Every archived CNF+LRAT proof is checked with lrat-check and with the formally verified
CakeML proof checker cake_lpr (required; the exporter aborts if cake_lpr is not found).

Run:
  PYTHONPATH=src python3 scripts/export_certificates.py --workers 6
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import time

import numpy as np
from pysat.solvers import Cadical195

from qecc_bounds.ame_odd_exact import load_ame_odd_lib, solve_ame_odd_class
from qecc_bounds.enumerators import hamming_macwilliams_matrix, hamming_shadow_matrix
from qecc_bounds.farkas import find_farkas_certificate, verify_farkas_exact
from qecc_bounds.impure_11_2_5 import (
    build_exact_s0_hrx_lp,
    build_subcase4b_D_cnf,
    check_gluing_necessary,
    symp_form_f3,
)
from qecc_bounds.qutrit_lc import (
    all_codewords,
    enumerate_self_orthogonal_qutrit_classes,
    gf3_rref,
    symplectic_dual_basis,
)
from qecc_bounds.qutrit_shorten_sat import CADICAL_BIN, LRAT_CHECK_BIN


def find_cake_lpr() -> str | None:
    env_p = os.environ.get("CAKE_LPR_BIN")
    if env_p and Path(env_p).exists():
        return env_p
    on_path = shutil.which("cake_lpr")
    if on_path:
        return on_path
    local = Path.home() / ".local/bin/cake_lpr"
    return str(local) if local.exists() else None


def require_cake_lpr() -> str:
    """Return the cake_lpr binary or abort loudly (never skip the verified check silently)."""
    cake_bin = find_cake_lpr()
    if cake_bin is None:
        raise SystemExit(
            "ERROR: cake_lpr not found (set CAKE_LPR_BIN or put cake_lpr on PATH; build it from "
            "https://github.com/tanyongkiam/cake_lpr). Refusing to continue without the formally "
            "verified LRAT checker."
        )
    return cake_bin


def build_slr_1d_lp(n: int, k: int, d: int, q: int, zero_weights: list[int]):
    n_vars = n + 1
    K = hamming_macwilliams_matrix(n, q)
    S = hamming_shadow_matrix(n, q)
    scale = Fraction(q ** k, q ** n)
    A_eq: list[list[Fraction]] = []
    b_eq: list[Fraction] = []
    A_ub: list[list[Fraction]] = []
    b_ub: list[Fraction] = []
    r0 = [Fraction(0)] * n_vars
    r0[0] = Fraction(1)
    A_eq.append(r0)
    b_eq.append(Fraction(1))
    A_eq.append([Fraction(1)] * n_vars)
    b_eq.append(Fraction(q ** (n - k)))
    for w in zero_weights:
        rw = [Fraction(0)] * n_vars
        rw[w] = Fraction(1)
        A_eq.append(rw)
        b_eq.append(Fraction(0))
    for j in range(n + 1):
        br = [K[j][i] * scale for i in range(n + 1)]
        br[j] -= Fraction(1)
        if j < d:
            A_eq.append(br)
            b_eq.append(Fraction(0))
        else:
            A_ub.append([-v for v in br])
            b_ub.append(Fraction(0))
        A_ub.append([-S[j][i] * scale for i in range(n + 1)])
        b_ub.append(Fraction(0))
    return A_eq, b_eq, A_ub, b_ub, n_vars


def sparse_int_encode(vec: list[int]) -> list[list]:
    return [[i, str(v)] for i, v in enumerate(vec) if v != 0]


def export_farkas_29(out_path: Path) -> None:
    t0 = time.time()
    cls2 = enumerate_self_orthogonal_qutrit_classes(7, max_r=2)[2]
    wt_profiles: dict[int, list[int]] = {}
    for idx in (49, 40, 46, 43, 54):
        cws = all_codewords(cls2[idx])
        wt_profiles[idx] = [
            int(c) for c in np.bincount(np.count_nonzero(cws[:, :7] | cws[:, 7:], axis=1), minlength=8)
        ]

    records = []

    # 1. Stage-1 1D SLR (2 certs) + u=1 S0-HRx (1 cert)
    for name, spec in [
        ("u1_truncated_10_2_5_slr", dict(kind="slr_1d", n=10, k=2, d=5, q=3, zero_weights=[])),
        ("u_ge7_A1_to_A6_zero", dict(kind="slr_1d", n=11, k=2, d=5, q=3, zero_weights=[1, 2, 3, 4, 5, 6])),
    ]:
        A_eq, b_eq, A_ub, b_ub, n_vars = build_slr_1d_lp(
            spec["n"], spec["k"], spec["d"], spec["q"], spec["zero_weights"]
        )
        st, cert = find_farkas_certificate(A_eq, b_eq, A_ub, b_ub, n_vars)
        assert st == "INFEASIBLE_CERTIFIED" and cert is not None
        ok, rhs_dot, min_col = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, cert.y_eq, cert.y_ub, n_vars)
        assert ok and rhs_dot < 0 and min_col >= 0
        records.append({
            "name": name,
            "spec": spec,
            "n_eq": len(A_eq),
            "n_ub": len(A_ub),
            "y_eq_sparse": sparse_int_encode(cert.y_eq),
            "y_ub_sparse": sparse_int_encode(cert.y_ub),
            "rhs_dot": str(rhs_dot),
            "min_col": str(min_col),
        })

    # 2. All 27 S0-enhanced H x R_X(u) certs (1 for u=1, 22 for Lemma 1, 4 for Subcase 4B)
    s0_jobs = [
        ("u1_rT8_s0_hrx", dict(n=11, k=2, d=5, u=1, r_T=8)),
        ("u2_rT7", dict(n=11, k=2, d=5, u=2, r_T=7, add_s0_cuts=False)),
        ("u2_rT8", dict(n=11, k=2, d=5, u=2, r_T=8, add_s0_cuts=False)),
        ("u2_rT6_aS0_w1", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=[1, 1])),
        ("u2_rT6_aS0_w2", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=[2, 1])),
        ("u2_rT6_aS0_w3", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=[3, 1])),
        ("u2_rT6_aS0_w4", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=[4, 1])),
        ("u2_rT6_aS0_w5", dict(n=11, k=2, d=5, u=2, r_T=6, min_a_s0_lb=[5, 1])),
        ("u3_rT5", dict(n=11, k=2, d=5, u=3, r_T=5, add_s0_cuts=False)),
        ("u3_rT6", dict(n=11, k=2, d=5, u=3, r_T=6, add_s0_cuts=False)),
        ("u3_rT7", dict(n=11, k=2, d=5, u=3, r_T=7, add_s0_cuts=False)),
        ("u3_rT4_aS0_w1", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=[1, 1])),
        ("u3_rT4_aS0_w2", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=[2, 1])),
        ("u3_rT4_aS0_w3_ge2", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=[3, 2])),
        ("u3_rT4_aS0_w4_ge2", dict(n=11, k=2, d=5, u=3, r_T=4, min_a_s0_lb=[4, 2])),
        ("u4_rT3", dict(n=11, k=2, d=5, u=4, r_T=3, add_s0_cuts=False)),
        ("u4_rT4", dict(n=11, k=2, d=5, u=4, r_T=4, add_s0_cuts=False)),
        ("u4_rT5", dict(n=11, k=2, d=5, u=4, r_T=5, add_s0_cuts=False)),
        ("u4_rT6", dict(n=11, k=2, d=5, u=4, r_T=6, add_s0_cuts=False)),
        ("u4_rT2_aS0_w1", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=[1, 1])),
        ("u4_rT2_aS0_w2", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=[2, 1])),
        ("u4_rT2_aS0_w3", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=[3, 1])),
        ("u4_rT2_aS0_w4_ge6", dict(n=11, k=2, d=5, u=4, r_T=2, min_a_s0_lb=[4, 6])),
        ("u4_4b_cls49", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[49])),
        ("u4_4b_cls40", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[40])),
        ("u4_4b_cls46", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[46])),
        ("u4_4b_cls43_54", dict(n=11, k=2, d=5, u=4, r_T=2, fixed_a_s0=wt_profiles[43])),
    ]
    for name, kw in s0_jobs:
        kw_call = dict(kw)
        if "min_a_s0_lb" in kw_call:
            kw_call["min_a_s0_lb"] = tuple(kw_call["min_a_s0_lb"])
        A_eq, b_eq, A_ub, b_ub, n_vars = build_exact_s0_hrx_lp(**kw_call)
        st, cert = find_farkas_certificate(A_eq, b_eq, A_ub, b_ub, n_vars)
        assert st == "INFEASIBLE_CERTIFIED" and cert is not None, f"Failed {name}: {st}"
        ok, rhs_dot, min_col = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, cert.y_eq, cert.y_ub, n_vars)
        assert ok and rhs_dot < 0 and min_col >= 0
        records.append({
            "name": name,
            "spec": {"kind": "s0_hrx", **kw},
            "n_eq": len(A_eq),
            "n_ub": len(A_ub),
            "y_eq_sparse": sparse_int_encode(cert.y_eq),
            "y_ub_sparse": sparse_int_encode(cert.y_ub),
            "rhs_dot": str(rhs_dot),
            "min_col": str(min_col),
        })

    assert len(records) == 29
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(out_path, "wt", encoding="utf-8") as f:
        json.dump({"count": len(records), "certificates": records}, f)
    print(f"[1/3] Exported & verified 29/29 exact integer Farkas duals -> {out_path} ({out_path.stat().st_size/1024:.1f} KB, {time.time()-t0:.1f}s)", flush=True)


def check_cnf_lrat(cnf_p: Path, lrat_p: Path, cake_bin: str | None) -> tuple[bool, bool]:
    r1 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
    ok_lrat = r1.returncode == 0 and "c VERIFIED" in r1.stdout
    ok_cake = False
    if cake_bin:
        r2 = subprocess.run([cake_bin, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
        ok_cake = r2.returncode == 0 and "s VERIFIED UNSAT" in r2.stdout
    return ok_lrat, ok_cake


def export_subcase4b_lrat(out_tar: Path, cake_bin: str | None) -> None:
    t0 = time.time()
    cls2 = enumerate_self_orthogonal_qutrit_classes(7, max_r=2)[2]
    cake_ok = 0
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        # 5 dead classes
        for idx in (41, 42, 44, 47, 53):
            cnf, _ = build_subcase4b_D_cnf(cls2[idx], break_t4_shear=False)
            cnf_p = td_p / f"cls_{idx:02d}_unsat.cnf"
            lrat_p = td_p / f"cls_{idx:02d}_unsat.lrat"
            cnf.write_dimacs(cnf_p)
            r = subprocess.run([CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            assert r.returncode == 20
            ok_l, ok_c = check_cnf_lrat(cnf_p, lrat_p, cake_bin)
            assert ok_l and ok_c, f"lrat-check/cake_lpr verification failed on {cnf_p.name}"
            if ok_c:
                cake_ok += 1

        # 4 surviving classes: enumerate all supercodes, verify 0 valid gluings, AND emit LRAT
        # completeness proof for (CNF + all blocking clauses) proving ZERO additional solutions exist!
        for idx in (45, 50, 51, 55):
            G0 = cls2[idx]
            cnf, meta = build_subcase4b_D_cnf(G0, break_t4_shear=True)
            inv_ord, G0_rref = meta["inv_ord"], meta["G0_rref"]
            free_t3, K_mat, P_t4, C_vars = meta["free_t3"], meta["K_mat"], meta["P_t4"], meta["C_vars"]
            n_sols = 0
            with Cadical195(bootstrap_with=cnf.clauses) as solver:
                while solver.solve():
                    mset = {lit for lit in solver.get_model() if lit > 0}
                    n_sols += 1
                    C_vals = np.zeros((4, 6), dtype=np.int16)
                    bcl = []
                    for r_i in range(4):
                        for m_i in range(6):
                            tr = C_vars[r_i][m_i]
                            v = 0 if tr[0] in mset else (1 if tr[1] in mset else 2)
                            C_vals[r_i, m_i] = v
                            bcl.append(-tr[v])
                    solver.add_clause(bcl)
                    cnf.add_clause(bcl)

                    D_ord = np.zeros((6, 14), dtype=np.uint8)
                    D_ord[:2] = G0_rref
                    for r_i in range(4):
                        D_ord[2 + r_i, free_t3[r_i]] = 1
                        D_ord[2 + r_i, 6:] = (P_t4[r_i] + C_vals[r_i] @ K_mat) % 3
                    D0 = D_ord[:, inv_ord]
                    C_s = symplectic_dual_basis(D0)
                    rr, _ = gf3_rref(symp_form_f3(C_s, C_s))
                    if rr.shape[0] == 6:
                        ok_g, _ = check_gluing_necessary(C_s, u=4, d=5, expected_r_T=2, D0_basis=D0)
                        assert not ok_g
            cnf_p = td_p / f"cls_{idx:02d}_complete_{n_sols}.cnf"
            lrat_p = td_p / f"cls_{idx:02d}_complete_{n_sols}.lrat"
            cnf.write_dimacs(cnf_p)
            r = subprocess.run([CADICAL_BIN, "--lrat", "--no-binary", str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            assert r.returncode == 20
            ok_l, ok_c = check_cnf_lrat(cnf_p, lrat_p, cake_bin)
            assert ok_l and ok_c, f"lrat-check/cake_lpr verification failed on {cnf_p.name}"
            if ok_c:
                cake_ok += 1

        out_tar.parent.mkdir(parents=True, exist_ok=True)
        with tarfile.open(out_tar, "w:xz") as tf:
            for p in sorted(td_p.iterdir()):
                tf.add(p, arcname=p.name)
    print(f"[2/3] Exported & verified 9/9 Subcase 4B CNF+LRAT proofs (cake_lpr={cake_ok}/9) -> {out_tar} ({out_tar.stat().st_size/1024:.1f} KB, {time.time()-t0:.1f}s)", flush=True)


def _ame_worker(args):
    idx, G0_list, dump_dir_str, skip_sat = args
    G0 = np.array(G0_list, dtype=np.uint8)
    load_ame_odd_lib()
    return idx, solve_ame_odd_class(
        G0,
        8,
        use_aut=True,
        verify_lrat=not skip_sat,
        stop_on_sat=False,
        dump_lrat_dir=Path(dump_dir_str) if dump_dir_str else None,
        dump_prefix=f"cls_{idx:02d}_",
        collect_surviving=True,
        skip_sat=skip_sat,
    )


def export_ame15_surviving_y(out_json_gz: Path, workers: int) -> None:
    """Export the exact 155 surviving (cls_idx, sol_idx, w_dual_basis, Y_free) records for AME(15, 3)."""
    t0 = time.time()
    d7 = np.load("results/qutrit_lc_cache_14_0_7.npz")["cls7_d3"]
    surv_idxs = [
        idx
        for idx in range(22)
        if json.loads(Path(f"results/proof_ame_15_3/cls_{idx:02d}.json").read_text())["bx_checked"] > 0
    ]
    assert len(surv_idxs) == 11
    load_ame_odd_lib()
    all_recs = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_ame_worker, (idx, d7[idx].tolist(), "", True)) for idx in surv_idxs]
        for fut in as_completed(futs):
            idx, res = fut.result()
            for r in res["surviving_y"]:
                all_recs.append(
                    {
                        "stem": f"cls_{idx:02d}_y{r['sol_idx']:03d}",
                        "cls_idx": idx,
                        "sol_idx": r["sol_idx"],
                        "w_dual_basis": r["w_dual_basis"],
                        "Y_free": r["Y_free"],
                    }
                )
    all_recs.sort(key=lambda r: (r["cls_idx"], r["sol_idx"]))
    assert len(all_recs) == 155
    out_json_gz.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(out_json_gz, "wt", encoding="utf-8") as f:
        json.dump({"count": len(all_recs), "records": all_recs}, f)
    print(
        f"[AME-Y] Exported 155 surviving AME(15,3) dual-basis/Y records -> {out_json_gz} "
        f"({out_json_gz.stat().st_size/1024:.1f} KB, {time.time()-t0:.1f}s)",
        flush=True,
    )


def export_ame15_lrat(out_tar: Path, out_y_gz: Path, workers: int, cake_bin: str | None) -> None:
    t0 = time.time()
    d7 = np.load("results/qutrit_lc_cache_14_0_7.npz")["cls7_d3"]
    # Only the 11 classes with bx_checked > 0 need to export CNF+LRAT proofs
    surv_idxs = []
    for idx in range(22):
        rec = json.loads(Path(f"results/proof_ame_15_3/cls_{idx:02d}.json").read_text())
        if rec["bx_checked"] > 0:
            surv_idxs.append(idx)
    assert len(surv_idxs) == 11

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        load_ame_odd_lib()
        tot_lrat = 0
        all_recs = []
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_ame_worker, (idx, d7[idx].tolist(), str(td_p), False)) for idx in surv_idxs]
            for fut in as_completed(futs):
                idx, res = fut.result()
                assert res["status"] == "UNSAT_VERIFIED" and res["n_sat"] == 0
                tot_lrat += res["bx_lrat_verified"]
                for r in res["surviving_y"]:
                    all_recs.append(
                        {
                            "stem": f"cls_{idx:02d}_y{r['sol_idx']:03d}",
                            "cls_idx": idx,
                            "sol_idx": r["sol_idx"],
                            "w_dual_basis": r["w_dual_basis"],
                            "Y_free": r["Y_free"],
                        }
                    )
        assert tot_lrat == 155 and len(all_recs) == 155
        all_recs.sort(key=lambda r: (r["cls_idx"], r["sol_idx"]))
        out_y_gz.parent.mkdir(parents=True, exist_ok=True)
        with gzip.open(out_y_gz, "wt", encoding="utf-8") as f:
            json.dump({"count": len(all_recs), "records": all_recs}, f)

        cnfs = sorted(td_p.glob("*.cnf"))
        assert len(cnfs) == 155
        cake_ok = 0
        for cnf_p in cnfs:
            lrat_p = cnf_p.with_suffix(".lrat")
            ok_l, ok_c = check_cnf_lrat(cnf_p, lrat_p, cake_bin)
            assert ok_l and ok_c, f"lrat-check/cake_lpr verification failed on {cnf_p.name}"
            if ok_c:
                cake_ok += 1

        out_tar.parent.mkdir(parents=True, exist_ok=True)
        with tarfile.open(out_tar, "w:xz") as tf:
            for p in sorted(td_p.iterdir()):
                tf.add(p, arcname=p.name)
    print(f"[3/3] Exported & verified 155/155 AME(15,3) B_X CNF+LRAT proofs (cake_lpr={cake_ok}/155) -> {out_tar} ({out_tar.stat().st_size/1024:.1f} KB, {time.time()-t0:.1f}s)", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--surviving-y-only", action="store_true", help="Export only results/certificates/ame_15_3_surviving_Y.json.gz")
    args = ap.parse_args()
    cert_dir = Path("results/certificates")
    if args.surviving_y_only:
        export_ame15_surviving_y(cert_dir / "ame_15_3_surviving_Y.json.gz", args.workers)
        return
    cake_bin = require_cake_lpr()
    print(f"Certificate exporter (lrat-check={LRAT_CHECK_BIN}, cake_lpr={cake_bin})", flush=True)
    export_farkas_29(cert_dir / "farkas_11_2_5.json.gz")
    export_subcase4b_lrat(cert_dir / "subcase4b_lrat.tar.xz", cake_bin)
    export_ame15_lrat(
        cert_dir / "ame_15_3_bx_lrat.tar.xz",
        cert_dir / "ame_15_3_surviving_Y.json.gz",
        args.workers,
        cake_bin,
    )


if __name__ == "__main__":
    main()
