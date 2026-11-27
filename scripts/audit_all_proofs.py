"""Unified certificate & checkpoint auditor for Theorems 1, 2, and 3:
  1. Re-verifies ALL 29 archived integer Farkas duals in results/certificates/farkas_11_2_5.json.gz
     directly in pure-Python arbitrary-precision integer arithmetic (zero LP solver calls).
  2. Re-verifies ALL 9 archived Subcase 4B CNF+LRAT proofs (5 dead classes + 4 exhaustion-completeness
     proofs) and ALL 155 archived AME(15, 3) B_X CNF+LRAT proofs via BOTH lrat-check and the formally
     verified checker cake_lpr. Missing cake_lpr is a hard failure unless --no-cake is given
     (in which case the run is reported as INCOMPLETE).
  3. Independently rebuilds and exhaustively verifies both [[15, 0, 7]]_3 graph states over all
     3^15 = 14,348,907 codewords.
  4. Audits all saved JSON proof checkpoints for pure u = 5 (155/155), pure u = 6 (63/63),
     impure u = 1..4, and AME(15, 3) (22/22).

Run:
  PYTHONPATH=src python3 scripts/audit_all_proofs.py
"""
from __future__ import annotations

import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

import numpy as np

from qecc_bounds.farkas import verify_farkas_exact
from qecc_bounds.impure_11_2_5 import build_exact_s0_hrx_lp
from qecc_bounds.qutrit_shorten_sat import LRAT_CHECK_BIN
from qecc_bounds.witness_15_0_7 import build_block_circulant_15, verify_qutrit_graph_state_15

_REPO_ROOT = str(Path(__file__).resolve().parent.parent)
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from scripts.export_certificates import build_slr_1d_lp, find_cake_lpr

CERT_DIR = Path("results/certificates")
ALLOW_NO_CAKE = "--no-cake" in sys.argv
VERBOSE = "--verbose" in sys.argv


def audit_archived_farkas() -> bool:
    p = Path("results/certificates/farkas_11_2_5.json.gz")
    if not p.exists():
        print(f"Farkas certificates: MISSING {p}")
        return False
    with gzip.open(p, "rt", encoding="utf-8") as f:
        data = json.load(f)
    certs = data["certificates"]
    verified = 0
    for rec in certs:
        spec = dict(rec["spec"])
        kind = spec.pop("kind")
        if kind == "slr_1d":
            A_eq, b_eq, A_ub, b_ub, n_vars = build_slr_1d_lp(
                spec["n"], spec["k"], spec["d"], spec["q"], spec["zero_weights"]
            )
        else:
            if "min_a_s0_lb" in spec:
                spec["min_a_s0_lb"] = tuple(spec["min_a_s0_lb"])
            A_eq, b_eq, A_ub, b_ub, n_vars = build_exact_s0_hrx_lp(**spec)
        y_eq = [0] * len(A_eq)
        for i, v_s in rec["y_eq_sparse"]:
            y_eq[i] = int(v_s)
        y_ub = [0] * len(A_ub)
        for i, v_s in rec["y_ub_sparse"]:
            y_ub[i] = int(v_s)
        ok, rhs_dot, min_col = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, y_eq, y_ub, n_vars)
        if not (ok and rhs_dot < 0 and min_col >= 0):
            print(f"Farkas verification FAILED on {rec['name']}")
            return False
        verified += 1
    print(f"Archived Farkas duals: {verified}/{len(certs)} independently re-verified in exact integer arithmetic")
    return verified == 29


def audit_archived_lrat_tar(tar_path: Path, expected: int, label: str) -> bool:
    if not tar_path.exists():
        print(f"{label}: MISSING {tar_path} (the LRAT archives are GitHub release assets; run scripts/fetch_certificates.sh)")
        return False
    cake_bin = find_cake_lpr()
    if cake_bin is None and not ALLOW_NO_CAKE:
        print(f"{label}: ERROR cake_lpr not found (set CAKE_LPR_BIN); rerun with --no-cake to run lrat-check only")
        return False
    lrat_ok = 0
    cake_ok = 0
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        with tarfile.open(tar_path, "r:xz") as tf:
            tf.extractall(td_p, filter="data")
        cnfs = sorted(td_p.glob("*.cnf"))
        if len(cnfs) != expected:
            print(f"{label}: expected {expected} CNFs, found {len(cnfs)}")
            return False
        for cnf_p in cnfs:
            lrat_p = cnf_p.with_suffix(".lrat")
            r1 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            if r1.returncode != 0 or "c VERIFIED" not in r1.stdout:
                print(f"{label}: lrat-check FAILED on {cnf_p.name}")
                return False
            lrat_ok += 1
            if cake_bin:
                r2 = subprocess.run([cake_bin, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
                if r2.returncode != 0 or "s VERIFIED UNSAT" not in r2.stdout:
                    print(f"{label}: cake_lpr FAILED on {cnf_p.name}")
                    return False
                cake_ok += 1
            if VERBOSE:
                print(f"  {cnf_p.name}: lrat-check VERIFIED" + (", cake_lpr s VERIFIED UNSAT" if cake_bin else ""), flush=True)
    cake_str = f", cake_lpr={cake_ok}/{expected}" if cake_bin else " (cake_lpr NOT RUN: INCOMPLETE)"
    print(f"{label}: {lrat_ok}/{expected} re-verified via lrat-check{cake_str}")
    return lrat_ok == expected and (cake_ok == expected or ALLOW_NO_CAKE)


def audit_witness_15_0_7() -> bool:
    p = Path("results/witness_15_0_7_q3.json")
    if not p.exists():
        print("[[15, 0, 7]]_3 witness: MISSING results/witness_15_0_7_q3.json")
        return False
    data = json.loads(p.read_text())
    wits = data.get("witnesses", {})
    if len(wits) < 2:
        print("[[15, 0, 7]]_3 witness: expected >= 2 witnesses")
        return False
    a7s = []
    any_loopless = False
    for name, rec in wits.items():
        A = np.array(rec["adjacency_matrix"], dtype=np.uint8)
        A_rebuilt = build_block_circulant_15(**rec["blocks_3x5"])
        if not np.array_equal(A, A_rebuilt):
            print(f"[[15, 0, 7]]_3 {name}: blocks_3x5 MISMATCH with adjacency_matrix")
            return False
        res = verify_qutrit_graph_state_15(A)
        saved_v = rec["verification"]
        if (
            res["d"] != 7
            or res["weight_enumerator_A"] != saved_v["weight_enumerator_A"]
            or res["loopless"] != saved_v["loopless"]
            or res["z5_invariant"] != saved_v["z5_invariant"]
            or not res["z5_invariant"]
        ):
            print(f"[[15, 0, 7]]_3 {name}: VERIFICATION MISMATCH")
            return False
        a7s.append(res["weight_enumerator_A"][7])
        if res["loopless"]:
            any_loopless = True
    ok = len(set(a7s)) >= 2 and any_loopless
    print(
        f"[[15, 0, 7]]_3 witnesses: {len(wits)} LC-inequivalent re-verified over all 3^15={3**15} words "
        f"(A_7={a7s}, any_loopless={any_loopless})"
    )
    return ok


def audit_ame_15_3_checkpoints() -> bool:
    proof_dir = Path("results/proof_ame_15_3")
    summary_p = proof_dir / "summary.json"
    if not summary_p.exists():
        print("AME(15, 3): MISSING summary.json")
        return False
    s = json.loads(summary_p.read_text())
    missing = 0
    sat_cls = []
    tot_y = tot_coset = tot_bx = tot_lrat = tot_nodes = 0
    for idx in range(22):
        p = proof_dir / f"cls_{idx:02d}.json"
        if not p.exists():
            missing += 1
            continue
        r = json.loads(p.read_text())
        if r.get("status") != "UNSAT_VERIFIED" or r.get("n_sat", 0) != 0:
            sat_cls.append(idx)
        tot_y += int(r["y_g0_valid"])
        tot_coset += int(r["y_pass_coset"])
        tot_bx += int(r["bx_checked"])
        tot_lrat += int(r["bx_lrat_verified"])
        tot_nodes += int(r["nodes"])
    ok = (
        missing == 0
        and len(sat_cls) == 0
        and s.get("all_unsat_verified") is True
        and tot_y == s.get("total_y_g0_valid") == 379
        and tot_coset == s.get("total_y_pass_coset") == 155
        and tot_bx == tot_lrat == s.get("total_bx_lrat_verified") == 155
        and tot_nodes == s.get("total_nodes")
    )
    print(f"AME(15, 3) checkpoints: {22 - missing}/22 consistent | Y_G0={tot_y} -> coset={tot_coset} -> BX={tot_lrat}/{tot_bx}")
    return ok


def main() -> int:
    ok_fk = audit_archived_farkas()
    ok_4b = audit_archived_lrat_tar(CERT_DIR / "subcase4b_lrat.tar.xz", 9, "Archived Subcase 4B LRAT")
    ok_ame_lrat = audit_archived_lrat_tar(CERT_DIR / "ame_15_3_bx_lrat.tar.xz", 155, "Archived AME(15,3) B_X LRAT")
    r1 = subprocess.run([sys.executable, "scripts/audit_proof_11_2_5.py"], check=False)
    ok1 = r1.returncode == 0
    ok2 = audit_ame_15_3_checkpoints()
    ok3 = audit_witness_15_0_7()
    if ok_fk and ok_4b and ok_ame_lrat and ok1 and ok2 and ok3:
        print("\n*** ALL ARCHIVED CERTIFICATES, WITNESSES, AND CHECKPOINTS VERIFIED ***")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
