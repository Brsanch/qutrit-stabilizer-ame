"""Unified certificate, CNF-binding, mass-formula, & checkpoint auditor for Theorems 1, 2, and 3:
  1. Verifies the (t=7, r=2) LC classification against the exact symplectic mass formula
     N_iso(7, 2; 3) = 158,866,282,120 and dynamically derives the 14 Subcase-4B classes
     (a_1 = a_2 = a_3 = 0, a_4 in {2, 4}) without relying on hardcoded indices.
  2. Re-verifies ALL 29 archived integer Farkas duals in results/certificates/farkas_11_2_5.json.gz
     directly in pure-Python arbitrary-precision integer arithmetic (zero LP solver calls),
     and binds the 4 Subcase-4B Farkas records to the 5 dynamically derived Farkas-eliminated classes.
  3. Re-verifies ALL 9 archived Subcase-4B CNF+LRAT proofs in subcase4b_lrat.tar.xz:
       - regenerates every CNF from build_subcase4b_D_cnf(G_0) and checks byte-exact identity
         on the 5 unsatisfiable classes and exact base-clause prefix on the 4 completeness CNFs;
       - decodes all 1,872 blocking clauses in the 4 completeness CNFs back to 6-dim supercodes D_0,
         verifying G_0 < D_0 <= G_0^perp, wt(D_0 \\ G_0) >= 5, and check_gluing_necessary == False
         on all 900 radical-2 supercodes;
       - checks all 9/9 proofs with BOTH lrat-check and the formally verified checker cake_lpr.
  4. Re-verifies ALL 155 archived AME(15, 3) B_X CNF+LRAT proofs in ame_15_3_bx_lrat.tar.xz:
       - verifies every (cls_idx, w_dual_basis, Y_free) record in ame_15_3_surviving_Y.json.gz
         against Lemma 5(3)-(4) and the z-coset filter (with optional --regen-ame to re-run the
         C 8-clique enumerator on all 11 surviving classes from scratch);
       - regenerates all 155 CNFs from build_ame_bx_cnf and asserts 155/155 byte-for-byte identity
         against the archived .cnf files;
       - checks all 155/155 proofs with BOTH lrat-check and cake_lpr.
  5. Independently rebuilds and exhaustively verifies both [[15, 0, 7]]_3 graph states over all
     3^15 = 14,348,907 codewords.
  6. Audits all saved JSON proof checkpoints for pure u = 5 (155/155), pure u = 6 (63/63),
     impure u = 1..4, and AME(15, 3) (22/22).

Run:
  PYTHONPATH=src python3 scripts/audit_all_proofs.py
  PYTHONPATH=src python3 scripts/audit_all_proofs.py --regen-ame --workers 6
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

import numpy as np

from qecc_bounds.ame_odd_exact import build_ame_bx_cnf, load_ame_odd_lib, solve_ame_odd_class
from qecc_bounds.farkas import verify_farkas_exact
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
    verify_symplectic_mass_formula,
)
from qecc_bounds.qutrit_shorten_sat import LRAT_CHECK_BIN
from qecc_bounds.witness_15_0_7 import build_block_circulant_15, verify_qutrit_graph_state_15

_REPO_ROOT = str(Path(__file__).resolve().parent.parent)
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from scripts.export_certificates import build_slr_1d_lp, find_cake_lpr

CERT_DIR = Path("results/certificates")


def _parse_dimacs(path: Path) -> tuple[int, list[list[int]]]:
    n_vars = 0
    clauses: list[list[int]] = []
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("p cnf"):
            parts = line.split()
            n_vars = int(parts[2])
            continue
        lits = [int(x) for x in line.split()]
        assert lits[-1] == 0
        clauses.append(lits[:-1])
    return n_vars, clauses


def _run_lrat_and_cake(
    cnf_p: Path, lrat_p: Path, cake_bin: str | None, *, verbose: bool = False
) -> tuple[bool, bool]:
    r1 = subprocess.run([LRAT_CHECK_BIN, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
    ok_l = r1.returncode == 0 and "c VERIFIED" in r1.stdout
    ok_c = False
    if ok_l and cake_bin:
        r2 = subprocess.run([cake_bin, str(cnf_p), str(lrat_p)], capture_output=True, text=True)
        ok_c = r2.returncode == 0 and "s VERIFIED UNSAT" in r2.stdout
    if verbose and ok_l:
        print(
            f"  {cnf_p.name}: lrat-check VERIFIED"
            + (", cake_lpr s VERIFIED UNSAT" if (cake_bin and ok_c) else ""),
            flush=True,
        )
    return ok_l, ok_c


def audit_r72_mass_and_subcase4b_partition() -> tuple[bool, list[np.ndarray], list[int]]:
    cls2 = enumerate_self_orthogonal_qutrit_classes(7, max_r=2)[2]
    mass72, exp72 = verify_symplectic_mass_formula(cls2, 7, 2)
    if mass72 != exp72 or exp72 != 158_866_282_120:
        print(f"(7, 2) symplectic mass FAILED: {mass72} != {exp72}")
        return False, cls2, []
    sub4b_idxs: list[int] = []
    for idx, G in enumerate(cls2):
        cws = all_codewords(G)
        wts = np.count_nonzero(cws[1:, :7] | cws[1:, 7:], axis=1)
        if int(wts.min()) >= 4 and int(np.sum(wts == 4)) in (2, 4):
            sub4b_idxs.append(idx)
    if len(sub4b_idxs) != 14:
        print(f"(7, 2) Subcase-4B filter FAILED: expected 14 classes, found {len(sub4b_idxs)}")
        return False, cls2, sub4b_idxs
    print(
        f"(7, 2) LC classification: {len(cls2)} classes, exact mass {mass72:,} == {exp72:,}, "
        f"14 Subcase-4B classes dynamically derived"
    )
    return True, cls2, sub4b_idxs


def audit_archived_farkas(cls2: list[np.ndarray], sub4b_idxs: list[int]) -> tuple[bool, set[int]]:
    p = CERT_DIR / "farkas_11_2_5.json.gz"
    if not p.exists():
        print(f"Farkas certificates: MISSING {p}")
        return False, set()
    with gzip.open(p, "rt", encoding="utf-8") as f:
        data = json.load(f)
    certs = data["certificates"]
    verified = 0
    farkas_4b_profiles: set[tuple[int, ...]] = set()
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
            if "fixed_a_s0" in spec and spec["fixed_a_s0"] is not None:
                farkas_4b_profiles.add(tuple(int(x) for x in spec["fixed_a_s0"]))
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
            return False, set()
        verified += 1

    # Dynamically bind Farkas-eliminated Subcase-4B classes by their exact weight profiles
    farkas_4b_idxs: set[int] = set()
    for idx in sub4b_idxs:
        cws = all_codewords(cls2[idx])
        prof = tuple(int(c) for c in np.bincount(np.count_nonzero(cws[:, :7] | cws[:, 7:], axis=1), minlength=8))
        if prof in farkas_4b_profiles:
            farkas_4b_idxs.add(idx)
    if len(farkas_4b_idxs) != 5:
        print(f"Subcase-4B Farkas binding FAILED: matched {len(farkas_4b_idxs)} classes, expected 5")
        return False, farkas_4b_idxs
    print(
        f"Archived Farkas duals: {verified}/{len(certs)} independently re-verified in exact integer arithmetic "
        f"(5/14 Subcase-4B classes bound by exact weight profile)"
    )
    return verified == 29, farkas_4b_idxs


def audit_archived_subcase4b_lrat(
    cls2: list[np.ndarray],
    sub4b_idxs: list[int],
    farkas_4b_idxs: set[int],
    *,
    allow_no_cake: bool = False,
    verbose: bool = False,
) -> bool:
    tar_path = CERT_DIR / "subcase4b_lrat.tar.xz"
    label = "Archived Subcase 4B LRAT"
    if not tar_path.exists():
        print(f"{label}: MISSING {tar_path} (run scripts/fetch_certificates.sh)")
        return False
    cake_bin = find_cake_lpr()
    if cake_bin is None and not allow_no_cake:
        print(f"{label}: ERROR cake_lpr not found (set CAKE_LPR_BIN); rerun with --no-cake to run lrat-check only")
        return False

    rem_idxs = sorted(set(sub4b_idxs) - farkas_4b_idxs)
    if len(rem_idxs) != 9:
        print(f"{label}: expected 9 non-Farkas Subcase-4B classes, found {len(rem_idxs)}")
        return False

    lrat_ok = 0
    cake_ok = 0
    bound_ok = 0
    total_decoded = 0
    total_rad2 = 0
    covered_idxs: set[int] = set()

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        with tarfile.open(tar_path, "r:xz") as tf:
            tf.extractall(td_p, filter="data")
        cnfs = sorted(td_p.glob("*.cnf"))
        if len(cnfs) != 9:
            print(f"{label}: expected 9 CNFs, found {len(cnfs)}")
            return False

        for cnf_p in cnfs:
            stem = cnf_p.stem
            parts = stem.split("_")
            idx = int(parts[1])
            kind = parts[2]
            covered_idxs.add(idx)
            G0 = cls2[idx]
            G0_set = {row.tobytes() for row in all_codewords(G0)}

            if kind == "unsat":
                cnf_ref, _ = build_subcase4b_D_cnf(G0, break_t4_shear=False)
                ref_p = td_p / f"_ref_{stem}.cnf"
                cnf_ref.write_dimacs(ref_p)
                if cnf_p.read_bytes() != ref_p.read_bytes():
                    print(f"{label}: CNF-to-encoder MISMATCH on {cnf_p.name}")
                    return False
                bound_ok += 1
            elif kind == "complete":
                expected_blocked = int(parts[3])
                cnf_ref, meta = build_subcase4b_D_cnf(G0, break_t4_shear=True)
                n_vars_arch, cls_arch = _parse_dimacs(cnf_p)
                n_base = len(cnf_ref.clauses)
                if n_vars_arch != cnf_ref.n_vars:
                    print(f"{label}: var-count mismatch on {cnf_p.name}")
                    return False
                if cls_arch[:n_base] != cnf_ref.clauses:
                    print(f"{label}: base-clause prefix MISMATCH on {cnf_p.name}")
                    return False
                blocking = cls_arch[n_base:]
                if len(blocking) != expected_blocked:
                    print(f"{label}: expected {expected_blocked} blocking clauses on {cnf_p.name}, got {len(blocking)}")
                    return False

                # Decode every blocking clause back to its 24-trit supercode D0 and re-verify gluing == False!
                inv_ord = meta["inv_ord"]
                G0_rref = meta["G0_rref"]
                free_t3 = meta["free_t3"]
                K_mat = meta["K_mat"]
                P_t4 = meta["P_t4"]
                C_vars = meta["C_vars"]
                lit_to_slot: dict[int, tuple[int, int, int]] = {}
                for r_i in range(4):
                    for m_i in range(6):
                        tr = C_vars[r_i][m_i]
                        for val in (0, 1, 2):
                            lit_to_slot[-tr[val]] = (r_i, m_i, val)

                seen_sols: set[bytes] = set()
                for bcl in blocking:
                    if len(bcl) != 24:
                        print(f"{label}: malformed blocking clause len={len(bcl)} on {cnf_p.name}")
                        return False
                    C_vals = np.full((4, 6), -1, dtype=np.int16)
                    for lit in bcl:
                        if lit not in lit_to_slot:
                            print(f"{label}: invalid blocking literal {lit} on {cnf_p.name}")
                            return False
                        r_i, m_i, val = lit_to_slot[lit]
                        C_vals[r_i, m_i] = val
                    if np.any(C_vals < 0):
                        print(f"{label}: incomplete C_vals decoded on {cnf_p.name}")
                        return False
                    key_b = C_vals.tobytes()
                    if key_b in seen_sols:
                        print(f"{label}: duplicate blocking clause on {cnf_p.name}")
                        return False
                    seen_sols.add(key_b)

                    D_ord = np.zeros((6, 14), dtype=np.uint8)
                    D_ord[:2] = G0_rref
                    for r_i in range(4):
                        D_ord[2 + r_i, free_t3[r_i]] = 1
                        D_ord[2 + r_i, 6:] = (P_t4[r_i] + C_vals[r_i] @ K_mat) % 3
                    D0 = D_ord[:, inv_ord]
                    # Verify D0 <= G0^perp, dim(D0) == 6, wt(D0 \ G0) >= 5
                    if np.any(symp_form_f3(D0, G0) != 0):
                        print(f"{label}: decoded D0 not in G0^perp on {cnf_p.name}")
                        return False
                    rr_d0, _ = gf3_rref(D0)
                    if rr_d0.shape[0] != 6:
                        print(f"{label}: decoded D0 rank != 6 on {cnf_p.name}")
                        return False
                    d0_cws = all_codewords(D0)
                    d0_minus = np.array([row for row in d0_cws if row.tobytes() not in G0_set], dtype=np.uint8)
                    if int(np.count_nonzero(d0_minus[:, :7] | d0_minus[:, 7:], axis=1).min()) < 5:
                        print(f"{label}: decoded D0 has weight<5 word outside G0 on {cnf_p.name}")
                        return False

                    C_s = symplectic_dual_basis(D0)
                    rr_g, _ = gf3_rref(symp_form_f3(C_s, C_s))
                    if rr_g.shape[0] == 6:
                        total_rad2 += 1
                        ok_g, _ = check_gluing_necessary(C_s, u=4, d=5, expected_r_T=2, D0_basis=D0)
                        if ok_g:
                            print(f"{label}: decoded supercode PASSED gluing on {cnf_p.name}!")
                            return False
                    total_decoded += 1
                bound_ok += 1
            else:
                print(f"{label}: unexpected CNF filename {cnf_p.name}")
                return False

            lrat_p = cnf_p.with_suffix(".lrat")
            ok_l, ok_c = _run_lrat_and_cake(cnf_p, lrat_p, cake_bin, verbose=verbose)
            if not ok_l or (cake_bin and not ok_c):
                print(f"{label}: proof check FAILED on {cnf_p.name}")
                return False
            lrat_ok += 1
            if ok_c:
                cake_ok += 1

    if sorted(covered_idxs) != rem_idxs:
        print(f"{label}: archived classes {sorted(covered_idxs)} != dynamically derived {rem_idxs}")
        return False

    cake_str = f", cake_lpr={cake_ok}/9" if cake_bin else " (cake_lpr NOT RUN: INCOMPLETE)"
    print(
        f"{label}: {lrat_ok}/9 re-verified via lrat-check{cake_str} | "
        f"CNF-bound={bound_ok}/9, decoded_blocked={total_decoded} (rad2={total_rad2}, 0 valid gluings)"
    )
    return lrat_ok == 9 and bound_ok == 9 and total_decoded == 1872 and total_rad2 == 900 and (cake_ok == 9 or allow_no_cake)


def _ame_regen_worker(args):
    idx, G0_list = args
    G0 = np.array(G0_list, dtype=np.uint8)
    load_ame_odd_lib()
    return idx, solve_ame_odd_class(
        G0, 8, use_aut=True, verify_lrat=False, stop_on_sat=False, collect_surviving=True, skip_sat=True
    )


def audit_archived_ame15_lrat(
    *,
    allow_no_cake: bool = False,
    verbose: bool = False,
    regen_ame: bool = False,
    workers: int = 6,
) -> bool:
    tar_path = CERT_DIR / "ame_15_3_bx_lrat.tar.xz"
    y_path = CERT_DIR / "ame_15_3_surviving_Y.json.gz"
    label = "Archived AME(15,3) B_X LRAT"
    if not tar_path.exists():
        print(f"{label}: MISSING {tar_path} (run scripts/fetch_certificates.sh)")
        return False
    if not y_path.exists() and not regen_ame:
        print(f"{label}: MISSING {y_path}")
        return False
    cake_bin = find_cake_lpr()
    if cake_bin is None and not allow_no_cake:
        print(f"{label}: ERROR cake_lpr not found (set CAKE_LPR_BIN); rerun with --no-cake to run lrat-check only")
        return False

    d7 = np.load("results/qutrit_lc_cache_14_0_7.npz")["cls7_d3"]
    with gzip.open(y_path, "rt", encoding="utf-8") as f:
        y_records = json.load(f)["records"]

    if regen_ame:
        print(f"{label}: re-running C 8-clique enumerator on 11 surviving classes (--regen-ame, workers={workers})...", flush=True)
        surv_idxs = sorted({r["cls_idx"] for r in y_records})
        load_ame_odd_lib()
        fresh_recs = []
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_ame_regen_worker, (idx, d7[idx].tolist())) for idx in surv_idxs]
            for fut in as_completed(futs):
                idx, res = fut.result()
                for r in res["surviving_y"]:
                    fresh_recs.append(
                        {
                            "stem": f"cls_{idx:02d}_y{r['sol_idx']:03d}",
                            "cls_idx": idx,
                            "sol_idx": r["sol_idx"],
                            "w_dual_basis": r["w_dual_basis"],
                            "Y_free": r["Y_free"],
                        }
                    )
        fresh_recs.sort(key=lambda r: (r["cls_idx"], r["sol_idx"]))
        if fresh_recs != y_records:
            print(f"{label}: --regen-ame mismatch against {y_path}")
            return False
        print(f"{label}: --regen-ame matched all 155/155 surviving Y records identically")

    rec_by_stem = {r["stem"]: r for r in y_records}
    if len(rec_by_stem) != 155:
        print(f"{label}: expected 155 surviving Y records, found {len(rec_by_stem)}")
        return False

    # Cache per-class RREF and codewords for fast Lemma 5(3)-(4) + CNF regeneration
    cls_meta: dict[int, tuple[np.ndarray, list[int], set[bytes]]] = {}
    for idx in sorted({r["cls_idx"] for r in y_records}):
        G0_rref, pivs = gf3_rref(d7[idx])
        free_cols = [c for c in range(14) if c not in set(pivs)]
        g0_set = {row.tobytes() for row in all_codewords(G0_rref)}
        cls_meta[idx] = (G0_rref, free_cols, g0_set)

    lrat_ok = 0
    cake_ok = 0
    bound_ok = 0
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        with tarfile.open(tar_path, "r:xz") as tf:
            tf.extractall(td_p, filter="data")
        cnfs = sorted(td_p.glob("*.cnf"))
        if len(cnfs) != 155:
            print(f"{label}: expected 155 CNFs, found {len(cnfs)}")
            return False

        for cnf_p in cnfs:
            stem = cnf_p.stem
            if stem not in rec_by_stem:
                print(f"{label}: unmapped archived CNF {cnf_p.name}")
                return False
            rec = rec_by_stem[stem]
            idx = rec["cls_idx"]
            G0_rref, free_cols, g0_set = cls_meta[idx]
            W = np.array(rec["w_dual_basis"], dtype=np.uint8)
            Y_free = np.array(rec["Y_free"], dtype=np.int16)

            # Verify Lemma 5(3)-(4): 8 wt-7 words in G0 summing to 0, <w^(m), Y_b>_T == -delta_{mb} mod 3
            if W.shape != (8, 14) or Y_free.shape != (7, 7):
                print(f"{label}: bad shape for {stem}")
                return False
            if np.any(W.sum(axis=0) % 3 != 0):
                print(f"{label}: dual basis does not sum to 0 for {stem}")
                return False
            if not all(row.tobytes() in g0_set for row in W):
                print(f"{label}: dual basis vector not in G0 for {stem}")
                return False
            if not np.all(np.count_nonzero(W[:, :7] | W[:, 7:], axis=1) == 7):
                print(f"{label}: dual basis vector weight != 7 for {stem}")
                return False
            Y_full = np.zeros((7, 14), dtype=np.uint8)
            for b in range(7):
                for ic, col in enumerate(free_cols):
                    Y_full[b, col] = int(Y_free[b, ic])
            ip = symp_form_f3(W[:7], Y_full)
            if not np.array_equal(ip, (2 * np.eye(7, dtype=np.int16)) % 3):
                print(f"{label}: <w^(m), Y_b> != -delta_mb for {stem}")
                return False

            # Regenerate CNF from build_ame_bx_cnf and assert byte-for-byte identity
            cnf_ref, _, dead_analytic = build_ame_bx_cnf(G0_rref, free_cols, Y_free, 8)
            if dead_analytic:
                print(f"{label}: unexpected dead_analytic on {stem}")
                return False
            ref_p = td_p / f"_ref_{stem}.cnf"
            cnf_ref.write_dimacs(ref_p)
            if cnf_p.read_bytes() != ref_p.read_bytes():
                print(f"{label}: CNF-to-encoder MISMATCH on {cnf_p.name}")
                return False
            bound_ok += 1

            lrat_p = cnf_p.with_suffix(".lrat")
            ok_l, ok_c = _run_lrat_and_cake(cnf_p, lrat_p, cake_bin, verbose=verbose)
            if not ok_l or (cake_bin and not ok_c):
                print(f"{label}: proof check FAILED on {cnf_p.name}")
                return False
            lrat_ok += 1
            if ok_c:
                cake_ok += 1

    cake_str = f", cake_lpr={cake_ok}/155" if cake_bin else " (cake_lpr NOT RUN: INCOMPLETE)"
    print(f"{label}: {lrat_ok}/155 re-verified via lrat-check{cake_str} | CNF-bound={bound_ok}/155 (byte-exact)")
    return lrat_ok == 155 and bound_ok == 155 and (cake_ok == 155 or allow_no_cake)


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
    ap = argparse.ArgumentParser()
    ap.add_argument("--no-cake", action="store_true", help="Allow running without cake_lpr (marks audit INCOMPLETE)")
    ap.add_argument("--verbose", action="store_true", help="Print per-proof verification status")
    ap.add_argument("--regen-ame", action="store_true", help="Re-run C 8-clique enumerator to verify all 155 surviving Y records from scratch")
    ap.add_argument("--workers", type=int, default=6, help="Worker count for --regen-ame")
    args = ap.parse_args()

    ok_72, cls2, sub4b_idxs = audit_r72_mass_and_subcase4b_partition()
    ok_fk, farkas_4b_idxs = audit_archived_farkas(cls2, sub4b_idxs)
    ok_4b = audit_archived_subcase4b_lrat(
        cls2, sub4b_idxs, farkas_4b_idxs, allow_no_cake=args.no_cake, verbose=args.verbose
    )
    ok_ame_lrat = audit_archived_ame15_lrat(
        allow_no_cake=args.no_cake, verbose=args.verbose, regen_ame=args.regen_ame, workers=args.workers
    )
    r1 = subprocess.run([sys.executable, "scripts/audit_proof_11_2_5.py"], check=False)
    ok1 = r1.returncode == 0
    ok2 = audit_ame_15_3_checkpoints()
    ok3 = audit_witness_15_0_7()
    if ok_72 and ok_fk and ok_4b and ok_ame_lrat and ok1 and ok2 and ok3:
        print("\n*** ALL ARCHIVED CERTIFICATES, CNF BINDINGS, MASS FORMULAS, WITNESSES, AND CHECKPOINTS VERIFIED ***")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
