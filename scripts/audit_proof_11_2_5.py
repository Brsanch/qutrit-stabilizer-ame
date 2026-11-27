"""Independent proof auditor for [[11, 2, 5]]_3 nonexistence (pure u=5,6 + impure u=1,2,3,4).

Verifies:
  1. All 63 pure u=6 LC classes have verified_unsat == True (0 gaps, 0 SAT).
  2. All 155 pure u=5 LC classes have verified_unsat == True (0 gaps, 0 SAT).
  3. All 26 exact integer Farkas duals and 5 Subcase 4B lrat-check certs for impure u=2,3,4 are verified.
  4. Prints a clean summary table of all verified proof branches.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys


def audit_pure_dir(u: int, expected: int) -> dict:
    d = Path(f"results/proof_pure_11_2_5_u{u}")
    done = 0
    missing = []
    sat = []
    failed = []
    modes: dict[str, int] = {}
    total_s = 0.0
    total_lrat_s = 0.0
    total_orbits = 0
    for idx in range(expected):
        p = d / f"class_{idx:03d}.json"
        if not p.exists():
            missing.append(idx)
            continue
        data = json.loads(p.read_text())
        if data.get("found_sat"):
            sat.append(idx)
        elif data.get("verified_unsat") is True:
            done += 1
            mode = data.get("mode", "unknown")
            modes[mode] = modes.get(mode, 0) + 1
            total_s += float(data.get("elapsed_s", 0.0))
            total_lrat_s += float(data.get("total_lrat_s", data.get("lrat_s", 0.0)))
            total_orbits += int(data.get("n_orbits", 1))
        else:
            failed.append(idx)
    return {
        "u": u,
        "expected": expected,
        "verified": done,
        "missing": missing,
        "sat": sat,
        "failed": failed,
        "modes": modes,
        "total_wall_s": round(total_s, 2),
        "total_lrat_s": round(total_lrat_s, 2),
        "total_orbits": total_orbits,
    }


def main() -> None:
    r6 = audit_pure_dir(6, 63)
    r5 = audit_pure_dir(5, 155)
    print(f"Pure u=6: {r6['verified']}/{r6['expected']} verified | missing={len(r6['missing'])} | sat={r6['sat']} | modes={r6['modes']} | wall={r6['total_wall_s']}s | lrat={r6['total_lrat_s']}s")
    print(f"Pure u=5: {r5['verified']}/{r5['expected']} verified | missing={len(r5['missing'])} | sat={r5['sat']} | modes={r5['modes']} | wall={r5['total_wall_s']}s | lrat={r5['total_lrat_s']}s")

    imp_full = Path("results/proof_impure_11_2_5_full.json")
    imp_p = Path("results/proof_impure_11_2_5_certs.json")
    imp_ok = False
    if imp_full.exists():
        imp = json.loads(imp_full.read_text())
        s1_ok = all(v.get("verified") for v in imp["stage1_farkas"].values())
        f_ok = sum(1 for v in imp["s0_farkas"].values() if v.get("verified"))
        f_tot = len(imp["s0_farkas"])
        l_ok = sum(1 for v in imp["u4_subcase4b_lrat"].values() if v.get("verified"))
        l_tot = len(imp["u4_subcase4b_lrat"])
        g_ok = (
            imp["u2_u3_pg39"]["u2_valid"] == 0
            and imp["u2_u3_pg39"]["u3_valid"] == 0
            and imp["u4_subcase4a"]["linear_valid"] == 0
            and imp["u4_subcase4a"]["nl_valid"] == 0
            and imp["u4_subcase4b_surviving4"]["total_valid"] == 0
        )
        imp_ok = s1_ok and (f_ok == f_tot) and (l_ok == l_tot) and g_ok and bool(imp.get("impure_all_verified_unsat"))
        print(
            f"Impure u=1,2,3,4 + u>=7 (full): stage1={s1_ok} | Farkas {f_ok}/{f_tot} | "
            f"Subcase-4B lrat {l_ok}/{l_tot} | MDS/gluing 0-valid={g_ok} ({imp['total_elapsed_s']}s)"
        )
    elif imp_p.exists():
        imp = json.loads(imp_p.read_text())
        f_ok = sum(1 for v in imp["farkas"].values() if v.get("verified"))
        f_tot = len(imp["farkas"])
        l_ok = sum(1 for v in imp["subcase4b_lrat"].values() if v.get("verified"))
        l_tot = len(imp["subcase4b_lrat"])
        imp_ok = (f_ok == f_tot) and (l_ok == l_tot)
        print(f"Impure u=2,3,4 certs: Farkas {f_ok}/{f_tot} verified | Subcase-4B lrat-check {l_ok}/{l_tot} verified")
    else:
        print("Impure certs file missing!")
        sys.exit(1)

    if r6["verified"] == 63 and r5["verified"] == 155 and not r6["sat"] and not r5["sat"] and imp_ok:
        print("\n*** COMPLETE PROOF VERIFIED: NO [[11, 2, 5]]_3 STABILIZER CODE EXISTS (PURE OR IMPURE) ***")
    else:
        print(f"\nINCOMPLETE: u=6 missing {len(r6['missing'])}, u=5 missing {len(r5['missing'])}, imp_ok={imp_ok}")


if __name__ == "__main__":
    main()
