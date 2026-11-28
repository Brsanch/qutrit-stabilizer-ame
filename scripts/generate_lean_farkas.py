"""Generate pure Lean 4 kernel-decide modules for all 29 archived integer Farkas duals.

Reads `results/certificates/farkas_11_2_5.json.gz`, reconstructs each exact rational LP
via `build_slr_1d_lp` / `build_exact_s0_hrx_lp`, extracts the active rows (those with
nonzero dual multiplier y_i), clears their common denominator D_act to exact integers
(preserving y_eq and y_ub verbatim!), and emits one Lean 4 module per certificate
proving LP infeasibility via kernel `decide` (zero `native_decide`, zero `sorry`,
zero Mathlib dependency).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import gzip
import hashlib
import json
from math import gcd
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "src"))
sys.path.insert(0, str(REPO_ROOT))

from qecc_bounds.farkas import verify_farkas_exact
from qecc_bounds.impure_11_2_5 import build_exact_s0_hrx_lp
from scripts.export_certificates import build_slr_1d_lp


def _lcm(a: int, b: int) -> int:
    return abs(a * b) // gcd(a, b) if a and b else abs(a or b)


def _fmt_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


def _fmt_list_int(xs: list[int]) -> str:
    return "[" + ", ".join(_fmt_int(v) for v in xs) + "]"


def _module_name(idx: int, name: str) -> str:
    clean = "".join(ch if ch.isalnum() or ch == "_" else "_" for ch in name)
    return f"Cert{idx:02d}_{clean}"


def build_cert_payload(idx: int, rec: dict) -> dict:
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

    # Full-vector verification first as sanity check
    y_eq_full = [0] * len(A_eq)
    for i, v_s in rec["y_eq_sparse"]:
        y_eq_full[i] = int(v_s)
    y_ub_full = [0] * len(A_ub)
    for i, v_s in rec["y_ub_sparse"]:
        y_ub_full[i] = int(v_s)
    ok, _, _ = verify_farkas_exact(A_eq, b_eq, A_ub, b_ub, y_eq_full, y_ub_full, n_vars)
    if not ok:
        raise RuntimeError(f"Python exact verification failed on cert {idx} ({rec['name']})")

    act_eq = [(int(i), int(v_s)) for i, v_s in rec["y_eq_sparse"] if int(v_s) != 0]
    act_ub = [(int(i), int(v_s)) for i, v_s in rec["y_ub_sparse"] if int(v_s) != 0]

    # Common denominator across all active rows and RHS entries
    d_act = 1
    for i, _ in act_eq:
        fb = b_eq[i] if isinstance(b_eq[i], Fraction) else Fraction(b_eq[i])
        d_act = _lcm(d_act, fb.denominator)
        for v in A_eq[i]:
            fv = v if isinstance(v, Fraction) else Fraction(v)
            d_act = _lcm(d_act, fv.denominator)
    for i, _ in act_ub:
        fb = b_ub[i] if isinstance(b_ub[i], Fraction) else Fraction(b_ub[i])
        d_act = _lcm(d_act, fb.denominator)
        for v in A_ub[i]:
            fv = v if isinstance(v, Fraction) else Fraction(v)
            d_act = _lcm(d_act, fv.denominator)

    eqs_int: list[tuple[int, list[int], int]] = []
    y_eq_int: list[int] = []
    for i, yv in act_eq:
        row_int = [int((v if isinstance(v, Fraction) else Fraction(v)) * d_act) for v in A_eq[i]]
        b_int = int((b_eq[i] if isinstance(b_eq[i], Fraction) else Fraction(b_eq[i])) * d_act)
        eqs_int.append((i, row_int, b_int))
        y_eq_int.append(yv)

    ubs_int: list[tuple[int, list[int], int]] = []
    y_ub_int: list[int] = []
    for i, yv in act_ub:
        if yv < 0:
            raise RuntimeError(f"Negative y_ub on cert {idx}: {yv}")
        row_int = [int((v if isinstance(v, Fraction) else Fraction(v)) * d_act) for v in A_ub[i]]
        b_int = int((b_ub[i] if isinstance(b_ub[i], Fraction) else Fraction(b_ub[i])) * d_act)
        ubs_int.append((i, row_int, b_int))
        y_ub_int.append(yv)

    # Double-check cleared integer Farkas conditions in Python
    rhs_dot = sum(y * b for (_, _, b), y in zip(eqs_int, y_eq_int)) + sum(
        y * b for (_, _, b), y in zip(ubs_int, y_ub_int)
    )
    col_sums = [0] * n_vars
    for (_, row, _), y in zip(eqs_int, y_eq_int):
        for j, a in enumerate(row):
            col_sums[j] += y * a
    for (_, row, _), y in zip(ubs_int, y_ub_int):
        for j, a in enumerate(row):
            col_sums[j] += y * a
    assert rhs_dot < 0, f"rhs_dot={rhs_dot} >= 0 on {rec['name']}"
    assert min(col_sums) >= 0, f"min(col_sums)={min(col_sums)} < 0 on {rec['name']}"

    return {
        "idx": idx,
        "name": rec["name"],
        "mod": _module_name(idx, rec["name"]),
        "kind": kind,
        "n_vars": n_vars,
        "n_eq_total": len(A_eq),
        "n_ub_total": len(A_ub),
        "d_act": d_act,
        "eqs": eqs_int,
        "ubs": ubs_int,
        "y_eq": y_eq_int,
        "y_ub": y_ub_int,
        "rhs_dot_cleared": rhs_dot,
        "min_col_cleared": min(col_sums),
        "ops": (len(eqs_int) + len(ubs_int)) * (n_vars + 1),
    }


def render_cert_lean(p: dict, gz_sha256: str) -> str:
    mod = p["mod"]
    lines = [
        "import QeccFarkas.Core",
        "",
        "/-!",
        f"# Farkas Certificate {p['idx']:02d}: `{p['name']}`",
        "",
        f"- Source: `results/certificates/farkas_11_2_5.json.gz` (SHA-256 `{gz_sha256}`)",
        f"- LP kind: `{p['kind']}`, `n_vars = {p['n_vars']}`, active eqs = `{len(p['eqs'])}/{p['n_eq_total']}`, active ubs = `{len(p['ubs'])}/{p['n_ub_total']}`",
        f"- Common denominator cleared: `D_act = {p['d_act']}`",
        f"- Kernel arithmetic ops: `{p['ops']}`",
        "-/",
        "",
        f"namespace QeccFarkas.{mod}",
        "",
        "/-- Active equality constraints `(row, rhs)` cleared by `D_act`. -/",
        "def eqs : List (List Int × Int) := [",
    ]
    for k, (orig_i, row, b) in enumerate(p["eqs"]):
        comma = "," if k + 1 < len(p["eqs"]) else ""
        lines.append(f"  -- orig eq row {orig_i}")
        lines.append(f"  ({_fmt_list_int(row)}, {_fmt_int(b)}){comma}")
    lines.append("]")
    lines.append("")
    lines.append("/-- Active upper-bound inequality constraints `(row, rhs)` cleared by `D_act`. -/")
    if p["ubs"]:
        lines.append("def ubs : List (List Int × Int) := [")
        for k, (orig_i, row, b) in enumerate(p["ubs"]):
            comma = "," if k + 1 < len(p["ubs"]) else ""
            lines.append(f"  -- orig ub row {orig_i}")
            lines.append(f"  ({_fmt_list_int(row)}, {_fmt_int(b)}){comma}")
        lines.append("]")
    else:
        lines.append("def ubs : List (List Int × Int) := []")
    lines.append("")
    lines.append("/-- Dual multipliers for active equality rows (verbatim from archived JSON). -/")
    lines.append(f"def yEq : List Int := {_fmt_list_int(p['y_eq'])}")
    lines.append("")
    lines.append("/-- Nonnegative dual multipliers for active inequality rows (verbatim from archived JSON). -/")
    lines.append(f"def yUb : List Int := {_fmt_list_int(p['y_ub'])}")
    lines.append("")
    lines.append("/-- Kernel `decide` verification of the exact integer Farkas dual. -/")
    lines.append("theorem cert_ok : checkFarkas eqs ubs yEq yUb = true := by")
    lines.append("  decide")
    lines.append("")
    lines.append("/-- Rational LP infeasibility for this case (no `q > 0`, `x ≥ 0` satisfies the system). -/")
    lines.append("theorem infeasible")
    lines.append("    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)")
    lines.append("    (heq : ∀ c ∈ eqs, evalRow c.1 x = q * c.2)")
    lines.append("    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ q * c.2) : False :=")
    lines.append("  farkas_infeasible eqs ubs yEq yUb cert_ok q hq x hx heq hub")
    lines.append("")
    lines.append("/-- Integer LP infeasibility corollary (`q = 1`). -/")
    lines.append("theorem infeasible_int")
    lines.append("    (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)")
    lines.append("    (heq : ∀ c ∈ eqs, evalRow c.1 x = c.2)")
    lines.append("    (hub : ∀ c ∈ ubs, evalRow c.1 x ≤ c.2) : False :=")
    lines.append("  farkas_infeasible_int eqs ubs yEq yUb cert_ok x hx heq hub")
    lines.append("")
    lines.append(f"end QeccFarkas.{mod}")
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", type=int, nargs="*", default=None, help="Only emit specific indices")
    ap.add_argument("--write-root", action="store_true", help="Write QeccFarkas.lean and QeccFarkas/Audit.lean")
    args = ap.parse_args()

    gz_path = REPO_ROOT / "results/certificates/farkas_11_2_5.json.gz"
    raw = gz_path.read_bytes()
    gz_sha256 = hashlib.sha256(raw).hexdigest()
    data = json.loads(gzip.decompress(raw))
    certs = data["certificates"]

    lean_dir = REPO_ROOT / "lean"
    pkg_dir = lean_dir / "QeccFarkas"
    pkg_dir.mkdir(parents=True, exist_ok=True)

    indices = args.only if args.only is not None else list(range(len(certs)))
    payloads = []
    for idx in indices:
        p = build_cert_payload(idx, certs[idx])
        payloads.append(p)
        out_path = pkg_dir / f"{p['mod']}.lean"
        out_path.write_text(render_cert_lean(p, gz_sha256), encoding="utf-8")
        print(f"Wrote {out_path.relative_to(REPO_ROOT)} (ops={p['ops']}, eq={len(p['eqs'])}, ub={len(p['ubs'])}, D_act={p['d_act']})")

    if args.write_root:
        mods = [p["mod"] for p in payloads]
        root_lines = ["import QeccFarkas.Core"] + [f"import QeccFarkas.{m}" for m in mods] + [""]
        (lean_dir / "QeccFarkas.lean").write_text("\n".join(root_lines), encoding="utf-8")

        audit_lines = [
            "import QeccFarkas",
            "",
            "/-! # Master Axiom Audit for all 29 Farkas Infeasibility Theorems -/",
            "",
            "#print axioms QeccFarkas.farkas_infeasible",
            "#print axioms QeccFarkas.farkas_infeasible_int",
        ]
        for m in mods:
            audit_lines.append(f"#print axioms QeccFarkas.{m}.infeasible")
        audit_lines.append("")
        (pkg_dir / "Audit.lean").write_text("\n".join(audit_lines), encoding="utf-8")
        print(f"Wrote QeccFarkas.lean and QeccFarkas/Audit.lean ({len(mods)} modules)")


if __name__ == "__main__":
    main()
