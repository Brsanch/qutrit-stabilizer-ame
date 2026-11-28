# Lean 4 Kernel-Decide Certification of the 29 Exact Integer Farkas Duals

Pure Lean 4 core (`leanprover/lean4:v4.29.0`) with **zero Mathlib dependency**, **zero `native_decide`**, and **zero `sorry`**.

## What is proved

- `QeccFarkas/Core.lean` proves `QeccFarkas.farkas_infeasible` (rational LP infeasibility for any `q > 0`, `x : Nat → Int` with `x j ≥ 0`) and `QeccFarkas.farkas_infeasible_int` (`q = 1`).
- `QeccFarkas/Cert00_*.lean` through `QeccFarkas/Cert28_*.lean` state the active integer constraints (cleared by `D_act`) and verbatim dual multipliers `(yEq, yUb)` from `results/certificates/farkas_11_2_5.json.gz`, and prove `cert_ok` by pure kernel `decide` and `infeasible` / `infeasible_int` by `farkas_infeasible`.
- `QeccFarkas/Audit.lean` runs `#print axioms` on `farkas_infeasible`, `farkas_infeasible_int`, and all 29 `infeasible` theorems.

## Build & verify

```bash
lakelock lake build
lakelock lake env lean QeccFarkas/Audit.lean
```

To regenerate all 29 modules from `results/certificates/farkas_11_2_5.json.gz`:

```bash
PYTHONPATH=src:. .venv/bin/python scripts/generate_lean_farkas.py --write-root
```
