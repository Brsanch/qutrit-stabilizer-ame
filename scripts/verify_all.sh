#!/usr/bin/env bash
# One-command re-verification of every archived certificate, witness, checkpoint, and test.
# Re-checks the archived proofs; it does NOT regenerate them (see README, "Full regeneration").
#
# Requires on PATH (or in ~/.local/bin): lrat-check, cake_lpr. Python deps: pip install -e .
# Usage: bash scripts/verify_all.sh            (from the repository root)
set -euo pipefail
cd "$(dirname "$0")/.."
PY="${PYTHON:-python3}"
export PYTHONPATH=src

bash scripts/fetch_certificates.sh

echo "[1/5] [[15,0,7]]_3 witnesses over all 3^15 codewords"
"$PY" scripts/verify_witness_15_0_7.py

echo "[2/5] Farkas duals, LRAT proofs (lrat-check + cake_lpr), witnesses, checkpoints"
"$PY" scripts/audit_all_proofs.py

echo "[3/5] Table 4 shadow intervals and H(n,9) Terwilliger SDP diagnostics"
"$PY" scripts/verify_companion_bounds.py

echo "[4/5] Test suite"
"$PY" -m pytest -q

echo "[5/5] Lean 4 kernel-decide Farkas verification (29 duals + Krawtchouk/HRx LP)"
if command -v lakelock >/dev/null 2>&1; then
  AUDIT_OUT="$(cd lean && lakelock lake build && lakelock lake env lean QeccFarkas/Audit.lean)"
elif command -v lake >/dev/null 2>&1; then
  AUDIT_OUT="$(cd lean && lake build && lake env lean QeccFarkas/Audit.lean)"
else
  echo "WARNING: lake not on PATH; skipping Lean 4 Farkas check (see lean/README.md)" >&2
  AUDIT_OUT=""
fi
if [ -n "$AUDIT_OUT" ]; then
  printf '%s\n' "$AUDIT_OUT"
  if printf '%s\n' "$AUDIT_OUT" | grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|Classical\.choice'; then
    echo "ERROR: Forbidden axiom detected in QeccFarkas/Audit.lean" >&2
    exit 1
  fi
fi

echo "verify_all.sh: all steps passed"
