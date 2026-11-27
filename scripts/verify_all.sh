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

echo "[1/4] [[15,0,7]]_3 witnesses over all 3^15 codewords"
"$PY" scripts/verify_witness_15_0_7.py

echo "[2/4] Farkas duals, LRAT proofs (lrat-check + cake_lpr), witnesses, checkpoints"
"$PY" scripts/audit_all_proofs.py

echo "[3/4] Table 4 shadow intervals and H(n,9) Terwilliger SDP diagnostics"
"$PY" scripts/verify_companion_bounds.py

echo "[4/4] Test suite"
"$PY" -m pytest -q

echo "verify_all.sh: all steps passed"
