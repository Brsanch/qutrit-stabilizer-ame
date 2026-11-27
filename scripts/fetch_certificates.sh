#!/usr/bin/env bash
# Download the archived CNF+LRAT proof bundles (GitHub release assets, too large for git)
# into results/certificates/ and check them against results/certificates/SHA256SUMS.
set -euo pipefail
cd "$(dirname "$0")/.."
TAG="${1:-v1.0.1}"
BASE="https://github.com/Brsanch/qutrit-stabilizer-ame/releases/download/${TAG}"
mkdir -p results/certificates
for f in subcase4b_lrat.tar.xz ame_15_3_bx_lrat.tar.xz; do
  [ -f "results/certificates/$f" ] || curl -fL --retry 3 -o "results/certificates/$f" "$BASE/$f"
done
cd results/certificates
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
