#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=1

lake build SharafCubics
export LEAN_PATH=".lake/build/lib/lean"
lean -j1 -DwarningAsError=true Audit.lean
leanchecker --fresh -v SharafCubics

results=$(mktemp -d)
trap 'rm -rf "$results"' EXIT
python3 -I -B oracle.py > "$results/plain"
python3 -I -O -B oracle.py > "$results/optimized"
python3 -I -B -W error oracle.py > "$results/warnings"
cmp "$results/plain" "$results/optimized"
cmp "$results/plain" "$results/warnings"
cat "$results/plain"
sha256sum "$results/plain" | cut -d' ' -f1
if [[ $# -gt 0 ]]; then
  python3 -I -B check_transfer.py "$1"
fi
