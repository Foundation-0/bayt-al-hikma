#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    python3 $flags test_radix.py
    python3 $flags verify_radix.py --standalone > "$out/replay.json"
    cmp certificate.json "$out/replay.json"
    python3 $flags verify_radix.py --check
done
