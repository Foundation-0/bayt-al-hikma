#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
out=$(mktemp)
trap 'rm -f "$out"' EXIT
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
    python3 $flags verify.py --standalone > "$out"
    cmp certificate.json "$out"
    python3 $flags verify.py --check
    python3 $flags test_certificate.py
done
