#!/bin/sh
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

run_python() {
    target=$work/$1
    shift
    python3 -I -B "$@" -m unittest discover -s .
    python3 -I -B "$@" verify.py "$target"
    cmp certificate.json "$target/certificate.json"
    cmp results.tsv "$target/results.tsv"
    if [ "$target" != "$work/base" ]; then
        for file in nodes input digits stencils values; do
            cmp "$work/base/$file.txt" "$target/$file.txt"
        done
    fi
}

run_python base
run_python optimized -O
run_python warnings -W error

# Require the documented rejection status. A crash cannot pass this check.
reject() {
    code=0
    "$1" < "$2" > /dev/null || code=$?
    test "$code" -eq "$3"
}

run_c() {
    echo "GCC $*"
    for unit in digits stencil engine; do
        gcc -std=c11 -pedantic -Wall -Wextra -Werror -ffp-contract=off "$@" \
            "$unit.c" -lm -o "$work/$unit"
    done
    "$work/digits" < "$work/base/input.txt" > "$work/digits.txt"
    "$work/stencil" < "$work/base/stencils.txt" > "$work/values.txt"
    "$work/engine" < "$work/base/nodes.txt" > "$work/results.tsv"
    for file in digits.txt values.txt results.tsv; do
        cmp "$work/base/$file" "$work/$file"
    done
    sed '1s/^../60/' "$work/base/input.txt" > "$work/bad"
    reject "$work/digits" "$work/bad" 1
    sed '1s/ [0-9]*$/ 0/' "$work/base/stencils.txt" > "$work/bad"
    reject "$work/stencil" "$work/bad" 1
    sed '$d' "$work/base/nodes.txt" > "$work/bad"
    reject "$work/engine" "$work/bad" 2
}

run_c -O3
export ASAN_OPTIONS=halt_on_error=1:detect_leaks=1
export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1
run_c -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie
echo 'PASS | 3 Python modes, 2 C builds, 9 iterates, 2 binary64 traps, 729 interpolants, 60 tests of association'
