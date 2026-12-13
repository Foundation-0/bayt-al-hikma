#!/bin/sh
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
export LEAN_BUILD_LOCK="${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}"
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# Reject unexpected entries before compiling or importing local sources.
test -z "$(find . \( -type l -o -name .lake -o -name __pycache__ \) -print)"
sha256sum -c SHA256SUMS --quiet
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    python3 $flags oracle.py > "$work/cert"
    cmp certificate.json "$work/cert"
done
python3 -I -B oracle.py --emit-c-inputs "$work"

reject_input() {
    status=0
    "$work/kernel" "$2" "$3" > "$work/rejected" || status=$?
    if [ "$status" -ne "$1" ]; then
        echo "Expected status $1, received $status" >&2
        exit 1
    fi
}

for build in fast sanitised; do
    case $build in
        fast) opts='-O3' ;;
        sanitised) opts='-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -no-pie' ;;
    esac
    opts="-std=c11 -Wall -Wextra -Werror -pedantic $opts"
    gcc $opts c/sahl_kernel.c -o "$work/kernel"
    gcc $opts -DSAHL_LIBRARY c/sahl_kernel.c c/bench_compare.c -o "$work/bench"
    "$work/kernel" "$work/bench.txt" "$work/rays.txt" > "$work/$build"
    cmp "$work/expected.txt" "$work/$build"
    tail -1 "$work/$build"
    # Corrupt each generated field, including signs and denominator.
    for field in 1 2 3 4 5 6 7 8 9 10 11 12 13; do
        awk -v i="$field" 'NR==1 { $i += 1; print; exit }' "$work/bench.txt" > "$work/bad"
        reject_input 4 "$work/bad" "$work/rays.txt"
    done
    for row in '0 2 2 1 1 4294967296' '0 2 3 1 1 4294967296' '1 3 2 2 1 8589934592' \
               '0 3 2 4 1 17179869184' '2 3 0 1 1 4294967296' '2 3 2 1 1 0'; do
        printf '%s\n' "$row" > "$work/bad"
        reject_input 5 "$work/bench.txt" "$work/bad"
    done
    for row in '' '1 2' '1 3 2 1 1 4294967296 extra' '999999999999999999999'; do
        printf '%s\n' "$row" > "$work/bad"
        reject_input 3 "$work/bench.txt" "$work/bad"
        reject_input 3 "$work/bad" "$work/rays.txt"
    done
    echo "$build"
    "$work/bench"
done

for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    echo "Python $flags"
    # The verifier uses flock on LEAN_BUILD_LOCK for each build and fresh replay.
    python3 $flags verify.py --check --check-c-output "$work/fast" > "$work/verified"
    python3 $flags test_mutants.py > "$work/tested"
    cat "$work/verified" "$work/tested" > "$work/result"
    cat "$work/result"
    if [ -f "$work/first" ]; then
        cmp "$work/first" "$work/result"
    else
        cp "$work/result" "$work/first"
    fi
done
sha256sum -c SHA256SUMS
test -z "$(find . \( -type l -o -name .lake -o -name __pycache__ -o -name '*.o' -o -name '*.olean' \) -print)"
