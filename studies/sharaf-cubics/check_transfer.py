# SPDX-License-Identifier: Apache-2.0
"""Check the maximum gap against continuum's cubic Bregman summand offline."""

import argparse
import ast
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path


SOURCE_SHA256 = "7698973b4c294c2fcb2eca28d583b010863d630d270774ceddcf8a48639b0755"


def load_divergence(path: Path):
    source = path.read_bytes()
    if sha256(source).hexdigest() != SOURCE_SHA256:
        raise SystemExit("Unexpected continuum source SHA-256")
    # Compile just the pinned function, without imports or module side effects.
    (fn,) = (node for node in ast.parse(source).body
             if isinstance(node, ast.FunctionDef) and node.name == "cubic_bregman_div")
    allowed = dict(any=any, sum=sum, zip=zip, ValueError=ValueError)
    scope = dict(__builtins__=allowed, Fraction=Q, Vec=list)
    exec(compile(ast.Module(body=[fn], type_ignores=[]), path.name, "exec"), scope)
    return scope[fn.name]


def gap(x: Q, m: Q) -> Q:
    a = 3 * m**2
    return (a * m - m**3) - (a * x - x**3)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="continuum file defining cubic_bregman_div")
    divergence = load_divergence(parser.parse_args().source)
    grid = sorted({Q(j, k) for j in range(1, 18) for k in range(1, 12)})
    for x in grid:
        for m in grid:
            if gap(x, m) != 3 * divergence([x], [m]):
                raise ValueError(f"Scalar mismatch for x={x}, m={m}")

    # Three vector calls from continuum's projection example.
    p = list(map(Q, [3, 1, 4, 2]))
    q = list(map(Q, [2, 2, 3, 3]))
    r = [Q(3)] * 4
    for u, v, expected in [(p, q, 30), (p, r, 46), (q, r, 16)]:
        total = sum(gap(x, m) for x, m in zip(u, v, strict=True))
        if total != expected or divergence(u, v) != Q(total, 3):
            raise ValueError("Vector normalization mismatch")

    for x, m in [(0, 2), (2, 0), (-1, 2), (2, -1)]:
        try:
            divergence([Q(x)], [Q(m)])
        except ValueError:
            continue
        raise ValueError(f"Domain guard missed x={x}, m={m}")

    # For b*x² - x³ with m=2b/3 the gap loses b*(x-m)².
    b, m, x = Q(3), Q(2), Q(1)
    other_gap = (b * m**2 - m**3) - (b * x**2 - x**3)
    if (other_gap, 3 * divergence([x], [m])) != (2, 5):
        raise ValueError("Expected distinct gaps for the quadratic and linear terms")
    print(f"PASS scalar_pairs={len(grid)**2} vectors=3 domain_rejections=4 quadratic_gap=2 summand=5")


if __name__ == "__main__":
    main()
