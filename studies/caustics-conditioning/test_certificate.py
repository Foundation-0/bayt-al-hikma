# SPDX-License-Identifier: Apache-2.0
"""Check the JSON independently, without importing or running the generator."""
import json
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path


PRECISION = {"FP16": 11, "FP32": 24, "FP64": 53}
RADICES = {"S2", "S3", "S4", "S5"}
FLIPS = RADICES | {"FP16", "FP32"}


def check(condition, label):
    if not condition:
        raise RuntimeError(label)


def encode(x, fmt):
    """Scale into an integer significand, then compare distances explicitly."""
    if x < 0:
        return -encode(-x, fmt)
    if fmt in RADICES:
        k = 60**int(fmt[-1])
        return Q(x*k//1, k)
    if not x:
        return Q(0)
    bound = 2**PRECISION[fmt]
    scale = Q(1)
    while x*scale < bound//2:
        scale *= 2
    if fmt == "FP16":
        scale = min(scale, 2**24)
    y = x*scale
    check(y < bound, "fixture out of range")
    a = y//1
    up = 2*y > 2*a+1 or (2*y == 2*a+1 and a % 2 == 1)
    return Q(a+int(up), scale)


def cubics(data):
    def read(row):
        a, c, delta, n = map(Q, row)
        x = 2*a/3
        peak = x*x*(a-x)
        check(a > 0 and c > 0 and delta == 27*(peak-c), "maximum")
        check(n == (2 if c < peak else int(c == peak)), "positive roots")
        return a, c, n

    check([read(row) for row in data["a3"]] == [(3, i, 5-i) for i in (3, 4, 5)], "fold")
    check([(r[0], r[1]) for r in data["brackets"]] ==
          [(i, j) for i in (8, 64, 1024, 65536) for j in (-1, 1)], "bracket grid")
    for n, side, low, high, rl, rh in data["brackets"]:
        xs = [Q(2, 3)+side*Q(w) for w in (low, high)]
        vals = [x*x*(1-x)-Q(4, 27)+Q(1, n*n) for x in xs]
        check(vals[0] > 0 > vals[1], "unshifted cubic")
        slopes = [Q(2, n)/abs(2*x-3*x*x) for x in xs]
        check(slopes == [Q(rh), Q(rl)] and Q(rl) < Q(rh), "slope bounds")
    check(set(data["flips"]) == set(data["thresholds"]) == FLIPS, "cubic formats")
    for fmt, cases in data["flips"].items():
        check(len(cases) == len(data["thresholds"][fmt]) == 2, "threshold count")
        for i, (before, after) in enumerate(cases):
            a, c, n = read(before)
            b, d, m = read(after)
            check((b, d, n, m) == (encode(a, fmt), encode(c, fmt), 2-2*i, 2*i), "flip")
            left, right = map(Q, data["thresholds"][fmt][i])
            check((c > right if n else c < left) and left <= right, "flip side")
            h = Q(1, 60**int(fmt[-1]) if fmt in RADICES else 2**(PRECISION[fmt]-1))
            for edge, upper in ((left, False), (right, True)):
                offset = Q(1, 2) if fmt in PRECISION else 0
                check((edge/h + offset).denominator == 1, "grid edge")
                j, k = [27*encode(edge+step*h/8, fmt) for step in (-1, 1)]
                peak = 4*b**3
                check((j <= peak < k) if upper else (j < peak <= k), "transition")


def resultant(q):
    """Sylvester determinant by row elimination, including singular cases."""
    derivative = [i*q[i] for i in range(1, 5)]
    rows = [[Q(0)]*i+p[::-1]+[Q(0)]*(7-i-len(p))
            for p in (q, derivative) for i in range(8-len(p))]
    det = Q(1)
    for i in range(7):
        j = next((j for j in range(i, 7) if rows[j][i]), None)
        if j is None:
            return Q(0)
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            det = -det
        det *= rows[i][i]
        for j in range(i+1, 7):
            f = rows[j][i]/rows[i][i]
            rows[j] = [x-f*y for x, y in zip(rows[j], rows[i])]
    return det


def optics(row, count, symmetric=False, outside=False):
    points = [tuple(map(Q, row[k])) for k in ("A", "B")]
    q = list(map(Q, row["Q"]))
    check(len(q) == 5 and q[4] != 0, "chart")
    for x, y in points:
        check(x*x+y*y > 1 if outside else x*x+y*y < 1, "mirror side")

    def at(t):
        return sum(c*t**i for i, c in enumerate(q))

    for t in map(Q, range(-2, 3)):
        u, v = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        (r, s), (p, w) = [(1-u*x-v*y, u*y-v*x) for x, y in points]
        check((r*w+s*p)*(1+t*t)**2 == at(t), "radial equation")
    disc = resultant(q)/q[4]
    check(disc == Q(row["disc"]), "resultant")
    if symmetric:
        (h, d), other = points
        check(other == (-h, d) and h > 0 and d > 0, "symmetry")
        gap = (d*d+h*h)**2-d*d
        check(count == (4 if gap > 0 else 2) and (gap == 0) == (disc == 0), "quadratic factors")
        if outside:
            check(d > 1 and h*h+d*d > 1, "one visible apex")
    elif count == 4:
        values = [at(t) for t in (-10, Q(-1, 8), 0, Q(1, 8), 10)]
        check(all(x*y < 0 for x, y in zip(values, values[1:])), "four sign changes")
    elif count == 2:
        check(disc < 0, "one conjugate pair")
    else:
        check(q[0] == q[1] == 0 and q[2] and q[3]**2 > 4*q[2]*q[4], "double point")
    expected = ([2, 0, 2] if symmetric else [3, 0, 1]) if not disc else [3, 1, 0]
    check(row["sturm"] == ([4, 0, 0] if count == 4 else expected), "variations")
    check(row["physical"] == (1 if outside else count), "visible count")
    return points


def mirrors(data):
    check(len(data["fold"]) == len(data["symmetric"]) == 4, "control count")
    for i, (row, n) in enumerate(zip(data["fold"], (2, 3, 4, 3))):
        source, eye = optics(row, n)
        r, s = (Q(1, 2), Q(8, 9)) if i < 3 else (Q(4, 5), Q(8, 15))
        eta = Q(i-1, 900) if i < 3 else 0
        check(1/r+1/s == Q(25, 8) and source == (1-r, 3*r/4) and
              eye == (1-s, eta-3*s/4), "fold inputs")
    for i, row in enumerate(data["symmetric"]):
        a, _ = optics(row, 2 if i < 2 else 4, symmetric=True, outside=i == 3)
        radius = [Q(3, 5), Q(4, 5), Q(9, 10), Q(2)][i]
        check(a == (3*radius/5, 4*radius/5), "symmetric inputs")
    check(set(data["flips"]) == FLIPS, "mirror formats")
    for fmt, cases in data["flips"].items():
        check(len(cases) == 2, "mirror pair")
        for i, (before, after) in enumerate(cases):
            original = optics(before, 4-2*i)
            stored = optics(after, 2+2*i)
            check(stored == [tuple(encode(x, fmt) for x in pt) for pt in original], "eye")


def independent_pi():
    # atan(1/2) + atan(1/3) = pi/4. Each tail < 2^-161.
    p = 4*sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for q in (2, 3) for j in range(80))
    grid = 10**44
    a = (p*grid)//1
    return Q(a, grid), Q(a+2, grid)


def sine(x, terms):
    term = total = x
    for j in range(1, terms):
        term *= -x*x/(2*j*(2*j+1))
        total += term
    return total


def accurate(value, b, ds):
    for d in ds:
        check(Q(2)**(-b-1)*d < abs(value-d) <= Q(2)**(-b)*d, "accuracy bits")
    check(value < ds[0] or value > ds[1], "error crosses zero")


def dips(data):
    pi = independent_pi()
    tables = data["formats"]
    check(set(tables) == set(PRECISION) | RADICES, "dip formats")
    check(len(data["lost_places"]) == 60, "dip grid")
    zeros = {fmt: [0]*3 for fmt in tables}
    radii = {}
    for m, gap in enumerate(data["lost_places"], 1):
        z, Z = [m*p/21600 for p in pi]
        ss = [sine(z, 12), sine(Z, 13)]
        ds = [2*x*x for x in ss]
        radii[m] = [1/d-1 for d in reversed(ds)]
        check(Q(2)**(-gap) <= ds[0] < ds[1] < Q(2)**(1-gap), "exponent gap")
        for fmt, table in tables.items():
            check(len(table["bits"]) == 60, "minute count")
            c, s = encode(1-ds[0], fmt), encode(ss[0], fmt)
            check(c == encode(1-ds[1], fmt) and s == encode(ss[1], fmt), "cell")
            values = [1-c, encode(2*s*s, fmt), 2*s*s]
            for i, v in enumerate(values):
                accurate(v, table["bits"][m-1][i], ds)
                zeros[fmt][i] += int(v == 0)
                if m == 34:
                    row = table["at34"]
                    check(v == Q(row["denominators"][i]), "stored denominator")
                    errors = row["radius_relative"][i]
                    if v:
                        l, h = map(Q, errors)
                        check(all(l <= c/v/r-1 <= h for r in radii[m]), "radius error")
                    else:
                        check(errors is None, "division by zero")
        if m == 34:
            nominal_d = ds
            sins = [sine(2*z, 12), sine(2*Z, 13)]
            slopes = [-s/(d*(1-d)) for s, d in zip(reversed(sins), ds)]
            elasticities = [2*t*g for t, g in zip((Z, z), slopes)]
    for fmt in tables:
        check(zeros[fmt] == tables[fmt]["zero_counts"], "underflows")
    a, b = radii[34]
    eps = Q(1, 10000)
    for key, bounds in {
        "D": nominal_d, "R_over_h": (a, b), "log_slope": slopes, "elasticity": elasticities,
        "R_at_652_and_one_twentieth": [x*Q(13041, 20) for x in (a, b)],
        "height_relative": (-eps, eps),
        "angle_relative": (radii[35][0]/b-1, radii[33][1]/a-1),
        "joint_relative": ((1-eps)*radii[35][0]/b-1, (1+eps)*radii[33][1]/a-1),
    }.items():
        l, h = map(Q, data["at34"][key])
        check(l <= bounds[0] <= bounds[1] <= h, key)


def corruptions(data):
    cases = [
        (cubics, "tusi", ("a3", 1, 3), 2, "positive roots"),
        (cubics, "tusi", ("brackets", 0, 5), "1", "slope bounds"),
        (cubics, "tusi", ("thresholds", "FP16", 0, 0), "1", "grid edge"),
        (mirrors, "haytham", ("fold", 0, "disc"), "0", "resultant"),
        (mirrors, "haytham", ("fold", 1, "Q", 2), "0", "radial equation"),
        (mirrors, "haytham", ("symmetric", 3, "physical"), 4, "visible count"),
        (dips, "biruni", ("formats", "FP16", "bits", 0, 1), 10, "accuracy bits"),
        (dips, "biruni", ("lost_places", 0), 24, "exponent gap"),
    ]
    for verify, section, path, value, reason in cases:
        sample = deepcopy(data[section])
        node = sample
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = value
        try:
            verify(sample)
        except RuntimeError as error:
            check(str(error) == reason, "unexpected rejection")
        else:
            raise RuntimeError(f"accepted corruption at {path}")


if __name__ == "__main__":
    certificate = json.loads(Path(__file__).with_name("certificate.json").read_bytes())
    cubics(certificate["tusi"])
    mirrors(certificate["haytham"])
    dips(certificate["biruni"])
    corruptions(certificate)
    print("Independent checks and eight negative controls passed")
