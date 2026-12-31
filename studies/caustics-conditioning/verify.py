# SPDX-License-Identifier: Apache-2.0
"""Recompute the three certificates using integer and rational arithmetic."""
import argparse
import json
from fractions import Fraction as F
from math import factorial
from pathlib import Path


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sign(x):
    return (x > 0) - (x < 0)


def exponent(x):
    """Floor of log2 for a positive rational."""
    require(x > 0, "nonpositive logarithm")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    return e - (x < F(2)**e)


# Significand precision, least and greatest normal exponents.
BINARY = {"FP16": (11, -14, 15), "FP32": (24, -126, 127), "FP64": (53, -1022, 1023)}
FORMATS = [*BINARY, "S2", "S3", "S4", "S5"]
CLIFFS = [name for name in FORMATS if name != "FP64"]


def quantize(x, name):
    x = F(x)
    if name not in BINARY:
        scale = 60**int(name[1:])
        return F(int(x * scale), scale)  # truncate towards zero
    if not x:
        return x
    p, emin, emax = BINARY[name]
    step = F(2)**(max(emin, exponent(abs(x))) + 1 - p)
    value = step * round(x / step)  # exact Fraction, ties to even
    require(abs(value) < F(2)**(emax + 1), "binary overflow")
    return value


# Ascending coefficients. The empty list represents zero.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def remainder(p, q):
    r = p.copy()
    while len(r) >= len(q):
        factor = r[-1] / q[-1]
        offset = len(r) - len(q)
        for i, c in enumerate(q):
            r[offset+i] -= factor*c
        trim(r)
    return r


def sturm(coeffs, positive=False):
    p = trim(list(map(F, coeffs)))
    require(len(p) >= 2, "constant polynomial")
    if positive:
        require(p[0] != 0, "zero endpoint")
    chain = [p, [i*p[i] for i in range(1, len(p))]]
    while True:
        r = remainder(*chain[-2:])
        if not r:
            break
        chain.append([-c for c in r])

    def variations(side):
        signs = [sign(q[-1])*side**(len(q)-1) if side else sign(q[0])
                 for q in chain]
        signs = [s for s in signs if s]
        return sum(x != y for x, y in zip(signs, signs[1:]))

    return [variations(0 if positive else -1), variations(1), len(chain[-1])-1]


def maximum(a):
    return 4 * F(a)**3 / 27


def cubic(a, c):
    require(a > 0 and c > 0, "positive data required")
    delta = 4*a**3 - 27*c
    left, right, gcd = sturm([c, 0, -a, 1], positive=True)
    require((left-right, gcd) == (1+sign(delta), int(delta == 0)), "cubic count")
    return [a, c, delta, left-right]


def cubic_study():
    cliffs = {}
    thresholds = {}
    for name in CLIFFS:
        binary = name in BINARY
        u = F(4, 2**BINARY[name][0]) if binary else F(1, 60**int(name[1:]))
        inputs = ([2+2*u/5, 2+3*u/5] if binary else [2+7*u/8, F(1, 2)+3*u/2])
        pairs = []
        thresholds[name] = []
        for a, direction in zip(inputs, (1, -1)):
            c = maximum(a) - direction*u/100
            before = cubic(a, c)
            after = cubic(quantize(a, name), quantize(c, name))
            require([before[-1], after[-1]] == [1+direction, 1-direction], "cubic flip")
            # For fixed rounded a, find the transition into strictly
            # insoluble data and the end of the two-root regime.
            m = maximum(after[0])
            tick = u/2 if binary else u
            require(not binary or 1 < m < 2, "unexpected binade")
            below = -((-m)//tick)-1
            above = m//tick+1
            bias = F(1, 2) if binary else 0
            edges = [(below+1-bias)*tick, (above-bias)*tick]
            for edge, index in zip(edges, (below+1, above)):
                require(quantize(edge-tick/4, name) == (index-1)*tick and
                        quantize(edge+tick/4, name) == index*tick, "cell boundary")
            require((edges[1] < c < maximum(a)) if direction == 1 else
                    (maximum(a) < c < edges[0]), "strict flip interval")
            thresholds[name].append(edges)
            pairs.append([before, after])
        cliffs[name] = pairs

    bounds = []
    for n in (8, 64, 1024, 65536):
        t = F(1, n)
        for side in (-1, 1):
            lo = t - side*t*t/2
            hi = lo + 3*t**3
            require(0 < lo < hi <= F(1, 4), "outside monotone branch")
            require(lo**2*(1+side*lo) < t*t < hi**2*(1+side*hi), "root bracket")
            ratios = [2*t/(2*w+3*side*w*w) for w in (hi, lo)]
            require(1-3*t < ratios[0] < ratios[1] < 1+3*t, "sensitivity bracket")
            bounds.append([n, side, lo, hi, *ratios])
    return {"a3": [cubic(3, c) for c in (3, 4, 5)],
            "brackets": bounds, "flips": cliffs, "thresholds": thresholds}


def quartic(A, B):
    x, y = A
    u, v = B
    m, n = x*v+y*u, x*u-y*v
    return [y+v-m, 4*n-2*(x+u), 6*m, -4*n-2*(x+u), -y-v-m]


def discriminant(coeffs):
    e, d, c, b, a = coeffs
    i = 12*a*e-3*b*d+c*c
    j = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return F(4*i**3-j**2, 27)


def mirror(A, B, expected, exterior=False):
    q = quartic(A, B)
    require(q[-1] != 0, "this table requires a finite chart")
    disc = discriminant(q)
    left, right, gcd = sturm(q)
    count = left-right
    require((count, gcd) == expected, "mirror multiplicity")
    require(sign(disc) == (0 if gcd else sign(count-3)), "quartic discriminant")
    if exterior:
        # Only the symmetric exterior fixture. The off-axis roots have
        # opposite normal signs. At the bottom both segments are occluded.
        h, d = A
        r2 = h*h + d*d
        require(B == (-h, d) and d > 1 and h != 0, "exterior geometry")
        require((1-d*d/r2)**2-h*h*(1-d*d/r2**2) < 0, "off-axis sign")
        physical = 1
    else:
        require(all(x*x+y*y < 1 for x, y in (A, B)), "interior geometry")
        physical = count
    return {"A": A, "B": B, "Q": q, "disc": disc, "sturm": [left, right, gcd],
            "physical": physical}


def mirror_study():
    A, B = (F(1, 2), F(3, 8)), (F(1, 9), F(-2, 3))
    C, D = (F(1, 5), F(3, 5)), (F(7, 15), F(-2, 5))
    folds = [mirror(A, (B[0], B[1]+F(i, 900)), (3+i, int(i == 0)))
             for i in (-1, 0, 1)]
    folds.append(mirror(C, D, (3, 1)))
    for row in (folds[1], folds[-1]):
        q = row["Q"]
        require(q[:2] == [0, 0] and q[2] and q[3]**2 > 4*q[2]*q[4], "simple fold")

    symmetric = []
    for r in (F(3, 5), F(4, 5), F(9, 10), F(2)):
        h, d = 3*r/5, 4*r/5
        expected = (2, 2) if d == r*r else (2 if d > r*r else 4, 0)
        row = mirror((h, d), (-h, d), expected, exterior=r > 1)
        require(row["Q"] == [2*d, -4*r*r, 0, 4*r*r, -2*d], "symmetric factors")
        require(row["disc"] == 2**14*(r**4-d*d)**3, "symmetric discriminant")
        symmetric.append(row)

    cliffs = {}
    for name in CLIFFS:
        pairs = []
        for count in (4, 2):
            if name in BINARY:
                step = F(1, 2**BINARY[name][0])
                source, eye = A, B
                shift = (3-count)*step/16
                dx, dy = 5*shift, 3*shift
            else:
                step = F(1, 60**int(name[1:]))
                source, eye = (C, D) if count == 4 else (A, B)
                dx = dy = -step/16
            eye = (eye[0]+dx, eye[1]+dy)
            before = mirror(source, eye, (count, 0))
            after = mirror(tuple(quantize(x, name) for x in source),
                           tuple(quantize(x, name) for x in eye), (6-count, 0))
            pairs.append([before, after])
        cliffs[name] = pairs
    return {"fold": folds, "symmetric": symmetric, "flips": cliffs}


# Outward compression keeps the Taylor denominators small.
SCALE = 10**40


def enclose(lo, hi, scale=SCALE):
    require(lo <= hi, "reversed interval")
    return [F((lo*scale)//1, scale), F(-((-hi*scale)//1), scale)]


def arctan_bounds(q):
    partial = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(32))
    return partial, partial+F(1, 65*q**65)


def pi_bounds():
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    return enclose(16*a-4*d, 16*b-4*c)


def series(x, odd, terms):
    return sum((-1)**j*x**(2*j+odd)/factorial(2*j+odd) for j in range(terms))


def dip(minutes, pi):
    lo, hi = [minutes*p/10800 for p in pi]
    require(0 < lo < hi < F(1, 50), "angle domain")
    c, C = enclose(series(hi, 0, 10), series(lo, 0, 11))
    s, S = enclose(series(lo/2, 1, 10), series(hi/2, 1, 11))
    require(2*s*s <= 1-c and 1-C <= 2*S*S, "half-angle inconsistency")
    return (c, C), (s, S)


def radius_ratio(cosines):
    return [c/(1-c) for c in cosines]


def bits(value, interval):
    """Largest integer b with relative error <= 2**(-b)."""
    lo, hi = interval
    require(value < lo or value > hi, "uncertified nonzero error")
    a, b = [exponent(x/abs(value-x)) for x in interval]
    require(a == b, "ambiguous bit count")
    return a


def rounded(interval, name):
    a, b = [quantize(x, name) for x in interval]
    require(a == b, "ambiguous rounding cell")
    return a


def measurement(angles, pi):
    (c, C), _ = angles[34]
    r, R = radius_ratio((c, C))
    lower = radius_ratio(angles[35][0])[0]
    upper = radius_ratio(angles[33][0])[1]
    eps = F(1, 10000)
    angle = enclose(lower/R-1, upper/r-1, 10**9)
    total = enclose((1-eps)*lower/R-1, (1+eps)*upper/r-1, 10**9)
    require(radius_ratio(angles[33][0])[0] > R*(1+500*eps), "angle effect")
    require(radius_ratio(angles[35][0])[1] < r*(1-500*eps), "angle effect")
    lo, hi = [34*p/10800 for p in pi]
    sn, Sn = enclose(series(lo, 1, 10), series(hi, 1, 11))
    g, G = (1+C)/(Sn*C), (1+c)/(sn*c)
    return {"D": enclose(1-C, 1-c, 10**25),
            "R_over_h": enclose(r, R, 10**12),
            "R_at_652_and_one_twentieth": enclose(r*F(13041, 20), R*F(13041, 20), 10**6),
            "log_slope": enclose(-G, -g, 10**9),
            "elasticity": enclose(-hi*G, -lo*g, 10**9),
            "height_relative": [-eps, eps], "angle_relative": angle, "joint_relative": total}


def dip_study():
    pi = pi_bounds()
    angles = {m: dip(m, pi) for m in range(1, 61)}
    gaps = []
    tables = {name: {"bits": [], "zero_counts": [0, 0, 0]} for name in FORMATS}
    for m, (cosines, sines) in angles.items():
        D = [1-c for c in reversed(cosines)]
        require(exponent(D[0]) == exponent(D[1]), "ambiguous cancellation")
        gaps.append(-exponent(D[0]))
        for name, table in tables.items():
            c = rounded(cosines, name)
            s = rounded(sines, name)
            direct = 1-c
            require(quantize(direct, name) == direct, "inexact subtraction")
            guarded = 2*s*s
            values = [direct, quantize(guarded, name), guarded]
            table["bits"].append([bits(x, D) for x in values])
            for i, value in enumerate(values):
                table["zero_counts"][i] += int(value == 0)
            if m == 34:
                r, R = radius_ratio(cosines)
                table["at34"] = {
                    "denominators": values,
                    "radius_relative": [enclose(c/(v*R)-1, c/(v*r)-1, 10**20)
                                        if v else None for v in values]}
    return {"at34": measurement(angles, pi), "lost_places": gaps, "formats": tables}


def identities():
    for name, (p, emin, _) in BINARY.items():
        tick = F(2)**(1-p)
        tiny = tick*F(2)**emin
        require(quantize(1+tick/2, name) == 1 and
                quantize(1+3*tick/2, name) == 1+2*tick, "ties to even")
        require(quantize(tiny/2, name) == 0 and
                quantize(3*tiny/2, name) == 2*tiny, "gradual underflow")
    # Polynomial equalities after normalising a=1 (degree at most three).
    for x in map(F, range(4)):
        for side in (-1, 1):
            z = F(2, 3)+side*x
            require(z*z*(1-z) == F(4, 27)-x*x-side*x**3, "translation")
    # Clear the log derivative by sin(theta) cos(theta) (1-cos(theta)).
    # With z=cos(theta) and sin^2(theta)=1-z^2 both sides have degree <= 3.
    for z in map(F, range(4)):
        require(-(1-z*z)*(1-z)-z*(1-z*z) == -(1+z)*(1-z), "dip identity")


def render(data, depth=0):
    """Keep short rows readable without putting the whole file on one line."""
    compact = json.dumps(data, default=str, sort_keys=True)
    if len(compact) <= 110 or not isinstance(data, (dict, list)):
        return compact
    pad = "  "*depth
    if isinstance(data, dict):
        begin, end = "{", "}"
        rows = [json.dumps(k)+": "+render(v, depth+1) for k, v in sorted(data.items())]
    else:
        begin, end = "[", "]"
        rows = [render(v, depth+1) for v in data]
    return begin+"\n"+",\n".join(pad+"  "+s for s in rows)+"\n"+pad+end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--standalone", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    identities()
    result = {"tusi": cubic_study(), "haytham": mirror_study(), "biruni": dip_study()}
    output = render(result)+"\n"
    if args.check:
        require(output.encode() == Path(__file__).with_name("certificate.json").read_bytes(),
                "certificate mismatch")
        print("Exact replay passed")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
