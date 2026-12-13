"""Rational isolation of the small sine root. Polynomial coefficients run low to high."""

from fractions import Fraction as Q
from math import isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compose(p, q):
    result = []
    for a in reversed(p):
        row = [Q(0)] * (len(result) + len(q) - 1 if result else 1)
        for i, u in enumerate(result):
            for j, v in enumerate(q):
                row[i + j] += u * v
        row[0] += a
        result = row
    return result


def divide(p, q):
    r = list(map(Q, p))
    quotient = [Q(0)] * (len(p) - len(q) + 1)
    while len(r) >= len(q):
        k = len(r) - len(q)
        quotient[k] = r[-1] / q[-1]
        for i, a in enumerate(q):
            r[i + k] -= quotient[k] * a
        while r and not r[-1]:
            r.pop()
    return quotient, r


# A(sin 15°) = 0, A(sin 3°) != 0, S5(sin 3°) = sin 15°.
A = [1, 0, -16, 0, 16]
S5 = [0, 5, 0, -20, 0, 16]
S3 = [0, 3, 0, -4]
P16, REMAINDER = divide(compose(A, S5), A)
P48 = compose(P16, S3)
require(not REMAINDER and len(P16) == 17 and len(P48) == 49, "sine polynomials")
require(all(a.denominator == 1 for a in P16 + P48), "integral coefficients")


def value(p, x):
    y = Q(0)
    for a in reversed(p):
        y = y * x + a
    return y


def derivative(p):
    return [i * p[i] for i in range(1, len(p))]


def sturm(p):
    chain = [p, derivative(p)]
    while len(chain[-1]) > 1:
        _, r = divide(*chain[-2:])
        require(r, "repeated root")
        # Positive rescaling of the *negative* remainder preserves variations.
        chain.append([-a / abs(r[-1]) for a in r])
    return chain


def variations(chain, x):
    signs = [v > 0 for p in chain if (v := value(p, x))]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def krawczyk(p, lo, hi):
    """Enclose K(m,I) by interval Horner on p' with Y = 1/p'(m)."""
    require(0 <= lo < hi, "positive interval required")
    dp = derivative(p)
    m = Q(lo + hi, 2)
    d = value(dp, m)
    require(d, "singular midpoint")
    lower = upper = Q(0)
    for a in reversed(dp):
        lower = a + min(lower * lo, lower * hi)
        upper = a + max(upper * lo, upper * hi)
    eta = max(abs(1 - lower / d), abs(1 - upper / d))
    center = m - value(p, m) / d
    radius = eta * (hi - lo) / 2
    require(eta < 1 and lo < center - radius <= center + radius < hi,
            "Krawczyk strict inclusion")
    return center - radius, center + radius, eta


def isolate(p, upper, places):
    """Bisect on a base-60 lattice, then verify both the domain and the cell."""
    scale = 60**places
    left, right = 0, upper * scale // 1
    require(right == upper * scale and value(p, Q(0)) > 0 > value(p, upper),
            "initial sign bracket")
    while right - left > 1:
        mid = (left + right) // 2
        if value(p, Q(mid, scale)) > 0:
            left = mid
        else:
            right = mid
    lo, hi = Q(left, scale), Q(right, scale)
    require(value(p, lo) > 0 > value(p, hi), "cell sign bracket")
    chain = sturm(p)
    v = [variations(chain, t) for t in (Q(0), lo, hi, upper)]
    require(v[0] - v[3] == v[1] - v[2] == 1, "Sturm root count")
    kl, kh, eta = krawczyk(p, lo, hi)
    # Retain outward-rounded K endpoints to keep the certificate small.
    grid = scale * 60**4
    a, b = Q(kl * grid // 1, grid), Q(-(-kh * grid // 1), grid)
    eta_bound = Q(-(-eta * scale // 1), scale)
    require(lo < a <= kl <= kh <= b < hi and eta <= eta_bound < 1,
            "outward Krawczyk enclosure")
    return (lo, hi), {
        "degree": len(p) - 1, "domain_upper": str(upper), "variations": v,
        "cell": [str(lo), str(hi)], "krawczyk": [str(a), str(b)],
        "krawczyk_slope_bound": str(eta_bound),
    }


def radical_sin3():
    """sin(18° - 15°) = ((√6 + √2)(√5 - 1) - (√6 - √2)√(10 + 2√5))/16."""
    scale = 60**26

    def root(x):
        i = isqrt(x * scale**2 // 1)
        return Q(i, scale), Q(i + 1, scale)

    a, b = root(2)
    c, d = root(5)
    e, f = root(6)
    g, _ = root(10 + 2 * c)
    _, h = root(10 + 2 * d)
    require(e > b and c > 1, "radical signs")
    return (((e + a) * (c - 1) - (f - a) * h) / 16,
            ((f + b) * (d - 1) - (e - b) * g) / 16)


B = Q(7, 400)
L = 4 * B**2


def sin1_interval():
    return isolate(P48, B, 24)[0]


def iteration(s, x):
    """Nine updates from zero with a downward-rounded input and grid."""
    slo, shi = s
    require(0 < slo < shi and (shi + 4 * B**3) / 3 < B and L < Q(1, 800),
            "invariant interval and contraction")
    scale = 60**16
    q, error = Q(0), B
    defect = (shi - slo) / 3 + Q(1, scale)
    for _ in range(9):
        q = Q(((slo + 4 * q**3) / 3) * scale // 1, scale)
        error = L * error + defect
        require(0 <= q <= x[0] < x[1] <= q + error <= B, "iteration bound")
    ideal = B * L**9
    require(error == ideal + defect * (1 - L**9) / (1 - L), "error budget")
    require(q * 60**14 // 1 == (q + error) * 60**14 // 1, "iteration prefix")
    return {"L": str(L), "steps": 9, "iterate": str(q), "ideal_bound": str(ideal),
            "with_truncation_bound": str(error)}


def binary64(x):
    """Nearest-even binary64 on the positive normal range used below."""
    require(x > 0, "positive argument")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**e:
        e -= 1
    require(-1022 <= e <= 1023, "binary64 normal range")
    ulp = Q(2)**(e - 52)
    y = round(x / ulp) * ulp
    require(y < 2**1024, "binary64 overflow")
    return y


def traps(lo, hi):
    f = binary64(lo)
    require(f == binary64(hi), "ambiguous binary conversion")
    v = f
    for _ in range(9):
        v = binary64(60 * v) % 1
    tenth = binary64(60 * v)
    require(round(tenth) == 17 and round(lo * 60**10) % 60 == 18,
            "repeated digit extraction")
    # Add twelve tenth-place units to move just above the ninth-place tie.
    shift = Q(12, 60**10)
    scaled = binary64(binary64(f + binary64(shift)) * 60**9)
    require(scaled % 1 == Q(1, 2) and round(scaled) < scaled, "binary64 tie")
    require(scaled < (lo + shift) * 60**9 < (hi + shift) * 60**9 < scaled + Q(1, 100),
            "true value above tie")
    return {"input": str(f), "binary64_tenth": str(tenth),
            "shift": str(shift), "binary64_shifted_scaled": str(scaled),
            "binary64_nearest": round(scaled), "exact_nearest": round((lo + shift) * 60**9)}


def sexagesimal(x, places):
    digits = []
    for _ in range(places):
        x, digit = divmod(x, 60)
        digits.append(f"{digit:02d}")
    return f"{x};" + ",".join(reversed(digits))


def certify():
    s, s_proof = isolate(P16, Q(1, 16), 20)
    x, x_proof = isolate(P48, B, 24)
    rlo, rhi = radical_sin3()
    lo, hi = x
    require(s[0] < rlo < rhi < s[1] and value(A, s[1]) > 0, "sin(3) identification")
    require(s[0] < value(S3, lo) < value(S3, hi) < s[1], "cubic branch")
    require(lo * 60**17 // 1 == hi * 60**17 // 1, "sexagesimal prefix")
    unit = lo * 60**16 // 1
    scaled = lo * 60**17 // 1
    # The unit-scale fixture in veins-and-branches, compared arithmetically.
    reference = [1, 2, 49, 43, 11, 14, 44, 16, 26, 17]
    ref = 0
    for digit in reference:
        ref = 60 * ref + digit
    nearest = round(lo * 60**10)
    require(ref // 60 == unit // 60**7 and ref + 1 == unit // 60**6
            == nearest == round(hi * 60**10), "reference comparison")
    require(Q(1480, 1000) < lo * 60**10 - ref < hi * 60**10 - ref < Q(1481, 1000),
            "error in tenth-place units")
    require(round(lo * 60**11) == round(hi * 60**11), "radius-60 rounding")
    return {
        "sin3": s_proof, "sin1": x_proof, "iteration": iteration(s, x),
        "unit_truncated": sexagesimal(unit, 16), "radius60_truncated": sexagesimal(scaled, 16),
        "unit_nearest": sexagesimal(nearest, 10),
        "radius60_nearest": sexagesimal(round(lo * 60**11), 10),
        "repository_reference": sexagesimal(ref, 10), "matching_places": 9,
        "traps": traps(lo, hi),
    }
