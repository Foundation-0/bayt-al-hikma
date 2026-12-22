"""Reproducible algebra certificates for six historical operator questions."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, isqrt, prod
import json


class Failure(Exception):
    """A failed certificate predicate."""


checks = 0
rejections = []
results = {}
OPEN = "OPENED_EXACT_THEOREM"
PART = "PARTIAL_WITH_EXACT_OBSTRUCTION"
REJECT = "LAW5_REJECTED_DISANALOGY"


def check(condition, reason):
    global checks
    if not condition:
        raise Failure(reason)
    checks += 1


def certify(reason, actual, expected, mutation):
    """Replay exactly the same predicate with a corrupted certificate field."""
    def validate(claim):
        check(actual == claim, reason)

    validate(expected)
    try:
        validate(mutation)
    except Failure as error:
        if str(error) != reason or reason in rejections:
            raise Failure("wrong or repeated rejection") from error
        rejections.append(reason)
    else:
        raise Failure("surviving mutation " + reason)


# Coefficients are in increasing order. Empty tuple represents zero.
def poly(coeffs):
    a = list(coeffs)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b):
    return poly([x + y for x, y in zip(a + (0,)*len(b), b + (0,)*len(a))])


def scale(a, k):
    return poly(k*x for x in a)


def mul(a, b):
    t = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            t[i+j] += x*y
    return poly(t)


def power(a, n):
    out = (1,)
    for _ in range(n):
        out = mul(out, a)
    return out


def deriv(a):
    return poly(i*x for i, x in enumerate(a) if i)


def value(a, x):
    y = 0
    for c in reversed(a):
        y = y*x+c
    return y


def reduce_p(a, p):
    return poly(x % p for x in a) if p else a


def divide(a, b, p=0):
    if not b:
        raise Failure("zero polynomial divisor")
    quot = [0]*max(0, len(a)-len(b)+1)
    inv = pow(b[-1], -1, p) if p else Q(1, b[-1])
    while len(a) >= len(b):
        i = len(a)-len(b)
        quot[i] = a[-1]*inv
        a = reduce_p(add(a, (0,)*i+scale(b, -quot[i])), p)
    return reduce_p(poly(quot), p), a


def gcd_poly(a, b, p=0):
    while b:
        a, b = b, divide(a, b, p)[1]
    return scale(a, Q(1, a[-1])) if not p else reduce_p(scale(a, pow(a[-1], -1, p)), p)


def modpow(a, n, f, p):
    t = (1,)
    while n:
        if n % 2:
            t = divide(mul(t, a), f, p)[1]
        a = divide(mul(a, a), f, p)[1]
        n //= 2
    return t


def splitting(f, p):
    """Factor degrees from deg gcd(f, X^(p^i)-X) at good primes."""
    g = reduce_p(f, p)
    if len(g) < len(f):
        return "degree loss"
    if len(gcd_poly(g, reduce_p(deriv(g), p), p)) > 1:
        return "ramified model"
    x = (0, 1)
    h = x
    out = []
    for i in range(1, len(g)):
        h = modpow(h, p, g, p)
        count = len(gcd_poly(g, reduce_p(add(h, (0, -1)), p), p))-1
        count -= sum(d for d in out if i % d == 0)
        if count < 0 or count % i:
            raise Failure("inconsistent Frobenius count")
        out.extend([i]*(count//i))
        if sum(out) == len(f)-1:
            return tuple(out)
    raise Failure("incomplete factorization")


def sturm(f, lo=None, hi=None):
    """Count distinct real roots. Missing endpoints denote infinities."""
    g, rem = divide(f, gcd_poly(f, deriv(f)))
    if rem:
        raise Failure("squarefree division")
    chain = [g, deriv(g)]
    while chain[-1]:
        chain.append(scale(divide(chain[-2], chain[-1])[1], -1))
    chain.pop()

    def variations(x, direction):
        if x is not None and not value(g, x):
            raise Failure("Sturm endpoint")
        v = [a[-1]*direction**(len(a)-1) if x is None else value(a, x) for a in chain]
        signs = [e > 0 for e in v if e]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return variations(lo, -1)-variations(hi, 1)


def det(rows):
    a = [list(row) for row in rows]
    d = 1
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        d *= a[j][j]
        for row in a[j+1:]:
            if row[j]:
                ratio = Q(row[j], a[j][j])
                for k in range(j, len(row)):
                    row[k] -= ratio*a[j][k]
    return d


def disc(f):
    n = len(f)-1
    rows = []
    for a, count in ((f, n-1), (deriv(f), n)):
        rows.extend((0,)*j+a[::-1]+(0,)*(count-1-j) for j in range(count))
    return Q((-1)**(n*(n-1)//2)*det(rows), f[-1])


def ferrari(f):
    e, d, c, b, a = f
    return (4*a*c*e-a*d*d-b*b*e, b*d-4*a*e, -c, 1)


def mirror(a, c, d):
    return (d*(a-1), 2*a+2*c-4*a*c, -6*a*d, 4*a*c+2*a+2*c, d*(a+1))


def axial(q):
    return add(scale(mul((0, 0, 1), power((3, -1), 4)), 4),
               scale(power((1, 0, 1), 3), -q))


def elementary(xs, j):
    return sum(prod(group) for group in combinations(xs, j))


def quartic_disc(q, d):
    # Discriminant as a cubic in the centered constant term.
    return (4*q**3*d**2-27*d**4, 16*q**4-144*q*d**2, -128*q*q, 256)


def moments(xs):
    return tuple(elementary(xs, i) for i in (2, 3, 4))


def door1():
    m = Q(1, 4)
    # After trace elimination each variable has degree at most four.
    for a, b, c in product((Q(i, 16) for i in range(5)), repeat=3):
        e = 1-a-b-c
        u, v = (a+b)/2, (c+e)/2
        terms = ((u-v)**2*(m*m+u*v)/4, (a-b)**2*v*v/4, a*b*(c-e)**2/4)
        check(sum(terms) == m**4-a*b*c*e and min(terms) >= 0, "global weighted squares")
        lam = (a, b, c, e)
        nq, d, h = moments(tuple(x-m for x in lam))
        q = -nq
        check(moments(lam) == (6*m*m-q, 4*m**3-2*m*q+d, m**4-m*m*q+m*d+h),
              "translation of elementary invariants")
        check(value(quartic_disc(q, d), h) == prod((i-j)**2 for i, j in combinations(lam, 2)),
              "squared Vandermonde")
    # Discriminant in h by interpolation, then the discriminant of that cubic.
    for q, d in product(range(10), range(9)):
        g = quartic_disc(q, d)
        for h in range(4):
            check(disc((h, -d, -q, 0, 1)) == value(g, h), "quartic resultant")
        check(disc(g) == 65536*d*d*(8*q**3-27*d*d)**3, "critical value collision")
    for i in range(-12, 13):
        t = Q(i, 48)
        for triple in (False, True):
            if triple and i < -4:
                continue
            x = (-t, -t, -t, 3*t) if triple else (t, t, -t, -t)
            lam = tuple(z+m for z in x)
            if triple:
                q, d, h = 6*t*t, 8*t**3, -3*t**4
                margin = t*t*(3*(t-Q(1, 3))**2+Q(1, 24))
                check(27*d*d == 8*q**3 and 12*h == -q*q, "triple cusp")
            else:
                q, d, h = 2*t*t, 0, t**4
                margin = (t*m)**2+t*t*(m+t)*(m-t)
                check(4*h == q*q, "pair collision")
            check(min(lam) >= 0 and sum(lam) == 1, "spectral domain")
            check(moments(x) == (-q, d, h), "centered stratum")
            check(prod(lam) == m**4-margin and margin >= 0, "axial squares")
            check(value(quartic_disc(q, d), h) == 0, "discriminant stratum")
    certify("1.triple-sign", moments((-1, -1, -1, 3)), (-6, 8, -3), (-6, -8, -3))
    certify("1.pair-height", moments((-1, -1, 1, 1)), (-2, 0, 1), (-2, 0, -1))
    certify("1.collision-power", disc(quartic_disc(1, 1)), 65536*(-19)**3, 65536*(-19)**2)
    results[1] = dict(verdict=OPEN, triple=[6, 8, -3], pair=[2, 0, 1])


def bow(m):
    """Numerator and denominator of the rational outgoing cosine."""
    d = (1, 0, -1)
    u = (9, 0, -16)
    c = (-1, 0, 8)
    t, s = (1,), c
    b, a = (), (1,)
    for _ in range(1, m):
        t, s = s, add(scale(mul(c, s), 2), scale(mul(power(d, 2), t), -64))
        b, a = a, add(scale(mul(c, a), 2), scale(mul(power(d, 2), b), -64))
    num = add(mul((-9, 0, 23), s), scale(mul((0,)+u, a), 14))
    den = scale(power(d, m+1), 9*8**m)
    g = gcd_poly(num, den)
    return divide(num, g)[0], divide(den, g)[0]


def primitive(f):
    from math import gcd, lcm
    h = lcm(*(x.denominator for x in f))
    a = [int(x*h) for x in f]
    return tuple(x//gcd(*a) for x in a)


def profile(f, patterns):
    for p, degrees in patterns.items():
        check(p >= 2 and all(p % i for i in range(2, isqrt(p)+1)), "prime modulus")
        check(splitting(f, p) == degrees, "factor degrees at " + str(p))


def rainbow():
    rows = [
        (2, Q(20, 27), 2160, 13, Q(361, 486), 120736, (0, 1, 2)),
        (3, Q(65, 72), 18720, 17, -Q(742727, 1179648),
         -44381875176125637256544256000, (0, 1, 2)),
        (4, Q(128, 135), 69120, 11, -Q(7009, 9375),
         -18148917171627645543996121348596905803776000000000000000000, (3, 2, 1)),
    ]
    for m, u, delta, p, z, delta_rest, counts in rows:
        check(0 < u < 1 and m*m*(1-u) == Q(16, 9)-u, "Snell stationarity")
        f = (-u.numerator, 0, u.denominator)
        check(disc(f) == delta and disc((f[0], f[2])) == 1, "incidence degree")
        profile(f, {7: (1, 1), p: (2,)})
        num, den = bow(m)
        t = Q(1, m)
        check(value(num, t) == z*value(den, t) and value(den, t) != 0, "bow output")
        levels = [primitive(add(num, scale(den, -z-Q(j, 1000)))) for j in (-1, 0, 1)]
        g = levels[1]
        check(len(g) == 2*m+1 and disc(g) == 0 and gcd_poly(g, deriv(g)) == (-t, 1),
              "one double incidence")
        check(disc(levels[0])*disc(levels[2]) < 0, "bow discriminant signs")
        check(tuple(sturm(h, 0, Q(3, 4)) for h in levels) == counts, "physical cosine counts")
        local = tuple(sturm(h, t-Q(1, 20), t+Q(1, 20)) for h in levels)
        check(local == ((2, 1, 0) if m == 4 else (0, 1, 2)), "local ray fold")
        rest, rem = divide(g, power((-1, m), 2))
        r = primitive(rest)
        check(not rem and disc(r) == delta_rest, "residual bow discriminant")
        if m == 2:
            profile(r, {3: (1, 1), 13: (2,)})
        elif m == 3:
            check(r == mul((29, 43), (1525, 405, -1301, 1387)), "rational residual ray")
            profile(r, {11: (1, 3), 29: (1, 1, 2)})
            profile(ferrari(r), {11: (3,), 29: (1, 2)})
        else:
            profile(r, {11: (6,), 23: (1, 5), 71: (1, 2, 3)})
    certify("2.bow-multiplicity", gcd_poly(g, deriv(g)), (-Q(1, 4), 1), (-Q(1, 3), 1))


def check_quartic(f, r, delta, prime4, prime3, real):
    check(ferrari(f) == r, "resolvent coefficients")
    check(disc(f) == disc(r) == delta, "resolvent discriminant")
    check(sturm(f) == real and sturm(r) == real-1, "quartic real roots")
    profile(f, {prime4: (4,), prime3: (1, 3)})
    profile(r, {prime4: (1, 2), prime3: (3,)})


def mirrors():
    f = mirror(2, 1, 2)
    h = mirror(2, 0, 3)
    check(f == (2, -2, -24, 14, 6) and h == (3, 4, -36, 4, 9), "mirror inputs")
    check_quartic(f, (-1568, -76, 24, 1), 76884736, 13, 5, 4)
    check_quartic(h, (-4080, -92, 36, 1), 569290496, 7, 11, 4)
    check(splitting(f, 3) == splitting(h, 3) == "degree loss", "mirror bad reduction")
    certify("2.mirror-model", (splitting(ferrari(f), 3), splitting(ferrari(h), 3)),
            ((3,), (1, 2)), ((3,), (3,)))
    family = [mirror(Q(1, 7), -Q(11, 75), Q(2, 75)+Q(j, 100)) for j in (-1, 0, 1)]
    check(primitive(family[1]) == mul(power((-1, 2), 2), (-3, -2, 1)), "mirror fold")
    check(value(add(family[2], scale(family[1], -1)), Q(1, 2)) == -Q(1, 100),
          "transverse mirror parameter")
    check(tuple(map(sturm, family)) == (4, 3, 2), "mirror Sturm counts")
    check(disc(family[0]) > disc(family[1]) == 0 > disc(family[2]), "mirror discriminants")


def off_axis(q):
    """Eliminate T. Return the resultant and numerator/denominator for L."""
    h = (1, 3)
    k = add((0,)+power((3, 1), 2), scale(power(h, 2), 9))
    b = add(scale(h, 18), mul((1, 1), (3, 1)))
    e = add(mul(b, h), scale(k, -2))
    c = scale(add(power(k, 2), mul(h, add(mul(e, b), scale(mul(h, k), -10)))), 4)
    d = add(scale(mul(mul(h, e), k), -40), scale(mul(power((3, 1), 3), power((1, -1), 6)), -q))
    r = add(power(d, 2), mul(c, add(mul(b, d), scale(mul(k, c), 10))))
    return r, scale(mul(h, d), -1), mul(k, c)


def maxwell():
    # A degree-six discriminant has coefficient degree ten.
    for q in range(5, 16):
        check(disc(axial(q)) == -1194393600000000*q**4*(q-20)*(q-128),
              "sextic discriminant polynomial")
    check(gcd_poly(axial(20), deriv(axial(20))) == (-Q(1, 2), 1), "physical fold")
    check(gcd_poly(axial(128), deriv(axial(128))) == (1, 1), "discard negative root")
    g = (5, 20, -6, 4, 1)
    check(axial(20) == scale(mul(power((-1, 2), 2), g), -4), "deflation at fold")
    check_quartic(g, (-600, 60, 6, 1), -13824000, 7, 17, 2)
    profile(axial(19), {7: (1, 2, 3), 11: (1, 5), 13: (6,)})
    profile(axial(21), {23: (1, 2, 3), 13: (1, 5), 11: (6,)})
    totals = []
    for q in (19, 20, 21):
        axis = sturm(axial(q), 0, 3)
        check(axis == 21-q and sturm(axial(q)) == axis+2, "axial filter")
        r, n, d = off_axis(q)
        f, rem = divide(r, power((-1, 1), 4))
        check(not rem and len(f) == 15 and sturm(f, 0, 1) == 1, "off-axis count")
        lo, hi = Q(4, 100), Q(6, 100)
        check(value(f, lo)*value(f, hi) < 0, "off-axis bracket")
        check(0 < Q(value(n, lo), value(d, lo)) < 1, "positive barycentrics")
        for a in (n, d, add(d, scale(n, -1))):
            check(sturm(a, lo, hi) == 0, "admissible off-axis lift")
        totals.append(axis+2)
    certify("2.charge-count", totals, [4, 3, 2], [6, 5, 4])
    # At the physical fold the doubled directions have nonzero mean.
    mu = (Q(5, 12), Q(5, 12), Q(1, 6))
    check(sum(mu) == 1 and (mu[0]+mu[1])*Q(3, 5)-mu[2] == Q(1, 3), "fold phase")


def door2():
    rainbow()
    mirrors()
    maxwell()
    results[2] = dict(verdict=PART, mirror_groups=["S4", "S4"], incidence="C2",
                      bow_residual=["C2", "S3", "S6"], charge_totals=[4, 3, 2],
                      charge_groups=["S6", "S4", "S6"])


# Small dense rational matrices.
def eye(n):
    return tuple(tuple(Q(i == j) for j in range(n)) for i in range(n))


def tr(a):
    return tuple(zip(*a))


def times(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def plus(*matrices):
    return tuple(tuple(map(sum, zip(*rows, strict=True))) for rows in zip(*matrices, strict=True))


def minus(a, b):
    return plus(a, times(-1, b))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mm(a, b):
    return tuple(tuple(dot(row, col) for col in tr(b)) for row in a)


def mpow(a, m):
    out = eye(len(a))
    for _ in range(m):
        out = mm(out, a)
    return out


def inverse(a):
    n = len(a)
    rows = [list(r+s) for r, s in zip(a, eye(n))]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            raise Failure("singular solve")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [Q(x, rows[j][j]) for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x-rows[i][j]*y for x, y in zip(rows[i], rows[j])]
    out = tuple(tuple(row[n:]) for row in rows)
    check(mm(a, out) == eye(n), "rational inverse")
    return out


def shifted(a, weight):
    h = Q(sum(row[i] for i, row in enumerate(a)), len(a))
    return times(Q(1, 1+weight), plus(a, times(weight*h, eye(len(a)))))


def spectral(lam, basis):
    n = len(lam)
    check(len(basis) == n and min(lam) >= 0 and det(basis) != 0, "PSD basis")
    check(all(dot(v, w) == 0 for v, w in combinations(basis, 2)), "orthogonal modes")
    return plus(*(times(Q(t, dot(v, v)), mm(tr((v,)), (v,))) for t, v in zip(lam, basis)))


def modes(a, lam, basis):
    return mm(a, tr(basis)) == tr(tuple(tuple(x*t for x in v) for t, v in zip(lam, basis)))


def kerala(x):
    # Return each rational correction and its denominator.
    i = eye(len(x))
    x2 = mm(x, x)
    ds = (times(4, x), plus(times(4, x2), i), mm(x, plus(times(4, x2), times(5, i))))
    return tuple((mm(n, inverse(d)), d) for n, d in zip((i, x, plus(x2, i)), ds))


def kerala_test(x):
    i = eye(len(x))
    mid = plus(times(2, x), i)
    g = inverse(mid)
    for (a, d), (b, e), k in zip(kerala(x), kerala(plus(x, i)), (4, -4, 9)):
        check(mm(mm(mm(minus(plus(a, b), g), d), e), mid) == times(k, i),
              "cleared telescoping defect")


def neumann(a, lam, basis):
    i = eye(len(a))
    rho = max(lam)
    z = times(-1, a)
    g = inverse(plus(i, a))
    b = inverse(plus(times(2, i), a))
    t = mm(a, b)
    corrections = (times(2, b), times(4, mm(b, b)))
    check(modes(a, lam, basis), "PSD spectrum")
    for n in (1, 2, 5, 12):
        sn = plus(*(mpow(z, k) for k in range(n)))
        tail = mpow(z, n)
        check(minus(g, sn) == mm(tail, g), "finite Neumann remainder")
        for j, c in enumerate(corrections, 1):
            check(minus(i, mm(plus(i, a), c)) == mpow(times(-1, t), j),
                  "resolvent residual")
            error = minus(g, plus(sn, mm(tail, c)))
            check(error == mm(mm(tail, mpow(times(-1, t), j)), g), "corrected matrix tail")
            eig = tuple((-x)**n*(-x/(2+x))**j/(1+x) for x in lam)
            check(modes(error, eig, basis), "error eigenvectors")
            check(max(map(abs, eig)) == rho**n/(1+rho)*(rho/(2+rho))**j,
                  "exact error norm")
    return corrections


def door3():
    for n in range(1, 10):
        kerala_test(((Q(n),),))
    b2 = ((1, 1), (1, -1))
    b3 = ((1, 1, 1), (1, -1, 0), (1, 1, -2))
    for lam, basis in (((Q(3, 4), Q(1, 4)), b2), ((Q(4, 5), Q(2, 5), Q(0)), b3)):
        a = spectral(lam, basis)
        kerala_test(plus(eye(len(lam)), a))
        c1, c2 = neumann(a, lam, basis)
        mean = sum(lam)/len(lam)
        neumann(shifted(a, 2), tuple((x+2*mean)/3 for x in lam), basis)
        if len(lam) == 2:
            certify("3.shift-denominator", c1, times(2, inverse(plus(times(2, eye(2)), a))),
                    times(2, inverse(plus(eye(2), a))))
            certify("3.correction-order", mm(c1, c1), c2, c1)
    h = spectral((Q(3, 2), Q(0)), b2)
    for w in (0, 2, 3):
        lam = tuple((x+w*Q(3, 4))/(1+w) for x in (Q(3, 2), Q(0)))
        neumann(shifted(h, w), lam, b2)
        check(max(lam) == {0: Q(3, 2), 2: 1, 3: Q(15, 16)}[w], "radius threshold")
    certify("3.unit-boundary", mpow(((-Q(1),),), 12), ((1,),), ((0,),))
    results[3] = dict(verdict=OPEN, radii=["3/2", "1", "15/16"])


def difference(f, b, t):
    return sum((-1)**(b-j)*comb(b, j)*f(t+j) for j in range(b+1))


def rank_p(rows, p):
    a = [[x % p for x in r] for r in rows]
    rank = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        inv = pow(a[rank][col], -1, p)
        for i in range(rank+1, len(a)):
            k = a[i][col]*inv
            a[i] = [(x-k*y) % p for x, y in zip(a[i], a[rank])]
        rank += 1
    return rank


def lucas(n, d, p):
    v = 1
    while n or d:
        v = v*comb(n % p, d % p) % p
        n //= p
        d //= p
    return v


def door4():
    for n in range(26):
        for k in range(12):
            check(sum(comb(j+k-1, k) for j in range(1, n+1)) == comb(n+k, k+1),
                  "stacked integration")
        s = sum(j**4 for j in range(1, n+1))
        check(30*s == n*(n+1)*(2*n+1)*(3*n*n+3*n-1), "fourth powers")
        check(s == sum(a*comb(n+1, j+1) for j, a in enumerate((0, 1, 14, 36, 24)) if j),
              "integral fourth-power basis")
    ranks = {}
    for p in (3, 5, 7, 11):
        for t in range(2*p+1):
            for d in range(p+2):
                check(comb(t, d) % p == lucas(t, d, p), "Lucas digits")
                for b in range(p+1):
                    v = difference(lambda x: comb(x, d), b, t)
                    check(v == (comb(t, d-b) if d >= b else 0), "integral finite difference")
            for b in range(1, p+1):
                v = difference(lambda x: x**b, b, t)
                check(v == factorial(b) and (v % p == 0) == (b == p), "factorial boundary")
        for b in range(1, p+1):
            idx = range(b+1)
            pascal = [[comb(t, j) for j in idx] for t in idx]
            vand = [[t**j for j in idx] for t in idx]
            change = [[difference(lambda x: x**j, k, 0) for j in idx] for k in idx]
            check(mm(pascal, change) == tuple(map(tuple, vand)), "Newton conversion")
            check(det(pascal) == 1 and det(vand) == det(change) == prod(map(factorial, idx)),
                  "integer basis determinants")
            row = [rank_p(a, p) for a in (pascal, vand, change)]
            check(row == [b+1, min(b+1, p), min(b+1, p)], "basis ranks")
        ranks[p] = row
        check(all(r[1] % p == r[p] % p for r in vand), "Frobenius kernel")
        check(all(comb(t, p) % p == (t//p) % p for t in range(p*p+1)), "next digit")
    certify("4.pascal-rank", ranks[7][0], 8, 7)
    certify("4.monomial-rank", ranks[11][1], 11, 12)
    certify("4.digit-period", comb(5, 5) % 5, 1, comb(0, 5) % 5)
    results[4] = dict(verdict=OPEN, ranks=ranks)


def quantize(x, bits):
    """Round to a fixed binary grid, breaking ties to even."""
    return Q(round(x*(1 << bits)), 1 << bits)


def conditioning():
    for s, c in ((Q(6, 5), Q(8, 5)), (Q(10, 13), Q(24, 13)), (Q(14, 25), Q(48, 25))):
        check(2-c == s*s/(2+c), "conjugate chord")
    basis = ((1, 1), (1, -1))
    i = eye(2)
    for k in (1, 5, 10, 26, 31):
        bits = 2*k+2
        gap = Q(1, 1 << bits)
        b = 1-gap
        z = 1-b*b
        mat = spectral((b, Q(0)), basis)
        d = minus(i, mm(mat, mat))
        f = minus(i, mat)
        check(modes(d, (z, 1), basis) and modes(f, (gap, 1), basis), "gap modes")
        check(f == mm(d, inverse(plus(i, mat))), "conjugate gap solve")
        r = inverse(f)
        check(r == mm(plus(i, mat), inverse(d)), "resolvent factorization")
        check(modes(r, (1/gap, 1), basis), "inverse conditioning")
        tau = Q(1, 8)
        damped = inverse(plus(f, times(tau, i)))
        check(modes(damped, (1/(gap+tau), 1/(1+tau)), basis), "shifted inverse")
        check(minus(r, damped) == times(tau, mm(r, damped)), "shift bias")
        eta = gap/8
        cond = (1+b)/gap
        direct, factored, solve, stable = [], [], [], []
        for eu, eb, ez in product((-eta, eta), repeat=3):
            u, v, w = 1+eu, b*(1+eb), z*(1+ez)
            direct.append(abs((u-v)/gap-1))
            factored.append(abs(w/(u+v)/gap-1))
            solve.append(abs(gap/(u-v)-1))
            stable.append(abs(gap*(u+v)/w-1))
        check(max(direct) == eta*cond and cond == 2**(bits+1)-1, "subtractive conditioning")
        check(max(factored) == max(stable) == 2*eta/(1-eta), "conjugate conditioning")
        check(max(solve) == eta*cond/(1-eta*cond), "subtractive inverse")
        check(quantize(b, bits-1) == 1 and quantize(b, bits) == b, "dyadic gap loss")
        check(quantize(z, bits-1)/(1+quantize(b, bits-1)) == gap, "guard bit recovery")
        if k == 26:
            certify("5.rounded-gap", 1-quantize(b, 53), 0, gap)
            certify("5.input-loss", 1-quantize(b, 53)**2, 0, quantize(z, 53))


def sym(a):
    return times(Q(1, 2), plus(a, tr(a)))


def door5():
    conditioning()
    rotation = ((Q(3, 5), -Q(4, 5)), (Q(4, 5), Q(3, 5)))
    check(mm(rotation, tr(rotation)) == eye(2), "rotation")
    check(sym(rotation) == times(Q(3, 5), eye(2)), "counter-rotation")
    h = ((3, 1), (1, 1))
    a = ((3, -1), (3, 1))
    check(sym(a) == h and sym(sym(a)) == sym(a), "skew projection")
    check(shifted(sym(a), 1) == sym(shifted(a, 1)), "commuting maps")
    check(shifted(a, 1) != sym(shifted(a, 1)), "residual skew")
    certify("5.spread", shifted(h, 1), ((Q(5, 2), Q(1, 2)), (Q(1, 2), Q(3, 2))), sym(h))
    certify("5.idempotence", shifted(shifted(h, 1), 1), shifted(h, 3), shifted(h, 1))
    results[5] = dict(verdict=PART, gap=OPEN, projection=REJECT, bit_schedule=[4, 12, 22, 54, 64])


def length(a, b):
    n = sum((x-y)**2 for x, y in zip(a, b))
    t = isqrt(n)
    check(t*t == n and t > 0, "rational length")
    return t


def area2(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def triangle(a, b, c):
    sides = (length(b, c), length(c, a), length(a, b))
    s = Q(sum(sides), 2)
    r = Q(area2(a, b, c), 2*s)
    check(r > 0 and r*r*s == prod(s-t for t in sides), "orientation and Heron")
    center = tuple(Q(dot(sides, row), 2*s) for row in tr((a, b, c)))
    for u, v in ((a, b), (b, c), (c, a)):
        check(area2(u, v, center) == r*length(u, v), "incentre distances")
    return r


def defects(points):
    a, b, c, d = points
    radii = (triangle(a, b, c), triangle(a, c, d), triangle(a, b, d), triangle(b, c, d))
    e, f, g, h = (length(a, b), length(b, c), length(c, d), length(d, a))
    u, v = length(a, c), length(b, d)
    sums = sorted((e+g, f+h, u+v))
    check(sums[2] == u+v, "crossing diagonals")
    cyclic = det([(x, y, x*x+y*y, 1) for x, y in points]) == 0
    check(cyclic == (e*g+f*h == u*v), "Ptolemy criterion")
    return radii, sum(radii[:2])-sum(radii[2:]), Q(sums[2]-sums[1], 2), cyclic


def kite(w, p, q):
    a, b = length((0, 0), (w, p)), length((0, 0), (w, q))
    x, y = Q(p, a+w), Q(q, b+w)
    return w*(x+y)*(1-x-y-x*y)/((1+x)*(1+y))


def door6():
    rows = [
        ("rectangle", ((0, 0), (3, 0), (3, 4), (0, 4)), (1, 1, 1, 1), 0, 1),
        ("trapezoid", ((-7, 0), (7, 0), (2, 12), (-2, 12)), (4, Q(3, 2), 4, Q(3, 2)), 0, 2),
        ("rhombus", ((0, 4), (-3, 0), (0, -4), (3, 0)),
         (Q(4, 3), Q(4, 3), Q(3, 2), Q(3, 2)), -Q(1, 3), 2),
        ("parallelogram", ((0, 0), (28, 0), (36, 15), (8, 15)), (5, 5, 6, 6), -2, 4),
        ("kite", ((0, 9), (-12, 0), (0, -5), (12, 0)), (4, 4, 4, Q(12, 5)), Q(8, 5), 5),
        ("scalene", ((0, 0), (0, -28), (21, 0), (15, 8)), (7, Q(7, 2), 5, 4), Q(3, 2), 4),
    ]
    witnesses = {}
    for name, points, rad, defect, delta in rows:
        rr, w, t, cyclic = defects(points)
        check((rr, w, t, cyclic) == (rad, defect, delta, defect == 0), name)
        turned = defects(points[1:]+points[:1])
        check(turned[1:] == (-w, t, cyclic), "diagonal exchange")
        twice = defects(tuple((2*x, 2*y) for x, y in points))
        check(twice[1:] == (2*w, 2*t, cyclic), "metric scaling")
        witnesses[name] = [str(w), str(t)]
    for u, v, c in ((3, 4, 5), (5, 12, 13), (12, 5, 13), (8, 15, 17)):
        w = defects(((0, v), (-u, 0), (0, -v), (u, 0)))[1]
        check(w == kite(u, v, v) == Q(2*u*v*(u-v), (c+u)*(c+v)), "rhombus factor")
    for p, q in product((5, 9, 16, 35), repeat=2):
        row = defects(((0, p), (-12, 0), (0, -q), (12, 0)))
        check(row[1] == kite(12, p, q) and row[3] == (p*q == 144), "kite factor")
    certify("6.diagonal-sign", kite(3, 4, 4), -Q(1, 3), Q(1, 3))
    certify("6.metric-factor", defects(rows[3][1])[2], 4, 8)
    certify("6.cyclicity", defects(rows[0][1])[2], 1, 0)
    results[6] = dict(verdict=OPEN, defects=witnesses)


def main():
    for number, run in enumerate((door1, door2, door3, door4, door5, door6), 1):
        run()
        check(sum(key.startswith(str(number)+".") for key in rejections) >= 2,
              "controls per door")
    check(len(rejections) == len(set(rejections)) >= 12, "distinct controls")
    print(json.dumps(dict(doors=results, checks=checks, tamper_count=len(rejections),
                          reasons=rejections), sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
