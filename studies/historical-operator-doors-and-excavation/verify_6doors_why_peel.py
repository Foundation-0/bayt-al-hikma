#!/usr/bin/env python3
"""Finite audits of polynomial, difference and residual signatures.

Coefficients ascend. All scalar probabilities are exact population fractions
or reconstructions from stored permutation exceedance counts.
"""
import itertools
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parent


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def load(name):
    return json.loads((SOURCE / (name + ".json")).read_text(encoding="utf8"),
                      parse_float=Q)


def factors(n):
    n = abs(n)
    check(n > 0, "zero has no finite factorization")
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def square(n):
    return n >= 0 and math.isqrt(n)**2 == n


def det(rows):
    """Bareiss elimination with exact divisions and row pivoting."""
    a = [list(row) for row in rows]
    n = len(a)
    sign = last = 1
    for k in range(n-1):
        if a[k][k] == 0:
            i = next((i for i in range(k+1, n) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign = -sign
        for i in range(k+1, n):
            for j in range(k+1, n):
                v = a[k][k]*a[i][j] - a[i][k]*a[k][j]
                check(v % last == 0, "inexact Bareiss division")
                a[i][j] = v // last
        last = a[k][k]
    return sign*a[-1][-1]


def discriminant(f):
    n = len(f)-1
    derivative = [i*f[i] for i in range(1, n+1)]
    rows = [[0]*i + g[::-1] + [0]*(m-i-1)
            for g, m in ((list(f), n-1), (derivative, n)) for i in range(m)]
    res = (-1)**(n*(n-1)//2)*det(rows)
    check(res % f[n] == 0, "resultant normalization")
    return res // f[n]


def cubic_disc(f):
    c, b, a, l = f
    return a*a*b*b - 4*l*b**3 - 4*a**3*c - 27*l*l*c*c + 18*l*a*b*c


def irreducible(f):
    c, b, a, l = f
    check(l == 1, "monic rational root test")
    return c != 0 and all(((x+a)*x+b)*x+c != 0
                          for x in range(-abs(c), abs(c)+1) if x and c % x == 0)


def integral(v, den, f):
    """Characteristic polynomial of multiplication by v(theta)/den."""
    c, b, a, _ = f
    x, y, z = v
    # Columns are v, theta*v, theta^2*v reduced modulo f.
    if (3*x-a*y+(a*a-2*b)*z) % den:
        return False
    u, w, t = -c*z, x-b*z, y-a*z
    m = [[x, u, -c*t], [y, w, u-b*t], [z, t, w-a*t]]
    s = sum(m[i][i]*m[j][j]-m[i][j]*m[j][i]
            for i, j in itertools.combinations(range(3), 2))
    return s % den**2 == 0 and det(m) % den**3 == 0


def enlarge(basis, den, p, f):
    # One representative per projective line of the lattice modulo p.
    for i in range(3):
        for tail in itertools.product(range(p), repeat=2-i):
            coeff = (0,)*i + (1,) + tail
            v = [sum(a*b for a, b in zip(coeff, col)) for col in zip(*basis)]
            if integral(v, den*p, f):
                new = [[p*x for x in row] for row in basis]
                new[i] = v
                return new
    return None


def field_disc(f, disc):
    """Saturate the power lattice inside the integers of a cubic field."""
    basis, den = [[1, 0, 0], [0, 1, 0], [0, 0, 1]], 1
    for p in factors(disc):
        while disc % (p*p) == 0:
            new = enlarge(basis, den, p, f)
            if new is None:
                break
            basis, den, disc = new, den*p, disc//(p*p)
    check(abs(det(basis)) == den**2 and
          all(integral(v, den, f) for v in basis), "integral lattice index")
    return disc


def contact(f):
    c, b, a, l = f
    check(cubic_disc(f) == 0, "contact off discriminant")
    if a*a == 3*l*b:
        r = Q(-a, 3*l)
        check((b, c) == (3*l*r*r, -l*r**3), "triple factor")
        return {"type": "3", "root": r}
    r = Q(9*l*c-a*b, 2*(a*a-3*l*b))
    s = Q(-a, l)-2*r
    check(r != s and (b, c) == (l*r*(r+2*s), -l*r*r*s), "double factor")
    return {"type": "2+1", "double": r, "single": s, "gap": s-r,
            "gap_over_double_from_zero": (s-r)/r if r else None}


def shape(f):
    """For depressed irreducible cubics with P*Q != 0, Q^2/P^3."""
    c, b, a, l = f
    p = Q(3*b*l-a*a, 3*l*l)
    q = Q(27*c*l*l-9*a*b*l+2*a**3, 27*l**3)
    check(p*q != 0, "exceptional affine shape")
    return q*q/p**3


def population():
    box = list(itertools.product(range(-4, 5), repeat=3))
    irr, contacts = [], []
    for a, b, c in box:
        f = (c, b, a, 1)
        d = cubic_disc(f)
        check(d == discriminant(f), "cubic resultant")
        if d == 0:
            contacts.append(contact(f))
        if irreducible(f):
            check(d != 0, "inseparable irreducible")
            fd = field_disc(f, d)
            check(square(d) == square(fd), "field square class")
            irr.append((f, d, fd))
    cyc = [(f, d, fd) for f, d, fd in irr if square(d)]
    counts = {d: sum(v == d for _, v, _ in cyc) for _, d, _ in cyc}
    check(all(v == w for _, v, w in cyc), "cyclic index")
    special = sum(d > 0 and list(factors(d).values()) in ([2], [4])
                  for _, d, _ in irr)
    raw = sum(len(factors(d)) == 1 for _, d, _ in irr)
    actual = sum(len(factors(fd)) == 1 for _, _, fd in irr)
    double = sum(x["type"] == "2+1" for x in contacts)
    n, total = len(irr), len(box)
    check((total, n, counts, special, len(contacts), double) ==
          (729, 514, {49: 8, 81: 6, 169: 4}, 18, 21, 18), "cubic census")
    return {"all": total, "irreducible": n, "C3_by_disc": counts,
            "C3": Q(len(cyc), n), "S3": Q(n-len(cyc), n),
            "positive_p2_or_p4": Q(special, n),
            "one_polynomial_prime": Q(raw, n), "one_field_prime": Q(actual, n),
            "repeated_all": Q(len(contacts), total), "double_all": Q(double, total),
            "triple_all": Q(len(contacts)-double, total), "repeated_irreducible": Q(0)}, irr


def monic_value(obj, x):
    if obj["kind"] == "poly":
        f = obj["coeffs"]
        return sum(a*x**i for i, a in enumerate(f))/f[-1]
    n, a = obj["dim"], obj["entries"]
    # Clear denominators before integer elimination.
    return Q(det([[(x.numerator if i == j else 0)-x.denominator*a[n*i+j]
                   for j in range(n)] for i in range(n)]), x.denominator**n)


def affine_witnesses(hits):
    data = load("ALGEBRAIC_OBJECTS_PURE_MATH")
    objects = {o["id"]: o for o in data["historical_objects"]+data["modern_objects"]}
    maps = {"wasan_cyclic_inradius_poly": (1, 1),
            "buzjani_heptagon_cubic": (2, 0),
            "nasir_tusi_walsh_h4": (Q(1, 2), 3),
            "tusi_cubic_margin_poly": (1, Q(7, 3)),
            "tusi_shifted_sos_poly": (2, Q(7, 3))}
    witnesses = {}
    for h, m, category, _ in hits:
        if category != "A_affine_equivalent_over_Q":
            continue
        u, v = maps[h]
        a, b = objects[h], objects[m]
        n = a["dim"] if "dim" in a else len(a["coeffs"])-1
        check(n == (b["dim"] if "dim" in b else len(b["coeffs"])-1), "affine degree")
        for i in range(n+1):
            x = Q(i)
            check(monic_value(b, u*x+v) == u**n*monic_value(a, x), "affine witness")
        witnesses[h] = [m, u, v]
    check(witnesses.keys() == maps.keys(), "affine coverage")
    return witnesses


def screens():
    result = load("ALG_SIEVE_RESULTS")
    pairs = result["pairs_by_score"]
    out = {}
    for mode in ("pooled", "stratified"):
        key = "hits_"+mode
        running = Q(0)
        hits = []
        for i, pair in enumerate(sorted(pairs, key=lambda p: p[key])):
            adj = Q((len(pairs)-i)*(1+pair[key]), result["null"]["B"]+1)
            running = min(1, max(running, adj))
            check(abs(pair["p_holm_"+mode]-running) <= Q(1, 2000000), "Holm replay")
            if running <= Q(1, 20):
                hits.append([pair["historical"], pair["modern"], pair["class"], running])
        out[mode] = hits
    check(len(pairs) == 308 and len(out["pooled"]) == 17 and
          len(out["stratified"]) == 7 and sum(x[2] == "none" for x in
          out["stratified"]) == 2, "screen counts")
    out["root_maps"] = affine_witnesses(out["stratified"])
    tags = load("MATCHER_RESULTS_FULL_59x18")
    h = tags["holm"]
    check(tags["counts"]["holm_p_le_0_05"] == 0 and h["family_size"] == 1062,
          "tag screen")
    out["tag_min"] = Q(h["min_p_holm_num"], h["p_den"])
    return out


def quadratic_disc(d):
    rad = (-1 if d < 0 else 1)*math.prod(p for p, e in factors(d).items() if e % 2)
    return rad if rad % 4 == 1 else 4*rad


def mul(f, g):
    out = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i+j] += x*y
    return out


def splitting(f, d):
    """Return group, finite ramification support and abelian conductor.

    Explicit factor and radical certificates for the non-generic entries
    are derived in the companion text. Fail closed on other quartics.
    """
    if len(f) == 3 or f == [0, 5, 0, 4]:
        fd = quadratic_disc(d)
        check(fd != 1, "expected quadratic field")
        return "C2", list(factors(fd)), abs(fd)
    if len(f) == 4:
        if not d or f == mul(mul([-1, 1], [-2, 1]), [-3, 1]):
            return "trivial", [], 1
        scale = 2 if f[-1] == 8 else 1
        check(all(x % scale**i == 0 for i, x in enumerate(f)), "integral rescaling")
        g = [x//scale**i for i, x in enumerate(f)]
        check(irreducible(g) and discriminant(g)*scale**6 == d, "cubic model")
        fd = field_disc(g, discriminant(g))
        if square(fd):
            return "C3", list(factors(fd)), math.isqrt(fd)
        return "S3", list(factors(fd)), None
    if f == mul([1, 1, 1], [1, 1, 1]):
        return "C2", [3], 3
    if f == mul(mul([-1, 1], [-1, 1]), mul([-1, 1], [3, 1])):
        return "trivial", [], 1
    if f == [2, 2, -1, -2, 1]:
        g = mul([-1, -1, 1], [-1, -1, 1])
        g[0] += 1
        check(f == g and d == 16*(5**2+4**2) and not square(41), "dihedral mirror")
        return "D4_order_8", list(factors(d)), None
    # y=2x, y^2 = -7 +/- 2 sqrt(10).
    check(f == [(7*7-4*10), 0, 2*7*4, 0, 16], "unknown quartic")
    cond = math.lcm(*(abs(quadratic_disc(x)) for x in (-5, -2, 10)))
    return "V4", list(factors(cond)), cond


def catalogue(irr):
    data = load("ALGEBRAIC_OBJECTS_PURE_MATH")
    records, contacts, polys = {}, {}, {}
    for obj in data["historical_objects"]+data["modern_objects"]:
        name = obj["id"]
        if obj["kind"] == "sym_matrix" and obj["dim"] == 3:
            a = obj["entries"]
            check(all(v == 0 for i, v in enumerate(a) if i % 4), "diagonal Gram")
            f = [1]
            for x in a[::4]:
                f = mul(f, [-x, 1])
            if discriminant(f) == 0:
                contacts[name] = contact(f)
        if obj["kind"] != "poly":
            continue
        f = obj["coeffs"]
        polys[name] = f
        d = discriminant(f)
        if len(f) == 4:
            check(d == cubic_disc(f), "catalogue cubic")
            if not d:
                contacts[name] = contact(f)
        group, primes, conductor = splitting(f, d)
        records[name] = {"disc": d, "disc_factors": factors(d) if d else None,
                         "disc_support": list(factors(d)) if d else None,
                         "splitting_group": group, "ramified": primes,
                         "abelian_conductor": conductor}
    b, m, k = ("buzjani_heptagon_cubic", "c7_spectral_minimal_cubic",
               "kashi_trisection_c3_cubic")
    target = polys[m]
    check(polys[b] == [x*2**i for i, x in enumerate(target)], "heptagon identity")
    check([records[x]["abelian_conductor"] for x in (b, m, k)] == [7, 7, 9],
          "conductor separation")
    check(shape(polys[b]) == shape(target) != shape(polys[k]), "affine separation")
    doubles = [r for r in contacts.values() if r["type"] == "2+1"]
    check(len(records) == 18 and len(doubles) == 7, "inventory")
    c3 = [f for f, d, fd in irr if square(fd)]
    n = len(irr)
    exact = sum(list(f) == target for f in c3)
    affine = sum(shape(f) == shape(target) for f in c3)
    same = sum(fd == 49 for _, _, fd in irr)
    check(1 == exact <= affine <= same == 8 and Q(exact, n) > Q(1, 1000),
          "fixed target resolution")
    return {"polynomials": records, "contacts": contacts,
            "distinct_marked_ratios": len({x["gap_over_double_from_zero"] for x in doubles}),
            "exact": Q(exact, n), "affine": Q(affine, n), "C3_7": Q(same, n),
            "conductor7_given_C3": Q(same, len(c3)), "conductor9_given_C3":
            Q(sum(fd == 81 for _, _, fd in irr), len(c3))}


def rank(rows, p):
    a = [[x % p for x in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][j], -1, p)
        a[r] = [x*inv % p for x in a[r]]
        for i in range(r+1, len(a)):
            v = a[i][j]
            a[i] = [(x-v*y) % p for x, y in zip(a[i], a[r])]
        r += 1
    return r


def lucas(n, k, p):
    v = 1
    while k:
        v = v*math.comb(n % p, k % p) % p
        n, k = n//p, k//p
    return v


def difference(values, p):
    return sum((-1)**(p-i)*math.comb(p, i)*x for i, x in enumerate(values))


def finite_fields():
    out = {}
    for p in (2, 3, 5, 7, 11):
        ranks = []
        for d in (p-1, p, 2*p-1, 2*p):
            ns = range(max(p*p, d+1))
            ks = range(d+1)
            v = [[pow(n, k, p) for k in ks] for n in ns]
            b = [[math.comb(n, k) % p for k in ks] for n in ns]
            rv, rb, short = rank(v, p), rank(b, p), rank(b[:p*p], p)
            check((rv, rb, short) == (min(p, d+1), d+1, min(p*p, d+1)), "rank law")
            check(all(b[n][k] == lucas(n, k, p) for n in ns for k in ks), "Lucas")
            ranks.append([d, rv, rb, short, factors(math.factorial(d)).get(p, 0)])
        count = 0
        for n in range(max(p*p, 2*p+1)):
            check(math.comb(n, p) % p == (n//p) % p, "next digit")
            for k in range(2*p+1):
                vals = [math.comb(n+i, k) for i in range(p+1)]
                expected = math.comb(n, k-p) if k >= p else 0
                check(difference(vals, p) == expected, "integral shift")
                check(difference([x % p for x in vals], p) % p ==
                      (vals[-1]-vals[0]) % p == expected % p, "modular shift")
                count += 1
            powers = [(n+i)**p for i in range(p+1)]
            check(difference(powers, p) == math.factorial(p) and
                  difference(powers, p) % p == 0, "factorial loss")
        out[p] = {"D_mono_binom_twoDigit_vFactorial": ranks, "shift_checks": count}
    return out


def cayley(x):
    return (x-1)/(x+1)


def inverse(t):
    return (1+t)/(1-t)


def check_mode(x):
    check(x > 0, "positive mode")
    t = cayley(x)
    check(-1 < t < 1 and inverse(t) == x and cayley(t) == -1/x, "Cayley inverse")
    c = plain = Q(0)
    for j in range(1, 9):
        c += 2*(-t)**(j-1)/(1+x)
        plain += (1-x)**(j-1)
        check(1-x*c == (-t)**j and abs(1/x-c) == abs(t)**j/x, "Cayley residual")
        check(1-x*plain == (1-x)**j and (abs(1-x*plain) < 1) == (x < 2),
              "Neumann boundary")
        check(abs(1-x*c) <= abs(1-x*plain), "mode comparison")


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def plus(a, b, scale=1):
    return [[x+scale*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def rotated_test(lo, hi):
    # Conjugate diag(lo,hi) by an orthogonal matrix with first column (3,4)/5.
    ident = [[1, 0], [0, 1]]
    def rotated(x, y):
        return [[(9*x+16*y)/25, 12*(x-y)/25], [12*(x-y)/25, (16*x+9*y)/25]]
    m = rotated(lo, hi)
    a = plus(m, ident, -1)
    b = rotated(1/(lo+1), 1/(hi+1))
    check(mm(plus(m, ident), b) == ident, "shifted inverse")
    t = mm(a, b)
    check(t == rotated(cayley(lo), cayley(hi)), "matrix transform")
    approx = [[0, 0], [0, 0]]
    for j in range(1, 9):
        approx = plus(plus(b, b), mm(t, approx), -1)
        residual = plus(ident, mm(m, approx), -1)
        check(residual == rotated((-cayley(lo))**j, (-cayley(hi))**j),
              "rotated matrix residual")


def resolvent():
    modes = sorted({Q(i, j) for i in range(1, 17) for j in range(1, 9)} | {Q(100)})
    for x in modes:
        check_mode(x)
    for i in range(-16, 17):
        u = Q(i, 17)
        check(inverse(u) > 0 and cayley(inverse(u)) == u, "reverse map")
    intervals = {}
    for root in (Q(3, 2), Q(2), Q(3), Q(5), Q(10), Q(100)):
        k = root**2
        q, r = cayley(root), cayley(k)
        check(r == 2*q/(1+q*q) and 0 < q < r < 1, "rate comparison")
        # Normalization [1,k] and the optimally centered [1/sqrt(k),sqrt(k)].
        rotated_test(Q(1), k)
        rotated_test(1/root, root)
        check(max(abs(cayley(1/root)), abs(cayley(root))) == q, "centered rate")
        prev, current = Q(1), 1/r
        values = []
        for j in range(1, 9):
            minimax = 1/current
            check(minimax == 2*q**j/(1+q**(2*j)), "Chebyshev recurrence")
            check(q**j < minimax <= r**j and (minimax == r**j) == (j == 1),
                  "finite polynomial comparison")
            if j <= 2:
                values.append([q**j, minimax, r**j, (k-1)**j])
            prev, current = current, 2*current/r-prev
        intervals[str(k)] = values
    return {"positive_modes": len(modes), "steps": 8, "rotated_matrices": 12,
            "qpower_minimax_cayley_neumann_j1_j2": intervals}


def validate(report):
    a, b, c, d = [report[key] for key in "ABCD"]
    check(a["S3"] + a["C3"] == 1, "group partition")
    check(a["one_field_prime"]*514 == 188 and a["one_polynomial_prime"]*514 == 158,
          "ramification counts")
    check(a["double_all"]+a["triple_all"] == a["repeated_all"], "contact partition")
    check(b["polynomials"]["buzjani_heptagon_cubic"]["ramified"] == [7],
          "spurious dyadic ramification")
    check(b["exact"]*514 == 1 and b["affine"]*514 == 6 and b["C3_7"]*514 == 8,
          "target frequencies")
    check(b["distinct_marked_ratios"] == 4, "marked contacts")
    check(c[2]["D_mono_binom_twoDigit_vFactorial"][-1] == [4, 2, 5, 4, 3],
          "two-digit overflow")
    check(sum(row["shift_checks"] for row in c.values()) == 3881, "shift coverage")
    rows = d["qpower_minimax_cayley_neumann_j1_j2"]["4"]
    check(rows[0] == [Q(1, 3), Q(3, 5), Q(3, 5), 3], "one-step tie")
    check(rows[1] == [Q(1, 9), Q(9, 41), Q(9, 25), 9], "two-step minimax")


def tamper_test(report):
    # Alter one computed claim at a time and demand its own diagnostic.
    cases = [
        ("group partition", ("A", "C3"), Q(1)),
        ("ramification counts", ("A", "one_field_prime"), Q(9, 257)),
        ("contact partition", ("A", "triple_all"), Q(0)),
        ("spurious dyadic ramification", ("B", "polynomials", "buzjani_heptagon_cubic",
                                          "ramified"), [2, 7]),
        ("target frequencies", ("B", "exact"), Q(1, 1001)),
        ("marked contacts", ("B", "distinct_marked_ratios"), 1),
        ("two-digit overflow", ("C", 2, "D_mono_binom_twoDigit_vFactorial", -1, 3), 5),
        ("shift coverage", ("C", 11, "shift_checks"), 0),
        ("one-step tie", ("D", "qpower_minimax_cayley_neumann_j1_j2", "4", 0, 1), Q(1, 3)),
        ("two-step minimax", ("D", "qpower_minimax_cayley_neumann_j1_j2", "4", 1, 1), Q(1, 9)),
    ]
    failures = []
    for reason, path, replacement in cases:
        node = report
        for key in path[:-1]:
            node = node[key]
        key = path[-1]
        saved, node[key] = node[key], replacement
        try:
            validate(report)
        except RuntimeError as exc:
            check(str(exc) == reason, "unexpected rejection")
            failures.append(reason)
        else:
            raise RuntimeError("accepted tamper " + reason)
        finally:
            node[key] = saved
    validate(report)
    return {"rejected": len(failures), "reasons": failures}


def main(args):
    check(args in ([], ["--tamper-test"]), "usage: verify_6doors_why_peel.py [--tamper-test]")
    a, irr = population()
    report = {"A": a, "B": catalogue(irr), "C": finite_fields(), "D": resolvent(),
              "screens": screens()}
    validate(report)
    if args:
        report = tamper_test(report)
    print(json.dumps(report, default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main(sys.argv[1:])
