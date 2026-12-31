"""Verify the chord, Cayley and half-angle tangent correspondence."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path


@dataclass(frozen=True)
class Quadratic:
    d: int
    a: Q
    b: Q = Q(0)

    def __post_init__(self):
        object.__setattr__(self, "a", Q(self.a))
        object.__setattr__(self, "b", Q(self.b))

    def _same_field(self, other):
        if self.d != other.d:
            raise ValueError("different quadratic fields")

    def __add__(self, other):
        self._same_field(other)
        return Quadratic(self.d, self.a+other.a, self.b+other.b)

    def __sub__(self, other):
        self._same_field(other)
        return Quadratic(self.d, self.a-other.a, self.b-other.b)

    def __mul__(self, other):
        self._same_field(other)
        return Quadratic(self.d, self.a*other.a+self.d*self.b*other.b,
                         self.a*other.b+self.b*other.a)

    def conjugate(self):
        return Quadratic(self.d, self.a, -self.b)

    def norm(self):
        return self.a*self.a - self.d*self.b*self.b

    def __truediv__(self, other):
        product = self * other.conjugate()
        return Quadratic(self.d, product.a/other.norm(), product.b/other.norm())

    def sign(self):
        if self.a*self.b >= 0:
            value = self.a or self.b
        else:
            value = self.norm() if self.a > 0 else -self.norm()
        return (value > 0) - (value < 0)


def verify(repository=None):
    checks = 0

    def check(condition, description):
        nonlocal checks
        if not condition:
            raise ValueError(description)
        checks += 1

    def verify_chord(one, t, secant, expected):
        two = one+one
        check(t.sign() > 0 and secant.sign() > 0, "positive acute-angle coordinates")
        check(secant*secant == one+t*t, "selected positive square root")
        cosine, sine = one/secant, t/secant
        c, s = two*sine, two*cosine
        check(c*c+s*s == two*two, "circle constraint")
        # The chord factorization gives the half-chord square.
        check((two-s)*(two+s) == c*c, "rationalized chord identity")
        half_chord_square = c*c/(two+s)
        check(half_chord_square == two-s, "chord square after halving")
        # Divide the positive chord by the positive complementary chord.
        check((two+s).sign() > 0, "positive complementary chord square")
        u = c/(two+s)
        check(u.sign() > 0 and (one-u).sign() > 0, "acute Cayley coordinate")
        check(u == t/(one+secant) and u == expected, "half-angle tangent")
        check(u*u == half_chord_square/(two+s), "positive square-root branch")
        check((one-u*u)/(one+u*u) == cosine and two*u/(one+u*u) == sine,
              "inverse Cayley reconstruction")
        check(two*u/(one-u*u) == t, "double-angle tangent")
        check(cosine/(one-cosine) == (one-u*u)/(two*u*u), "al-Biruni dip ratio")
        return u

    # Polynomial identities in the free Cayley coordinate u. Coefficients
    # are in increasing order. On 0<u<1, x and the two denominators are positive.
    def multiply(left, right):
        result = [0]*(len(left)+len(right)-1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                result[i+j] += a*b
        return result

    x, y, z = [1, 0, -1], [0, 2, 0], [1, 0, 1]
    check([a+b for a, b in zip(multiply(x, x), multiply(y, y))] == multiply(z, z),
          "symbolic Cayley circle identity")
    check(multiply([0, 1], [x[0]+z[0], x[1]+z[1], x[2]+z[2]]) == y+[0],
          "symbolic half-angle operator identity")

    units = []
    for d, t_coeff, sec_coeff, root_coeff, norm in (
        (2, (1, 0), (0, 1), (-1, 1), -1),
        (3, (0, Q(1, 3)), (0, Q(2, 3)), (2, -1), 1),
    ):
        one = Quadratic(d, 1)
        u = verify_chord(one, Quadratic(d, *t_coeff), Quadratic(d, *sec_coeff),
                         Quadratic(d, *root_coeff))
        check(u.norm() == norm and u.a.denominator == u.b.denominator == 1,
              "algebraic integer of unit norm")
        check(u*(u.conjugate()/Quadratic(d, norm)) == one, "inverse in Z[sqrt(d)]")
        check(u.b != 0, "a finite rational table entry cannot equal this unit")
        units.append({"field": d, "coefficients": [int(u.a), int(u.b)], "norm": norm})

    for c, s in ((Q(6, 5), Q(8, 5)), (Q(10, 13), Q(24, 13)), (Q(14, 25), Q(48, 25))):
        verify_chord(Quadratic(2, 1), Quadratic(2, c/s), Quadratic(2, 2/s),
                     Quadratic(2, c/(2+s)))

    # Test an entire rational family of chart points and recover the half-angle map.
    for denominator in range(2, 17):
        for numerator in range(1, denominator):
            u = Q(numerator, denominator)
            verify_chord(Quadratic(2, 1), Quadratic(2, 2*u/(1-u*u)),
                         Quadratic(2, (1+u*u)/(1-u*u)), Quadratic(2, u))

    source_files = {}
    if repository is not None:
        source = {
            "heritage-exact-operators/REPORT.md": (
                "R(t)/h = (1 - t^2)/(2 t^2)",
            ),
            "studies/classical-laurent-biruni-kashi-lean4/ClassicalAlgebraAndOpticsHeritage.lean": (
                "theorem heritage_kashi_rational_chord_and_cubic_contraction",
                "(hcirc : c * c + s * s = R * R)",
                "(2 * R * R - 2 * R * c) * (2 * R * R + 2 * R * c) = (2 * R * s) * (2 * R * s)",
            ),
            "studies/kashi-polygon-acceleration/test_kashi_acceleration_r5.py": (
                "side^2 = 2 - sqrt(3)", "24 * tan(15 deg) = 24 * (2 - sqrt(3))",
            ),
        }
        for path, fragments in source.items():
            blob = (repository/path).read_bytes()
            for fragment in fragments:
                check(fragment.encode() in blob, f"source identity missing in {path}")
            source_files[path] = sha256(blob).hexdigest()

    return {"verdict": "SURVIVES", "checks": checks, "units": units,
            "source_files": source_files, "rational_chord_rows": 123}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, help="check the source identities in a clone")
    print(json.dumps(verify(parser.parse_args().repository), sort_keys=True))
