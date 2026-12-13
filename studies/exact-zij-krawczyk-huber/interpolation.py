"""Rational enclosures for zīj tables and continuous second-difference errors."""

from fractions import Fraction as Q
from functools import lru_cache


def _check(condition, message):
    if not condition:
        raise ValueError(message)


def _outward(lo, hi, scale=1 << 96):
    _check(lo <= hi, "inverted interval")
    return Q(lo * scale // 1, scale), Q(-(-hi * scale // 1), scale)


def _atan(x):
    """Consecutive alternating sums bound atan(x), including x=0."""
    _check(0 <= x <= Q(1, 5), "arctangent argument out of range")
    total = Q(0)
    term = x
    # Each even count leaves the next power positive.
    count = 8 if x <= Q(1, 100) else 16 if x <= Q(1, 10) else 24
    ratio = -x*x
    for k in range(count):
        total += term / (2*k + 1)
        term *= ratio
    return _outward(total, total + term / (2*count + 1))


def _pi():
    # tan(4 atan(1/5)) = 120/119. Subtracting atan(1/239) gives
    # an angle in (0, pi/2) with tangent 1.
    a, b = _atan(Q(1, 5))
    c, d = _atan(Q(1, 239))
    return 16*a - 4*d, 16*b - 4*c


PI_LO, PI_HI = _pi()


@lru_cache(maxsize=2048)
def _sine(degrees):
    """First-quadrant sine by alternating sums and the 1-Lipschitz bound."""
    if degrees == 0 or degrees == 90:
        value = Q(degrees, 90)
        return value, value
    x = degrees * PI_LO / 180
    delta = degrees * (PI_HI - PI_LO) / 180
    _check(0 < x < 2, "sine argument out of range")
    term = upper = x
    for k in range(1, 18):
        term *= -x*x / (2*k * (2*k + 1))
        if k < 17:
            upper += term
    return _outward(max(0, upper + term - delta), min(1, upper + delta))


ECCENTRICITY = Q(1, 24)
FIFTH = 60**5
SCALE = 60**6


def _correction(a, b, u, v, e):
    """Positive angle atan(e sin E / (1 + e cos E)) in degrees."""
    lo = _atan(e*a / (1 + e*v))[0] * 180 / PI_HI
    hi = _atan(e*b / (1 + e*u))[1] * 180 / PI_LO
    return lo, hi


def table(kind, degrees, e=ECCENTRICITY):
    """Enclose a model ordinate at an exact angle on the upper semicircle.

    The eccentric point is (e + cos E, sin E). Its longitude in degrees
    is E minus the positive equation of centre. The mean angle measured
    from the opposite point (2e, 0) exceeds E by the reflected correction.
    Chords use radius 60.
    """
    _check(type(degrees) in (int, Q) and 0 <= degrees <= 180, "invalid angle")
    _check(type(e) in (int, Q) and 0 <= e <= Q(1, 10), "invalid eccentricity")
    angle = Q(degrees)
    if kind == "chord":
        a, b = _sine(angle / 2)
        return 120*a, 120*b
    a, b = _sine(min(angle, 180 - angle))
    if kind == "sine":
        return a, b
    _check(kind in ("centre", "longitude", "mean", "equant"), "unknown table")
    u, v = _sine(abs(90 - angle))
    if angle > 90:
        u, v = -v, -u
    if kind in ("mean", "equant"):
        reflected_lo, reflected_hi = _correction(a, b, -v, -u, e)
        if kind == "mean":
            return _outward(angle + reflected_lo, angle + reflected_hi)
    lo, hi = _correction(a, b, u, v, e)
    if kind == "longitude":
        return _outward(angle - hi, angle - lo)
    if kind == "equant":
        return _outward(lo + reflected_lo, hi + reflected_hi)
    return _outward(lo, hi)


def _node(pair):
    lo, hi = pair
    a, b = round(lo * SCALE), round(hi * SCALE)
    _check(lo <= hi and a == b, "six-place rounding unresolved")
    return a


def _quadratic(nodes, t):
    """Newton's forward differences with normalized argument t in [0, 2]."""
    _check(type(t) in (int, Q) and 0 <= t <= 2, "outside the stencil")
    t = Q(t)
    a, b, c = nodes
    return (a + t*(b-a) + t*(t-1)*(c-2*b+a)/2) / SCALE


def _error(value, pair):
    lo, hi = pair
    return FIFTH * max(0, lo - value, value - hi), FIFTH * max(value - lo, hi - value)


def _ceilings(kind, step, e):
    # With z=e exp(iE) the third derivative of arg(1+z) in radians
    # is -Re[z(1-z)/(1+z)^3]. The longitude has the opposite derivative.
    # The equant adds the reflected correction. Combining the two
    # derivatives gives -2 Re[z(1+6z^2+z^4)/(1-z^2)^3].
    m3 = {
        "sine": 1,
        "chord": 15,
        "centre": (180 / PI_LO) * e*(1+e)/(1-e)**3,
        "equant": (180 / PI_LO) * 2*e*(1+6*e**2+e**4)/(1-e**2)**3,
    }[kind]
    r = step * PI_HI / 180
    inv_sqrt3 = Q(577351, 10**6)
    _check(3 * inv_sqrt3**2 > 1, "invalid reciprocal radical bound")
    # |t(t-1)(t-2)| <= 2/(3 sqrt(3)), and equals 3/8 at either midpoint.
    # On [0,1] the sum of absolute Lagrange weights is 1+t(1-t) <= 5/4.
    # Reflection handles [1,2], used for the last cell in each grid.
    rounding = Q(5, 8*SCALE)
    return (FIFTH * (m3 * r**3 * inv_sqrt3 / 9 + rounding),
            FIFTH * (m3 * r**3 / 16 + rounding))


def _band(lo, hi):
    """Report rational bounds rounded outwards to millionths of a fifth."""
    return list(map(str, _outward(lo, hi, 10**6)))


def _grid(kind, step, e):
    # First or last stencil, near the maximum of the nodal product.
    end = kind == "centre"
    start = 180 - 2*step if end else Q(0)
    t = Q(11 if end else 3, 7)
    angle = start + t*step
    nodes = [_node(table(kind, start + j*step, e)) for j in range(3)]
    lo, hi = _error(_quadratic(nodes, t), table(kind, angle, e))
    ceiling, _ = _ceilings(kind, step, e)
    _check(0 < lo <= hi <= ceiling, "inconsistent interpolation bounds")
    return {
        "witness_degrees": str(angle),
        "nodes_in_sixths": nodes,
        "t": str(t),
        "witness_error_fifths": _band(lo, hi),
        "sup_error_fifths": _band(lo, ceiling),
    }


def midpoints(step, e):
    cells = 180 // step
    nodes = [_node(table("centre", i * step, e)) for i in range(cells+1)]
    for i in range(cells):
        j = min(i, cells - 2)
        position = i + Q(1, 2)
        yield position * step, nodes[j:j+3], position - j


def _midpoint_trap():
    # Eccentricity chosen to put the midpoint ceiling just below a fifth.
    step, e = Q(1, 4), Q(1, 238)
    grid = _grid("centre", step, e)
    _, limit = _ceilings("centre", step, e)
    maximum = Q(0)
    cells = 0
    for angle, nodes, t in midpoints(step, e):
        cells += 1
        _, hi = _error(_quadratic(nodes, t), table("centre", angle, e))
        maximum = max(maximum, hi)
    _check(cells == 720 and maximum <= limit < 1 < Q(grid["witness_error_fifths"][0]),
           "midpoint counterexample failed")
    return {
        "synthetic_eccentricity": str(e),
        "step_degrees": str(step),
        "midpoints_checked": cells,
        "max_midpoint_upper_fifths": _band(0, maximum)[1],
        "midpoint_ceiling_fifths": _band(0, limit)[1],
        **grid,
    }


def certify():
    return {
        "pi": [str(PI_LO), str(PI_HI)],
        "eccentricity": str(ECCENTRICITY),
        "node_places": 6,
        "domain_degrees": [0, 180],
        "grids": {
            kind: {str(h): _grid(kind, h, ECCENTRICITY) for h in (Q(1), Q(1, 4))}
            for kind in ("sine", "chord", "centre", "equant")
        },
        "midpoint_trap": _midpoint_trap(),
    }
