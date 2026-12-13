"""Exact refraction, interval bounds in vertex radii and integer interchange."""
import argparse
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

SOURCE = {
    "record_id": "ibn_sahl_dioptrique_refraction_rashed",
    "author": "Abū Saʿd al-ʿAlāʾ ibn Sahl",
    "work": "Kitāb al-Ḥarrāqāt (On Burning Instruments)",
    "place_date": "Baghdad, c. 984 CE",
    "edition": "Roshdi Rashed (1996), Geometry and Dioptrics in the 10th Century: "
               "Ibn Sahl, al-Qūhī and Ibn al-Haytham",
    "archive": "elshandawily478",
    "catalogue": "04_optics_mechanics_chemistry/ibn_sahl_wa_al_quhi_4th_century_h/"
                 "al_handasa_wa_al_dioptrique/02_critical_arabic_edition/"
                 "roshdi_rashed_dioptrique_edition/schema_metadata.json",
}
MEDIA = {"Water": (4, 3), "Crown glass": (3, 2), "Pythagorean Flint": (5, 3),
         "Dense Pythagorean Flint": (17, 15), "Sapphire": (7, 4),
         "Diamond": (12, 5), "BK7 approximation": (73, 48)}
SHAPES = ("hyperbola", "sphere", "paraboloid")
GRID = tuple(F(i, 25) for i in range(1, 26))
WIDE = (F(3, 2), F(2), F(3))
ONE = 1 << 32
DEN = 10**36


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def root(x):
    """Bracket sqrt(x) using an integer floor and a perfect-square test."""
    x = F(x)
    require(x >= 0, "negative radicand")
    d = 10**48
    a = isqrt(x.numerator * d*d // x.denominator)
    lo = F(a, d)
    hi = lo if lo*lo == x else F(a+1, d)
    require(lo*lo <= x <= hi*hi and hi-lo < F(1, 10**30), "root bracket")
    return lo, hi


def bounds(lo, hi):
    pair = [lo*DEN // 1, -((-hi)*DEN // 1)]
    require(lo <= hi and 0 <= pair[1]-pair[0] < 10**6, "interval width")
    return pair


def trace(p, q, shape, t):
    """Signed errors at fixed height. OPL to the reference focus even for TIR."""
    require(0 < q < p and 0 < t <= 3 and shape in SHAPES, "ray domain")
    n, f = F(p, q), F(q, p-q)
    g = n*n-1
    if shape == "hyperbola":
        # c²=1+g t², d=c²-g t². L=f+(c-1)/g=(c+n)/g.
        # The positive focal distance is f+n*sag by the conic equation.
        c2 = 1+g*t*t
        require(c2-g*t*t == 1 and f*g == n+1, "hyperbolic invariant")
        return {"dy": [0, 0], "df": [0, 0], "opl": [0, 0], "tir": False}
    if shape == "sphere":
        require(t <= 1, "no sphere intersection")
        c2 = 1-t*t
        c0, c1 = root(c2)
        s0, s1 = 1-c1, 1-c0
    else:
        c2 = c0 = c1 = F(1)
        s0 = s1 = F(t*t, 2)
    L0, L1 = f+s0, f+s1
    d = c2-g*t*t
    opl = bounds(root(L0*L0+t*t)[0]-f-n*s1, root(L1*L1+t*t)[1]-f-n*s0)
    if d < 0:
        return {"dy": None, "df": None, "opl": opl, "tir": True}
    r0, r1 = root(d)
    # A is the axial distance to the ray's intercept, t/tan(deflection).
    a0, a1 = F(c0+n*r0, g), F(c1+n*r1, g)
    require(0 < a0 <= a1, "backward ray")
    return {"dy": bounds(t-F(t*L1, a0), t-F(t*L0, a1)), "df": bounds(a0-L1, a1-L0),
            "opl": opl, "tir": False}


def fixed(p, q, shape, t):
    """The discrete Q32.32 contract, with exact rational TIR classification."""
    a, d = t.numerator, t.denominator
    b = p*p-q*q
    height = a*ONE//d
    f = q*ONE//(p-q)
    def component(rad):
        return isqrt(rad << 64)//d
    if shape == "hyperbola":
        c = component(q*q*d*d+b*a*a)
        disc = q*q*d*d
        length = (q*c+p*q*ONE)//b
        distance = (p*c+q*q*ONE)//b
        opl = distance - (p*(c-q*ONE)+q*(p+q)*ONE)//b
    else:
        c = component(q*q*(d*d-a*a)) if shape == "sphere" else q*ONE
        sag = ONE-c//q if shape == "sphere" else a*a*ONE//(2*d*d)
        length = f+sag
        disc = q*q*d*d-(p*p if shape == "sphere" else b)*a*a
        opl = isqrt(length*length+height*height)-f-p*sag//q
    if disc < 0:
        return 0, -1, opl
    intercept = (q*c+p*component(disc))//b
    return 1, height*abs(length-intercept)//intercept, opl


def triangles(h, a, b, x, y, p, q):
    require(0 < q < p and min(h, x, y) > 0, "triangle domain")
    require(x*x == a*a+h*h and y*y == b*b+h*h, "triangles")
    require(p*x == q*y and p*(h*x) == q*(h*y), "Snell ratio")
    require(p*p*x*x == q*q*y*y and y > x and b*b > a*a, "bending")
    require(q*q*(b*b-a*a) == (p*p-q*q)*(a*a+h*h), "excess")
    return [h, a, b, x, y, p, q]


def cross(a, b):
    x, y, z = a
    i, j, k = b
    return y*k - z*j, z*i-x*k, x*j-y*i


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def surface(p, q, u, y, z, s, ell=False):
    b = p*p-q*q
    j, k = (q, p) if ell else (p, q)
    sign = -1 if ell else 1
    normal = b*u, sign*k*k*y, sign*k*k*z
    axial = (1, 0, 0)
    ray = (u+s*j, -y, -z)
    r = j*u+s*k*k
    require(b*u*u-sign*k*k*(y*y+z*z) == s*s*k*k*b, "surface")
    require(k*k*dot(ray, ray) == r*r and r > 0, "distance")
    require(dot(ray, normal) == b*s*r and normal[0] > 0, "forward")
    left, right = cross(ray, normal), cross(axial, normal)
    require(all(k*k*x == j*r*w for x, w in zip(left, right)), "vector Snell")
    if not ell:
        margin = q*q*dot(normal, normal)-p*p*dot(right, right)
        require(margin == q**4*b*b*s*s > 0, "TIR constant")
        require(j*(1000-u)+r == j*1000+s*k*k, "OPL")
    else:
        require(q*(1000-u)+r == q*1000+p*p, "dual OPL")
    return r


def conjugates(p, q):
    b = p*p-q*q
    rows = []
    for v in (F(1), F(1, 2), F(1, 3)):
        e = F(p*(b-v*v), b+v*v)
        radius = F(2*b*v, b+v*v)
        dual = surface(p, q, e, F(3*radius, 5), F(4*radius, 5), 1, True)
        # Prescribe a shared radius and solve for the scale on each face.
        def face(t, sign):
            s = F(radius*(b-t*t), 2*b*t)
            u = F(s*q*(b+t*t), b-t*t)
            r = surface(p, q, u, sign*F(3*radius, 5), sign*F(4*radius, 5), s)
            return s, u, r
        s1, u1, r1 = face(v, -1)
        s2, u2, r2 = face(F(v, 2), 1)
        total = r1+p*(500-u1)+p*(600-u2)+r2
        require(0 < u1 < 500 and 0 < u2 < 600 and s1 > 0 and s2 > 0, "face")
        require(total == p*1100+q*q*(s1+s2), "conjugates")
        rows.append(list(map(str, (radius, dual, s1, s2, total))))
    return rows


def sphere_point(p, q, t):
    b = p*p-q*q
    x = F(b*(1-t*t), 1+t*t)
    y = F(2*b*t, q*(1+t*t))
    u = F(p*p-x, q)
    require(x*x+q*q*y*y == b*b, "sphere")
    require(b*u*u-q*q*y*y-q*q*b == p*p*(u-q)**2, "residual")
    h = q*q*((u+p)**2+y*y)
    require(h == (p*u+q*q)**2-p*p*(u-q)**2 == q*(p+q)*(2*p*u-p*q+q*q),
            "shortage")
    a = q*q*(p*p*((u+p)**2+y*y)*(q*y)**2-q*q*((p+u)*q*y+y*x)**2)
    require(a == 2*p**3*q**3*y*y*(p+q)*(u-q) > 0, "aberration")
    margin = q*q*(x*x+(q*y)**2)-p*p*(q*y)**2
    require(margin == q*q*(b*b-p*p*y*y), "sphere margin")
    return list(map(str, (u, y, a, margin)))


def obstruction(p, q, u, y, c):
    b = p*p-q*q
    defect = q*q*((u+p)*q*q*y+y*c*u)-p*(p*u+q*q)*q*q*y
    require(defect == (c-b)*q*q*y*u, "eccentricity")
    return defect


def index_state(p, q, u, y, z):
    b = p*p-q*q
    normal = b*u, q*q*y, q*q*z
    tangent = cross((1, 0, 0), normal)
    return (b*u*u-q*q*(y*y+z*z)-q*q*b,
            q*q*dot(normal, normal)-p*p*dot(tangent, tangent),
            dot((u+p, -y, -z), normal))


def boundaries(p, q):
    u = max(p, q)+1
    require(index_state(q, p, u, 1, 1)[0] < 0, "inversion")
    require(obstruction(q, q, q, 0, 0) == 0, "vacuum")
    c = F(q*q, u*u-q*q)
    require(c*u*u-q*q == q*q*c and obstruction(p, q, u, 1, c) != 0, "wrong conic")
    require(index_state(q, q, q, 0, 0) == (0, 0, 0), "collapse")
    return str(obstruction(p, q, u, 1, c))


def bench():
    for alpha, beta in ((2, 1), (4, 1), (9, 4), (11, 5)):
        p, q, b = alpha**2+beta**2, alpha**2-beta**2, 2*alpha*beta
        require(0 < q < p and p*p-q*q == b*b and b > 0, "Euclid")
        for k in range(2, 14):
            for m in range(1-k, k):
                w, u, y = k*k - m*m, q*(k*k+m*m), 2*b*k*m
                dx, dy, r = q*(u+p*w), -q*y, p*u+q*q*w
                require(w > 0 and dx*dx+dy*dy == r*r, "unit norm")
                require(surface(p, q, u, y, 0, w) == r, "bench")
                nx, ny = b*b*q*k, q*q*b*k
                require(q*q*(nx*nx+ny*ny)-p*p*ny*ny == 0, "cone")
                yield alpha, beta, k, m, p, q, b, u, y, w, dx, dy, r


def sweep():
    for name, (p, q) in MEDIA.items():
        for shape in SHAPES:
            for t in GRID+(WIDE if shape == "hyperbola" else ()):
                yield name, p, q, shape, t


def line(*fields):
    return " ".join(map(str, fields))+"\n"


def c_data():
    vectors = "".join(line(*row) for row in bench())
    rays, output = [], []
    counts = [0]*3
    for _, p, q, shape, t in sweep():
        i = SHAPES.index(shape)
        args = (i, p, q, t.numerator, t.denominator, t*ONE//1)
        result = fixed(p, q, shape, t)
        rays.append(line(*args))
        output.append(line(*args, *result))
        counts[i] += result[0]
    output.append(line("survived", *counts))
    return vectors, "".join(rays), "".join(output)


def certificate():
    data = {}
    for name, (p, q) in MEDIA.items():
        data[name] = {"index": str(F(p, q)), "radius": str(F(p*p-q*q, q)),
                      "conjugates": conjugates(p, q), "defect": boundaries(p, q),
                      "sphere_samples": [sphere_point(p, q, F(i, 5)) for i in range(1, 6)],
                      "survival": dict.fromkeys(SHAPES, 0),
                      **{shape: [] for shape in SHAPES}}
    for name, p, q, shape, t in sweep():
        ray = trace(p, q, shape, t)
        success, miss, opl = fixed(p, q, shape, t)
        require(success == int(not ray["tir"]), "fixed classification")
        for field, value in (("opl", opl), ("dy", -miss)):
            if ray[field] is not None:
                lo, hi = ray[field]
                require(lo*ONE-512*DEN <= value*DEN <= hi*ONE+512*DEN, "fixed error")
        if t <= 1:
            data[name]["survival"][shape] += success
        data[name][shape].append({"t": str(t), **ray})
    for name, (p, q) in MEDIA.items():
        counts = data[name]["survival"]
        require(counts["hyperbola"] == 25 and counts["sphere"] == 25*q//p, "cutoff")
    return {"source": SOURCE, "media": data, "interval_denominator": DEN,
            "triangle": triangles(12, 5, 9, 13, 15, 15, 13), "bench_rows": len(list(bench()))}


def canonical():
    return json.dumps(certificate(), ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"))+"\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit-cert", type=Path)
    parser.add_argument("--emit-c-inputs", type=Path)
    args = parser.parse_args()
    if args.emit_c_inputs:
        folder = args.emit_c_inputs
        folder.mkdir(parents=True, exist_ok=True)
        for name, text in zip(("bench.txt", "rays.txt", "expected.txt"), c_data()):
            folder.joinpath(name).write_bytes(text.encode())
    if args.emit_cert:
        args.emit_cert.write_bytes(canonical().encode())
    elif not args.emit_c_inputs:
        print(canonical(), end="")


if __name__ == "__main__":
    main()
