"""Exercise the semantic checks independently of the file manifest."""
import ast
import re
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).absolute().parent


def load(source):
    scope = {"__name__": "study", "__file__": str(ROOT.joinpath("verify.py"))}
    exec(compile(source, "study", "exec"), scope)
    return SimpleNamespace(**scope)


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def rejects(action, error=RuntimeError):
    try:
        action()
    except error:
        return True
    return False


VERIFIER = ROOT.joinpath("verify.py").read_text(encoding="utf-8")
V = load(VERIFIER)
ORACLE = V.clean(V.read(ROOT.joinpath("oracle.py")))
O = load(ORACLE)
LEAN = V.clean(V.read(ROOT.joinpath("lean", V.LIB+".lean")))
REPORT = V.clean(V.read(ROOT.joinpath("lean", "VerifyAxioms.lean")))
CERT = V.clean(V.read(ROOT.joinpath("certificate.json")))


def controls():
    V.compare(O.canonical(), CERT)
    V.audit_lean(LEAN, REPORT)
    for name, source in (("oracle.py", ORACLE), ("verify.py", VERIFIER)):
        V.audit_python(name, source)
        for expr in ("1.25", "1/3", "float(1)", "2**-1", "1j", "pow(2,-1)"):
            check(rejects(lambda: V.audit_python(name, source+"\nx = "+expr)), expr)
    for bad in ("{", "{}", CERT[:-1], CERT.replace("984", "985"), CERT+"\n"):
        check(rejects(lambda: V.compare(bad, CERT)), "certificate tamper")
    for bad in (b"\r\n", b"\x00", "\u202e".encode(), "\u2066".encode()):
        check(rejects(lambda: V.clean(bad)), "hidden text")
    with tempfile.TemporaryDirectory() as d:
        link = Path(d, "link")
        link.symlink_to(ROOT, target_is_directory=True)
        check(rejects(lambda: V.read(link.joinpath("oracle.py")), OSError), "ancestor link")
        leaf = Path(d, "leaf")
        leaf.symlink_to(ROOT.joinpath("oracle.py"))
        check(rejects(lambda: V.read(leaf), OSError), "file link")
    for token in V.BLOCKED:
        check(rejects(lambda: V.audit_lean(token+"\n"+LEAN, REPORT)), token)
    for bad in ("theorem rogue : 0 < (1 : Int) := by decide\n",
                "theorem empty (x : Int) : x = x := rfl\n"):
        check(rejects(lambda: V.audit_lean(bad+LEAN, REPORT)), "extra theorem")
    for claim in ("p = p", "(q*q) = (q*q)", "p*q + u = p*q + u"):
        altered = LEAN.replace("p*(X₀-u) + (p*u+q*q) = p*X₀ + q*q", claim)
        check(rejects(lambda: V.audit_lean(altered, REPORT)), "reflexive claim")
    check(rejects(lambda: V.audit_lean(LEAN, REPORT[:-10])), "truncated report")
    check(rejects(lambda: V.check_report("", ["missing"])), "missing proof")
    check(rejects(lambda: O.triangles(12, 5, 9, 13, 15, 14, 13)), "ratio")
    check(O.triangles(12, 5, 9, 13, 15, 15, 13)[0] == 12, "leg")
    check(O.index_state(5, 3, 5, 4, 4)[0] != 0, "off surface")
    check(O.index_state(5, 3, 3, 0, 0) == (0, 20736, 384), "vertex")
    check(O.index_state(5, 3, 3, 4, 0)[1] == 0, "asymptote")
    check(O.index_state(3, 3, 4, 0, 0) == (0, 0, 0), "vacuum")
    check(O.index_state(3, 5, 6, 0, 0)[0] < 0, "inversion")
    check(O.obstruction(5, 3, 4, 1, 16) == 0 and
          O.obstruction(5, 3, 4, 1, 17) == 36, "eccentricity")
    check(rejects(lambda: O.surface(5, 3, 3, 1, 0, 1)), "surface")
    check(len(O.conjugates(5, 3)) == 3, "conjugates")
    check(F(O.sphere_point(5, 3, F(1, 3))[2]) > 0, "aberration")
    check(O.root(F(4, 9))[0] <= F(2, 3) <= O.root(F(4, 9))[1], "bracket")
    check(O.root(4) == (2, 2) and rejects(lambda: O.root(-1)), "root domain")
    check(len(list(O.bench())) == 672, "bench")
    for p, q in O.MEDIA.values():
        cut = F(q, p)
        for i in (-1, 0, 1):
            ray = O.trace(p, q, "sphere", cut+F(i, 10**40))
            check(ray["tir"] == (i > 0), "critical sign")
        for t in O.GRID+O.WIDE:
            check(O.trace(p, q, "hyperbola", t)["opl"] == [0, 0], "conic")
            if t > 1:
                check(rejects(lambda: O.trace(p, q, "sphere", t)), "no sphere")
        for shape in ("sphere", "paraboloid"):
            ray = O.trace(p, q, shape, F(1, 5))
            check(all(ray[x][1] < 0 for x in ("dy", "df", "opl")), "error signs")
    for p, q in ((0, 1), (1, 1), (1, 2), (1, 0)):
        check(rejects(lambda: O.trace(p, q, "sphere", F(1))), "bad index")


# Each pair changes a single expression. Require a different syntax tree and
# either an invariant failure or an observable change to one of the artefacts.
CHANGES = [
    ("a*a+h*h", "a*a-h*h"), ("q*(h*y)", "p*(h*y)"),
    ("q*q*(b*b-a*a)", "q*q*(b*b+a*a)"),
    ("y*k - z*j", "y*k+z*j"),
    ("sign*k*k*y", "-sign*k*k*y"),
    ("-1 if ell", "1 if ell"),
    ("u+s*j, -y", "u-s*j, -y"), ("j*u+s*k*k", "j*u+s*j*k"),
    ("b*u*u-sign", "b*u*u+sign"), ("k*k*dot(ray", "j*k*dot(ray"),
    ("b*s*r", "b*r"), ("j*r*w", "k*r*w"),
    ("-p*p*dot(right", "+p*p*dot(right"), ("q**4*b*b", "q**3*b*b"),
    ("j*(1000-u)", "j*(1000+u)"), ("q*(1000-u)", "p*(1000-u)"),
    ("p*(b-v*v)", "p*(b+v*v)"), ("2*b*v", "3*b*v"),
    ("radius*(b-t*t)", "radius*(b+t*t)"), ("s*q*(b+t*t)", "s*q*(b-t*t)"),
    ("p*(600-u2)", "p*(600+u2)"), ("s1+s2", "s1-s2"),
    ("b*(1-t*t)", "b*(1+t*t)"), ("(p*p-x, q)", "(p*p+x, q)"),
    ("b*u*u-q*q*y*y", "b*u*u+q*q*y*y"), ("(p*u+q*q)**2", "(p*u-q*q)**2"),
    ("2*p*u-p*q", "2*p*u+p*q"), ("q*y+y*x", "q*y-y*x"),
    ("2*p**3", "3*p**3"), ("q**3*y*y", "q**2*y*y"),
    ("b*b-p*p*y*y", "b*b-q*q*y*y"), ("y*c*u", "y*c*q"),
    ("(c-b)*q*q", "(c+b)*q*q"), ("alpha**2+beta**2", "alpha**2-beta**2"),
    ("alpha**2-beta**2", "alpha**2+beta**2"), ("2*alpha*beta", "3*alpha*beta"),
    ("k*k - m*m", "k*k+m*m"), ("q*(k*k+m*m)", "q*(k*k - m*m)"),
    ("2*b*k*m", "b*k*m"), ("q*(u+p*w)", "q*(u-p*w)"),
    ("-q*y, p*u", "q*y, p*u"), ("p*u+q*q*w", "q*u+q*q*w"),
    ("b*b*q*k", "b*b*p*k"), ("F(p*p-q*q, q)", "F(p*p-q*q, p)"),
    ("n*n-1", "n*n+1"), ("1-t*t\n", "1+t*t\n"),
    ("F(t*t, 2)", "F(t*t, 3)"), ("c2-g*t*t\n", "c2+g*t*t\n"),
    ("if d < 0", "if d <= 0"), ("c0+n*r0", "c0+r0"),
    ("L0*L0+t*t", "L0*L0-t*t"), ("t-F(t*L1", "t+F(t*L1"),
    ("a0-L1", "a0+L1"), ("f-n*s1", "f+n*s1"),
    ("rad << 64", "rad << 62"), ("if disc < 0", "if disc <= 0"),
    ("p*component(disc)", "q*component(disc)"),
]


def changed(source, old, new):
    check(old in source, "missing site "+old)
    result = source.replace(old, new, 1)
    check(ast.dump(ast.parse(source)) != ast.dump(ast.parse(result)), "unchanged tree")
    return result


def oracle_mutants():
    expected = O.c_data()
    for old, new in CHANGES:
        mutant = load(changed(ORACLE, old, new))
        try:
            result = mutant.canonical() != CERT or mutant.c_data() != expected
        except RuntimeError:
            result = True
        yield old, result


def guard_mutants():
    for old, new, expr in (("not isinstance(node, ast.Assert)", "True", "assert False"),
                           ("Expr FloorDiv", "Expr Div FloorDiv", "x = 1/3"),
                           ("int, bool, str", "int, bool, float, str", "x = 1.5"),
                           ('"float", "complex"', '"round", "complex"', "x = float(1)"),
                           ("node.op, ast.Pow", "node.op, ast.MatMult", "x = 2**-1")):
        m = load(changed(VERIFIER, old, new))
        probe = ORACLE+"\n"+expr+"\n"
        name = "test_mutants.py" if expr.startswith("assert") else "oracle.py"
        check(rejects(lambda: V.audit_python(name, probe)), expr)
        yield expr, not rejects(lambda: m.audit_python(name, probe))
    for word in ("sorry", "axiom", "admit", "native_decide", "unsafe", "implemented_by", "import"):
        m = load(changed(VERIFIER, '"'+word+'"', '"omitted"'))
        yield word, not rejects(lambda: m.audit_lean(word+"\n"+LEAN, REPORT))
    m = load(changed(VERIFIER, "report == expected", "expected.startswith(report)"))
    yield "coverage", not rejects(lambda: m.audit_lean(LEAN, REPORT[:-10]))
    m = load(changed(VERIFIER, "actual == expected", "actual.strip() == expected.strip()"))
    yield "bytes", not rejects(lambda: m.compare(CERT+"\n", CERT))


# Independent renamed declarations in a single elaboration. A nonzero exit
# alone is insufficient. Each changed proof must have its own diagnostic.
PROOFS = [
    ("ibn_sahl_squared_ratio", "q*q*(H₂*H₂)", "p*q*(H₂*H₂)"),
    ("hyperboloid_opl_constant", "p*X₀ + q*q", "p*X₀ - q*q"),
    ("hyperboloid_tir_factor", "q*q*B p q", "p*q*B p q"),
    ("ellipsoid_opl_constant", "p*p+q*u", "p*p-q*u"),
    ("biconvex_total_opl_constant", "s₁+s₂", "s₁-s₂"),
    ("sphere_aberration_impossibility_exact", "2*(p*p*p)", "3*(p*p*p)"),
    ("wrong_eccentricity_snell_obstruction", "≠ p*(p*u", "= p*(p*u"),
    ("euclid_index_pythagorean", "(2*a*b)", "(3*a*b)"),
    ("rational_hyperbola_cleared_snell", "p*W k m", "q*W k m"),
]


def proof_mutants():
    src = LEAN.rsplit("end "+V.LIB, 1)[0]
    ranges = []
    for name, old, new in PROOFS:
        block = "theorem "+name+LEAN.split("theorem "+name, 1)[1].split("\n\n", 1)[0]
        check(old in block, name)
        start = src.count("\n")+1
        src += block.replace(name, "altered_"+name, 1).replace(old, new, 1)+"\n\n"
        ranges.append((name, start, src.count("\n")))
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "Trial.lean").write_text(src+"end "+V.LIB+"\n", encoding="utf-8")
        Path(folder, "lean-toolchain").write_bytes(V.read(ROOT.joinpath("lean", "lean-toolchain")))
        run = subprocess.run(["lean", "Trial.lean"], cwd=folder, capture_output=True, text=True)
        errors = [int(i) for i in re.findall(r"Trial.lean:(\d+):\d+: error", run.stdout)]
        check(run.returncode == 1 and errors and min(errors) >= ranges[0][1], run.stdout[:500])
        for name, start, end in ranges:
            yield name, any(start <= line <= end for line in errors)


def main():
    controls()
    results = [*oracle_mutants(), *guard_mutants(), *proof_mutants()]
    total = len(results)
    alive = [name for name, killed in results if not killed]
    check(len(set(CHANGES)) == len(CHANGES) and total >= 65, "mutant inventory")
    check(not alive, "survived "+repr(alive))
    print(f"MUTANTS_KILLED: {total}/{total} (100.0%)")


if __name__ == "__main__":
    main()
