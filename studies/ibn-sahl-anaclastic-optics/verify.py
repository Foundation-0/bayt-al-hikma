"""Fail closed on altered sources, proofs, certificates or integer traces."""
import argparse
import ast
import hashlib
import os
import re
import stat
import subprocess
import tempfile
import unicodedata
from pathlib import Path

ROOT = Path(__file__).absolute().parent
LIB = "IbnSahlAnaclastic"
FILES = {
    "": {"README.md", "SHA256SUMS", "check.sh", "oracle.py", "verify.py",
         "certificate.json", "test_mutants.py", "c", "lean"},
    "lean": {LIB+".lean", "VerifyAxioms.lean", "lean-toolchain", "lakefile.toml",
             "lake-manifest.json"},
    "c": {"sahl_kernel.c", "sahl_kernel.h", "bench_compare.c"},
}
PUBLIC = re.compile(
    r"\b(?:LPI|EXP|SOP|CS|SUBQ|LZ|K|AUDIT)-[\w]+|\bTrack\s+S\w*|/(?:home|Users)/"
    r"|(?i:\b(?:ch" r"atg" r"pt|ope" r"nai|cla" r"ude|code" r"x|gemi" r"ni|co" r"pilot|gp" r"t|ll"
    r"m|cur" r"sor|anth" r"ropic|a" r"i|c" r"li)\b)")
DIR = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def read(path, listing=False):
    parts = Path(path).absolute().parts
    fd = os.open(parts[0], DIR)
    try:
        for part in parts[1:-1]:
            child = os.open(part, DIR, dir_fd=fd)
            os.close(fd)
            fd = child
        flags = DIR if listing else os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
        leaf = os.open(parts[-1], flags, dir_fd=fd)
        try:
            if listing:
                return set(os.listdir(leaf))
            info = os.fstat(leaf)
            require(stat.S_ISREG(info.st_mode) and info.st_size <= 2000000, "file type or size")
            with os.fdopen(leaf, "rb", closefd=False) as stream:
                return stream.read()
        finally:
            os.close(leaf)
    finally:
        os.close(fd)


def clean(raw):
    text = raw.decode("utf-8")
    require("\r" not in text, "carriage return")
    require(all(c in "\n\t" or unicodedata.category(c) not in
                {"Cc", "Cf", "Zl", "Zp"} for c in text), "hidden character")
    require(not PUBLIC.search(text), "private token")
    return text


def workspace():
    result = {}
    for folder, names in FILES.items():
        directory = ROOT.joinpath(folder)
        require(read(directory, True) == names, "unexpected directory contents")
        for name in names:
            if name not in FILES:
                result[os.path.join(folder, name)] = clean(read(directory.joinpath(name)))
    return result


IMPORTS = {
    "oracle.py": {"import argparse", "import json", "from fractions import Fraction as F",
                  "from math import isqrt", "from pathlib import Path"},
    "verify.py": {"import argparse", "import ast", "import hashlib", "import os",
                  "import re", "import stat", "import subprocess", "import tempfile",
                  "import unicodedata", "from pathlib import Path"},
}


# Only the syntax used by this package is admitted. Numerical operations
# have further restrictions below, including exponent shape and value.
NODES = set("""
    Add And Assign Attribute AugAssign BinOp BitOr BoolOp Call Compare Constant
    Continue Dict DictComp Eq Expr FloorDiv For FunctionDef GeneratorExp Gt GtE
    If IfExp Import ImportFrom In Is IsNot LShift List ListComp Load Lt LtE Module
    Mult Name Not NotEq NotIn Or Pow Raise Return Set Slice Starred Store Sub
    Subscript Try Tuple USub UnaryOp With Yield alias arg arguments comprehension
    keyword withitem
""".split())


def audit_python(name, source):
    tree = ast.parse(source)
    imports = set()
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "bare assertion")
        if name == "test_mutants.py":
            continue
        require(type(node).__name__ in NODES, "syntax outside exact subset")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            require(node in tree.body, "nested import")
            imports.add(ast.unparse(node))
        if isinstance(node, ast.Constant):
            require(type(node.value) in {int, bool, str, bytes, type(None)}, "numeric literal")
        if isinstance(node, ast.AugAssign):
            require(isinstance(node.op, ast.Add), "augmented operator")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            require(isinstance(node.right, ast.Constant) and type(node.right.value) is int
                    and node.right.value >= 0, "exponent")
        word = getattr(node, "id", getattr(node, "attr", ""))
        require(word not in {"float", "complex", "sqrt", "pow", "from_float", "eval",
                             "truediv", "__truediv__", "__float__", "fromhex",
                             "__import__", "__builtins__", "globals", "locals"}, "numeric escape")
        if name == "oracle.py":
            require(word not in {"getattr", "exec", "compile", "vars", "loads", "load"}
                    and (not word.startswith("__") or word == "__name__"), "dynamic access")
    if name != "test_mutants.py":
        require(imports == IMPORTS[name], "unexpected imports")


BLOCKED = {"import", "sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by",
           "opaque", "sorryAx", "ofReduceBool", "propext", "choice", "soundAx",
           "lemma", "example", "macro", "syntax", "elab", "run_tac", "extern", "partial"}


def audit_lean(source, report):
    # The library uses only line comments, plain identifiers and no quotations.
    code = re.sub(r"--[^\n]*", "", source)
    require(not re.search(r'/-|-/|["`«»#@]', code), "outside Lean subset")
    tokens = re.findall(r"[\w'₀-₉]+|:=|[^\s]", code)
    require(BLOCKED.isdisjoint(tokens), "blocked Lean token")
    declarations = re.findall(r"(?m)^theorem (\w+)\b", code)
    require(len(declarations) == len(set(declarations)) == tokens.count("theorem"),
            "theorem syntax")
    require(len(declarations) == 153 and code.strip().endswith("end "+LIB), "library structure")
    for header in re.findall(r"(?ms)^theorem (.*?):=", code):
        compact = re.sub(r"\s+", "", header)
        require(not re.search(r"(?:^|[:∧∨→↔(])([\w'₀-₉]+|\([^=]+\))=\1(?:$|[∧∨→↔)])",
                              compact), "reflexive statement")
        for claim in re.split(r"[:∧∨→↔]", compact):
            sides = claim.split("=")
            if len(sides) == 2:
                require(sides[0] != sides[1], "identical sides")
    expected = "import "+LIB+"\n"+"".join("#print axioms "+LIB+"."+n+"\n" for n in declarations)
    require(report == expected, "incomplete theorem coverage")
    return declarations


def check_report(output, names):
    expected = ["'"+LIB+"."+n+"' does not depend on any axioms" for n in names]
    require(output.splitlines() == expected, "nonempty or missing axiom report")


def live(files, names):
    with tempfile.TemporaryDirectory() as folder:
        for name in FILES["lean"]:
            Path(folder, name).write_bytes(files["lean/"+name].encode())
        def run(*cmd):
            result = subprocess.run(cmd, cwd=folder, capture_output=True, text=True,
                                    env=dict(os.environ, CUDA_VISIBLE_DEVICES="",
                                             PYTHONDONTWRITEBYTECODE="1"))
            require(result.returncode == 0, result.stdout[-3000:]+result.stderr[-1000:])
            return result.stdout
        lock = os.environ.get("LEAN_BUILD_LOCK") or "/tmp/lean_build.lock"
        require("version 4.36.0," in run("lean", "--version"), "Lean version")
        run("flock", lock, "lake", "build")
        run("flock", lock, "lake", "env", "leanchecker", "--fresh", LIB)
        check_report(run("lake", "env", "lean", "VerifyAxioms.lean"), names)


def compare(actual, expected):
    require(actual == expected, "canonical bytes differ")


def verify(output):
    files = workspace()
    for name in IMPORTS.keys() | {"test_mutants.py"}:
        audit_python(name, files[name])
    require(files["lean/lean-toolchain"] == "leanprover/lean4:v4.36.0\n", "toolchain")
    names = audit_lean(files["lean/"+LIB+".lean"], files["lean/VerifyAxioms.lean"])
    sums = "".join(hashlib.sha256(files[name].encode()).hexdigest()+"  "+name+"\n"
                   for name in sorted(files) if name != "SHA256SUMS")
    compare(files["SHA256SUMS"], sums)
    require(not re.search(r"\b(?:float|double|__int128)\b", files["c/sahl_kernel.c"]),
            "kernel type")
    namespace = {"__name__": "optics"}
    exec(compile(files["oracle.py"], "oracle.py", "exec"), namespace)
    compare(files["certificate.json"], namespace["canonical"]())
    if output:
        compare(clean(read(output)), namespace["c_data"]()[2])
    live(files, names)
    print("Verified certificate and", len(names), "theorems [] with fresh kernel replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--check-c-output")
    args = parser.parse_args()
    verify(args.check_c_output)
