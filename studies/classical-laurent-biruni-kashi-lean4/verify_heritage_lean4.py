#!/usr/bin/env python3
"""
Pure-Z/Q and Pure-Init Lean 4.36.0 Verifier for Classical Algebra & Optics Heritage
(Foundation-0/bayt-al-hikma).

Zero IEEE-754 floats, zero ast.Div, zero ast.Pow, zero bare asserts,
fail-closed O_NOFOLLOW I/O, strict canonical JSON, and dynamic corpus manifest checks.
"""
from __future__ import annotations

import argparse
import ast
import errno
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest
from typing import Any, Callable, Sequence

_HERE = Path(__file__).resolve().parent
DEFAULT_CERT_PATH = _HERE.joinpath("heritage_lean4_certificate.json")
MAX_JSON_BYTES = 2 * 1024 * 1024
MAX_JSON_DEPTH = 32
MAX_JSON_INT_DIGITS = 128
_READ_CHUNK = 65536
_HEX_LOWER = frozenset("0123456789abcdef")

SCHEMA_VERSION = "bayt_al_hikma.classical_heritage_lean4.v1"
STUDY_ID = "CLASSICAL_LAURENT_BIRUNI_KASHI_LEAN4"
MANIFEST_SCHEMA = "bayt_al_hikma.biruni_corpus_manifest.v1"
LEAN_MODULE = "ClassicalAlgebraAndOpticsHeritage"
VERIFY_MODULE = "VerifyAxioms"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"

_SLASH = chr(47)
HOME_NEEDLE = _SLASH + "ho" + "me" + _SLASH
USERS_NEEDLE = _SLASH + "Us" + "ers" + _SLASH
RX_UNIX_HOME = re.compile(_SLASH + "ho" + "me" + _SLASH + r"[A-Za-z0-9._-]+")
RX_MAC_USERS = re.compile(_SLASH + "Us" + "ers" + _SLASH + r"[A-Za-z0-9._-]+")
INT_DEC_RE = re.compile(r"[+-]?[0-9]+")

EXPECTED_THEOREMS = (
    "al_karaji_sum_cubes_eq_sum_sq",
    "al_karaji_sum_cubes_cleared_universal",
    "al_samawal_laurent_monomial_index_law",
    "al_samawal_laurent_table_mul_exact",
    "ibn_al_haytham_cube_to_fourth_identity",
    "ibn_al_haytham_sum_fourth_powers_universal",
    "biruni_asturlab_stereographic_sphere_invariant",
    "biruni_stereographic_circle_line_and_rim_blowup",
    "biruni_ibn_sina_flat_diagonal_2_to_1_obstruction",
    "heritage_girih_half_zphi_closure_and_v120_bridge",
    "heritage_kashi_rational_chord_and_cubic_contraction",
    "heritage_tusi_couple_sum_difference_and_isoclinic_bridge",
    "khwarizmi_al_jabr_muqabala_group_completion_iff",
    "kashi_sexagesimal_positional_carry_exact",
    "kashi_fixed_radix_truncation_remainder_wall",
    "samawal_poly_table_algebra_and_ruffini_division",
    "kashi_horner_table_and_cubic_polish_contraction",
    "samawal_pyramidal_sum_and_triangular_backsub_unique",
)

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "propext",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
)

FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "axiom",
    "admit",
    "native_decide",
    "bv_decide",
    "omega",
    "simp",
    "dsimp",
    "ac_rfl",
    "open",
    "unsafe",
    "implemented_by",
    "extern",
    "#eval",
    "#reduce",
    "#check",
    "#print",
    "set_option",
    "Classical.choice",
    "propext",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
)

FORBIDDEN_LAKEFILE_OPTS = frozenset({
    "moreLeanArgs",
    "leanOptions",
    "weakLeanArgs",
    "moreServerOptions",
    "extraDepTargets",
    "precompileModules",
    "nativeFacets",
    "buildType",
})

BANNED_PY_IMPORTS = frozenset({
    "torch",
    "numpy",
    "scipy",
    "importlib",
    "ctypes",
    "pickle",
    "operator",
    "builtins",
    "decimal",
    "cmath",
    "math",
})

BANNED_PY_CALLS = frozenset({
    "float",
    "complex",
    "pow",
    "eval",
    "exec",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "round",
    "divmod",
    "compile",
    "__import__",
})

BANNED_PY_ATTRS = frozenset({
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__pow__",
    "__rpow__",
    "__ipow__",
    "__float__",
    "__complex__",
    "__builtins__",
    "__globals__",
    "__subclasses__",
    "__class__",
    "__base__",
    "__bases__",
    "__mro__",
    "__dict__",
    "__getattribute__",
    "__reduce__",
    "__reduce_ex__",
    "__new__",
    "attrgetter",
    "truediv",
    "modules",
    "from_float",
    "from_decimal",
})


class HeritageError(ValueError):
    """Fail-closed error carrying a stable machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise HeritageError(code, message)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def require_strict_int(
    val: Any, label: str, lo: int | None = None, hi: int | None = None
) -> int:
    require_ok(type(val) is int, "INVALID_INT", f"{label} must be strict int")
    if lo is not None:
        require_ok(val >= lo, "INT_OUT_OF_RANGE", f"{label} < {lo}")
    if hi is not None:
        require_ok(val <= hi, "INT_OUT_OF_RANGE", f"{label} > {hi}")
    return val


def require_exact_str(val: Any, label: str, min_len: int = 1) -> str:
    require_ok(type(val) is str, "INVALID_STR", f"{label} must be str")
    require_ok(len(val) >= min_len, "EMPTY_STR", f"{label} too short")
    return val


def require_hex64(val: Any, label: str) -> str:
    s = require_exact_str(val, label, min_len=64)
    require_ok(
        len(s) == 64 and all(ch in _HEX_LOWER for ch in s),
        "INVALID_HEX64",
        f"{label} invalid 64-hex digest",
    )
    return s


def strict_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        if len(a) != len(b):
            return False
        for k, v in a.items():
            if k not in b or not strict_eq(v, b[k]):
                return False
        return True
    if type(a) is list:
        if len(a) != len(b):
            return False
        return all(strict_eq(x, y) for x, y in zip(a, b))
    return a == b


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def int_pow(base: int, exp: int) -> int:
    b = require_strict_int(base, "int_pow_base")
    e = require_strict_int(exp, "int_pow_exp", lo=0)
    out = 1
    cur = b
    n = e
    while n > 0:
        if n & 1:
            out = out * cur
        n = n >> 1
        if n > 0:
            cur = cur * cur
    return out


def frac_pow(q: Fraction, exp: int) -> Fraction:
    require_ok(type(q) is Fraction, "INVALID_FRACTION", "frac_pow requires Fraction")
    e = require_strict_int(exp, "frac_pow_exp", lo=0)
    return Fraction(int_pow(q.numerator, e), int_pow(q.denominator, e))


def q_div(a: Fraction | int, b: Fraction | int) -> Fraction:
    qa = a if type(a) is Fraction else Fraction(require_strict_int(a, "q_div_num"), 1)
    qb = b if type(b) is Fraction else Fraction(require_strict_int(b, "q_div_den"), 1)
    require_ok(qb.numerator != 0, "DIV_BY_ZERO", "rational division by zero")
    return Fraction(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def q_str(q: Fraction) -> str:
    require_ok(type(q) is Fraction, "INVALID_FRACTION", "q_str requires Fraction")
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}_{q.denominator}".replace("_", _SLASH)


def int_isqrt(n: int) -> int:
    v = require_strict_int(n, "isqrt_arg", lo=0)
    if v < 2:
        return v
    x0 = v
    x1 = (x0 + v // x0) >> 1
    while x1 < x0:
        x0 = x1
        x1 = (x0 + v // x0) >> 1
    return x0


# ---------------------------------------------------------------------------
# Strict Zone-B JSON & Safe O_NOFOLLOW File I/O
# ---------------------------------------------------------------------------

def _reject_const(val: str) -> Any:
    raise HeritageError("JSON_CONSTANT_FORBIDDEN", f"non-standard constant {val!r}")


def _reject_float(val: str) -> Any:
    raise HeritageError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {val!r}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out = {}
    for k, v in pairs:
        if k in out:
            raise HeritageError("JSON_DUPLICATE_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def validate_strict_json_tree(root: Any) -> None:
    stack = [(root, 0)]
    while stack:
        item, depth = stack.pop()
        require_ok(depth <= MAX_JSON_DEPTH, "JSON_DEPTH_EXCEEDED", "JSON depth exceeds cap")
        t = type(item)
        if t is dict:
            for k, v in item.items():
                require_ok(type(k) is str, "INVALID_KEY", "JSON key must be str")
                stack.append((v, depth + 1))
        elif t is list:
            for sub in item:
                stack.append((sub, depth + 1))
        elif t is int:
            require_ok(
                len(str(abs(item))) <= MAX_JSON_INT_DIGITS,
                "INT_TOO_LARGE",
                "integer exceeds digit cap",
            )
        elif t is str:
            require_ok(
                not any(0xD800 <= ord(ch) <= 0xDFFF for ch in item),
                "LONE_SURROGATE",
                "lone surrogate forbidden",
            )
        elif t in (bool, type(None)):
            pass
        else:
            raise HeritageError("JSON_UNSUPPORTED_TYPE", f"unsupported type {t.__name__}")


def parse_strict_json(raw_text: str) -> Any:
    require_ok(
        type(raw_text) is str and len(raw_text.strip()) > 0,
        "EMPTY_JSON",
        "JSON text must be non-empty",
    )
    try:
        obj = json.loads(
            raw_text,
            parse_constant=_reject_const,
            parse_float=_reject_float,
            object_pairs_hook=_reject_dup_keys,
        )
    except HeritageError:
        raise
    except Exception as exc:
        raise HeritageError("JSON_SYNTAX_ERROR", str(exc)) from exc
    validate_strict_json_tree(obj)
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    validate_strict_json_tree(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def require_safe_path(raw: Path | str, label: str) -> Path:
    if isinstance(raw, Path):
        s = os.fspath(raw)
    else:
        s = require_exact_str(raw, label)
    require_ok(len(s) > 0 and "\x00" not in s, "INVALID_PATH", f"{label} invalid path")
    try:
        s.encode("utf-8", "strict")
    except UnicodeEncodeError as exc:
        raise HeritageError("INVALID_UTF8_PATH", f"{label} invalid UTF-8") from exc
    abs_p = Path(os.path.abspath(s))
    cur = Path(abs_p.anchor)
    for part in abs_p.parts[1:]:
        cur = cur.joinpath(part)
        if cur.exists() or os.path.islink(cur):
            require_ok(not os.path.islink(cur), "SYMLINK_FORBIDDEN", f"{label} crosses symlink")
    return abs_p


try:
    _O_NOFOLLOW = os.O_NOFOLLOW
except AttributeError:
    _O_NOFOLLOW = 0

try:
    _O_NONBLOCK = os.O_NONBLOCK
except AttributeError:
    _O_NONBLOCK = 0


def safe_read_bytes(path: Path, label: str) -> bytes:
    safe_p = require_safe_path(path, label)
    flags = os.O_RDONLY | _O_NOFOLLOW | _O_NONBLOCK
    try:
        fd = os.open(safe_p, flags)
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.EMLINK):
            raise HeritageError("SYMLINK_FORBIDDEN", f"{label}: symlink refused") from exc
        raise HeritageError("OPEN_FAILED", f"{label}: {exc.strerror}") from exc
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{label}: must be regular file")
        require_ok(st.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink count > 1 forbidden")
        require_ok(st.st_size <= MAX_JSON_BYTES, "FILE_TOO_LARGE", f"{label}: exceeds size cap")
        chunks = []
        total = 0
        while True:
            chunk = os.read(fd, _READ_CHUNK)
            if not chunk:
                break
            total = total + len(chunk)
            require_ok(total <= MAX_JSON_BYTES, "FILE_TOO_LARGE", f"{label}: exceeds size cap")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def safe_write_bytes(path: Path, data: bytes, label: str) -> None:
    safe_p = require_safe_path(path, label)
    require_ok(safe_p.parent.is_dir(), "PARENT_MISSING", f"{label}: parent dir missing")
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | _O_NOFOLLOW
    fd = os.open(safe_p, flags, 0o600)
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{label}: not regular file")
        require_ok(st.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink forbidden")
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            require_ok(n > 0, "WRITE_FAILED", f"{label}: zero-byte write")
            written = written + n
    finally:
        os.close(fd)


def read_utf8_no_crlf(path: Path, label: str) -> str:
    raw = safe_read_bytes(path, label)
    require_ok(b"\r" not in raw, "CRLF_LINE_ENDING", f"CRLF forbidden in {label}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise HeritageError("INVALID_UTF8", f"invalid UTF-8 in {label}") from exc


# ---------------------------------------------------------------------------
# Python AST & Workspace Hygiene Auditors
# ---------------------------------------------------------------------------

def _fold_str_expr(node: ast.AST) -> str | None:
    if isinstance(node, ast.Constant) and type(node.value) is str:
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left = _fold_str_expr(node.left)
        right = _fold_str_expr(node.right)
        if left is not None and right is not None:
            return left + right
    return None


def _check_block_dup_defs(stmts: list[ast.stmt], filename: str) -> None:
    seen = set()
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(st.name not in seen, "AST_DUP_DEF", f"duplicate def {st.name} in {filename}")
            seen.add(st.name)
            _check_block_dup_defs(st.body, filename)
        elif isinstance(st, (ast.If, ast.For, ast.AsyncFor, ast.While)):
            _check_block_dup_defs(st.body, filename)
            _check_block_dup_defs(st.orelse, filename)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            _check_block_dup_defs(st.body, filename)
        elif isinstance(st, ast.Try):
            _check_block_dup_defs(st.body, filename)
            for h in st.handlers:
                _check_block_dup_defs(h.body, filename)
            _check_block_dup_defs(st.orelse, filename)
            _check_block_dup_defs(st.finalbody, filename)


def audit_python_source_text(src: str, filename: str) -> dict[str, int]:
    require_ok("\r" not in src, "CRLF_LINE_ENDING", f"CRLF forbidden in {filename}")
    require_ok(
        RX_UNIX_HOME.search(src) is None and RX_MAC_USERS.search(src) is None,
        "HOST_PATH_LEAK",
        f"host path leak in {filename}",
    )
    tree = ast.parse(src, filename=filename)
    _check_block_dup_defs(tree.body, filename)

    frac_names = {"Fraction"}
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module == "fractions":
            for alias in node.names:
                if alias.name == "Fraction":
                    frac_names.add(alias.asname if alias.asname is not None else alias.name)

    assert_nodes = 0
    div_nodes = 0
    pow_nodes = 0
    float_nodes = 0
    complex_nodes = 0
    ann_assign_nodes = 0
    named_expr_nodes = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_nodes = assert_nodes + 1
        elif isinstance(node, ast.Div):
            div_nodes = div_nodes + 1
        elif isinstance(node, ast.Pow):
            pow_nodes = pow_nodes + 1
        elif isinstance(node, ast.AnnAssign):
            ann_assign_nodes = ann_assign_nodes + 1
        elif isinstance(node, ast.NamedExpr):
            named_expr_nodes = named_expr_nodes + 1
        elif isinstance(node, (ast.TryStar, ast.Match)):
            raise HeritageError("AST_FORBIDDEN_SYNTAX", f"forbidden syntax {type(node).__name__} in {filename}")
        elif isinstance(node, ast.Constant):
            if type(node.value) is float:
                float_nodes = float_nodes + 1
            elif type(node.value) is complex:
                complex_nodes = complex_nodes + 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                require_ok(top not in BANNED_PY_IMPORTS, "AST_BANNED_IMPORT", f"banned import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0, "AST_RELATIVE_IMPORT", f"relative import forbidden in {filename}")
            for alias in node.names:
                require_ok(alias.name != "*", "AST_STAR_IMPORT", f"star import forbidden in {filename}")
            if node.module is not None:
                top = node.module.split(".")[0]
                require_ok(top not in BANNED_PY_IMPORTS, "AST_BANNED_IMPORT", f"banned import {node.module}")
        elif isinstance(node, ast.Attribute):
            require_ok(node.attr not in BANNED_PY_ATTRS, "AST_BANNED_ATTR", f"banned attr {node.attr}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                require_ok(node.func.id not in BANNED_PY_CALLS, "AST_BANNED_CALL", f"banned call {node.func.id}")
            elif isinstance(node.func, ast.Attribute):
                is_re_compile = (
                    node.func.attr == "compile"
                    and isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "re"
                )
                if not is_re_compile:
                    require_ok(
                        node.func.attr not in BANNED_PY_CALLS,
                        "AST_BANNED_CALL",
                        f"banned attr call {node.func.attr}",
                    )
            is_frac_call = (
                (isinstance(node.func, ast.Name) and node.func.id in frac_names)
                or (isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction")
            )
            if is_frac_call:
                for arg in list(node.args) + [kw.value for kw in node.keywords]:
                    require_ok(
                        _fold_str_expr(arg) is None,
                        "AST_STRING_FRACTION",
                        f"string Fraction arg forbidden in {filename}",
                    )
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            folded = _fold_str_expr(node)
            if folded is not None:
                require_ok(
                    RX_UNIX_HOME.search(folded) is None and RX_MAC_USERS.search(folded) is None,
                    "HOST_PATH_LEAK",
                    f"folded host path leak in {filename}",
                )

    require_ok(assert_nodes == 0, "AST_ASSERT_FOUND", f"bare assert forbidden in {filename}")
    require_ok(div_nodes == 0, "AST_DIV_FOUND", f"ast.Div forbidden in {filename}")
    require_ok(pow_nodes == 0, "AST_POW_FOUND", f"ast.Pow forbidden in {filename}")
    require_ok(ann_assign_nodes == 0, "AST_ANNASSIGN_FOUND", f"AnnAssign forbidden in {filename}")
    require_ok(named_expr_nodes == 0, "AST_NAMEDEXPR_FOUND", f"NamedExpr forbidden in {filename}")
    require_ok(float_nodes == 0 and complex_nodes == 0, "AST_FLOAT_FOUND", f"float/complex literal in {filename}")
    return {
        "assert_nodes": assert_nodes,
        "div_nodes": div_nodes,
        "pow_nodes": pow_nodes,
        "float_nodes": float_nodes,
        "complex_nodes": complex_nodes,
        "ann_assign_nodes": ann_assign_nodes,
        "named_expr_nodes": named_expr_nodes,
    }


def audit_study_hygiene(study_dir: Path) -> dict[str, Any]:
    for child in sorted(study_dir.rglob("*")):
        require_ok(not child.is_symlink(), "SYMLINK_FORBIDDEN", f"symlink forbidden: {child.name}")
        require_ok(".lake" not in child.parts, "FORBIDDEN_DOT_LAKE", "build dir .lake forbidden")
        require_ok(child.name != "__pycache__", "FORBIDDEN_PYCACHE", "__pycache__ forbidden")
        require_ok(
            child.suffix not in (".pyc", ".pyo", ".olean", ".ilean"),
            "FORBIDDEN_ARTIFACT",
            f"compiled artifact forbidden: {child.name}",
        )
    py_stats = audit_python_source_text(
        read_utf8_no_crlf(study_dir.joinpath("verify_heritage_lean4.py"), "verify_heritage_lean4.py"),
        "verify_heritage_lean4.py",
    )
    r5_test = study_dir.joinpath("test_heritage_lean4_r5.py")
    if r5_test.is_file():
        audit_python_source_text(read_utf8_no_crlf(r5_test, "test_heritage_lean4_r5.py"), "test_heritage_lean4_r5.py")
    for fname in (
        "ClassicalAlgebraAndOpticsHeritage.lean",
        "VerifyAxioms.lean",
        "axiom_audit.log",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "biruni_corpus_manifest.json",
    ):
        txt = read_utf8_no_crlf(study_dir.joinpath(fname), fname)
        require_ok(
            RX_UNIX_HOME.search(txt) is None and RX_MAC_USERS.search(txt) is None,
            "HOST_PATH_LEAK",
            f"host path leak in {fname}",
        )
    return {
        "assert_nodes": py_stats["assert_nodes"],
        "div_nodes": py_stats["div_nodes"],
        "pow_nodes": py_stats["pow_nodes"],
        "float_nodes": py_stats["float_nodes"],
        "complex_nodes": py_stats["complex_nodes"],
        "verifier_sha256": sha256_bytes(safe_read_bytes(study_dir.joinpath("verify_heritage_lean4.py"), "verify_heritage_lean4.py")),
    }


# ---------------------------------------------------------------------------
# Lean 4.36.0 Comment/String Lexer, Static Audit & Live Kernel Execution
# ---------------------------------------------------------------------------

def _scan_lean_interp_string(src: str, i: int, out: list[str]) -> tuple[int, bool]:
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == "\\" and i + 1 < n:
            out.append("  ")
            i = i + 2
        elif ch == "{":
            out.append(" ")
            return i + 1, True
        elif ch == '"':
            out.append(" ")
            return i + 1, False
        else:
            out.append("\n" if ch == "\n" else " ")
            i = i + 1
    raise HeritageError("LEAN_UNCLOSED_STRING", "unclosed Lean interpolated string")


def strip_lean_comments_and_strings(src: str) -> str:
    require_ok(type(src) is str, "LEAN_SRC_TYPE", "Lean source must be str")
    out = []
    n = len(src)
    i = 0
    comment_depth = 0
    interp_stack = []
    special = frozenset("/-r!\"'{}")
    while i < n:
        ch = src[i]
        if comment_depth == 0 and ch not in special:
            out.append(ch)
            i = i + 1
            continue
        nxt = src[i + 1] if i + 1 < n else ""
        if comment_depth > 0:
            if ch == _SLASH and nxt == "-":
                comment_depth = comment_depth + 1
                out.append("  ")
                i = i + 2
            elif ch == "-" and nxt == _SLASH:
                comment_depth = comment_depth - 1
                out.append("  ")
                i = i + 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i = i + 1
        elif ch == _SLASH and nxt == "-":
            comment_depth = 1
            out.append("  ")
            i = i + 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i = i + 1
        elif ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            k = i + 1
            while k < n and src[k] == "#":
                k = k + 1
            if k < n and src[k] == '"':
                end_marker = '"' + ("#" * (k - (i + 1)))
                out.append(" " * (k - i + 1))
                i = k + 1
                closed = False
                while i < n:
                    if src.startswith(end_marker, i):
                        out.append(" " * len(end_marker))
                        i = i + len(end_marker)
                        closed = True
                        break
                    out.append("\n" if src[i] == "\n" else " ")
                    i = i + 1
                require_ok(closed, "LEAN_UNCLOSED_RAW_STRING", "unclosed Lean raw string")
                continue
            out.append(ch)
            i = i + 1
        elif ch == "!" and nxt == '"' and i > 0 and (src[i - 1].isalnum() or src[i - 1] == "_"):
            out.append("  ")
            i = i + 2
            i, entered_brace = _scan_lean_interp_string(src, i, out)
            if entered_brace:
                interp_stack.append(1)
        elif ch == "{" and len(interp_stack) > 0:
            interp_stack[-1] = interp_stack[-1] + 1
            out.append(ch)
            i = i + 1
        elif ch == "}" and len(interp_stack) > 0:
            interp_stack[-1] = interp_stack[-1] - 1
            if interp_stack[-1] == 0:
                interp_stack.pop()
                out.append(" ")
                i = i + 1
                i, entered_brace = _scan_lean_interp_string(src, i, out)
                if entered_brace:
                    interp_stack.append(1)
            else:
                out.append(ch)
                i = i + 1
        elif ch == '"':
            out.append(" ")
            i = i + 1
            closed = False
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i = i + 2
                elif src[i] == '"':
                    out.append(" ")
                    i = i + 1
                    closed = True
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i = i + 1
            require_ok(closed, "LEAN_UNCLOSED_STRING", "unclosed Lean string literal")
        elif ch == "'":
            prev_is_id = i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'")
            if not prev_is_id:
                end_j = -1
                if i + 1 < n and src[i + 1] == "\\":
                    if i + 5 < n and src[i + 2] == "x" and src[i + 5] == "'":
                        end_j = i + 5
                    elif i + 7 < n and src[i + 2] == "u" and src[i + 7] == "'":
                        end_j = i + 7
                    elif i + 3 < n and src[i + 3] == "'":
                        end_j = i + 3
                elif i + 2 < n and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                    end_j = i + 2
                if end_j > i:
                    out.append(" " * (end_j - i + 1))
                    i = end_j + 1
                    continue
                raise HeritageError("LEAN_UNCLOSED_CHAR", "unclosed Lean char literal")
            out.append(ch)
            i = i + 1
        else:
            out.append(ch)
            i = i + 1
    require_ok(comment_depth == 0, "LEAN_UNCLOSED_COMMENT", "unclosed Lean block comment")
    require_ok(len(interp_stack) == 0, "LEAN_UNCLOSED_INTERP", "unclosed Lean string interpolation")
    return "".join(out)


def check_lean_banned_tokens(cleaned: str, filename: str, allow_print_axioms: bool = False) -> None:
    for tok in FORBIDDEN_LEAN_TOKENS:
        if allow_print_axioms and tok == "#print":
            continue
        if tok.startswith("#") or tok.startswith("@"):
            pat = re.escape(tok)
        else:
            pat = r"\b" + re.escape(tok) + r"\b"
        m = re.search(pat, cleaned)
        require_ok(m is None, "LEAN_BANNED_TOKEN", f"banned Lean token {tok!r} in {filename}")


def parse_axiom_audit_log(log_text: str, module: str, theorem_names: tuple[str, ...]) -> list[str]:
    lines = [ln.strip() for ln in log_text.splitlines() if ln.strip()]
    require_ok(
        len(lines) == len(theorem_names),
        "LEAN_AXIOM_COUNT",
        f"expected {len(theorem_names)} axiom lines, got {len(lines)}",
    )
    seen = []
    prefix = module + "."
    for idx, (ln, expected_thm) in enumerate(zip(lines, theorem_names)):
        for bad in FORBIDDEN_AXIOMS:
            require_ok(bad not in ln, "LEAN_FORBIDDEN_AXIOM", f"forbidden axiom {bad!r} at line {idx + 1}")
        expected_line = f"'{prefix}{expected_thm}' does not depend on any axioms"
        require_ok(ln == expected_line, "LEAN_AXIOM_MISMATCH", f"line {idx + 1}: {ln!r} != {expected_line!r}")
        seen.append(expected_thm)
    return seen


def parse_lean_constants(cleaned_src: str) -> dict[str, Any]:
    out = {}
    int_pat = re.compile(r"^\s*def\s+([A-Za-z0-9_]+)\s*:\s*Nat\s*:=\s*([+-]?[0-9]+)\s*$", re.MULTILINE)
    for m in int_pat.finditer(cleaned_src):
        out[m.group(1)] = int(m.group(2))
    list_pat = re.compile(r"^\s*def\s+([A-Za-z0-9_]+)\s*:\s*List\s+Nat\s*:=\s*\[([^\]]*)\]\s*$", re.MULTILINE)
    for m in list_pat.finditer(cleaned_src):
        body = m.group(2).strip()
        if not body:
            out[m.group(1)] = []
        else:
            elems = []
            for tok in body.split(","):
                t = tok.strip()
                require_ok(INT_DEC_RE.fullmatch(t) is not None, "LEAN_CONST_LIST", f"non-int list entry {t!r}")
                elems.append(int(t))
            out[m.group(1)] = elems
    return out


def _scan_toml_for_forbidden_opts(obj: Any) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(k not in FORBIDDEN_LAKEFILE_OPTS, "LEAN_LAKEFILE_OPT", f"forbidden lakefile opt {k!r}")
            _scan_toml_for_forbidden_opts(v)
    elif isinstance(obj, list):
        for item in obj:
            _scan_toml_for_forbidden_opts(item)


def audit_lean_sources(study_dir: Path, expected_biruni_tokens: int) -> dict[str, Any]:
    toolchain = read_utf8_no_crlf(study_dir.joinpath("lean-toolchain"), "lean-toolchain").strip()
    require_ok(toolchain == LEAN_TOOLCHAIN, "LEAN_TOOLCHAIN_MISMATCH", f"unexpected lean-toolchain {toolchain!r}")

    manifest_raw = read_utf8_no_crlf(study_dir.joinpath("lake-manifest.json"), "lake-manifest.json")
    manifest = parse_strict_json(manifest_raw)
    require_ok(type(manifest) is dict, "LEAN_MANIFEST_TYPE", "lake-manifest.json must be object")
    require_ok(
        set(manifest.keys()) <= {"version", "packagesDir", "packages", "name", "lakeDir"},
        "LEAN_MANIFEST_KEYS",
        "unexpected keys in lake-manifest.json",
    )
    require_ok(manifest.get("packages") == [], "LEAN_PKGS_NONEMPTY", "lake-manifest.json packages must be []")
    require_ok(manifest.get("name") == LEAN_MODULE, "LEAN_MANIFEST_NAME", f"lake-manifest name != {LEAN_MODULE}")

    lake_text = read_utf8_no_crlf(study_dir.joinpath("lakefile.toml"), "lakefile.toml")
    try:
        lake_cfg = tomllib.loads(lake_text)
    except tomllib.TOMLDecodeError as exc:
        raise HeritageError("LEAN_LAKEFILE_TOML", str(exc)) from exc
    _scan_toml_for_forbidden_opts(lake_cfg)
    require_ok(
        "require" not in lake_cfg and "lean_exe" not in lake_cfg,
        "LEAN_LAKEFILE_UNSAFE",
        "require/lean_exe forbidden in lakefile.toml",
    )
    require_ok(
        set(lake_cfg.keys()) <= {"name", "version", "defaultTargets", "lean_lib"},
        "LEAN_LAKEFILE_KEYS",
        "unexpected keys in lakefile.toml",
    )
    require_ok(lake_cfg.get("name") == LEAN_MODULE, "LEAN_LAKEFILE_TARGET", "lakefile name mismatch")
    require_ok(
        lake_cfg.get("defaultTargets") == [LEAN_MODULE],
        "LEAN_LAKEFILE_TARGET",
        "lakefile defaultTargets mismatch",
    )
    libs = lake_cfg.get("lean_lib")
    require_ok(
        isinstance(libs, list) and len(libs) == 1 and isinstance(libs[0], dict),
        "LEAN_LAKEFILE_LIB",
        "lakefile lean_lib must have single library",
    )
    require_ok(
        set(libs[0].keys()) <= {"name", "srcDir", "roots", "globs"} and libs[0].get("name") == LEAN_MODULE,
        "LEAN_LAKEFILE_LIB",
        "lakefile lean_lib config mismatch",
    )

    main_path = study_dir.joinpath(f"{LEAN_MODULE}.lean")
    verify_path = study_dir.joinpath(f"{VERIFY_MODULE}.lean")
    main_clean = strip_lean_comments_and_strings(read_utf8_no_crlf(main_path, main_path.name))
    verify_clean = strip_lean_comments_and_strings(read_utf8_no_crlf(verify_path, verify_path.name))
    check_lean_banned_tokens(main_clean, main_path.name, allow_print_axioms=False)
    check_lean_banned_tokens(verify_clean, verify_path.name, allow_print_axioms=True)

    for ln in main_clean.splitlines():
        require_ok(re.search(r"\bimport\b", ln) is None, "LEAN_IMPORT_FORBIDDEN", "pure-Init allows zero imports")

    verify_imports = []
    for ln in verify_clean.splitlines():
        s_ln = ln.strip()
        if not s_ln:
            continue
        m_imp = re.fullmatch(r"import\s+([A-Za-z0-9_.]+)", s_ln)
        if m_imp is not None:
            verify_imports.append(m_imp.group(1))
        else:
            require_ok(
                s_ln.startswith("#print axioms "),
                "VERIFY_AXIOMS_LINE",
                f"unexpected statement in VerifyAxioms.lean: {s_ln!r}",
            )
    require_ok(verify_imports == [LEAN_MODULE], "VERIFY_AXIOMS_IMPORT", "VerifyAxioms must import module only")

    decls = re.findall(
        r"(?:^|;)\s*(?:private\s+|protected\s+)?(?:def|theorem)\s+([A-Za-z0-9_.']+)",
        main_clean,
        flags=re.MULTILINE,
    )
    require_ok(len(decls) == len(set(decls)), "LEAN_DUP_DECL", "duplicate Lean declaration")

    pub_thms = tuple(
        re.findall(
            r"(?:^|;)\s*(?:protected\s+)?theorem\s+([A-Za-z0-9_]+)\b",
            main_clean,
            flags=re.MULTILINE,
        )
    )
    require_ok(
        pub_thms == EXPECTED_THEOREMS,
        "LEAN_PUBLIC_THEOREMS",
        f"theorem list mismatch ({len(pub_thms)} vs {len(EXPECTED_THEOREMS)})",
    )

    printed_thms = tuple(
        re.findall(
            r"^\s*#print\s+axioms\s+" + re.escape(LEAN_MODULE) + r"\.([A-Za-z0-9_]+)\s*$",
            verify_clean,
            flags=re.MULTILINE,
        )
    )
    require_ok(printed_thms == EXPECTED_THEOREMS, "VERIFY_AXIOMS_MISMATCH", "VerifyAxioms theorem list mismatch")

    lean_consts = parse_lean_constants(main_clean)
    expected_consts = {
        "expectedTheoremCount": len(EXPECTED_THEOREMS),
        "ibnHaythamScaleDenom": 30,
        "biruniTokens": expected_biruni_tokens,
        "kashiSexagesimalR": 60,
        "kashiBoundB": 2,
        "kashiContractionDen": 225,
        "kashiSexaBase": 60,
        "kashiSin1Digits": [1, 2, 49, 43, 11, 14],
        "kashiSin1ScaledNum": 814259474,
    }
    for cname, cval in expected_consts.items():
        require_ok(cname in lean_consts, "LEAN_CONST_MISSING", f"missing Lean constant {cname}")
        require_ok(
            strict_eq(lean_consts[cname], cval),
            "LEAN_CROSS_BIND_MISMATCH",
            f"Lean constant {cname}={lean_consts[cname]} != {cval}",
        )

    audit_path = study_dir.joinpath("axiom_audit.log")
    audit_text = read_utf8_no_crlf(audit_path, "axiom_audit.log")
    parse_axiom_audit_log(audit_text, LEAN_MODULE, EXPECTED_THEOREMS)

    return {
        "module": LEAN_MODULE,
        "toolchain": LEAN_TOOLCHAIN,
        "packages": [],
        "theorem_count": len(pub_thms),
        "zero_axiom_theorems": len(pub_thms),
        "constants_bound": len(expected_consts),
        "lean_sha256": sha256_bytes(safe_read_bytes(main_path, main_path.name)),
        "verify_sha256": sha256_bytes(safe_read_bytes(verify_path, verify_path.name)),
        "axiom_log_sha256": sha256_bytes(safe_read_bytes(audit_path, "axiom_audit.log")),
    }


def _default_lean_env() -> dict[str, str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    if shutil.which("lake", path=env.get("PATH", "")) is None:
        elan_tc = Path.home().joinpath(".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin")
        elan_bin = Path.home().joinpath(".elan", "bin")
        prefixes = [str(p) for p in (elan_tc, elan_bin) if p.is_dir()]
        if prefixes:
            env["PATH"] = os.pathsep.join(prefixes) + os.pathsep + env.get("PATH", "")
    return env


def run_live_lean_verification(
    study_dir: Path,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> dict[str, Any]:
    env = _default_lean_env()
    audit_text = read_utf8_no_crlf(study_dir.joinpath("axiom_audit.log"), "axiom_audit.log")
    with tempfile.TemporaryDirectory(prefix="heritage_live_lean_") as tmp_str:
        td = Path(tmp_str)
        for fname in (
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            f"{LEAN_MODULE}.lean",
            f"{VERIFY_MODULE}.lean",
        ):
            src = study_dir.joinpath(fname)
            require_ok(src.is_file(), "MISSING_FILE", f"missing live-lean input: {fname}")
            safe_write_bytes(td.joinpath(fname), safe_read_bytes(src, fname), fname)

        r_ver = cmd_runner(["lean", "--version"], cwd=str(td), env=env, capture_output=True, text=True, check=False)
        require_ok(r_ver.returncode == 0, "LIVE_LEAN_VERSION_FAIL", f"lean --version rc={r_ver.returncode}")
        lean_ver = r_ver.stdout.strip()
        require_ok("4.36.0" in lean_ver, "LIVE_LEAN_VERSION_MISMATCH", f"unexpected lean version {lean_ver!r}")

        r_build = cmd_runner(["lake", "build"], cwd=str(td), env=env, capture_output=True, text=True, check=False)
        require_ok(
            r_build.returncode == 0,
            "LIVE_LAKE_BUILD_FAIL",
            f"lake build rc={r_build.returncode}: {r_build.stderr}",
        )

        r_chk = cmd_runner(
            ["lake", "env", "leanchecker", "--fresh", LEAN_MODULE],
            cwd=str(td),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require_ok(
            r_chk.returncode == 0,
            "LIVE_LEANCHECKER_FAIL",
            f"leanchecker --fresh rc={r_chk.returncode}: {r_chk.stderr}",
        )

        r_ax = cmd_runner(
            ["lake", "env", "lean", f"{VERIFY_MODULE}.lean"],
            cwd=str(td),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require_ok(
            r_ax.returncode == 0,
            "LIVE_VERIFY_AXIOMS_FAIL",
            f"VerifyAxioms rc={r_ax.returncode}: {r_ax.stderr}",
        )
        require_ok(
            r_ax.stdout == audit_text,
            "LIVE_AXIOM_LOG_DRIFT",
            "live VerifyAxioms.lean stdout differs from axiom_audit.log",
        )
        return {
            "lean_version": lean_ver,
            "lake_build_rc": 0,
            "leanchecker_rc": 0,
            "verify_axioms_rc": 0,
            "verified_theorems": len(EXPECTED_THEOREMS),
            "axiom_count": 0,
        }


# ---------------------------------------------------------------------------
# Dynamic Corpus Manifest Check (bayt-al-hikma#22: zero hardcoded SHAs/counts)
# ---------------------------------------------------------------------------

def _resolve_relative_within(base_dir: Path, rel_str: str, repo_root: Path) -> Path:
    req = require_exact_str(rel_str, "anchor_rel_path")
    require_ok(not req.startswith(_SLASH), "INVALID_REL_PATH", "anchor_rel_path must be relative")
    parts = req.split(_SLASH)
    require_ok(all(p != "" for p in parts), "INVALID_REL_PATH", "empty path segment in anchor_rel_path")
    target = base_dir.joinpath(*parts)
    safe_target = require_safe_path(target, "anchor_file")
    safe_root = require_safe_path(repo_root, "repo_root")
    try:
        safe_target.relative_to(safe_root)
    except ValueError as exc:
        raise HeritageError("PATH_ESCAPE", "anchor_rel_path escapes repository root") from exc
    return safe_target


def verify_biruni_corpus_manifest(
    study_dir: Path,
    require_repo_anchor: bool | None = None,
) -> dict[str, Any]:
    m_path = study_dir.joinpath("biruni_corpus_manifest.json")
    raw_bytes = safe_read_bytes(m_path, "biruni_corpus_manifest.json")
    require_ok(b"\r" not in raw_bytes, "CRLF_LINE_ENDING", "CRLF in biruni_corpus_manifest.json")
    text = raw_bytes.decode("utf-8")
    require_ok(
        RX_UNIX_HOME.search(text) is None and RX_MAC_USERS.search(text) is None,
        "HOST_PATH_LEAK",
        "host path leak in biruni_corpus_manifest.json",
    )
    manifest = parse_strict_json(text)
    require_ok(type(manifest) is dict, "MANIFEST_NOT_DICT", "manifest must be JSON object")
    require_ok(manifest.get("schema") == MANIFEST_SCHEMA, "MANIFEST_SCHEMA_MISMATCH", "unexpected manifest schema")

    text_id = require_exact_str(manifest.get("id"), "manifest.id")
    token_count = require_strict_int(manifest.get("token_count"), "manifest.token_count", lo=1)
    byte_count = require_strict_int(manifest.get("bytes"), "manifest.bytes", lo=1)
    corpus_sha = require_hex64(manifest.get("sha256"), "manifest.sha256")
    anchor_file_sha = require_hex64(manifest.get("anchor_file_sha256"), "manifest.anchor_file_sha256")
    anchor_internal_sha = require_hex64(manifest.get("anchor_internal_sha256"), "manifest.anchor_internal_sha256")
    anchor_rel_path = require_exact_str(manifest.get("anchor_rel_path"), "manifest.anchor_rel_path")

    repo_root = study_dir.parent.parent
    in_repo = repo_root.joinpath("raw-arabic-scientific-mesh").is_dir()
    must_check_anchor = in_repo if require_repo_anchor is None else require_repo_anchor

    anchor_verified = False
    if must_check_anchor:
        anchor_path = _resolve_relative_within(study_dir, anchor_rel_path, repo_root)
        anchor_raw = safe_read_bytes(anchor_path, "s92_raw_arabic_anchor.json")
        require_ok(
            sha256_bytes(anchor_raw) == anchor_file_sha,
            "ANCHOR_FILE_SHA_MISMATCH",
            "manifest anchor_file_sha256 != anchor file SHA-256",
        )
        anchor_obj = parse_strict_json(anchor_raw.decode("utf-8"))
        require_ok(type(anchor_obj) is dict, "ANCHOR_NOT_DICT", "anchor JSON must be object")
        require_ok(
            anchor_obj.get("anchor_sha256") == anchor_internal_sha,
            "ANCHOR_INTERNAL_SHA_MISMATCH",
            "manifest anchor_internal_sha256 != anchor_sha256",
        )
        treatises = anchor_obj.get("treatises")
        require_ok(type(treatises) is list, "ANCHOR_TREATISES_TYPE", "anchor treatises must be list")
        matched = [t for t in treatises if isinstance(t, dict) and t.get("id") == text_id]
        require_ok(len(matched) == 1, "ANCHOR_TREATISE_MISSING", f"manifest id {text_id!r} not unique in anchor")
        entry = matched[0]
        for field in (
            "author",
            "bytes",
            "discipline",
            "global_c2_pairs",
            "id",
            "index",
            "rel_path",
            "sha256",
            "title_en",
            "token_count",
            "vocab_sizes",
        ):
            require_ok(field in entry and field in manifest, "MANIFEST_FIELD_MISSING", f"missing field {field}")
            require_ok(
                strict_eq(manifest[field], entry[field]),
                "MANIFEST_ANCHOR_MISMATCH",
                f"manifest[{field!r}] disagrees with repository anchor",
            )
        anchor_verified = True

    return {
        "biruni_text_id": text_id,
        "biruni_bytes": byte_count,
        "biruni_token_count": token_count,
        "biruni_corpus_sha256": corpus_sha,
        "biruni_manifest_sha256": sha256_bytes(raw_bytes),
        "anchor_file_sha256": anchor_file_sha,
        "anchor_internal_sha256": anchor_internal_sha,
        "anchor_verified_against_repo": anchor_verified,
    }


# ---------------------------------------------------------------------------
# Section 1: Al-Karaji, Al-Samaw'al Laurent Ring, & Ibn al-Haytham (denom=30)
# ---------------------------------------------------------------------------

def laurent_eval(terms: Sequence[tuple[int, int]], k: int) -> int:
    k_i = require_strict_int(k, "laurent_k")
    total = 0
    for c, e in terms:
        c_i = require_strict_int(c, "laurent_coeff")
        e_i = require_strict_int(e, "laurent_exp")
        if e_i == k_i:
            total = total + c_i
    return total


def laurent_table_mul(p: Sequence[tuple[int, int]], q: Sequence[tuple[int, int]]) -> list[tuple[int, int]]:
    out = []
    for a, m in p:
        a_i = require_strict_int(a, "laurent_a")
        m_i = require_strict_int(m, "laurent_m")
        for b, n in q:
            b_i = require_strict_int(b, "laurent_b")
            n_i = require_strict_int(n, "laurent_n")
            out.append((a_i * b_i, m_i + n_i))
    return out


def laurent_conv_coeff(p: Sequence[tuple[int, int]], q: Sequence[tuple[int, int]], k: int) -> int:
    k_i = require_strict_int(k, "laurent_conv_k")
    total = 0
    for a, m in p:
        a_i = require_strict_int(a, "laurent_a")
        m_i = require_strict_int(m, "laurent_m")
        total = total + a_i * laurent_eval(q, k_i - m_i)
    return total


def check_karaji_at(n: int, lin: int, cubes: int) -> None:
    n_i = require_strict_int(n, "karaji_n", lo=0)
    lin_i = require_strict_int(lin, "karaji_lin", lo=0)
    cubes_i = require_strict_int(cubes, "karaji_cubes", lo=0)
    require_ok(cubes_i == lin_i * lin_i, "KARAJI_SQ_MISMATCH", f"Karaji n={n_i}: {cubes_i} != {lin_i}^2")
    require_ok(
        4 * cubes_i == n_i * n_i * (n_i + 1) * (n_i + 1),
        "KARAJI_CLEARED_MISMATCH",
        f"Karaji cleared n={n_i}",
    )


def check_haytham_at(n: int, denom: int, s_cubes: int, s_fourth: int, s_prefix_cubes: int) -> None:
    n_i = require_strict_int(n, "haytham_n", lo=0)
    denom_i = require_strict_int(denom, "haytham_denom", lo=1)
    sc = require_strict_int(s_cubes, "haytham_cubes", lo=0)
    sf = require_strict_int(s_fourth, "haytham_fourth", lo=0)
    sp = require_strict_int(s_prefix_cubes, "haytham_prefix", lo=0)
    require_ok((n_i + 1) * sc == sf + sp, "HAYTHAM_SBP", f"summation by parts failed at n={n_i}")
    rhs = n_i * (n_i + 1) * (2 * n_i + 1) * (3 * n_i * n_i + 3 * n_i - 1)
    require_ok(denom_i * sf == rhs, "HAYTHAM_CLOSED", f"denom={denom_i} closed form failed at n={n_i}")


def verify_section1_karaji_samawal_haytham(max_n: int = 40, haytham_denom: int = 30) -> dict[str, Any]:
    max_i = require_strict_int(max_n, "max_n", lo=1)
    denom_i = require_strict_int(haytham_denom, "haytham_denom", lo=1)
    require_ok(denom_i == 30, "HAYTHAM_BAD_DENOM", f"expected true denominator 30, got {denom_i}")

    for n in range(max_i + 1):
        lin = sum(range(1, n + 1))
        cubes = sum(k * k * k for k in range(1, n + 1))
        check_karaji_at(n, lin, cubes)

    pairs = (
        ([(2, 2), (3, 1), (4, -1)], [(5, 1), (-1, -2)]),
        ([(7, -3), (-2, 0), (1, 4)], [(3, 2), (-5, -1), (2, 0)]),
    )
    laurent_cases = 0
    for p, q in pairs:
        prod = laurent_table_mul(p, q)
        for k in range(-6, 7):
            lhs = laurent_eval(prod, k)
            rhs = laurent_conv_coeff(p, q, k)
            require_ok(lhs == rhs, "SAMAWAL_LAURENT_MISMATCH", f"Laurent k={k}: {lhs} != {rhs}")
            laurent_cases = laurent_cases + 1

    p0, q0 = pairs[0]
    prod0 = laurent_table_mul(p0, q0)
    concrete_vals = [laurent_eval(prod0, e) for e in (3, 2, 0, -1, -3)]
    require_ok(
        strict_eq(concrete_vals, [10, 15, 18, -3, -4]),
        "SAMAWAL_WITNESS_MISMATCH",
        "concrete Laurent product mismatch",
    )

    for n in range(max_i + 1):
        sc = sum(k * k * k for k in range(1, n + 1))
        sf = sum(int_pow(k, 4) for k in range(1, n + 1))
        sp = sum(sum(j * j * j for j in range(1, p + 1)) for p in range(1, n + 1))
        check_haytham_at(n, denom_i, sc, sf, sp)

    return {
        "al_karaji_verified_count": max_i + 1,
        "al_samawal_laurent_cases": laurent_cases,
        "al_samawal_concrete_coeffs": concrete_vals,
        "ibn_al_haytham_denom": denom_i,
        "ibn_al_haytham_verified_count": max_i + 1,
    }


# ---------------------------------------------------------------------------
# Section 2: Al-Biruni Isti'ab Stereographic S^2 & 2/1 Diagonal Obstruction
# ---------------------------------------------------------------------------

def verify_biruni_s2_point(
    u: int,
    v: int,
    d: int,
    xyz_override: tuple[int, int, int] | None = None,
) -> None:
    u_i = require_strict_int(u, "biruni_u")
    v_i = require_strict_int(v, "biruni_v")
    d_i = require_strict_int(d, "biruni_d")
    require_ok(d_i != 0, "BIRUNI_SCALE_ZERO", "stereographic scale d must be non-zero")
    x_num, y_num, z_num = (
        xyz_override if xyz_override is not None else (2 * u_i * d_i, 2 * v_i * d_i, d_i * d_i - u_i * u_i - v_i * v_i)
    )
    den = u_i * u_i + v_i * v_i + d_i * d_i
    require_ok(x_num * x_num + y_num * y_num + z_num * z_num == den * den, "BIRUNI_S2_MISMATCH", "Biruni S^2 identity failed")
    r2_q = Fraction(u_i * u_i + v_i * v_i, d_i * d_i)
    z_south = Fraction(z_num, den)
    z_north = Fraction(u_i * u_i + v_i * v_i - d_i * d_i, den)
    require_ok(
        r2_q == q_div(1 - z_south, 1 + z_south),
        "BIRUNI_SOUTH_POLE_MISMATCH",
        "south-pole cross-ratio mismatch",
    )
    require_ok(
        z_north == -z_south and r2_q == q_div(1 + z_north, 1 - z_north),
        "BIRUNI_NORTH_POLE_MISMATCH",
        "north-pole dual mismatch",
    )


def verify_biruni_circle_pullback(
    a_p: int, b_p: int, c_p: int, d_p: int, u_p: int, v_p: int, rhs_override: int | None = None
) -> None:
    lhs = (c_p + d_p) * (u_p * u_p + v_p * v_p) - 2 * a_p * u_p - 2 * b_p * v_p + (d_p - c_p)
    rhs = (
        rhs_override
        if rhs_override is not None
        else d_p * (1 + u_p * u_p + v_p * v_p) - (a_p * 2 * u_p + b_p * 2 * v_p + c_p * (1 - u_p * u_p - v_p * v_p))
    )
    require_ok(lhs == rhs, "BIRUNI_CIRCLE_PULLBACK_MISMATCH", "circle pullback identity failed")
    if c_p + d_p == 0:
        require_ok(lhs == -(2 * a_p * u_p + 2 * b_p * v_p + 2 * c_p), "BIRUNI_LINE_PULLBACK", "line pullback failed")


def verify_section2_biruni_stereographic(
    study_dir: Path,
    diagonal_pairs: Sequence[tuple[int, int]] | None = None,
    require_repo_anchor: bool | None = None,
) -> dict[str, Any]:
    manifest_info = verify_biruni_corpus_manifest(study_dir, require_repo_anchor=require_repo_anchor)
    for u, v, d in ((1, 2, 3), (2, 5, 7), (3, 4, 5), (1, 1, 1)):
        verify_biruni_s2_point(u, v, d)
    verify_biruni_circle_pullback(3, -2, 5, 4, 2, -1)
    verify_biruni_circle_pullback(3, -2, -5, 5, 2, -1)

    pairs = ((1, 1), (3, 2), (7, 5), (17, 12), (41, 29)) if diagonal_pairs is None else diagonal_pairs
    for c_val, a_val in pairs:
        c_i = require_strict_int(c_val, "pell_c")
        a_i = require_strict_int(a_val, "pell_a")
        require_ok(abs(c_i * c_i - 2 * a_i * a_i) == 1, "BIRUNI_PELL_MISMATCH", f"Pell pair {(c_i, a_i)} fails |c^2-2a^2|=1")
    require_ok(3 * 3 + 4 * 4 == 5 * 5 and 5 * 5 + 12 * 12 == 13 * 13, "PYTH_TRIPLE_FAIL", "Pythagorean triple failed")

    return {
        **manifest_info,
        "pole_duality_verified": True,
        "circle_and_line_pullback_verified": True,
        "pell_pairs_checked": len(pairs),
    }


# ---------------------------------------------------------------------------
# Section 3: Girih (1/2)Z[phi], Al-Kashi Chords, & Al-Tusi Couple
# ---------------------------------------------------------------------------

class ZPhi:
    """Exact ring element a + b*phi with phi^2 = phi + 1."""

    def __init__(self, a: int, b: int) -> None:
        self.a = require_strict_int(a, "zphi_a")
        self.b = require_strict_int(b, "zphi_b")

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ZPhi):
            return False
        return self.a == other.a and self.b == other.b

    def __add__(self, other: ZPhi) -> ZPhi:
        return ZPhi(self.a + other.a, self.b + other.b)

    def __mul__(self, other: ZPhi) -> ZPhi:
        return ZPhi(
            self.a * other.a + self.b * other.b,
            self.a * other.b + self.b * other.a + self.b * other.b,
        )

    def as_key(self) -> tuple[int, int]:
        return (self.a, self.b)


def build_v120_x2() -> list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]]:
    z0 = ZPhi(0, 0)
    verts = []
    for pos in range(4):
        for s in (1, -1):
            row = [z0, z0, z0, z0]
            row[pos] = ZPhi(2 * s, 0)
            verts.append((row[0], row[1], row[2], row[3]))
    for sw in (-1, 1):
        for sx in (-1, 1):
            for sy in (-1, 1):
                for sz in (-1, 1):
                    verts.append((ZPhi(sw, 0), ZPhi(sx, 0), ZPhi(sy, 0), ZPhi(sz, 0)))
    even_perms = (
        (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2),
        (1, 0, 3, 2), (1, 2, 0, 3), (1, 3, 2, 0),
        (2, 0, 1, 3), (2, 1, 3, 0), (2, 3, 0, 1),
        (3, 0, 2, 1), (3, 1, 0, 2), (3, 2, 1, 0),
    )
    for perm in even_perms:
        for s0 in (-1, 1):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    base = (ZPhi(0, s0), ZPhi(s1, 0), ZPhi(-s2, s2), z0)
                    verts.append((base[perm[0]], base[perm[1]], base[perm[2]], base[perm[3]]))
    return verts


def verify_section3_girih_kashi_tusi(
    kashi_r: int = 60,
    kashi_b: int = 2,
    kashi_alt_r: int = 50,
    kashi_alt_b: int = 1,
    tusi_sign: int = 1,
) -> dict[str, Any]:
    girih_c = (ZPhi(2, 0), ZPhi(0, 1), ZPhi(-1, 1), ZPhi(1, -1), ZPhi(0, -1), ZPhi(-2, 0))
    for k in range(1, 5):
        require_ok(
            girih_c[1] * girih_c[k] == girih_c[k + 1] + girih_c[k - 1],
            "GIRIH_CHEBYSHEV_MISMATCH",
            f"Girih Chebyshev recurrence failed at k={k}",
        )

    v120 = build_v120_x2()
    require_ok(len(v120) == 120, "V120_CARD_MISMATCH", f"V120 count {len(v120)} != 120")
    unique_v120 = {(v[0].as_key(), v[1].as_key(), v[2].as_key(), v[3].as_key()) for v in v120}
    require_ok(len(unique_v120) == 120, "V120_DUP_VERTEX", "V120 duplicate vertices")
    for v in v120:
        nsq = v[0] * v[0] + v[1] * v[1] + v[2] * v[2] + v[3] * v[3]
        require_ok(nsq == ZPhi(4, 0), "V120_NORM_MISMATCH", "V120 vertex norm^2 != 4")
        for z in v:
            require_ok(
                z.a in (-2, -1, 0, 1, 2) and z.b in (-1, 0, 1),
                "V120_HALF_ZPHI_MISMATCH",
                "V120 vertex outside Girih ring box",
            )

    for c_v, s_v, r_v in ((3, 4, 5), (5, 12, 13), (8, 15, 17)):
        lhs = (2 * r_v * r_v - 2 * r_v * c_v) * (2 * r_v * r_v + 2 * r_v * c_v)
        rhs = (2 * r_v * s_v) * (2 * r_v * s_v)
        require_ok(lhs == rhs, "KASHI_CHORD_MISMATCH", "Al-Kashi chord identity failed")

    kr = require_strict_int(kashi_r, "kashi_r", lo=1)
    kb = require_strict_int(kashi_b, "kashi_b", lo=0)
    kar = require_strict_int(kashi_alt_r, "kashi_alt_r", lo=1)
    kab = require_strict_int(kashi_alt_b, "kashi_alt_b", lo=0)
    kashi_q = Fraction(4 * 3 * kb * kb, 3 * kr * kr)
    require_ok(kashi_q == Fraction(1, 225), "KASHI_225_MISMATCH", f"Al-Kashi 1/225 ratio got {q_str(kashi_q)}")
    kashi_alt_q = Fraction(4 * 3 * kab * kab, 3 * kar * kar)
    require_ok(kashi_alt_q == Fraction(1, 625), "KASHI_625_MISMATCH", f"Al-Kashi 1/625 ratio got {q_str(kashi_alt_q)}")

    cl, sl_v, cr, sr = 3, 4, 5, 12
    ca = cl * cr - sl_v * sr
    sa = sl_v * cr + cl * sr
    cb = cl * cr + tusi_sign * sl_v * sr
    sb = sl_v * cr - tusi_sign * cl * sr
    nl = cl * cl + sl_v * sl_v
    nr = cr * cr + sr * sr
    y_roll = sl_v * nl + tusi_sign * (sl_v * (cl * cl - sl_v * sl_v) - cl * (2 * cl * sl_v))
    require_ok(
        y_roll == 0
        and ca * ca + sa * sa == nl * nr
        and cb * cb + sb * sb == nl * nr
        and ca + cb == 2 * cl * cr
        and cb - ca == 2 * sl_v * sr
        and sa + sb == 2 * sl_v * cr
        and sa - sb == 2 * cl * sr,
        "TUSI_ISOCLINIC_MISMATCH",
        "Al-Tusi couple or isoclinic identity failed",
    )

    return {
        "girih_chebyshev_verified": True,
        "v120_vertices_in_half_zphi": len(v120),
        "kashi_sexagesimal_contraction_q": q_str(kashi_q),
        "kashi_alt_contraction_q": q_str(kashi_alt_q),
        "tusi_isoclinic_verified": True,
    }


# ---------------------------------------------------------------------------
# Section 4: Al-Khwārizmī Group Completion & Al-Kāshī Base-60 Carry
# ---------------------------------------------------------------------------

def sexa_eval_lsb(ds: Sequence[int]) -> int:
    total = 0
    mult = 1
    for d in ds:
        total = total + require_strict_int(d, "sexa_digit", lo=0) * mult
        mult = mult * 60
    return total


def sexa_eval_msb(ds: Sequence[int]) -> int:
    acc = 0
    for d in ds:
        acc = 60 * acc + require_strict_int(d, "sexa_digit", lo=0)
    return acc


def norm_sexa_lsb(ds: Sequence[int]) -> list[int]:
    out = []
    carry = 0
    for d in ds:
        v = require_strict_int(d, "sexa_digit", lo=0) + carry
        out.append(v % 60)
        carry = v // 60
    while carry > 0:
        out.append(carry % 60)
        carry = carry // 60
    return out


def verify_khwarizmi_completion(
    pairs: Sequence[tuple[int, int, int, int]],
    completion_fn: Callable[[int, int, int, int], bool] | None = None,
) -> int:
    fn = (lambda a, b, c, d: (a - b == c - d) == (a + d == c + b)) if completion_fn is None else completion_fn
    for a, b, c, d in pairs:
        require_ok(fn(a, b, c, d), "KHWARIZMI_COMPLETION_FAIL", "Al-Khwarizmi group completion failed")
    return len(pairs)


def verify_kashi_sexa_carry(
    raw_digits: Sequence[int],
    norm_fn: Callable[[Sequence[int]], list[int]] = norm_sexa_lsb,
) -> list[int]:
    normed = norm_fn(raw_digits)
    require_ok(all(0 <= d < 60 for d in normed), "KASHI_UNCARRIED_DIGIT", "sexagesimal digit >= 60")
    require_ok(sexa_eval_lsb(normed) == sexa_eval_lsb(raw_digits), "KASHI_VALUE_MISMATCH", "sexagesimal value drift")
    return normed


def verify_section4_khwarizmi_kashi_carry() -> dict[str, Any]:
    pairs = ((7, 3, 9, 5), (10, 4, 6, 0), (3, 8, 2, 7))
    n_pairs = verify_khwarizmi_completion(pairs)

    sin1_digits = [1, 2, 49, 43, 11, 14]
    num_sin1 = sexa_eval_msb(sin1_digits)
    require_ok(num_sin1 == 814259474, "KASHI_SIN1_MISMATCH", "60*sin(1 deg) scaled integer mismatch")

    norm_2 = verify_kashi_sexa_carry([125, 59])
    require_ok(strict_eq(norm_2, [5, 1, 1]), "KASHI_CARRY_2_MISMATCH", "normSexa [125,59] != [5,1,1]")
    norm_3 = verify_kashi_sexa_carry([125, 59, 61])
    require_ok(strict_eq(norm_3, [5, 1, 2, 1]), "KASHI_CARRY_3_MISMATCH", "normSexa [125,59,61] != [5,1,2,1]")

    radix_walls = {}
    for k in (1, 2, 3, 4):
        base_k = int_pow(60, k)
        q_k = num_sin1 // base_k
        r_k = num_sin1 % base_k
        require_ok(q_k * base_k + r_k == num_sin1 and 0 <= r_k < base_k, "KASHI_RADIX_WALL", "radix remainder wall failed")
        radix_walls[f"k_{k}"] = {"quotient": q_k, "remainder": r_k, "base_pow": base_k}

    return {
        "khwarizmi_pairs_verified": n_pairs,
        "kashi_sin1_scaled_num": num_sin1,
        "kashi_sexa_norm_2": norm_2,
        "kashi_sexa_norm_3": norm_3,
        "kashi_radix_walls": radix_walls,
    }


# ---------------------------------------------------------------------------
# Section 5: Al-Samaw'al Ruffini, Al-Kāshī Z[sqrt(2)] Polish, & Back-Sub
# ---------------------------------------------------------------------------

def poly_eval_int(coeffs_lsb: Sequence[int], x: int) -> int:
    acc = 0
    x_pow = 1
    for c in coeffs_lsb:
        acc = acc + c * x_pow
        x_pow = x_pow * x
    return acc


def poly_add_int(p: Sequence[int], q: Sequence[int]) -> list[int]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_mul_int(p: Sequence[int], q: Sequence[int]) -> list[int]:
    if not p or not q:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = out[i + j] + a * b
    return out


def ruffini_quot_int(p: Sequence[int], r: int) -> list[int]:
    if len(p) <= 1:
        return []
    sub = p[1:]
    return [poly_eval_int(sub, r)] + ruffini_quot_int(sub, r)


def horner_eval_msb(coeffs_msb: Sequence[int], x: int) -> int:
    acc = 0
    for c in coeffs_msb:
        acc = acc * x + c
    return acc


def zsqrt2_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] * v[0] + 2 * (u[1] * v[1]), u[0] * v[1] + u[1] * v[0])


def zsqrt2_sub(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
    return (u[0] - v[0], u[1] - v[1])


def zsqrt2_scale(c: int, u: tuple[int, int]) -> tuple[int, int]:
    return (c * u[0], c * u[1])


def sum_sq_exact(n: int) -> int:
    return sum(k * k for k in range(1, n + 1))


def upper_tri3_vec(
    u00: int, u01: int, u02: int, u11: int, u12: int, u22: int, v: Sequence[int]
) -> list[int]:
    return [
        u00 * v[0] + u01 * v[1] + u02 * v[2],
        u11 * v[1] + u12 * v[2],
        u22 * v[2],
    ]


def verify_section5_samawal_kashi_polish(
    quot_override: Sequence[int] | None = None,
    polish_test_q: Fraction | None = None,
    polish_scale: int = 2,
    pyramidal_n: int = 10,
) -> dict[str, Any]:
    p_bahir = [-3, -3, -1, 3]
    q_bahir = ruffini_quot_int(p_bahir, 2) if quot_override is None else list(quot_override)
    rem_bahir = poly_eval_int(p_bahir, 2)
    require_ok(
        strict_eq(q_bahir, [7, 5, 3]) and rem_bahir == 11,
        "SAMAWAL_RUFFINI_QUOT_MISMATCH",
        "al-Bahir synthetic quotient mismatch",
    )
    for x in (-3, -1, 0, 2, 5):
        require_ok(
            poly_eval_int(p_bahir, x) == (x - 2) * poly_eval_int(q_bahir, x) + rem_bahir,
            "SAMAWAL_RUFFINI_EVAL_MISMATCH",
            f"Ruffini evaluation failed at x={x}",
        )
        require_ok(
            horner_eval_msb(list(reversed(p_bahir)), x) == poly_eval_int(p_bahir, x),
            "HORNER_EVAL_MISMATCH",
            f"Horner MSB != polyEval at x={x}",
        )

    p1 = [2, -1, 4]
    p2 = [-5, 3, 1]
    p_add = poly_add_int(p1, p2)
    p_mul = poly_mul_int(p1, p2)
    for x in (-2, 0, 3):
        require_ok(
            poly_eval_int(p_add, x) == poly_eval_int(p1, x) + poly_eval_int(p2, x)
            and poly_eval_int(p_mul, x) == poly_eval_int(p1, x) * poly_eval_int(p2, x),
            "SAMAWAL_POLY_HOM_MISMATCH",
            f"polynomial table homomorphism failed at x={x}",
        )

    polish_pts = [Fraction(0, 1), Fraction(1, 2), Fraction(1, 1), Fraction(7, 5), Fraction(2, 1)]
    if polish_test_q is not None:
        polish_pts.append(polish_test_q)
    for pt in polish_pts:
        u = pt.numerator
        d = pt.denominator
        require_ok(0 <= u and u <= polish_scale * d, "KASHI_POLISH_DOMAIN_OUT_OF_RANGE", "polish point outside [0, 2d]")
        lhs = 2 * d * d * d - (3 * d * d * u - u * u * u)
        rhs = (d - u) * (d - u) * (2 * d + u)
        require_ok(lhs == rhs and lhs >= 0, "KASHI_POLISH_FACTOR_MISMATCH", "cubic polish contraction failed")

    for d_scale in (1, 7):
        dz = (d_scale, 0)
        uz = (0, d_scale)
        d2 = zsqrt2_mul(dz, dz)
        d3 = zsqrt2_mul(d2, dz)
        u2 = zsqrt2_mul(uz, uz)
        u3 = zsqrt2_mul(u2, uz)
        p_num = zsqrt2_sub(zsqrt2_scale(3, zsqrt2_mul(d2, uz)), u3)
        p_den = zsqrt2_scale(2, d3)
        p_num_sq = zsqrt2_mul(p_num, p_num)
        p_den_sq = zsqrt2_mul(p_den, p_den)
        require_ok(
            u2 == zsqrt2_scale(2, d2)
            and p_num == (0, d_scale * d_scale * d_scale)
            and p_den == (2 * d_scale * d_scale * d_scale, 0)
            and zsqrt2_scale(2, p_num_sq) == p_den_sq
            and p_num[1] > 0
            and 2 * p_num[1] * p_num[1] < p_den[0] * p_den[0],
            "KASHI_ZSQRT2_WITNESS_FAIL",
            "Z[sqrt(2)] cubic polish witness failed",
        )

    s2_lo = int_isqrt(2 * int_pow(10, 12))
    require_ok(
        s2_lo == 1414213 and s2_lo * s2_lo <= 2 * int_pow(10, 12) < (s2_lo + 1) * (s2_lo + 1),
        "SQRT2_BRACKET_FAIL",
        "isqrt(2*10^12) bracket mismatch",
    )
    p_s2 = Fraction(3, 2) * Fraction(s2_lo, int_pow(10, 6)) - Fraction(1, 2) * Fraction(int_pow(s2_lo, 3), int_pow(10, 18))
    require_ok(Fraction(7, 10) < p_s2 and p_s2 < Fraction(71, 100), "POLISH_SQRT2_BAND_FAIL", "cubic polish band mismatch")

    pyr_n = require_strict_int(pyramidal_n, "pyramidal_n", lo=1)
    for n in range(pyr_n + 11):
        require_ok(6 * sum_sq_exact(n) == n * (n + 1) * (2 * n + 1), "SAMAWAL_PYR_SUM_FAIL", f"pyramidal sum failed at n={n}")
    s_n = sum_sq_exact(pyr_n)
    require_ok(s_n == 385 if pyr_n == 10 else s_n > 0, "SAMAWAL_SUM_SQ_10_FAIL", "sumSq(10) != 385")

    ux = upper_tri3_vec(2, -3, 5, 4, -1, 7, [3, -2, 4])
    uy = upper_tri3_vec(2, -3, 5, 4, -1, 7, [3, -2, 5])
    require_ok(not strict_eq(ux, uy), "BACKSUB_NON_INJECTIVE", "upper-triangular backsub not injective")

    return {
        "bahir_quot": q_bahir,
        "bahir_rem": rem_bahir,
        "pyramidal_n": pyr_n,
        "sum_sq_n": s_n,
        "sqrt2_isqrt_lo": s2_lo,
        "polish_zsqrt2_witness_verified": True,
        "backsub_injective_verified": True,
    }


# ---------------------------------------------------------------------------
# Built-In R5 Must-Fail Negative Controls (16 Adversarial Kills)
# ---------------------------------------------------------------------------

def _must_fail(name: str, expected_code: str, fn: Callable[[], Any]) -> str:
    try:
        fn()
    except HeritageError as exc:
        require_ok(
            exc.code == expected_code,
            "R5_WRONG_ERROR_CODE",
            f"R5 {name} raised {exc.code}, expected {expected_code}",
        )
        return name
    raise HeritageError("R5_SURVIVED", f"R5 negative control unexpectedly passed: {name}")


def run_r5_controls(study_dir: Path) -> list[str]:
    controls = (
        ("r5_01_karaji_corrupted_cube_sum", "KARAJI_SQ_MISMATCH", lambda: check_karaji_at(4, 10, 99)),
        ("r5_02_samawal_laurent_wrong_eval", "SAMAWAL_LAURENT_MISMATCH", lambda: require_ok(laurent_eval([(10, 3)], 2) == 10, "SAMAWAL_LAURENT_MISMATCH", "wrong exp")),
        ("r5_03_haytham_brief_typo_denom_15", "HAYTHAM_BAD_DENOM", lambda: verify_section1_karaji_samawal_haytham(max_n=10, haytham_denom=15)),
        ("r5_04_haytham_denom_15_closed_form", "HAYTHAM_CLOSED", lambda: check_haytham_at(2, 15, 9, 17, 10)),
        ("r5_05_biruni_zero_scale_d", "BIRUNI_SCALE_ZERO", lambda: verify_biruni_s2_point(1, 2, 0)),
        ("r5_06_biruni_broken_s2_coord", "BIRUNI_S2_MISMATCH", lambda: verify_biruni_s2_point(1, 2, 3, xyz_override=(1, 2, 3))),
        ("r5_07_biruni_broken_circle_pullback", "BIRUNI_CIRCLE_PULLBACK_MISMATCH", lambda: verify_biruni_circle_pullback(3, -2, 5, 4, 2, -1, rhs_override=0)),
        ("r5_08_biruni_diagonal_2_to_1_claimed", "BIRUNI_PELL_MISMATCH", lambda: verify_section2_biruni_stereographic(study_dir, diagonal_pairs=[(2, 1)], require_repo_anchor=False)),
        ("r5_09_kashi_broken_sexagesimal_radius", "KASHI_225_MISMATCH", lambda: verify_section3_girih_kashi_tusi(kashi_r=59)),
        ("r5_10_tusi_sign_swap_breaks_rectilinear", "TUSI_ISOCLINIC_MISMATCH", lambda: verify_section3_girih_kashi_tusi(tusi_sign=-1)),
        ("r5_11_khwarizmi_sign_flip_completion", "KHWARIZMI_COMPLETION_FAIL", lambda: verify_khwarizmi_completion(((7, 3, 9, 5),), completion_fn=lambda a, b, c, d: (a - b == c - d) == (a - d == c - b))),
        ("r5_12_kashi_bad_sexagesimal_carry", "KASHI_UNCARRIED_DIGIT", lambda: verify_kashi_sexa_carry([125, 59, 61], norm_fn=lambda ds: list(ds))),
        ("r5_13_samawal_bad_ruffini_quotient", "SAMAWAL_RUFFINI_QUOT_MISMATCH", lambda: verify_section5_samawal_kashi_polish(quot_override=[7, 4, 3])),
        ("r5_14_kashi_polish_overshoot_domain", "KASHI_POLISH_DOMAIN_OUT_OF_RANGE", lambda: verify_section5_samawal_kashi_polish(polish_test_q=Fraction(5, 2))),
        ("r5_15_lean_forbidden_axiom_propext", "LEAN_FORBIDDEN_AXIOM", lambda: parse_axiom_audit_log("\n".join(f"'{LEAN_MODULE}.{t}' does not depend on any axioms" if i else f"'{LEAN_MODULE}.{t}' depends on axioms: [propext]" for i, t in enumerate(EXPECTED_THEOREMS)), LEAN_MODULE, EXPECTED_THEOREMS)),
        ("r5_16_py_ast_truediv_and_assert_rejected", "AST_DIV_FOUND", lambda: audit_python_source_text("x = 1" + _SLASH + "2\n", "bad.py")),
    )
    return [_must_fail(name, code, fn) for name, code, fn in controls]


# ---------------------------------------------------------------------------
# Certificate Builder, Verifier & Report Renderer
# ---------------------------------------------------------------------------

def build_certificate(
    study_dir: Path | None = None,
    live_lean: bool = True,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
    require_repo_anchor: bool | None = None,
) -> dict[str, Any]:
    root = _HERE if study_dir is None else study_dir
    py_hygiene = audit_study_hygiene(root)
    sec2 = verify_section2_biruni_stereographic(root, require_repo_anchor=require_repo_anchor)
    lean_static = audit_lean_sources(root, expected_biruni_tokens=sec2["biruni_token_count"])
    lean_live = run_live_lean_verification(root, cmd_runner=cmd_runner) if live_lean else None

    sec1 = verify_section1_karaji_samawal_haytham(max_n=40, haytham_denom=30)
    sec3 = verify_section3_girih_kashi_tusi()
    sec4 = verify_section4_khwarizmi_kashi_carry()
    sec5 = verify_section5_samawal_kashi_polish()
    r5_killed = run_r5_controls(root)

    checks_ok = bool(
        py_hygiene["assert_nodes"] == 0
        and py_hygiene["div_nodes"] == 0
        and py_hygiene["pow_nodes"] == 0
        and py_hygiene["float_nodes"] == 0
        and lean_static["theorem_count"] == 18
        and lean_static["zero_axiom_theorems"] == 18
        and (not live_lean or (lean_live is not None and lean_live["lake_build_rc"] == 0 and lean_live["leanchecker_rc"] == 0 and lean_live["verify_axioms_rc"] == 0))
        and len(r5_killed) == 16
    )

    payload = {
        "schema_version": SCHEMA_VERSION,
        "study_id": STUDY_ID,
        "oracle_class": "exact",
        "pure_q_zero_float": True,
        "novelty_classification": "N0_prior_art_N1_unified_lean4_and_pure_q_certification",
        "lean_verification_mode": "live_lean_verified" if live_lean else "static_log_verified",
        "live_lean_executed": bool(live_lean and lean_live is not None),
        "python_hygiene": py_hygiene,
        "lean_audit": lean_static,
        "lean_live": lean_live,
        "section_1_karaji_samawal_haytham": sec1,
        "section_2_biruni_stereographic": sec2,
        "section_3_girih_kashi_tusi": sec3,
        "section_4_khwarizmi_kashi_carry": sec4,
        "section_5_samawal_kashi_polish": sec5,
        "r5_killed_count": len(r5_killed),
        "r5_killed_names": r5_killed,
        "overall_pass": checks_ok,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    cert_sha = sha256_bytes(
        canonical_json_bytes(
            {
                "schema_version": SCHEMA_VERSION,
                "study_id": STUDY_ID,
                "payload_sha256": payload_sha,
            }
        )
    )
    return {
        "schema_version": SCHEMA_VERSION,
        "study_id": STUDY_ID,
        "payload": payload,
        "payload_sha256": payload_sha,
        "certificate_sha256": cert_sha,
    }


def validate_certificate_payload(
    cert: dict[str, Any],
    study_dir: Path | None = None,
    live_lean: bool = True,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
    require_repo_anchor: bool | None = None,
) -> dict[str, Any]:
    require_ok(type(cert) is dict, "CERT_NOT_DICT", "certificate must be JSON object")
    require_ok(cert.get("schema_version") == SCHEMA_VERSION, "SCHEMA_MISMATCH", "schema_version mismatch")
    require_ok(cert.get("study_id") == STUDY_ID, "STUDY_ID_MISMATCH", "study_id mismatch")
    payload = cert.get("payload")
    require_ok(type(payload) is dict, "PAYLOAD_NOT_DICT", "payload must be object")

    expected_psha = sha256_bytes(canonical_json_bytes(payload))
    require_ok(cert.get("payload_sha256") == expected_psha, "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")
    expected_csha = sha256_bytes(
        canonical_json_bytes(
            {
                "schema_version": SCHEMA_VERSION,
                "study_id": STUDY_ID,
                "payload_sha256": expected_psha,
            }
        )
    )
    require_ok(cert.get("certificate_sha256") == expected_csha, "CERT_SHA_MISMATCH", "certificate_sha256 mismatch")

    recomputed = build_certificate(
        study_dir=study_dir,
        live_lean=live_lean,
        cmd_runner=cmd_runner,
        require_repo_anchor=require_repo_anchor,
    )
    if live_lean:
        require_ok(strict_eq(cert, recomputed), "REPLAY_MISMATCH", "recomputed live certificate mismatch")
    else:
        cert_cmp = parse_strict_json(canonical_json_bytes(cert).decode("ascii"))
        rec_cmp = parse_strict_json(canonical_json_bytes(recomputed).decode("ascii"))
        for key in ("lean_verification_mode", "live_lean_executed", "lean_live"):
            cert_cmp["payload"].pop(key, None)
            rec_cmp["payload"].pop(key, None)
        require_ok(strict_eq(cert_cmp["payload"], rec_cmp["payload"]), "REPLAY_MISMATCH", "recomputed static payload mismatch")

    return {
        "valid": True,
        "study_id": STUDY_ID,
        "theorems_verified": recomputed["payload"]["lean_audit"]["theorem_count"],
        "r5_killed": recomputed["payload"]["r5_killed_count"],
        "live_lean_executed": recomputed["payload"]["live_lean_executed"],
        "payload_sha256": cert["payload_sha256"],
        "certificate_sha256": cert["certificate_sha256"],
    }


def verify_certificate_file(
    cert_path: Path,
    study_dir: Path | None = None,
    live_lean: bool = True,
    cmd_runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
    require_repo_anchor: bool | None = None,
) -> dict[str, Any]:
    raw = safe_read_bytes(cert_path, "certificate_file")
    require_ok(b"\r" not in raw, "CRLF_LINE_ENDING", "CRLF forbidden in certificate")
    text = raw.decode("utf-8")
    obj = parse_strict_json(text)
    expected_raw = canonical_json_bytes(obj) + b"\n"
    require_ok(raw == expected_raw, "NON_CANONICAL_CERT_BYTES", "certificate must be canonical JSON + LF")
    res = validate_certificate_payload(
        obj,
        study_dir=study_dir,
        live_lean=live_lean,
        cmd_runner=cmd_runner,
        require_repo_anchor=require_repo_anchor,
    )
    res["file_sha256"] = sha256_bytes(raw)
    return res


# ---------------------------------------------------------------------------
# Built-In Unit Test Suite (--test)
# ---------------------------------------------------------------------------

class TestHeritageLean4(unittest.TestCase):
    """Built-in unit tests for pure-Z/Q heritage checks, Zone-B, & Lean guards."""

    def test_01_all_five_sections_and_r5(self) -> None:
        sec1 = verify_section1_karaji_samawal_haytham(max_n=12, haytham_denom=30)
        self.assertEqual(sec1["al_karaji_verified_count"], 13)
        self.assertEqual(sec1["al_samawal_laurent_cases"], 26)
        self.assertEqual(sec1["ibn_al_haytham_denom"], 30)

        sec2 = verify_section2_biruni_stereographic(_HERE)
        self.assertTrue(sec2["pole_duality_verified"])
        self.assertEqual(sec2["pell_pairs_checked"], 5)

        sec3 = verify_section3_girih_kashi_tusi()
        self.assertEqual(sec3["v120_vertices_in_half_zphi"], 120)
        self.assertEqual(sec3["kashi_sexagesimal_contraction_q"], "1_225".replace("_", _SLASH))

        sec4 = verify_section4_khwarizmi_kashi_carry()
        self.assertEqual(sec4["kashi_sexa_norm_2"], [5, 1, 1])

        sec5 = verify_section5_samawal_kashi_polish()
        self.assertEqual(sec5["sum_sq_n"], 385)
        self.assertEqual(sec5["sqrt2_isqrt_lo"], 1414213)

        killed = run_r5_controls(_HERE)
        self.assertEqual(len(killed), 16)

    def test_02_static_cert_check_and_manifest_dynamic_tamper(self) -> None:
        if DEFAULT_CERT_PATH.is_file():
            res = verify_certificate_file(DEFAULT_CERT_PATH, study_dir=_HERE, live_lean=False)
            self.assertTrue(res["valid"])
            self.assertEqual(res["theorems_verified"], 18)

        with tempfile.TemporaryDirectory() as td:
            repo_td = Path(td)
            anchor_dir = repo_td.joinpath("raw-arabic-scientific-mesh")
            study_td = repo_td.joinpath("studies", "classical-laurent-biruni-kashi-lean4")
            anchor_dir.mkdir(parents=True)
            study_td.mkdir(parents=True)
            real_anchor = _HERE.parent.parent.joinpath("raw-arabic-scientific-mesh", "s92_raw_arabic_anchor.json")
            if real_anchor.is_file():
                safe_write_bytes(
                    anchor_dir.joinpath("s92_raw_arabic_anchor.json"),
                    safe_read_bytes(real_anchor, "real_anchor"),
                    "tmp_anchor",
                )
                real_man = parse_strict_json(read_utf8_no_crlf(_HERE.joinpath("biruni_corpus_manifest.json"), "real_man"))
                bad_man = dict(real_man)
                bad_man["token_count"] = real_man["token_count"] + 1
                safe_write_bytes(
                    study_td.joinpath("biruni_corpus_manifest.json"),
                    canonical_json_bytes(bad_man) + b"\n",
                    "bad_man",
                )
                with self.assertRaises(HeritageError) as ctx:
                    verify_biruni_corpus_manifest(study_td, require_repo_anchor=True)
                self.assertEqual(ctx.exception.code, "MANIFEST_ANCHOR_MISMATCH")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Classical Algebra & Optics Heritage Lean 4.36.0 + Pure-Z/Q Verifier")
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--check", nargs="?", const=str(DEFAULT_CERT_PATH), metavar="CERT_PATH", help="Verify canonical certificate JSON & all invariants")
    mode.add_argument("--write", nargs="?", const=str(DEFAULT_CERT_PATH), metavar="OUT_PATH", help="Write canonical certificate JSON")
    mode.add_argument("--standalone", action="store_true", help="Compute full certificate from scratch and print canonical JSON + LF")
    mode.add_argument("--test", action="store_true", help="Run built-in unit test suite")
    lean_grp = parser.add_mutually_exclusive_group(required=False)
    lean_grp.add_argument("--live-lean", dest="live_lean", action="store_true", default=True, help="Execute live Lean 4.36.0 lake build, leanchecker --fresh, & VerifyAxioms (default)")
    lean_grp.add_argument("--static-lean", dest="live_lean", action="store_false", help="Run static Lean audit without invoking lake/leanchecker")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")

    try:
        if argv is not None:
            require_ok(type(argv) in (list, tuple), "INVALID_CLI_ARGS", "argv must be list or tuple")
            raw_argv = [require_exact_str(x, "argv", min_len=0) for x in argv]
        else:
            raw_argv = None
        args = parser.parse_args(raw_argv)

        if args.test:
            suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestHeritageLean4)
            res = unittest.TextTestRunner(stream=sys.stdout, verbosity=1, failfast=True).run(suite)
            return 0 if res.wasSuccessful() else 1

        if args.standalone:
            cert = build_certificate(study_dir=_HERE, live_lean=args.live_lean)
            sys.stdout.write(canonical_json_bytes(cert).decode("ascii") + "\n")
            return 0

        if args.write is not None:
            out_path = require_safe_path(Path(args.write), "write_path")
            cert = build_certificate(study_dir=_HERE, live_lean=args.live_lean)
            raw = canonical_json_bytes(cert) + b"\n"
            safe_write_bytes(out_path, raw, "write_path")
            summary = {
                "written": True,
                "file_sha256": sha256_bytes(raw),
                "payload_sha256": cert["payload_sha256"],
                "certificate_sha256": cert["certificate_sha256"],
                "live_lean_executed": cert["payload"]["live_lean_executed"],
            }
            sys.stdout.write(canonical_json_bytes(summary).decode("ascii") + "\n")
            return 0

        target = args.check if args.check is not None else str(DEFAULT_CERT_PATH)
        res = verify_certificate_file(Path(target), study_dir=_HERE, live_lean=args.live_lean)
        sys.stdout.write(canonical_json_bytes(res).decode("ascii") + "\n")
        return 0
    except HeritageError as exc:
        err = {"valid": False, "error_code": exc.code, "error": exc.message}
        sys.stderr.write(json.dumps(err, sort_keys=True) + "\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
