#!/usr/bin/env python3
"""
Zone-B hardened CLI verifier for Exact Classical Pure-Z/Q Witnesses
(Foundation-0/bayt-al-hikma).

Zero IEEE-754 floats, zero bare asserts, strict LF-only canonical JSON,
and fail-closed path/fd validation.
"""
from __future__ import annotations

import argparse
import errno
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
from typing import Any, Sequence

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from classical_witnesses_oracle import (  # noqa: E402
    MAX_JSON_DEPTH,
    MAX_JSON_INT_DIGITS,
    ClassicalWitnessError,
    build_certificate,
    canonical_json_bytes,
    require_exact_str,
    require_ok,
    validate_certificate_payload,
)

DEFAULT_CERT_PATH = _HERE / "classical_witnesses_certificate.json"
MAX_JSON_BYTES = 512 * 1024
_READ_CHUNK = 65536


def _reject_const(val: str) -> Any:
    raise ClassicalWitnessError("JSON_CONSTANT_FORBIDDEN", f"non-standard constant {val!r}")


def _reject_float(val: str) -> Any:
    raise ClassicalWitnessError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {val!r}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ClassicalWitnessError("JSON_DUPLICATE_KEY", f"duplicate key {k!r}")
        out[k] = v
    return out


def parse_strict_exact_json(raw_text: str) -> Any:
    require_ok(type(raw_text) is str and len(raw_text.strip()) > 0, "EMPTY_JSON", "JSON text must be non-empty")
    try:
        obj = json.loads(
            raw_text,
            parse_constant=_reject_const,
            parse_float=_reject_float,
            object_pairs_hook=_reject_dup_keys,
        )
    except ClassicalWitnessError:
        raise
    except Exception as exc:
        raise ClassicalWitnessError("JSON_SYNTAX_ERROR", str(exc)) from exc
    _check_depth_and_ints(obj)
    return obj


def _check_depth_and_ints(root: Any) -> None:
    stack: list[tuple[Any, int]] = [(root, 0)]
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
            require_ok(len(str(abs(item))) <= MAX_JSON_INT_DIGITS, "INT_TOO_LARGE", "integer exceeds digit cap")
        elif t is str:
            require_ok(not any(0xD800 <= ord(ch) <= 0xDFFF for ch in item), "LONE_SURROGATE", "lone surrogate forbidden")


def require_safe_path(raw: Path | str, label: str) -> Path:
    if isinstance(raw, Path):
        s = os.fspath(raw)
    else:
        s = require_exact_str(raw, label)
    require_ok(len(s) > 0 and "\x00" not in s, "INVALID_PATH", f"{label} invalid path string")
    try:
        s.encode("utf-8", "strict")
    except UnicodeEncodeError as exc:
        raise ClassicalWitnessError("INVALID_UTF8_PATH", f"{label} invalid UTF-8") from exc
    abs_p = Path(os.path.abspath(s))
    cur = Path(abs_p.anchor)
    for part in abs_p.parts[1:]:
        cur = cur / part
        if cur.exists() or os.path.islink(cur):
            require_ok(not os.path.islink(cur), "SYMLINK_FORBIDDEN", f"{label} crosses symlink component")
    return abs_p


def safe_read_bytes(path: Path, label: str) -> bytes:
    safe_p = require_safe_path(path, label)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(safe_p, flags)
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.EMLINK):
            raise ClassicalWitnessError("SYMLINK_FORBIDDEN", f"{label}: symlink refused") from exc
        raise ClassicalWitnessError("OPEN_FAILED", f"{label}: {exc.strerror}") from exc
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{label}: must be regular file")
        require_ok(st.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink count > 1 forbidden")
        require_ok(st.st_size <= MAX_JSON_BYTES, "FILE_TOO_LARGE", f"{label}: file exceeds size cap")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, _READ_CHUNK)
            if not chunk:
                break
            total += len(chunk)
            require_ok(total <= MAX_JSON_BYTES, "FILE_TOO_LARGE", f"{label}: stream exceeds size cap")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def safe_write_bytes(path: Path, data: bytes, label: str) -> None:
    safe_p = require_safe_path(path, label)
    require_ok(safe_p.parent.is_dir(), "PARENT_MISSING", f"{label}: parent dir missing")
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(safe_p, flags, 0o600)
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{label}: target not regular file")
        require_ok(st.st_nlink <= 1, "HARDLINK_FORBIDDEN", f"{label}: hardlink target forbidden")
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            require_ok(n > 0, "WRITE_FAILED", f"{label}: zero-byte write")
            written += n
    finally:
        os.close(fd)


def verify_certificate_file(cert_path: Path, *, full_replay: bool = True) -> dict[str, Any]:
    raw = safe_read_bytes(cert_path, "certificate_file")
    require_ok(b"\r" not in raw, "CR_FORBIDDEN", "CRLF/CR line endings forbidden")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ClassicalWitnessError("INVALID_UTF8", "certificate is not valid UTF-8") from exc
    obj = parse_strict_exact_json(text)
    expected_raw = canonical_json_bytes(obj) + b"\n"
    require_ok(raw == expected_raw, "NON_CANONICAL_CERT_BYTES", "certificate bytes must be canonical JSON + LF")
    res = validate_certificate_payload(obj, full_replay=full_replay)
    res["file_sha256"] = hashlib.sha256(raw).hexdigest()
    return res


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact Classical Pure-Q Witnesses CLI Verifier")
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--standalone", action="store_true", help="Compute all 6 pillars from scratch and emit canonical JSON")
    mode.add_argument("--write", nargs="?", const=str(DEFAULT_CERT_PATH), metavar="OUT_PATH", help="Write canonical certificate JSON")
    mode.add_argument("--check", metavar="CERT_PATH", help="Verify canonical certificate JSON")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON summary")
    parser.add_argument("--no-replay", action="store_true", help="Verify schema/hashes only (valid only with --check)")

    try:
        if argv is not None:
            require_ok(type(argv) in (list, tuple), "INVALID_CLI_ARGS", "argv must be list or tuple")
            raw_argv: list[str] | None = [require_exact_str(x, "argv", min_len=0) for x in argv]
        else:
            raw_argv = None
        args = parser.parse_args(raw_argv)
        require_ok(
            not (args.no_replay and (args.standalone or args.write is not None)),
            "INVALID_CLI_ARGS",
            "--no-replay is valid only with --check",
        )

        if args.standalone:
            cert = build_certificate()
            sys.stdout.write(canonical_json_bytes(cert).decode("ascii") + "\n")
            return 0

        if args.write is not None:
            out_path = require_safe_path(Path(args.write), "write_path")
            cert = build_certificate()
            raw = canonical_json_bytes(cert) + b"\n"
            safe_write_bytes(out_path, raw, "write_path")
            summary = {
                "written": True,
                "file_sha256": hashlib.sha256(raw).hexdigest(),
                "payload_sha256": cert["payload_sha256"],
                "certificate_sha256": cert["certificate_sha256"],
            }
            print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
            return 0

        target = args.check if args.check is not None else str(DEFAULT_CERT_PATH)
        res = verify_certificate_file(Path(target), full_replay=not args.no_replay)
        print(json.dumps(res, sort_keys=True, separators=(",", ":")))
        return 0
    except ClassicalWitnessError as exc:
        print(json.dumps({"valid": False, "error_code": exc.code, "error": exc.message}, sort_keys=True), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
