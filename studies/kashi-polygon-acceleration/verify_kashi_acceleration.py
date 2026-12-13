#!/usr/bin/env python3
"""
CLI verifier for studies/kashi-polygon-acceleration/ (Foundation-0/bayt-al-hikma).

  --standalone        recompute everything and print the canonical certificate
  --write [PATH]      recompute and write the canonical certificate
  --check PATH        read a certificate, refuse anything non-canonical, recompute and compare
  (no flag)           --check on the committed certificate

Zero IEEE-754 floats, zero bare asserts, strict LF-only canonical JSON.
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

from kashi_acceleration_oracle import (  # noqa: E402
    KashiAccelerationError,
    build_certificate,
    canonical_json_bytes,
    require_exact_str,
    require_ok,
    validate_certificate_payload,
)

DEFAULT_CERT_PATH = _HERE / "kashi_acceleration_certificate.json"
MAX_JSON_BYTES = 512 * 1024
_READ_CHUNK = 65536


def _reject_const(val: str) -> Any:
    raise KashiAccelerationError("JSON_CONSTANT_FORBIDDEN", f"non-standard constant {val!r}")


def _reject_float(val: str) -> Any:
    raise KashiAccelerationError("JSON_FLOAT_FORBIDDEN", f"float literal forbidden: {val!r}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise KashiAccelerationError("JSON_DUPLICATE_KEY", f"duplicate key {k!r}")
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
    except KashiAccelerationError:
        raise
    except Exception as exc:
        raise KashiAccelerationError("JSON_SYNTAX_ERROR", str(exc)) from exc
    return obj


def safe_read_bytes(path: Path, label: str) -> bytes:
    """Read a regular, non-symlink, size-capped file."""
    target = os.path.abspath(os.fspath(path))
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(target, flags)
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.EMLINK):
            raise KashiAccelerationError("SYMLINK_FORBIDDEN", f"{label}: symlink refused") from exc
        raise KashiAccelerationError("OPEN_FAILED", f"{label}: {exc.strerror}") from exc
    try:
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"{label}: must be a regular file")
        require_ok(st.st_size <= MAX_JSON_BYTES, "FILE_TOO_LARGE", f"{label}: file exceeds size cap")
        chunks: list[bytes] = []
        remaining = st.st_size
        while remaining > 0:
            chunk = os.read(fd, min(_READ_CHUNK, remaining))
            if not chunk:
                break
            remaining -= len(chunk)
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def safe_write_bytes(path: Path, data: bytes, label: str) -> None:
    target = os.path.abspath(os.fspath(path))
    require_ok(os.path.isdir(os.path.dirname(target)), "PARENT_MISSING", f"{label}: parent directory missing")
    flags = os.O_WRONLY | os.O_CREAT | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(target, flags, 0o644)
    except OSError as exc:
        raise KashiAccelerationError("OPEN_FAILED", f"{label}: {exc.strerror}") from exc
    with os.fdopen(fd, "wb") as handle:
        require_ok(stat.S_ISREG(os.fstat(handle.fileno()).st_mode), "NON_REGULAR_FILE", f"{label}: target not a regular file")
        handle.truncate(0)
        handle.write(data)


def verify_certificate_file(cert_path: Path, *, full_replay: bool = True) -> dict[str, Any]:
    raw = safe_read_bytes(cert_path, "certificate_file")
    require_ok(b"\r" not in raw, "CR_FORBIDDEN", "CRLF/CR line endings forbidden")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise KashiAccelerationError("INVALID_UTF8", "certificate is not valid UTF-8") from exc
    obj = parse_strict_exact_json(text)
    require_ok(raw == canonical_json_bytes(obj) + b"\n", "NON_CANONICAL_CERT_BYTES", "certificate bytes must be canonical JSON + LF")
    res = validate_certificate_payload(obj, full_replay=full_replay)
    res["file_sha256"] = hashlib.sha256(raw).hexdigest()
    return res


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="al-Kashi polygon sequence under the Liu Hui and Seki rules: exact verifier")
    mode = parser.add_mutually_exclusive_group(required=False)
    mode.add_argument("--standalone", action="store_true", help="Recompute everything and emit canonical JSON")
    mode.add_argument("--write", nargs="?", const=str(DEFAULT_CERT_PATH), metavar="OUT_PATH", help="Write the canonical certificate")
    mode.add_argument("--check", metavar="CERT_PATH", help="Verify a canonical certificate")
    parser.add_argument("--no-replay", action="store_true", help="Check schema and digests only (valid only with --check)")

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
            sys.stdout.write(canonical_json_bytes(build_certificate()).decode("ascii") + "\n")
            return 0

        if args.write is not None:
            cert = build_certificate()
            raw = canonical_json_bytes(cert) + b"\n"
            safe_write_bytes(Path(args.write), raw, "write_path")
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
    except KashiAccelerationError as exc:
        print(json.dumps({"valid": False, "error_code": exc.code, "error": exc.message}, sort_keys=True), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
