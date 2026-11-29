#!/usr/bin/env python3
"""
Assertion-free R5 adversarial tamper-kill & Zone-B hardening suite for
studies/classical-laurent-biruni-kashi-lean4/.
"""
from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import copy
from fractions import Fraction
import hashlib
import io
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import verify_heritage_lean4 as vh  # noqa: E402


def _rehash_cert(cert: dict[str, object]) -> dict[str, object]:
    out = copy.deepcopy(cert)
    psha = vh.sha256_bytes(vh.canonical_json_bytes(out["payload"]))
    out["payload_sha256"] = psha
    out["certificate_sha256"] = vh.sha256_bytes(
        vh.canonical_json_bytes(
            {
                "schema_version": out["schema_version"],
                "study_id": out["study_id"],
                "payload_sha256": psha,
            }
        )
    )
    return out


def _copy_study_files(dst: Path) -> None:
    for fname in (
        "ClassicalAlgebraAndOpticsHeritage.lean",
        "VerifyAxioms.lean",
        "axiom_audit.log",
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "biruni_corpus_manifest.json",
        "verify_heritage_lean4.py",
        "test_heritage_lean4_r5.py",
    ):
        src = _HERE.joinpath(fname)
        if src.is_file():
            vh.safe_write_bytes(dst.joinpath(fname), vh.safe_read_bytes(src, fname), fname)


class TestAstAndZoneBHardening(unittest.TestCase):
    """AST hygiene (zero assert/float/Div/Pow/AnnAssign) & Zone-B parser/FS guards."""

    def test_01_ast_hygiene_across_study_python_files(self) -> None:
        for py_path in sorted(_HERE.glob("*.py")):
            stats = vh.audit_python_source_text(vh.read_utf8_no_crlf(py_path, py_path.name), py_path.name)
            self.assertEqual(stats["assert_nodes"], 0)
            self.assertEqual(stats["div_nodes"], 0)
            self.assertEqual(stats["pow_nodes"], 0)
            self.assertEqual(stats["float_nodes"], 0)
            self.assertEqual(stats["complex_nodes"], 0)
            self.assertEqual(stats["ann_assign_nodes"], 0)
            self.assertEqual(stats["named_expr_nodes"], 0)

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            for bad_src, code in (
                ("assert True\n", "AST_ASSERT_FOUND"),
                ("x = 1" + vh._SLASH + "2\n", "AST_DIV_FOUND"),
                ("x = 2 ** 3\n", "AST_POW_FOUND"),
                ("x = 1.5\n", "AST_FLOAT_FOUND"),
                ("x: int = 1\n", "AST_ANNASSIGN_FOUND"),
                ("if (x := 1):\n  pass\n", "AST_NAMEDEXPR_FOUND"),
                ("import math\n", "AST_BANNED_IMPORT"),
                ("x = float(1)\n", "AST_BANNED_CALL"),
                ('p = "' + vh._SLASH + 'ho' + 'me' + vh._SLASH + 'u"\n', "HOST_PATH_LEAK"),
                ('p = "' + vh._SLASH + 'Us" + "ers' + vh._SLASH + 'u"\n', "HOST_PATH_LEAK"),
                ("x = (1).__truediv__(2)\n", "AST_BANNED_ATTR"),
            ):
                with self.assertRaises(vh.HeritageError) as ctx:
                    vh.audit_python_source_text(bad_src, "bad.py")
                self.assertEqual(ctx.exception.code, code)

            _copy_study_files(td_p)
            vh.audit_study_hygiene(td_p)
            td_p.joinpath(".lake").mkdir()
            with self.assertRaises(vh.HeritageError) as ctx_lake:
                vh.audit_study_hygiene(td_p)
            self.assertEqual(ctx_lake.exception.code, "FORBIDDEN_DOT_LAKE")
            shutil.rmtree(td_p.joinpath(".lake"))

            td_p.joinpath("__pycache__").mkdir()
            with self.assertRaises(vh.HeritageError) as ctx_pc:
                vh.audit_study_hygiene(td_p)
            self.assertEqual(ctx_pc.exception.code, "FORBIDDEN_PYCACHE")
            shutil.rmtree(td_p.joinpath("__pycache__"))

            td_p.joinpath("bad.pyc").write_bytes(b"")
            with self.assertRaises(vh.HeritageError) as ctx_pyc:
                vh.audit_study_hygiene(td_p)
            self.assertEqual(ctx_pyc.exception.code, "FORBIDDEN_ARTIFACT")

    def test_02_zone_b_json_and_fs_rejections(self) -> None:
        for bad_json, code in (
            ('{"a":1,"a":2}', "JSON_DUPLICATE_KEY"),
            ('{"a":1.5}', "JSON_FLOAT_FORBIDDEN"),
            ('{"a":NaN}', "JSON_CONSTANT_FORBIDDEN"),
            ("", "EMPTY_JSON"),
        ):
            with self.assertRaises(vh.HeritageError) as ctx:
                vh.parse_strict_json(bad_json)
            self.assertEqual(ctx.exception.code, code)

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            crlf_p = td_p.joinpath("crlf.json")
            crlf_p.write_bytes(b'{"a":1}\r\n')
            with self.assertRaises(vh.HeritageError) as ctx_cr:
                vh.verify_certificate_file(crlf_p, study_dir=_HERE, live_lean=False)
            self.assertEqual(ctx_cr.exception.code, "CRLF_LINE_ENDING")

            real_p = td_p.joinpath("real.json")
            real_p.write_bytes(b'{"a":1}\n')
            sym_p = td_p.joinpath("sym.json")
            os.symlink(real_p, sym_p)
            with self.assertRaises(vh.HeritageError) as ctx_sym:
                vh.verify_certificate_file(sym_p, study_dir=_HERE, live_lean=False)
            self.assertEqual(ctx_sym.exception.code, "SYMLINK_FORBIDDEN")


class TestCertificateManifestAndLeanTamperKills(unittest.TestCase):
    """Real R5 tamper kills across certificate, dynamic manifest, Lean & math oracles."""

    def test_03_committed_certificate_and_tamper_kills(self) -> None:
        res = vh.verify_certificate_file(vh.DEFAULT_CERT_PATH, study_dir=_HERE, live_lean=False)
        self.assertTrue(res["valid"])
        self.assertEqual(res["theorems_verified"], 18)
        self.assertEqual(res["r5_killed"], 16)

        cert = vh.parse_strict_json(vh.read_utf8_no_crlf(vh.DEFAULT_CERT_PATH, "cert"))

        bad_val = copy.deepcopy(cert)
        bad_val["payload"]["section_1_karaji_samawal_haytham"]["ibn_al_haytham_denom"] = 15
        bad_val = _rehash_cert(bad_val)
        with self.assertRaises(vh.HeritageError) as ctx:
            vh.validate_certificate_payload(bad_val, study_dir=_HERE, live_lean=False)
        self.assertEqual(ctx.exception.code, "REPLAY_MISMATCH")

        bad_psha = copy.deepcopy(cert)
        bad_psha["payload_sha256"] = "0" * 64
        with self.assertRaises(vh.HeritageError) as ctx2:
            vh.validate_certificate_payload(bad_psha, study_dir=_HERE, live_lean=False)
        self.assertEqual(ctx2.exception.code, "PAYLOAD_SHA_MISMATCH")

        bad_csha = copy.deepcopy(cert)
        bad_csha["certificate_sha256"] = "0" * 64
        with self.assertRaises(vh.HeritageError) as ctx3:
            vh.validate_certificate_payload(bad_csha, study_dir=_HERE, live_lean=False)
        self.assertEqual(ctx3.exception.code, "CERT_SHA_MISMATCH")

        with tempfile.TemporaryDirectory() as td:
            non_canon = Path(td).joinpath("non_canon.json")
            non_canon.write_bytes(b'{"a": 1}\n')
            with self.assertRaises(vh.HeritageError) as ctx4:
                vh.verify_certificate_file(non_canon, study_dir=_HERE, live_lean=False)
            self.assertEqual(ctx4.exception.code, "NON_CANONICAL_CERT_BYTES")

    def test_04_dynamic_biruni_manifest_and_anchor_tamper_kills(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo_td = Path(td)
            anchor_dir = repo_td.joinpath("raw-arabic-scientific-mesh")
            study_td = repo_td.joinpath("studies", "classical-laurent-biruni-kashi-lean4")
            anchor_dir.mkdir(parents=True)
            study_td.mkdir(parents=True)
            _copy_study_files(study_td)

            real_anchor = _HERE.parent.parent.joinpath("raw-arabic-scientific-mesh", "s92_raw_arabic_anchor.json")
            anchor_raw = vh.safe_read_bytes(real_anchor, "real_anchor")
            anchor_p = anchor_dir.joinpath("s92_raw_arabic_anchor.json")
            vh.safe_write_bytes(anchor_p, anchor_raw, "tmp_anchor")

            info = vh.verify_biruni_corpus_manifest(study_td, require_repo_anchor=True)
            self.assertTrue(info["anchor_verified_against_repo"])

            man_p = study_td.joinpath("biruni_corpus_manifest.json")
            orig_man = vh.parse_strict_json(vh.read_utf8_no_crlf(man_p, "orig_man"))

            for key, bad_val, expected_code in (
                ("schema", "bad.schema", "MANIFEST_SCHEMA_MISMATCH"),
                ("token_count", orig_man["token_count"] + 1, "MANIFEST_ANCHOR_MISMATCH"),
                ("sha256", "a" * 64, "MANIFEST_ANCHOR_MISMATCH"),
                ("anchor_file_sha256", "b" * 64, "ANCHOR_FILE_SHA_MISMATCH"),
                ("anchor_internal_sha256", "c" * 64, "ANCHOR_INTERNAL_SHA_MISMATCH"),
                ("anchor_rel_path", ".._.._.._etc_passwd".replace("_", vh._SLASH), "PATH_ESCAPE"),
            ):
                mut = copy.deepcopy(orig_man)
                mut[key] = bad_val
                vh.safe_write_bytes(man_p, vh.canonical_json_bytes(mut) + b"\n", "mut_man")
                with self.assertRaises(vh.HeritageError) as ctx:
                    vh.verify_biruni_corpus_manifest(study_td, require_repo_anchor=True)
                self.assertEqual(ctx.exception.code, expected_code)

            vh.safe_write_bytes(man_p, vh.canonical_json_bytes(orig_man) + b"\n", "restore_man")

            # Tampering biruniTokens in Lean disagrees dynamically with manifest token_count
            lean_p = study_td.joinpath("ClassicalAlgebraAndOpticsHeritage.lean")
            orig_lean = vh.read_utf8_no_crlf(lean_p, "lean")
            vh.safe_write_bytes(
                lean_p,
                orig_lean.replace("def biruniTokens : Nat := 15907", "def biruniTokens : Nat := 15908", 1).encode("utf-8"),
                "bad_lean_tokens",
            )
            with self.assertRaises(vh.HeritageError) as ctx_tok:
                vh.audit_lean_sources(study_td, expected_biruni_tokens=orig_man["token_count"])
            self.assertEqual(ctx_tok.exception.code, "LEAN_CROSS_BIND_MISMATCH")

    def test_05_lean_static_and_mock_live_tamper_kills(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            _copy_study_files(td_p)
            man = vh.verify_biruni_corpus_manifest(td_p, require_repo_anchor=False)
            toks = man["biruni_token_count"]
            vh.audit_lean_sources(td_p, expected_biruni_tokens=toks)

            # Toolchain tamper
            tc_p = td_p.joinpath("lean-toolchain")
            orig_tc = vh.safe_read_bytes(tc_p, "tc")
            vh.safe_write_bytes(tc_p, b"leanprover/lean4:v4.0.0\n", "bad_tc")
            with self.assertRaises(vh.HeritageError) as ctx:
                vh.audit_lean_sources(td_p, expected_biruni_tokens=toks)
            self.assertEqual(ctx.exception.code, "LEAN_TOOLCHAIN_MISMATCH")
            vh.safe_write_bytes(tc_p, orig_tc, "restore_tc")

            # lakefile.toml require + forbidden option
            lf_p = td_p.joinpath("lakefile.toml")
            orig_lf = vh.safe_read_bytes(lf_p, "lf")
            for bad_lf, code in (
                ('name = "ClassicalAlgebraAndOpticsHeritage"\ndefaultTargets = ["ClassicalAlgebraAndOpticsHeritage"]\n[[require]]\nname = "mathlib"\n[[lean_lib]]\nname = "ClassicalAlgebraAndOpticsHeritage"\n', "LEAN_LAKEFILE_UNSAFE"),
                ('name = "ClassicalAlgebraAndOpticsHeritage"\ndefaultTargets = ["ClassicalAlgebraAndOpticsHeritage"]\nmoreLeanArgs = ["-O0"]\n[[lean_lib]]\nname = "ClassicalAlgebraAndOpticsHeritage"\n', "LEAN_LAKEFILE_OPT"),
            ):
                vh.safe_write_bytes(lf_p, bad_lf.encode("utf-8"), "bad_lf")
                with self.assertRaises(vh.HeritageError) as ctx_lf:
                    vh.audit_lean_sources(td_p, expected_biruni_tokens=toks)
                self.assertEqual(ctx_lf.exception.code, code)
            vh.safe_write_bytes(lf_p, orig_lf, "restore_lf")

            # lake-manifest.json packages non-empty
            lm_p = td_p.joinpath("lake-manifest.json")
            orig_lm = vh.safe_read_bytes(lm_p, "lm")
            vh.safe_write_bytes(lm_p, b'{"name":"ClassicalAlgebraAndOpticsHeritage","packages":["mathlib"]}\n', "bad_lm")
            with self.assertRaises(vh.HeritageError) as ctx_lm:
                vh.audit_lean_sources(td_p, expected_biruni_tokens=toks)
            self.assertEqual(ctx_lm.exception.code, "LEAN_PKGS_NONEMPTY")
            vh.safe_write_bytes(lm_p, orig_lm, "restore_lm")

            # Lean source tamper: import, sorry, native_decide, protected extra, hiding public thm, char bypass
            lean_p = td_p.joinpath("ClassicalAlgebraAndOpticsHeritage.lean")
            orig_lean = vh.read_utf8_no_crlf(lean_p, "lean")
            for bad_lean, code in (
                ("import Mathlib\n" + orig_lean, "LEAN_IMPORT_FORBIDDEN"),
                (orig_lean + "\ntheorem fake : True := by sorry\n", "LEAN_BANNED_TOKEN"),
                (orig_lean + "\ntheorem fake : True := by native_decide\n", "LEAN_BANNED_TOKEN"),
                (orig_lean + "\nprotected theorem extra_pub : True := trivial\n", "LEAN_PUBLIC_THEOREMS"),
                (orig_lean.replace("theorem samawal_pyramidal_sum_and_triangular_backsub_unique", "private theorem samawal_pyramidal_sum_and_triangular_backsub_unique", 1), "LEAN_PUBLIC_THEOREMS"),
                (orig_lean + '\ndef q := \'"\' ++ sorry\n', "LEAN_BANNED_TOKEN"),
            ):
                vh.safe_write_bytes(lean_p, bad_lean.encode("utf-8"), "bad_lean")
                with self.assertRaises(vh.HeritageError) as ctx_ln:
                    vh.audit_lean_sources(td_p, expected_biruni_tokens=toks)
                self.assertEqual(ctx_ln.exception.code, code)
            vh.safe_write_bytes(lean_p, orig_lean.encode("utf-8"), "restore_lean")

            # Live Lean runner mocks
            audit_text = vh.read_utf8_no_crlf(td_p.joinpath("axiom_audit.log"), "audit_log")

            def mk_runner(fail_step: int, ax_out: str | None = None):
                calls = {"n": 0}

                def _run(cmd, cwd=None, env=None, capture_output=True, text=True, check=False):
                    calls["n"] = calls["n"] + 1
                    idx = calls["n"]
                    if idx == 1:
                        return subprocess.CompletedProcess(cmd, 0, "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 0)\n", "")
                    if idx == fail_step:
                        return subprocess.CompletedProcess(cmd, 1, "", "mock failure")
                    if cmd[:3] == ["lake", "env", "lean"]:
                        return subprocess.CompletedProcess(cmd, 0, audit_text if ax_out is None else ax_out, "")
                    return subprocess.CompletedProcess(cmd, 0, "", "")

                return _run

            live_ok = vh.run_live_lean_verification(td_p, cmd_runner=mk_runner(0))
            self.assertEqual(live_ok["verified_theorems"], 18)
            for fail_idx, code in (
                (2, "LIVE_LAKE_BUILD_FAIL"),
                (3, "LIVE_LEANCHECKER_FAIL"),
                (4, "LIVE_VERIFY_AXIOMS_FAIL"),
            ):
                with self.assertRaises(vh.HeritageError) as ctx_lv:
                    vh.run_live_lean_verification(td_p, cmd_runner=mk_runner(fail_idx))
                self.assertEqual(ctx_lv.exception.code, code)

            with self.assertRaises(vh.HeritageError) as ctx_drift:
                vh.run_live_lean_verification(td_p, cmd_runner=mk_runner(0, ax_out="drifted\n"))
            self.assertEqual(ctx_drift.exception.code, "LIVE_AXIOM_LOG_DRIFT")

    def test_06_three_mode_isolated_parity_and_cli_error(self) -> None:
        script = str(_HERE.joinpath("verify_heritage_lean4.py"))
        digests = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, script, "--static-lean", "--standalone"],
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", errors="replace"))
            digests.append(hashlib.sha256(proc.stdout).hexdigest())
        self.assertEqual(len(set(digests)), 1)

        out_buf = io.StringIO()
        err_buf = io.StringIO()
        with redirect_stdout(out_buf), redirect_stderr(err_buf):
            rc = vh.main(["--check", str(_HERE.joinpath("nonexistent_cert.json")), "--static-lean"])
        self.assertEqual(rc, 1)
        self.assertIn("OPEN_FAILED", err_buf.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=2)
