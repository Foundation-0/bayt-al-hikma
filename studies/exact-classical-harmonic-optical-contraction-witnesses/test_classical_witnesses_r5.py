#!/usr/bin/env python3
"""
Assertion-free R5 adversarial & zero-float test suite for
studies/exact-classical-harmonic-optical-contraction-witnesses/.
"""
from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import copy
from fractions import Fraction
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import classical_witnesses_oracle as oracle  # noqa: E402
import verify_classical_witnesses as cli  # noqa: E402


def _rehash_cert(cert: dict[str, object]) -> dict[str, object]:
    out = copy.deepcopy(cert)
    psha = oracle.sha256_canonical(out["payload"])
    out["payload_sha256"] = psha
    out["certificate_sha256"] = oracle.sha256_canonical({
        "schema_version": out["schema_version"],
        "study_id": out["study_id"],
        "payload_sha256": psha,
    })
    return out


class TestZeroFloatAndZeroAssertAST(unittest.TestCase):
    """Static AST check: zero IEEE-754 floats and zero bare asserts across all study Python files."""

    def test_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        for py_path in sorted(_HERE.glob("*.py")):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            for node in ast.walk(tree):
                self.assertFalse(isinstance(node, ast.Assert), f"bare assert in {py_path.name}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Constant):
                    self.assertFalse(isinstance(node.value, float), f"float literal in {py_path.name}:{node.lineno}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(node.func.id, "float", f"float() call in {py_path.name}:{node.lineno}")


class TestClassicalPureQPillarsAndR5Controls(unittest.TestCase):
    """Independent exact cross-checks and R5 must-fail negative controls across all 6 pillars."""

    def test_pillar1_al_farabi_exact_and_r5_controls(self) -> None:
        p1 = oracle.build_pillar_1_al_farabi()
        self.assertEqual(p1["intervals_q"]["zalzal_neutral_third"], "27/22")
        self.assertEqual(p1["intervals_q"]["pythagorean_comma"], "531441/524288")
        self.assertEqual(p1["classical_six_outside_12tet_count"], 6)
        self.assertTrue(p1["all_six_classical_intervals_non_12tet"])

        # Independent check of (3/2)^12 / 2^7 == 531441 / 524288
        self.assertEqual((Fraction(3, 2) ** 12) / 128, Fraction(531441, 524288))
        # R5 must-fail: classical intervals must fail 12-TET dyadic test
        for bad in (Fraction(3, 2), Fraction(4, 3), Fraction(9, 8), Fraction(27, 22), Fraction(256, 243), Fraction(531441, 524288)):
            self.assertFalse(oracle.is_power_of_two_ratio_q(bad))
        self.assertTrue(oracle.is_power_of_two_ratio_q(Fraction(4, 1)))
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
            oracle.is_power_of_two_ratio_q(Fraction(0, 1))
        self.assertEqual(ctx.exception.code, "RATIO_NONPOS")

    def test_pillar2_ibn_al_haytham_optics_grin_iso_and_quartic(self) -> None:
        p2 = oracle.build_pillar_2_ibn_al_haytham()
        self.assertEqual(p2["optics_vs_grin"]["homogeneous_spherical_aberration_delta_q"], "3/8")
        self.assertEqual(p2["optics_vs_grin"]["grin_symplectic"]["det_q"], "1")
        self.assertEqual(p2["optics_vs_grin"]["grin_symplectic"]["quadratic_invariant_max_drift_q"], "0")
        self.assertEqual(p2["isoperimetric_ratios_q"]["hex_over_square_area_p2_sq"], "4/3")
        self.assertEqual(p2["isoperimetric_ratios_q"]["hex_over_triangle_area_p2_sq"], "9/4")
        self.assertEqual(p2["alhazen_quartic_obstructions"]["asymmetric_20_03_rational_roots"], 0)
        self.assertEqual(p2["alhazen_quartic_obstructions"]["classic_3_7_m18_m1_1_rational_roots"], 0)
        self.assertEqual(p2["discrete_sphere_packing_foundations"]["c16_weight4"], 140)
        self.assertEqual(p2["discrete_sphere_packing_foundations"]["had16_3_minimax_t6_q"], "-3/7")

        # R5 must-fail: non-symplectic GRIN matrix fails det=1
        bad_cos, bad_sin = Fraction(4, 5), Fraction(2, 5)
        self.assertNotEqual(bad_cos * bad_cos + bad_sin * bad_sin, Fraction(1, 1))
        # R5 must-fail: non-positive GRIN parameter rejected
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
            oracle.verify_grin_symplectic_q(Fraction(0, 1))
        self.assertEqual(ctx.exception.code, "GRIN_PARAM")

    def test_pillar3_al_biruni_radius_and_r5_2place_truncation(self) -> None:
        p3 = oracle.build_pillar_3_al_biruni(cos_34_places=3)
        self.assertEqual(p3["earth_radius_cubits_q"], "28167341479/2200")
        self.assertTrue(p3["within_1_cubit"])
        # R5 must-fail: 2-sexagesimal-place truncation fails within_1_cubit
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
            oracle.build_pillar_3_al_biruni(cos_34_places=2)
        self.assertEqual(ctx.exception.code, "BIRUNI_RADIUS_EXCEEDS_1_CUBIT")

    def test_pillar4_al_kashi_contraction_and_r5_non_contractive(self) -> None:
        p4 = oracle.build_pillar_4_al_kashi()
        self.assertEqual(p4["contraction_factor_L_q"], "1/625")
        self.assertEqual(p4["sin1_pinned_dec12"], "0.017452406437")
        self.assertEqual(len(p4["banach_iterations"]), 4)
        # R5 must-fail: overly large domain bound makes L >= 1
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
            oracle.run_kashi_banach_contraction(p_unit=Fraction(3, 4), domain_bound=Fraction(1, 2))
        self.assertEqual(ctx.exception.code, "KASHI_NOT_CONTRACTIVE")

    def test_pillar5_laurent_thabit_qin_nafis_and_r5_archimedean(self) -> None:
        p5 = oracle.build_pillar_5_karaji_samawal_thabit_nafis()
        self.assertEqual(p5["karaji_samawal_laurent_v0"]["v0_f_plus_g"], -2)
        self.assertEqual(p5["karaji_samawal_laurent_v0"]["v0_f_times_g"], -3)
        self.assertTrue(p5["karaji_samawal_laurent_v0"]["archimedean_x2_breaks_ultrametric"])
        self.assertEqual(p5["thabit_ibn_qurra"]["n3_composite_boundary"], [23, 11, 287])
        self.assertEqual(p5["thabit_ibn_qurra"]["n3_factorization"], "287 = 7 * 41")
        self.assertEqual(p5["ibn_al_nafis_pulmonary_schur"]["schur_det_q"], "97/5")
        # R5 must-fail: valuation of zero Laurent polynomial undefined
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
            oracle.laurent_val_0({0: Fraction(0, 1)})
        self.assertEqual(ctx.exception.code, "LAURENT_ZERO_VAL")

    def test_pillar6_honest_boundary_and_r5_tamper_controls(self) -> None:
        p6 = oracle.build_pillar_6_honest_boundary_sina_kindi()
        self.assertEqual(p6["sina_3x3_taste_grid_count"], 9)
        self.assertEqual(p6["kindi_2k_doubling_ratios"], ["1", "2", "4", "8", "16"])
        self.assertEqual(p6["padic_z8_gromov_delta_q"], "0")
        self.assertEqual(p6["c4_cycle_gromov_delta_q"], "1")
        self.assertFalse(p6["honest_boundary_certificate"]["isomorphic_to_modern_hyperbolic_olfaction"])

        # R5 must-fail: smuggling True isomorphism must be rejected
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
            oracle.certify_boundary_non_isomorphism({
                "disposition": "EXACT_SCOPE_OBSTRUCTION",
                "isomorphic_to_modern_hyperbolic_olfaction": True,
            })
        self.assertEqual(ctx.exception.code, "BOUNDARY_SMUGGLING_REJECTED")

        # R5 must-fail: metric triangle violation must be rejected
        bad_tri = [
            [Fraction(0), Fraction(1), Fraction(5), Fraction(1)],
            [Fraction(1), Fraction(0), Fraction(1), Fraction(1)],
            [Fraction(5), Fraction(1), Fraction(0), Fraction(1)],
            [Fraction(1), Fraction(1), Fraction(1), Fraction(0)],
        ]
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx2:
            oracle.exact_gromov_delta_rational(bad_tri)
        self.assertEqual(ctx2.exception.code, "METRIC_TRIANGLE_VIOLATION")


class TestZoneBHardeningAndThreeModeParity(unittest.TestCase):
    """Zone-B parser/IO rejections, tampered certificate kills, and 3x -I parity."""

    def test_committed_certificate_passes_full_replay(self) -> None:
        res = cli.verify_certificate_file(cli.DEFAULT_CERT_PATH, full_replay=True)
        self.assertTrue(res["valid"])
        self.assertTrue(res["full_replay"])
        self.assertEqual(res["pillars_verified"], 6)

    def test_tampered_certificate_rejected(self) -> None:
        cert = oracle.build_certificate()
        bad_val = copy.deepcopy(cert)
        bad_val["payload"]["pillar_3_al_biruni_geodesy"]["earth_radius_cubits_q"] = "1/1"
        bad_val = _rehash_cert(bad_val)
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
            oracle.validate_certificate_payload(bad_val, full_replay=True)
        self.assertEqual(ctx.exception.code, "REPLAY_MISMATCH")

        bad_sha = copy.deepcopy(cert)
        bad_sha["payload_sha256"] = "0" * 64
        with self.assertRaises(oracle.ClassicalWitnessError) as ctx2:
            oracle.validate_certificate_payload(bad_sha, full_replay=False)
        self.assertEqual(ctx2.exception.code, "PAYLOAD_SHA_MISMATCH")

    def test_zone_b_json_and_fs_rejections(self) -> None:
        for bad_json, code in (
            ('{"a":1,"a":2}', "JSON_DUPLICATE_KEY"),
            ('{"a":1.5}', "JSON_FLOAT_FORBIDDEN"),
            ('{"a":NaN}', "JSON_CONSTANT_FORBIDDEN"),
            ("", "EMPTY_JSON"),
        ):
            with self.assertRaises(oracle.ClassicalWitnessError) as ctx:
                cli.parse_strict_exact_json(bad_json)
            self.assertEqual(ctx.exception.code, code)

        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            crlf_p = td_p / "crlf.json"
            crlf_p.write_bytes(b'{"a":1}\r\n')
            with self.assertRaises(oracle.ClassicalWitnessError) as ctx_cr:
                cli.verify_certificate_file(crlf_p)
            self.assertEqual(ctx_cr.exception.code, "CR_FORBIDDEN")

            real_p = td_p / "real.json"
            real_p.write_bytes(b'{"a":1}\n')
            sym_p = td_p / "sym.json"
            os.symlink(real_p, sym_p)
            with self.assertRaises(oracle.ClassicalWitnessError) as ctx_sym:
                cli.verify_certificate_file(sym_p)
            self.assertEqual(ctx_sym.exception.code, "SYMLINK_FORBIDDEN")

    def test_three_isolated_modes_bit_identical(self) -> None:
        script = str(_HERE / "verify_classical_witnesses.py")
        digests: list[str] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, script, "--standalone"],
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", errors="replace"))
            digests.append(hashlib.sha256(proc.stdout).hexdigest())
        self.assertEqual(len(set(digests)), 1)

        out_buf, err_buf = io.StringIO(), io.StringIO()
        with redirect_stdout(out_buf), redirect_stderr(err_buf):
            rc = cli.main(["--standalone", "--no-replay"])
        self.assertEqual(rc, 1)
        self.assertIn("INVALID_CLI_ARGS", err_buf.getvalue())


if __name__ == "__main__":
    unittest.main(verbosity=2)
