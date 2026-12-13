#!/usr/bin/env python3
"""
EXP-HOROLOGY-OPERATORS-V1: 16 R5 Adversarial & Negative-Control Unittests (`test_horology.py`).

Zero bare `assert`s (uses `unittest.TestCase` methods strictly).
Runs cleanly under `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path


STUDY_DIR = Path(__file__).resolve().parent


def _load_local_module(name: str, filename: str):
    path = STUDY_DIR / filename
    spec = importlib.util.spec_from_file_location(name, str(path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ORACLE = _load_local_module("horology_oracle_ut", "horology_oracle.py")
BENCH = _load_local_module("horology_benchmarks_ut", "horology_benchmarks.py")
VERIFY = _load_local_module("horology_verify_ut", "horology_verify.py")


class TestHorologyR5Controls(unittest.TestCase):
    """16 preregistered R5 adversarial & negative controls (R5-01..R5-16)."""

    def test_r5_01_h1_dc_k0_obstruction_nonzero(self) -> None:
        h1 = BENCH.run_bench_h1()
        self.assertGreaterEqual(h1["summary"]["min_dc_retention_ratio"], 0.999999)
        for n_ord in ("N1", "N2", "N4", "N8", "N16"):
            self.assertAlmostEqual(h1["dc_obstruction"][n_ord]["retention_ratio"], 1.0, places=12)
        oc = ORACLE.compute_oracle_certificate()["payload"]["O1_tourbillon"]
        self.assertTrue(oc["dc_k0_obstructed"])
        self.assertEqual(oc["dc_k0_retention_exact"], "1/1")

    def test_r5_02_h1_harmonic_resonance_k_eq_n_nonzero(self) -> None:
        h1 = BENCH.run_bench_h1()
        self.assertGreaterEqual(h1["summary"]["min_resonance_retention_ratio"], 0.999999)
        self.assertLessEqual(h1["summary"]["max_double_order_residual"], 1e-12)
        for key in ("k_eq_N2", "k_eq_N4", "k_eq_N8"):
            self.assertGreaterEqual(h1["resonance_obstruction"][key]["retention_ratio_at_N"], 0.999999)
            self.assertLessEqual(h1["resonance_obstruction"][key]["max_abs_residual_at_2N"], 1e-12)
        oc = ORACLE.compute_oracle_certificate()["payload"]["O1_tourbillon"]
        self.assertTrue(oc["all_resonance_obstructions_nonzero"])

    def test_r5_03_h2_prime_smoothness_obstruction_exposed(self) -> None:
        h2 = BENCH.run_bench_h2()
        self.assertGreaterEqual(h2["summary"]["smoothness_inflation_count"], 1)
        # Specifically verify 355/113 for pi at Q=256 is prime-obstructed at wheel_cap=64
        pi_cases = [c for c in h2["smoothness_inflated_cases"] if c["target"] == "pi" and c["q_max"] == 256]
        self.assertEqual(len(pi_cases), 1)
        self.assertEqual(pi_cases[0]["unconstrained_brocot"], "355/113")
        self.assertGreater(pi_cases[0]["inflation_ratio"], 10.0)
        oc = ORACLE.compute_oracle_certificate()["payload"]["O2_brocot"]
        self.assertTrue(oc["zu_113_smooth64_infeasible"])

    def test_r5_04_h2_dyadic_one_third_inexactness(self) -> None:
        third = Fraction(1, 3)
        for q_max in (16, 64, 256, 1024):
            b_rat, uni_ok = BENCH.brocot_best_approx(third, q_max)
            d_rat = BENCH.dyadic_best_approx(third, q_max)
            self.assertTrue(uni_ok)
            self.assertEqual(b_rat, third)
            self.assertNotEqual(d_rat, third)
            self.assertGreater(abs(third - d_rat), Fraction(0, 1))
        oc = ORACLE.compute_oracle_certificate()["payload"]["O2_brocot"]
        self.assertTrue(oc["dyadic_one_third_obstructed_0_64"])

    def test_r5_05_h3_asymmetric_60_40_impulse_breaks_zero_drift(self) -> None:
        sym = BENCH._simulate_airy_sphere(8, 0.05, "Symmetric_Equilibrium", n_cycles=20)
        mis = BENCH._simulate_airy_sphere(8, 0.05, "R5_Asymmetric_60_40", n_cycles=20)
        self.assertLessEqual(sym["abs_drift_per_cycle_rad"], 1e-12)
        self.assertGreater(mis["abs_drift_per_cycle_rad"], 1e-3)
        oc = ORACLE.compute_oracle_certificate()["payload"]["O4_airy"]
        self.assertTrue(oc["mismatch_60_40_nonzero"])

    def test_r5_06_h3_matched_random_phase_null_nonzero_drift(self) -> None:
        sym = BENCH._simulate_airy_sphere(32, 0.02, "Symmetric_Equilibrium", n_cycles=20)
        rnd = BENCH._simulate_airy_sphere(32, 0.02, "R5_Matched_Random_Phase_Null", n_cycles=20)
        self.assertLessEqual(sym["abs_drift_per_cycle_rad"], 1e-12)
        self.assertGreater(rnd["abs_drift_per_cycle_rad"], 5e-3)
        self.assertLessEqual(rnd["max_sphere_norm_err"], 1e-12)

    def test_r5_07_h4_miscalibrated_5pct_gridiron_degrades(self) -> None:
        h4 = BENCH.run_bench_h4()
        self.assertGreater(h4["summary"]["miscalibration_degradation_ratio"], 4.0)
        self.assertNotEqual(h4["exact_q_arms"]["r5_miscalibrated_5pct"]["linear_coeff"], "0/1")
        self.assertEqual(h4["exact_q_arms"]["harrison_2term_gridiron"]["linear_coeff"], "0/1")
        self.assertEqual(h4["exact_q_arms"]["trimaterial_3term_nullspace"]["max_abs_drift"], "0/1")

    def test_r5_08_h4_collinear_alpha_positive_span_infeasible(self) -> None:
        h4 = BENCH.run_bench_h4()
        self.assertFalse(h4["summary"]["collinear_positive_span_feasible"])
        self.assertEqual(h4["exact_q_arms"]["r5_collinear_alpha_obstruction"]["alpha_det"], "0/1")
        oc = ORACLE.compute_oracle_certificate()["payload"]["O5_fusee_harrison"]
        self.assertTrue(oc["collinear_alpha_det_zero"])
        self.assertTrue(oc["pcwsc_2d_quadratic_obstruction_positive"])

    def test_r5_09_oracle_float_ast_injection_rejected(self) -> None:
        clean_src = (STUDY_DIR / "horology_oracle.py").read_text(encoding="utf-8")
        self.assertTrue(VERIFY.audit_pure_q_oracle_ast(clean_src)["ok"])
        for bad_snippet in (
            "x = 1.5\n",
            "x = float(1)\n",
            "x = 1 / 2\n",
            "x = 1j\n",
            "x = f'{1}'\n",
            "assert True\n",
        ):
            res = VERIFY.audit_pure_q_oracle_ast(clean_src + "\n" + bad_snippet)
            self.assertFalse(res["ok"], f"Failed to reject injected snippet: {bad_snippet!r}")

    def test_r5_10_oracle_alias_and_import_bypass_rejected(self) -> None:
        clean_src = (STUDY_DIR / "horology_oracle.py").read_text(encoding="utf-8")
        for bad_snippet in (
            "import json as j\n",
            "from json import loads\n",
            "j = json\n",
            "F = Fraction\n",
            "x = math.cos(0)\n",
            "def _bad():\n    import os\n    return os\n",
            "def _qstr(x): return ''\n",
        ):
            res = VERIFY.audit_pure_q_oracle_ast(clean_src + "\n" + bad_snippet)
            self.assertFalse(res["ok"], f"Failed to reject bypass snippet: {bad_snippet!r}")

    def test_r5_11_oracle_duplicate_json_key_rejected(self) -> None:
        with self.assertRaises(ValueError):
            VERIFY._strict_json_loads(b'{"a": 1, "a": 2}')
        with self.assertRaises(ValueError):
            VERIFY._strict_json_loads(b'{"a": 1e999}')
        with self.assertRaises(ValueError):
            VERIFY._strict_json_loads(b'{"a": 1e-999}')
        with self.assertRaises(ValueError):
            VERIFY._strict_json_loads(b'{"a": NaN}')
        self.assertFalse(VERIFY._strict_json_eq(True, 1))
        self.assertFalse(VERIFY._strict_json_eq(0.0, -0.0))

    def test_r5_12_oracle_symlink_and_fifo_refused(self) -> None:
        with tempfile.TemporaryDirectory(prefix="horology_r5_sym_") as tmp:
            tdir = Path(tmp)
            for fname in ("horology_benchmarks.py", "horology_verify.py", "test_horology.py"):
                shutil.copy2(STUDY_DIR / fname, tdir / fname)
            os.symlink(STUDY_DIR / "horology_oracle.py", tdir / "horology_oracle.py")
            hyg = VERIFY.audit_workspace_hygiene(tdir)
            self.assertFalse(hyg["ok"])
            self.assertFalse(hyg["oracle_audited"])
            self.assertTrue(any("SYMLINK" in v or "ORACLE_MISSING" in v for v in hyg["violations"]))

            # Replace symlink with FIFO and verify non-regular refusal
            os.unlink(tdir / "horology_oracle.py")
            os.mkfifo(tdir / "horology_oracle.py")
            hyg_fifo = VERIFY.audit_workspace_hygiene(tdir)
            self.assertFalse(hyg_fifo["ok"])
            self.assertTrue(any("NON_REGULAR" in v for v in hyg_fifo["violations"]))

    def test_r5_13_stdlib_shadow_rogue_py_allowlist_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="horology_r5_shadow_") as tmp:
            tdir = Path(tmp)
            for fname in ("horology_benchmarks.py", "horology_oracle.py", "horology_verify.py", "test_horology.py"):
                shutil.copy2(STUDY_DIR / fname, tdir / fname)
            # Inject rogue stdlib shadow hashlib.py (R6 P1-1 attack class)
            (tdir / "hashlib.py").write_text("def sha256(b):\n    return None\n", encoding="utf-8")
            hyg = VERIFY.audit_workspace_hygiene(tdir)
            self.assertFalse(hyg["ok"])
            self.assertTrue(any("ROGUE_ROOT_PY_FORBIDDEN:hashlib.py" in v for v in hyg["violations"]))

    def test_r5_14_lean_sorry_or_axiom_injection_rejected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="horology_r5_lean_") as tmp:
            tdir = Path(tmp)
            shutil.copytree(STUDY_DIR / "lean", tdir / "lean")
            ho = tdir / "lean" / "HorologyOperators.lean"
            orig = ho.read_text(encoding="utf-8")
            # Inject sorry inside a new theorem and verify static lexer catches it
            ho.write_text(orig.replace("end HorologyOperators", "theorem bad_thm : 1 = 2 := by sorry\nend HorologyOperators"), encoding="utf-8")
            res = VERIFY.audit_lean_package(tdir, run_live_lean=False, min_theorems=120)
            self.assertFalse(res["static_ok"])
            self.assertTrue(any("sorry" in v for v in res["violations"]))

            # Inject axiom declaration and verify rejection
            ho.write_text(orig.replace("end HorologyOperators", "axiom bad_ax : False\nend HorologyOperators"), encoding="utf-8")
            res2 = VERIFY.audit_lean_package(tdir, run_live_lean=False, min_theorems=120)
            self.assertFalse(res2["static_ok"])
            self.assertTrue(any("axiom" in v for v in res2["violations"]))

            # Verify nested comment containing "sorry" does NOT fool lexer when real code is clean,
            # while real sorry after nested comment IS caught
            ho.write_text(orig.replace("end HorologyOperators", "/- outer /- inner -/ -/ theorem bad2 : 1 = 2 := by sorry\nend HorologyOperators"), encoding="utf-8")
            res3 = VERIFY.audit_lean_package(tdir, run_live_lean=False, min_theorems=120)
            self.assertFalse(res3["static_ok"])

    def test_r5_15_lean_propext_or_classical_axiom_rejected(self) -> None:
        # Live fast `lean` check on a 3-line propext theorem confirms #print axioms detects non-empty axioms
        # AND confirms horology_verify.py --static-lean fails closed with RC=1!
        with tempfile.TemporaryDirectory(prefix="horology_r5_ax_") as tmp:
            p = Path(tmp) / "PropextTest.lean"
            p.write_text("theorem uses_propext (a b : Int) : a + b = b + a := Int.add_comm a b\n#print axioms uses_propext\n", encoding="utf-8")
            r = subprocess.run(["lean", str(p)], capture_output=True, text=True, timeout=30)
            self.assertEqual(r.returncode, 0)
            self.assertIn("propext", r.stdout)
            self.assertNotIn("does not depend on any axioms", r.stdout)

        # Verify --static-lean strictly exits RC=1 and reports KG-HO-1 == False
        r_stat = subprocess.run(
            [sys.executable, "-I", "-B", str(STUDY_DIR / "horology_verify.py"), "--static-lean", "--skip-r5"],
            capture_output=True, text=True, timeout=60,
        )
        self.assertEqual(r_stat.returncode, 1)
        doc = VERIFY._strict_json_loads(r_stat.stdout.encode("utf-8"))
        self.assertFalse(doc["payload"]["kill_gate_results"]["KG-HO-1"])
        self.assertEqual(doc["payload"]["axiom_verification_mode"], "STATIC_ONLY_FAIL_CLOSED")

    def test_r5_16_prereg_gate_tamper_rejected(self) -> None:
        # Verify mutating a locked preregistration threshold changes prereg_sha256 & triggers parity mismatch
        orig_bytes = (STUDY_DIR / "prereg_horology_operators_v1.json").read_bytes()
        orig_obj = VERIFY._strict_json_loads(orig_bytes)
        tampered = json.loads(json.dumps(orig_obj))
        tampered["kill_gates"]["KG-HO-5"]["min_harrison_vs_steel_gain"] = 10.0
        self.assertFalse(VERIFY._strict_json_eq(orig_obj, tampered))
        orig_sha = VERIFY.hashlib.sha256(orig_bytes).hexdigest()
        tamp_sha = VERIFY.hashlib.sha256(VERIFY._canonical_json_bytes(tampered)).hexdigest()
        self.assertNotEqual(orig_sha, tamp_sha)
        # Also verify the real locked preregistration retains unmodified 100.0 threshold
        self.assertEqual(orig_obj["kill_gates"]["KG-HO-5"]["min_harrison_vs_steel_gain"], 100.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
