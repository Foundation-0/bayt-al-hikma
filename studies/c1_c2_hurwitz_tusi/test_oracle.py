"""Unit, boundary, tamper, and R5 falsification test suite for oracle.py.

Standalone under `python3 -I -B test_oracle.py` (zero disk STAGE1_VERDICT.json
parity check inside --test-cmd), targeting 100.0% mutation kill rate.
"""

from __future__ import annotations

import copy
from fractions import Fraction
from pathlib import Path
import sys
import tempfile
import unittest

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import oracle  # noqa: E402


def _make_minimal_lean_dir(root: Path) -> Path:
    ld = root.joinpath("lean")
    sub = ld.joinpath("F0BaytC1Unify")
    sub.mkdir(parents=True, exist_ok=True)
    ld.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
    ld.joinpath("lake-manifest.json").write_text('{"version":"1.1.0","packages":[]}\n', encoding="utf-8")
    ld.joinpath("lakefile.toml").write_text('name = "f0"\ndefaultTargets = ["F0BaytC1Unify"]\n', encoding="utf-8")
    ld.joinpath("F0BaytC1Unify.lean").write_text("import F0BaytC1Unify.A\n", encoding="utf-8")
    sub.joinpath("A.lean").write_text("theorem t1 : True := trivial\n", encoding="utf-8")
    sub.joinpath("B.lean").write_text("theorem t2 : True := trivial\n", encoding="utf-8")
    sub.joinpath("C.lean").write_text("theorem t3 : True := trivial\n", encoding="utf-8")
    sub.joinpath("D.lean").write_text("theorem t4 : True := trivial\n", encoding="utf-8")
    ld.joinpath("VerifyAxioms.lean").write_text(
        "import F0BaytC1Unify\n"
        "#print axioms F0BaytC1Unify.t1\n"
        "#print axioms F0BaytC1Unify.t2\n"
        "#print axioms F0BaytC1Unify.t3\n"
        "#print axioms F0BaytC1Unify.t4\n",
        encoding="utf-8",
    )
    return ld


class TestExactGuardsAndJson(unittest.TestCase):
    def test_require_and_strict_int(self) -> None:
        oracle.require(True, "OK", "ok")
        with self.assertRaises(oracle.GuardError) as ctx:
            oracle.require(False, "TEST_FAIL", "failed")
        self.assertEqual(ctx.exception.code, "TEST_FAIL")

        self.assertEqual(oracle.require_strict_int(0, "INT", "x"), 0)
        self.assertEqual(oracle.require_strict_int(-42, "INT", "x"), -42)
        with self.assertRaises(oracle.GuardError) as ctx_bool:
            oracle.require_strict_int(True, "INT", "b")
        self.assertEqual(ctx_bool.exception.code, "INT")
        ok_big = (1 << 4096) - 1
        self.assertEqual(oracle.require_strict_int(ok_big, "INT", "big"), ok_big)
        with self.assertRaises(oracle.GuardError) as ctx_big:
            oracle.require_strict_int(1 << 4096, "INT", "too_big")
        self.assertEqual(ctx_big.exception.code, "INT_BIT_LIMIT")

    def test_require_fraction_boundaries(self) -> None:
        self.assertEqual(oracle.require_fraction(3, "FRAC", "a"), Fraction(3, 1))
        ok_max = (1 << 4096) - 1
        self.assertEqual(oracle.require_fraction(Fraction(ok_max, 1), "FRAC", "n"), Fraction(ok_max, 1))
        self.assertEqual(oracle.require_fraction(Fraction(1, ok_max), "FRAC", "d"), Fraction(1, ok_max))
        self.assertEqual(oracle.frac_str(Fraction(6, 4)), "3/2")
        with self.assertRaises(oracle.GuardError) as ctx_t:
            oracle.require_fraction(True, "FRAC", "b")
        self.assertEqual(ctx_t.exception.code, "FRAC")
        with self.assertRaises(oracle.GuardError) as ctx_num:
            oracle.require_fraction(Fraction(1 << 4096, 1), "FRAC", "n")
        self.assertEqual(ctx_num.exception.code, "INT_BIT_LIMIT")
        with self.assertRaises(oracle.GuardError) as ctx_den:
            oracle.require_fraction(Fraction(1, 1 << 4096), "FRAC", "d")
        self.assertEqual(ctx_den.exception.code, "INT_BIT_LIMIT")

    def test_strict_json_and_eq(self) -> None:
        parsed = oracle.load_strict_json_text('{"b": 2, "a": [1, true]}\n')
        self.assertTrue(oracle.strict_json_eq(parsed, {"a": [1, True], "b": 2}))
        self.assertFalse(oracle.strict_json_eq({"a": True}, {"a": 1}))
        self.assertFalse(oracle.strict_json_eq({"a": 1}, {"b": 1}))
        self.assertFalse(oracle.strict_json_eq([1, 2], [1]))
        self.assertEqual(len(oracle.sha256_bytes(oracle.canonical_json_bytes(parsed))), 64)

        for bad_in, code in [
            (123, "JSON_NOT_STR"),
            ('{"a": 1}\r\n', "CRLF_FORBIDDEN"),
            ('{"a": 1, "a": 2}', "JSON_DUP_KEY"),
            ('{"x": 1.5}', "JSON_FLOAT_FORBIDDEN"),
            ('{"x": NaN}', "JSON_FLOAT_FORBIDDEN"),
            ("{bad", "JSON_PARSE_ERROR"),
        ]:
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.load_strict_json_text(bad_in)  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, code)


class TestC1OperatorsAndTamperGuards(unittest.TestCase):
    def test_c1_record_and_summary_guards(self) -> None:
        rec = oracle.verify_c1_identity_pair((1, 2, -1, 3), (-2, 1, 4, -1))
        oracle.validate_c1_record(rec)
        for field, code in [
            ("fdisc", "C1_FRICKE_DIFF_MISMATCH"),
            ("cross_sq", "C1_LAGRANGE_MISMATCH"),
            ("ab_norm_sq", "C1_EULER_NORM_MISMATCH"),
        ]:
            bad = dict(rec)
            bad[field] = bad[field] + 1
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_c1_record(bad)
            self.assertEqual(ctx.exception.code, code)

        c1 = oracle.run_c1_exhaustive(grid_bound=1)
        self.assertEqual(c1["exhaustive_pairs_verified"], 6561)
        for tamper, code in [
            ({"exhaustive_pairs_verified": 6560}, "C1_GRID_COUNT_FAIL"),
            ({"grid_mismatches": 1}, "C1_GRID_MISMATCH"),
            ({"krein_eigen_ok": False}, "C1_KREIN_EIGEN_FAIL"),
            ({"krein_broken_pt_null_norm": [1, 0]}, "C1_KREIN_NULL_NORM_FAIL"),
            ({"krein_scalar_I3_neg_counts": {"UL": 1, "LU": 2}}, "C1_SCALAR_KREIN_FAIL"),
            ({"krein_nonscalar_G3_neg_counts": {"UL": 1, "LU": 1}}, "C1_NONSCALAR_KREIN_FAIL"),
            ({"z2_bianchi_mismatches": 1}, "C1_BIANCHI_FAIL"),
            ({"cf53_split_fricke": -1155}, "C1_CF53_MISMATCH"),
        ]:
            bad_c1 = copy.deepcopy(c1)
            bad_c1.update(tamper)
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_c1_summary(bad_c1)
            self.assertEqual(ctx.exception.code, code)

        with self.assertRaises(oracle.GuardError) as ctx_g:
            oracle.run_c1_exhaustive(grid_bound=0)
        self.assertEqual(ctx_g.exception.code, "INVALID_GRID_BOUND")

    def test_c1_su2_cayley_and_split_guards(self) -> None:
        w = oracle.verify_c1_unit_su2(
            (Fraction(3, 5), Fraction(4, 5), Fraction(0, 1), Fraction(0, 1)),
            (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3), Fraction(0, 1)),
        )
        oracle.validate_su2_witness(w)
        bad_w1 = dict(w, comm_w="0/1")
        with self.assertRaises(oracle.GuardError) as ctx_w1:
            oracle.validate_su2_witness(bad_w1)
        self.assertEqual(ctx_w1.exception.code, "C1_SU2_TRACE_MISMATCH")
        bad_w2 = dict(w, so3_lhs="0/1")
        with self.assertRaises(oracle.GuardError) as ctx_w2:
            oracle.validate_su2_witness(bad_w2)
        self.assertEqual(ctx_w2.exception.code, "C1_SO3_FROB_MISMATCH")

        with self.assertRaises(oracle.GuardError) as ctx_nb:
            oracle.verify_c1_unit_su2(
                (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
                (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)),
            )
        self.assertEqual(ctx_nb.exception.code, "C1_NONUNIT_NORM")

        self.assertEqual(oracle.verify_cayley_acute_pos(5, 3, 1, 2), 80)
        for args, code in [
            ((0, 1, 1, 0), "C1_NONPOS_DENOM"),
            ((5, 3, 0, 0), "C1_ZERO_VEC"),
            ((4, 4, 1, 0), "C1_OBTUSE_SIGN_FLIP"),
        ]:
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.verify_cayley_acute_pos(*args)
            self.assertEqual(ctx.exception.code, code)

        self.assertEqual(oracle.verify_fricke_definite_nonneg((2, 1, 1, 3)), 0)
        with self.assertRaises(oracle.GuardError) as ctx_cf:
            oracle.verify_fricke_definite_nonneg((16, 5, 3, 1))
        self.assertEqual(ctx_cf.exception.code, "C1_SPLIT_GL2_NO_FORCED_BRIDGE")


class TestC2OperatorsAndTamperGuards(unittest.TestCase):
    def test_c2_exact_summary_and_projector_tamper(self) -> None:
        c2 = oracle.run_c2_exact()
        for field, val, code in [
            ("shift_identities_verified", 3, "C2_SHIFT_COUNT_FAIL"),
            ("tusi_triples_verified", 2, "C2_TUSI_COUNT_FAIL"),
            ("walsh_d4_characters_verified", 15, "C2_WALSH16_COUNT_FAIL"),
            ("fourier4_parseval_vectors_verified", 199, "C2_DFT4_COUNT_FAIL"),
            ("flux_helicity_pythagorean_wavevectors_verified", 7, "C2_FH_COUNT_FAIL"),
            ("skew_h4_orthogonal_ok", False, "C2_SKEW_ORTH_FAIL"),
            ("skew_h4_involutive", True, "C2_SKEW_SHOULD_NOT_INVOLUTE"),
        ]:
            bad = dict(c2)
            bad[field] = val
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_c2_summary(bad)
            self.assertEqual(ctx.exception.code, code)

        # Direct projector triple tamper coverage
        p0, pp, pm = oracle.build_flux_helicity_projectors_q((1, 2, 2))
        a0, ap, am = Fraction(3, 5), Fraction(7, 4), Fraction(2, 3)
        y = [Fraction(2, 1), Fraction(-3, 2), Fraction(5, 3), Fraction(-1, 1), Fraction(4, 5), Fraction(7, 2)]
        g = [Fraction(-1, 2), Fraction(3, 1), Fraction(-2, 5), Fraction(5, 4), Fraction(1, 3), Fraction(-3, 2)]
        oracle.validate_fh_projector_triple(p0, pp, pm, a0, ap, am, y, g)

        # Tamper sum != I_6
        bad_p0 = copy.deepcopy(p0)
        bad_p0[0][0] += Fraction(1, 1)
        with self.assertRaises(oracle.GuardError) as ctx_res:
            oracle.validate_fh_projector_triple(bad_p0, pp, pm, a0, ap, am, y, g)
        self.assertEqual(ctx_res.exception.code, "C2_FH_RES_FAIL")

        # Tamper idempotency while preserving sum = I_6 (shift diagonal +1 on p0, -1 on pp)
        t_p0 = copy.deepcopy(p0)
        t_pp = copy.deepcopy(pp)
        t_p0[0][0] += Fraction(1, 1)
        t_pp[0][0] -= Fraction(1, 1)
        with self.assertRaises(oracle.GuardError) as ctx_idp0:
            oracle.validate_fh_projector_triple(t_p0, t_pp, pm, a0, ap, am, y, g)
        self.assertEqual(ctx_idp0.exception.code, "C2_FH_IDEMP_P0_FAIL")

        # Tamper pp^2 != pp while p0^2 == p0 and sum == I_6
        t_pp2 = copy.deepcopy(pp)
        t_pm2 = copy.deepcopy(pm)
        t_pp2[0][0] += Fraction(1, 1)
        t_pm2[0][0] -= Fraction(1, 1)
        with self.assertRaises(oracle.GuardError) as ctx_idpp:
            oracle.validate_fh_projector_triple(p0, t_pp2, t_pm2, a0, ap, am, y, g)
        self.assertEqual(ctx_idpp.exception.code, "C2_FH_IDEMP_PP_FAIL")

        # Non-orthogonal idempotent triple: P0 = [[1,0,...]], Pp = [[0,1,...]], Pm = I - P0 - Pp
        # Choose P0 = diag(1,0,0,0,0,0), Pp = diag(0,1,0,0,0,0) with off-diag, or exact rank-1 idempotents:
        # P0 = e0 e0^T, Pp = [[0,0,...],[1,1,...]] (idempotent! Pp^2=Pp), Pm = I - P0 - Pp (NOT idempotent -> hits PM!)
        zero6 = [[Fraction(0, 1) for _ in range(6)] for _ in range(6)]
        id6 = [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(6)] for i in range(6)]
        m_p0 = copy.deepcopy(zero6)
        m_p0[0][0] = Fraction(1, 1)
        m_pp = copy.deepcopy(zero6)
        m_pp[1][0] = Fraction(1, 1)
        m_pp[1][1] = Fraction(1, 1)
        m_pm = [[id6[i][j] - m_p0[i][j] - m_pp[i][j] for j in range(6)] for i in range(6)]
        # Here m_p0^2=m_p0, m_pp^2=m_pp, m_pm^2!=m_pm because m_pm[1][0]=-1, m_pm[0][0]=0, m_pm[1][1]=0 => m_pm^2[1][0]=0 != -1!
        with self.assertRaises(oracle.GuardError) as ctx_idpm:
            oracle.validate_fh_projector_triple(m_p0, m_pp, m_pm, a0, ap, am, y, g)
        self.assertEqual(ctx_idpm.exception.code, "C2_FH_IDEMP_PM_FAIL")

        # Direct orthogonality and epilogue VJP / weighted-Parseval tamper tests
        with self.assertRaises(oracle.GuardError) as ctx_o:
            oracle.validate_projector_orthogonal(id6, id6, "C2_FH_ORTH_0P_FAIL")
        self.assertEqual(ctx_o.exception.code, "C2_FH_ORTH_0P_FAIL")

        m_op = [[a0 * p0[i][j] + ap * pp[i][j] + am * pm[i][j] for j in range(6)] for i in range(6)]
        oracle.validate_fh_epilogue_vjp(m_op, p0, pp, pm, a0, ap, am, y, g)

        # Asymmetric M -> C2_FH_SYMM_FAIL
        bad_m_asym = copy.deepcopy(m_op)
        bad_m_asym[0][1] += Fraction(1, 1)
        with self.assertRaises(oracle.GuardError) as ctx_sym:
            oracle.validate_fh_epilogue_vjp(bad_m_asym, p0, pp, pm, a0, ap, am, y, g)
        self.assertEqual(ctx_sym.exception.code, "C2_FH_SYMM_FAIL")

        # Wrong VJP operator -> passes M == M^T, fails <M y, g> == <y, M_vjp g>!
        bad_vjp = [[Fraction(2, 1) * m_op[i][j] for j in range(6)] for i in range(6)]
        with self.assertRaises(oracle.GuardError) as ctx_vjp:
            oracle.validate_fh_epilogue_vjp(m_op, p0, pp, pm, a0, ap, am, y, g, m_vjp=bad_vjp)
        self.assertEqual(ctx_vjp.exception.code, "C2_FH_VJP_FAIL")

        # Symmetric M with wrong scale -> passes symmetry + VJP, fails weighted Parseval!
        bad_m_scale = [[Fraction(2, 1) * m_op[i][j] for j in range(6)] for i in range(6)]
        with self.assertRaises(oracle.GuardError) as ctx_wp:
            oracle.validate_fh_epilogue_vjp(bad_m_scale, p0, pp, pm, a0, ap, am, y, g)
        self.assertEqual(ctx_wp.exception.code, "C2_FH_WPARSEVAL_FAIL")

        oracle.verify_shift_rl_is_id([Fraction(0, 1), Fraction(3, 2)])
        self.assertEqual(oracle.lshift_q([]), [])
        with self.assertRaises(oracle.GuardError) as ctx_w:
            oracle.walsh_transform_d4_q([Fraction(1, 1)])
        self.assertEqual(ctx_w.exception.code, "C2_WALSH_LEN")
        for bad_k, code in [
            ((1, 2), "C2_BAD_K_LEN"),
            ((0, 0, 0), "C2_ZERO_K"),
            ((1, 1, 1), "C2_NON_PYTHAGOREAN_K"),
        ]:
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.build_flux_helicity_projectors_q(bad_k)  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, code)

        h4 = [
            [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)],
            [Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(-1, 1)],
            [Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1)],
            [Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1), Fraction(1, 1)],
        ]
        oracle.verify_self_adjoint_involution(h4, 4)
        with self.assertRaises(oracle.GuardError) as ctx_inv:
            oracle.verify_self_adjoint_involution(h4, 8)
        self.assertEqual(ctx_inv.exception.code, "C2_NOT_INVOLUTIVE")


class TestSeedBridge3LeanAndVerdictGuards(unittest.TestCase):
    def test_axiom_classification_and_census_tamper(self) -> None:
        self.assertEqual(oracle.classify_axiom_set([]), "cleanZero")
        self.assertEqual(oracle.classify_axiom_set(["propext"]), "cleanPropext")
        self.assertEqual(oracle.classify_axiom_set(["propext", "Quot.sound"]), "cleanPureInit")
        self.assertEqual(oracle.classify_axiom_set(["Classical.choice"]), "leakChoice")
        self.assertEqual(oracle.classify_axiom_set(["Lean.ofReduceBool"]), "leakCompilerTrust")
        self.assertEqual(oracle.classify_axiom_set(["x._native.native_decide.ax_1_1"]), "leakCompilerTrust")
        self.assertEqual(oracle.classify_axiom_set(["sorryAx"]), "leakIncomplete")
        self.assertEqual(oracle.classify_axiom_set(["Custom.bogusAx"]), "leakOther")

        self.assertEqual(oracle.verify_literal_zero_axioms([], "t0"), "cleanZero")
        self.assertEqual(oracle.verify_pure_init_axioms(["propext", "Quot.sound"], "t1"), "cleanPureInit")
        with self.assertRaises(oracle.GuardError) as ctx_s:
            oracle.verify_pure_init_axioms(["sorryAx"], "ts")
        self.assertEqual(ctx_s.exception.code, "S3_INCOMPLETE_AXIOM")
        with self.assertRaises(oracle.GuardError) as ctx_u:
            oracle.verify_pure_init_axioms(["Custom.ax"], "tu")
        self.assertEqual(ctx_u.exception.code, "S3_UNKNOWN_AXIOM")

        census = oracle.verify_bayt_census_accounting()
        self.assertEqual(census["total_public_theorems"], 94)

        for pkg_idx, field, delta, code in [
            (0, "public_theorems", 1, "S3_CENSUS_PUB_COUNT"),
            (0, "clean_zero", 1, "S3_CENSUS_HIST_SUM"),
            (0, "public_choice_leaks", 1, "S3_CENSUS_PUB_CHOICE"),
            (0, "full_env_constants", 1, "S3_CENSUS_ENV_COUNT"),
            (3, "full_env_choice_leaks", -1, "S3_CENSUS_ENV_CHOICE"),
            (0, "has_axiom_audit_file", True, "S3_CENSUS_MISSING_AUDIT"),
        ]:
            bad = copy.deepcopy(oracle.BAYT_UPSTREAM_CENSUS)
            if type(delta) is bool:
                bad["packages"][pkg_idx][field] = delta
            else:
                bad["packages"][pkg_idx][field] += delta
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.verify_bayt_census_accounting(bad)
            self.assertEqual(ctx.exception.code, code)

        # TAU cliff boundary test: 599 fails, 600 passes
        bad_scores = dict(oracle.TAU_SCORE_X100, cleanPureInit=99)
        with self.assertRaises(oracle.GuardError) as ctx_cl:
            oracle.validate_tau_cliff(bad_scores, oracle.TAU_RANK)
        self.assertEqual(ctx_cl.exception.code, "S3_TAU_CLIFF_FAIL")

    def test_lean_static_and_live_output_guards(self) -> None:
        src = 'def a := "sorry" /- nested /- sorry -/ -/ -- sorry\ntheorem ok : True := trivial\n'
        cleaned = oracle.strip_lean_comments(src)
        self.assertNotIn("sorry", cleaned)
        self.assertIn("theorem ok", cleaned)
        self.assertNotIn("sorry", oracle.strip_lean_comments(r'def s := "a \" sorry"' + "\n"))

        st = oracle.verify_lean_suite(STUDY_DIR.joinpath("lean"), live_lean=False)
        self.assertEqual(st["public_theorem_count"], oracle.EXPECTED_PUBLIC_THEOREM_COUNT)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            with self.assertRaises(oracle.GuardError) as ctx_m:
                oracle.validate_lean_dir_static(root.joinpath("nope"), expected_count=4)
            self.assertEqual(ctx_m.exception.code, "LEAN_DIR_MISSING")

            # Valid synthetic 4-theorem dir
            ld = _make_minimal_lean_dir(root)
            self.assertEqual(len(oracle.validate_lean_dir_static(ld, expected_count=4)), 4)

            # 1. CR in lean-toolchain
            ld1 = _make_minimal_lean_dir(root.joinpath("c1"))
            ld1.joinpath("lean-toolchain").write_bytes(b"leanprover/lean4:v4.36.0\r\n")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld1, expected_count=4)
            self.assertEqual(ctx.exception.code, "CRLF_FORBIDDEN")

            # 2. Wrong toolchain version
            ld2 = _make_minimal_lean_dir(root.joinpath("c2"))
            ld2.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld2, expected_count=4)
            self.assertEqual(ctx.exception.code, "LEAN_TOOLCHAIN_DRIFT")

            # 3. Non-empty packages
            ld3 = _make_minimal_lean_dir(root.joinpath("c3"))
            ld3.joinpath("lake-manifest.json").write_text('{"version":"1.1.0","packages":["mathlib"]}\n', encoding="utf-8")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld3, expected_count=4)
            self.assertEqual(ctx.exception.code, "LEAN_NONEMPTY_PACKAGES")

            # 4. CR in lakefile.toml
            ld4 = _make_minimal_lean_dir(root.joinpath("c4"))
            ld4.joinpath("lakefile.toml").write_bytes(b'name = "f0"\r\n')
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld4, expected_count=4)
            self.assertEqual(ctx.exception.code, "CRLF_FORBIDDEN")

            # 5. leanOptions in lakefile.toml
            ld5 = _make_minimal_lean_dir(root.joinpath("c5"))
            ld5.joinpath("lakefile.toml").write_text('name = "f0"\n[leanOptions]\n', encoding="utf-8")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld5, expected_count=4)
            self.assertEqual(ctx.exception.code, "LEAN_FORBIDDEN_OPTIONS")

            # 6. Wrong file count
            ld6 = _make_minimal_lean_dir(root.joinpath("c6"))
            ld6.joinpath("F0BaytC1Unify", "D.lean").unlink()
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld6, expected_count=4)
            self.assertEqual(ctx.exception.code, "LEAN_FILE_COUNT")

            # 7. CR in .lean file
            ld7 = _make_minimal_lean_dir(root.joinpath("c7"))
            ld7.joinpath("F0BaytC1Unify", "A.lean").write_bytes(b"theorem t1 : True := trivial\r\n")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld7, expected_count=4)
            self.assertEqual(ctx.exception.code, "CRLF_FORBIDDEN")

            # 8. Forbidden token in .lean file
            ld8 = _make_minimal_lean_dir(root.joinpath("c8"))
            ld8.joinpath("F0BaytC1Unify", "A.lean").write_text("theorem t1 : True := sorry\n", encoding="utf-8")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld8, expected_count=4)
            self.assertEqual(ctx.exception.code, "LEAN_FORBIDDEN_TOKEN")

            # 9. Duplicate theorem name
            ld9 = _make_minimal_lean_dir(root.joinpath("c9"))
            ld9.joinpath("F0BaytC1Unify", "B.lean").write_text("theorem t1 : True := trivial\n", encoding="utf-8")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld9, expected_count=4)
            self.assertEqual(ctx.exception.code, "LEAN_DUP_THM")

            # 10. Wrong theorem count
            ld10 = _make_minimal_lean_dir(root.joinpath("c10"))
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld10, expected_count=5)
            self.assertEqual(ctx.exception.code, "LEAN_THM_COUNT_MISMATCH")

            # 11. VerifyAxioms coverage mismatch
            ld11 = _make_minimal_lean_dir(root.joinpath("c11"))
            ld11.joinpath("VerifyAxioms.lean").write_text("#print axioms F0BaytC1Unify.t1\n", encoding="utf-8")
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_lean_dir_static(ld11, expected_count=4)
            self.assertEqual(ctx.exception.code, "LEAN_VERIFY_AXIOMS_COVERAGE")

        # Synthetic live Lean output validator tests
        ok_ver = "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117, Release)"
        ok_va = "'F0BaytC1Unify.t1' does not depend on any axioms\n"
        out = oracle.validate_live_lean_outputs(
            ver_rc=0,
            ver_stdout=ok_ver,
            build_rc=0,
            lc_main_rc=0,
            lc_va_rc=0,
            va_rc=0,
            va_stdout=ok_va,
            public_thms=["F0BaytC1Unify.t1"],
        )
        self.assertEqual(out["literal_zero_axiom_count"], 1)

        for kwargs, code in [
            ({"ver_rc": 1}, "LEAN_VERSION_FAIL"),
            ({"ver_stdout": "Lean (version 4.35.0)"}, "LEAN_VERSION_MISMATCH"),
            ({"build_rc": 1}, "LEAN_BUILD_FAIL"),
            ({"lc_main_rc": 1}, "LEANCHECKER_FRESH_FAIL"),
            ({"lc_va_rc": 1}, "LEANCHECKER_FRESH_FAIL"),
            ({"va_rc": 1}, "LEAN_VERIFY_AXIOMS_FAIL"),
            ({"va_stdout": ""}, "LEAN_MISSING_AXIOM_LINE"),
            ({"va_stdout": "'F0BaytC1Unify.t1' depends on axioms: [propext]\n"}, "S3_NONZERO_AXIOM"),
        ]:
            params: dict[str, object] = {
                "ver_rc": 0,
                "ver_stdout": ok_ver,
                "build_rc": 0,
                "lc_main_rc": 0,
                "lc_va_rc": 0,
                "va_rc": 0,
                "va_stdout": ok_va,
                "public_thms": ["F0BaytC1Unify.t1"],
            }
            params.update(kwargs)
            with self.assertRaises(oracle.GuardError) as ctx:
                oracle.validate_live_lean_outputs(**params)  # type: ignore[arg-type]
            self.assertEqual(ctx.exception.code, code)

    def test_verdict_file_and_r5_controls(self) -> None:
        r5 = oracle.run_r5_falsification_controls()
        self.assertEqual(r5["controls_run"], 12)
        self.assertEqual(r5["controls_caught"], 12)
        with self.assertRaises(oracle.GuardError) as ctx_w:
            oracle._expect_guard_code(lambda: oracle.require(False, "ACTUAL", "m"), "EXPECTED", "p")
        self.assertEqual(ctx_w.exception.code, "R5_WRONG_ERROR_CODE")
        with self.assertRaises(oracle.GuardError) as ctx_e:
            oracle._expect_guard_code(lambda: None, "EXPECTED", "p")
        self.assertEqual(ctx_e.exception.code, "R5_CONTROL_ESCAPED")

        with tempfile.TemporaryDirectory() as td:
            vp = Path(td).joinpath("STAGE1_VERDICT.json")
            good = {"overall_pass": True, "val": 1}
            with self.assertRaises(oracle.GuardError) as ctx_miss:
                oracle.validate_verdict_file(vp, good)
            self.assertEqual(ctx_miss.exception.code, "VERDICT_MISSING")

            vp.write_bytes(oracle.canonical_json_bytes(good))
            oracle.validate_verdict_file(vp, good)

            with self.assertRaises(oracle.GuardError) as ctx_par:
                oracle.validate_verdict_file(vp, {"overall_pass": True, "val": 2})
            self.assertEqual(ctx_par.exception.code, "VERDICT_PARITY_MISMATCH")

            fail_v = {"overall_pass": False, "val": 1}
            vp.write_bytes(oracle.canonical_json_bytes(fail_v))
            with self.assertRaises(oracle.GuardError) as ctx_np:
                oracle.validate_verdict_file(vp, fail_v)
            self.assertEqual(ctx_np.exception.code, "VERDICT_NOT_PASS")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    runner = unittest.TextTestRunner(verbosity=2)
    res = runner.run(suite)
    raise SystemExit(0 if res.wasSuccessful() else 1)
