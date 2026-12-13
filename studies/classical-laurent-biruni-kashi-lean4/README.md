# Classical Algebraic, Geometric & Optical Heritage in Pure-`Init` Lean `4.36.0`

Self-contained, zero-axiom pure-`Init` `Lean 4.36.0` formalization (`packages = []`, zero `Mathlib`/`Std`) paired with a zero-float, zero-bare-assert, pure-$\mathbb{Z}/\mathbb{Q}$ Python verification suite and dynamic corpus manifest check.

## Novelty & Scope Classification

- **Historical Mathematical Prior Art (`N0`):** All classical theorems, methods, and treatises (al-Khwārizmī, al-Karajī, Ibn al-Haytham, al-Bīrūnī, al-Samawʾal al-Maghribī, Naṣīr al-Dīn al-Ṭūsī, and Jamshīd al-Kāshī) are historical prior art (`N0`).
- **Unified Formalization & Exact Verification (`N1`):** Consolidates `18` universally quantified and witness-checked pure-`Init` Lean `4.36.0` theorems (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), dynamic corpus manifest cross-checking against `raw-arabic-scientific-mesh/s92_raw_arabic_anchor.json`, and `16` built-in plus standalone R5 adversarial tamper controls.

## Contents

- `ClassicalAlgebraAndOpticsHeritage.lean`: `18` public zero-axiom pure-`Init` theorems across five classical heritage sections.
- `VerifyAxioms.lean` & `axiom_audit.log`: `#print axioms` audit log confirming zero axioms for all `18` theorems.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: Pinned `leanprover/lean4:v4.36.0` standalone Lake configuration (`"packages": []`).
- `biruni_corpus_manifest.json`: Dynamic primary-corpus metadata pin for Al-Bīrūnī's *Istīʿāb al-Wujūh fī Ṣanʿat al-Asṭurlāb* (`15,907` tokens, SHA-256 `be393fecf6d0394af949c305d5c31e9621abd48d61b5537d6e83547d87eba666`), verified dynamically against `../../raw-arabic-scientific-mesh/s92_raw_arabic_anchor.json` rather than hardcoded in the verifier.
- `verify_heritage_lean4.py`: Fail-closed pure-$\mathbb{Z}/\mathbb{Q}$ verifier (`O_NOFOLLOW`, strict JSON, AST hygiene, static + live Lean kernel/leanchecker replay, and certificate check).
- `test_heritage_lean4_r5.py`: Assertion-free R5 adversarial tamper-kill and three-mode isolated parity test suite.
- `heritage_lean4_certificate.json`: Canonical live-Lean-verified certificate (`payload_sha256 = 79459e79f8b677e65bb9af43386223b9ae930e52a95cc376c1a470e24d513e97`, `certificate_sha256 = a6931aba30bc26470077c21e3504ec761889de2ec4d551544e5082fb23d79120`).
- `REPORT.md`: Detailed theorem inventory and verification ledger.

## Reproduction

```bash
# 1. Direct Lean 4.36.0 build, fresh kernel check, and axiom audit (in a temp copy)
tmp="$(mktemp -d)"
cp -r studies/classical-laurent-biruni-kashi-lean4/. "$tmp/"
(cd "$tmp" && lake build && lake env leanchecker --fresh ClassicalAlgebraAndOpticsHeritage && lake env lean VerifyAxioms.lean)
python3 -I -B -c "import shutil, sys; shutil.rmtree(sys.argv[1])" "$tmp"

# 2. Pure-Z/Q live-Lean verifier & three-mode isolated parity
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags studies/classical-laurent-biruni-kashi-lean4/verify_heritage_lean4.py --live-lean --check --json
  PYTHONDONTWRITEBYTECODE=1 python3 $flags studies/classical-laurent-biruni-kashi-lean4/test_heritage_lean4_r5.py
done
PYTHONDONTWRITEBYTECODE=1 python3 -I -B studies/classical-laurent-biruni-kashi-lean4/verify_heritage_lean4.py --test
```
