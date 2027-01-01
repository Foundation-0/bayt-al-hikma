# Conceptual Invariance, Khipu 2D Ledger Codes, and Tupu-Chakana Lattice Invariants

This study contains abstract arithmetic proofs, a hand-authored toy fixture, and modern mathematical models inspired by khipu and stepped-cross geometry. It does not establish historical use of the models, comparative language performance, or model efficiency.

## Contents

- `ClciKhipuChakanaInvariantsCore.lean`: 32 public `import Init` Lean 4.37.1 theorems across three pillars, with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero `maxHeartbeats` overrides.

- `check_axioms.lean`: `#print axioms` audit over all 32 public theorems (4 zero-axiom, 28 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `verify_clci_khipu_chakana.py`: standalone standard-library Python arithmetic verifier and toy-key illustration using exact integers, `fractions.Fraction`, and quadratic-field arithmetic, with zero floats and zero bare `assert` statements.

- `clci_v2_benchmark_items.jsonl`: deterministic 69-item hand-authored fixture. Its language/domain labels and assigned answers are unadjudicated; the labels are not a verified count of languages.

- `SHA256SUMS.txt`: SHA-256 manifest covering all study files.

## How to Replay

Run the exact Python verifier across all three interpreter modes. All three runs exit 0 with byte-identical stdout SHA-256 `ecabd7c992ec2bce4ab7c324696990415fd12aa31d57426e9cb59cce3f729239`:

```bash
python3 -I -B verify_clci_khipu_chakana.py > out_ib.json
python3 -I -O -B verify_clci_khipu_chakana.py > out_iob.json
python3 -I -B -W error verify_clci_khipu_chakana.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `ClciKhipuChakanaInvariantsCore.lean` with warnings treated as errors, run the fresh kernel checker, inspect axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/ClciKhipuChakanaInvariantsCore.olean" ClciKhipuChakanaInvariantsCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh ClciKhipuChakanaInvariantsCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/ClciKhipuChakanaInvariantsCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Scope of the evidence

The representation statements are abstract factoring implications under the stated hypotheses, not facts about natural languages. The collision identity and coarsening inequalities are exact arithmetic. The 69-item fixture illustrates them by construction: both keys are manually assigned, some deliberately share different answers and others encode the answer. The reported 209/189 overlap, 25/4 errors and 6.25 ratio describe these keys only; the corresponding Lean conjuncts are literal arithmetic. No analyzer, extractor, neural model or compute/quality comparison was run. The selective residual result is likewise a toy-key calculation. The top-K discrete distortion bound is the classical most-frequent-class counting argument.

The el row TR-F01-1-2 is English, while TU-F23-1b is Greek; sa, qu and egy include English or romanized formulae, and akk includes Sumerian terminology in English. Other rows including Swahili, Quechua and Chokwe have no independently recorded translation or annotation provenance. Existing status: gold and split labels are fixture metadata only, not adjudicated ground truth or validated language holdouts. The fixture is retained unchanged for auditability.

The modern mathematical khipu-inspired codec formalizes its stipulated knot rules, not an archeological finding; the rectangular band-by-color plus grand-sum code formalizes a classical two-way parity/product-code construction. The two-leaf cancellation applies when two distinct leaves have identical membership in every band (and nonzero opposite errors); it does not apply to arbitrary laminar families with separating singleton bands. The 12-cord example is illustrative and counts 98 six-subsets and 126 all-size subsets yielding 44; the Lean theorem does not define or prove localization collapse.

The yield profile (10,4,1) and stepped-cross B_1(k) are illustrative modern models, not historical reconstructions of tupu or chakana. The AM-HM identity, Pell unit recurrence and crystallographic restriction are classical mathematics. The four displayed polynomials satisfy the claimed arithmetic inequalities, but no Ising polynomial or coefficient identification is defined. The Laplacian identity is lap4(f ∘ T45)(x,y) = lapDiag(f)(T45(x,y)); axis harmonicity of the composition is equivalent to diagonal harmonicity at the transformed point. The order numbers 8 and 192 and the tally sums are literal arithmetic, not formal group classifications or verified historical data.

Historical attribution to Locke (1923), Ascher, Cobo, Theon and Baudhayana is inherited from the original study without pinned source/specimen, edition or passage evidence. No historical claim is established here, including claims of attested band/color/grand-cord ledgers, tupu yield measurement, or provenance of the numerical examples and tallies. The Pell computation of 577/408 is arithmetic only.

Issue #43 remains unmet: no permissively licensed independently annotated aligned corpus, native-authored and validated holdouts, independent representation extraction, adjudication or matched inference/compute comparison. No language, semantic or efficiency superiority follows. The full uncached kernel-walk audit was author-reported and its tool is not shipped; check_axioms is the reproducible audit.
