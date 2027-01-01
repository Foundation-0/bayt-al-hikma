# Cross-Language Conceptual-Invariance Benchmark

This study provides a shared multilingual benchmark fixture, an exact Python verifier, and a standalone Lean 4.37.1 proof module for measuring what mathematical and logical structure survives translation across languages and what disappears. It fixes all three split-isolation hold conditions raised on Issue #43 and pairs cross-tradition operator checks with exact information-loss proofs.

## What this benchmark tests

### Six cross-tradition bare operators (what survives identically)

Each operator is checked in exact integer and fraction arithmetic to confirm identical mathematical output across distinct linguistic and notational traditions:

- **Euclidean, Kuttaka, and Dayan remainder arithmetic:** Extended greatest common divisor and generalized non-coprime Chinese Remainder Theorem (`23 mod 105` for Sunzi and `35 mod 72` for Qin Jiushao's non-coprime system).

- **Fangcheng and Gaussian elimination:** Solving the first problem of Chapter 8 of the Nine Chapters (`[37/4, 17/4, 11/4]`) from its column-major tableau matches row-major Gaussian elimination identically.

- **Brahmagupta-Chakravala composition and Pell witnesses:** Universal integer norm multiplicativity plus Bhaskara II's exact norm-one solutions at `D = 61` (`1766319049^2 - 61 * 226153980^2 = 1`) and `D = 67` (`48842^2 - 67 * 5967^2 = 1`).

- **Pingala binary and Gray-code bijection:** Exact bijective rank and unrank plus single-bit adjacent transitions across all 510 binary meter patterns of width `1..8`.

- **Chokwe Sona Eulerian loop count:** Direct geometric ray-bounce traversal across all 144 rectangular dot grids (`1 <= m, n <= 12`) confirms exact loop count `gcd(m, n)` with 91 single-loop grids.

- **Andean Khipu positional conservation:** Base-10 pendant-to-summary cord summation (`732`) and strict non-equivalence when an empty tens knot is omitted (`305 != 35`).

### Three-level-disjoint multilingual fixture (`clci_benchmark_items.jsonl`)

The committed fixture contains 50 items across 9 languages (`ar`, `el`, `en`, `la`, `qu`, `sa`, `sw`, `yo`, `zh`) partitioned into four splits: `train` (26), `val` (8), `test_unseen_worlds_and_families` (10), and `test_unseen_lang_sw` (6).

- **Zero leakage at all three levels:** Every split uses disjoint world identifiers (`0` overlap), disjoint composition families (`0` overlap), and disjoint surface strings (`0` overlap). Swahili (`sw`) appears exclusively in `test_unseen_lang_sw` with its own unseen worlds and families.

- **Contested annotations preserved:** Four items covering Quechua evidentiality suffixes (`-mi` vs `-si`) and Yoruba serial-verb contrasts retain `status = "contested"` instead of flattening uncertainty into gold labels.

- **Quotient erasure vs residual recovery:** Same-world concept survival is `57/57`, and false merges on concept-distinguished minimal pairs (role swap, negation, quantifier scope, evidentiality, correction) are `0/19`. On the 4 quotation and wordplay controls, strict invariant-only decoding suffers `4/4` (100%) false merges, while keeping the residual drops false merges to `0/4`.

- **Renyi-2 coarsening inflation and lossy state:** Removing Arabic diacritical dots (rasm projection) on a 20-term mathematical lexicon inflates the exact Renyi-2 collision rate from `1/20` to `21/200` (ratio `21/10`). On 500 paired states, lossy signed sums suffer `500/500` false merges while reversible ordered pairs suffer `0/500`.

## Scope and boundaries

This package establishes finite algebraic invariance, exact information-loss bounds, and a clean shared CPU fixture. It makes no claim of a universal language-independent representation, semantic superiority of any language, or neural compute advantage prior to matched downstream inference experiments.

## Contents

- `ConceptualInvarianceCore.lean`: 23 public theorems in Lean 4.37.1, zero imports (prelude only), complete kernel-checked proofs.

- `check_axioms.lean`: Prints the axiom dependencies of all 23 public theorems in `ConceptualInvarianceCore`.

- `verify_conceptual_invariance.py`: Standalone Python standard library verifier using exact integers and fractions only, with zero bare `assert` statements.

- `clci_benchmark_items.jsonl`: Deterministic, shared, three-level-disjoint multilingual benchmark fixture (SHA-256 `cb6acc5f387bf5282f5ab7feef0404e53b72a9170533c0b200f244418b4fb4dd`).

- `SHA256SUMS.txt`: Checksums for all verified files in this directory.

## Verification

Compile and check with Lean 4.37.1 and `leanchecker --fresh`:

```bash
lean --root=. -M 2048 -j 1 -DwarningAsError=true -o ConceptualInvarianceCore.olean ConceptualInvarianceCore.lean
LEAN_PATH=. leanchecker --fresh ConceptualInvarianceCore
LEAN_PATH=. lean check_axioms.lean
```

All 23 theorems compile with zero warnings and pass `leanchecker --fresh`. Axiom results: 5 depend on no axioms, 1 depends on `propext` and `Classical.choice`, and 17 depend only on `propext`, `Classical.choice`, and `Quot.sound`.

Run the Python verifier across all three isolated modes (byte-identical JSON output, empty stderr, stdout SHA-256 `7503140a22c3231168278e72bebc275d8e80db4c11ad7bff7d629aa07d31010f`):

```bash
python3 -I -B verify_conceptual_invariance.py
python3 -I -O -B verify_conceptual_invariance.py
python3 -I -B -W error verify_conceptual_invariance.py
```

Verify checksums:

```bash
sha256sum -c SHA256SUMS.txt
```
