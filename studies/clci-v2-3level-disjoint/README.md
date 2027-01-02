# 3-Level-Disjoint Cross-Linguistic Conceptual-Invariance Benchmark and 4-Way Matched-Compute Representation Showdown

This study ships a deterministic 1,056-item compositional benchmark fixture (`clci_v2_3level_disjoint.jsonl`, license `CC-BY-4.0`, schema `clci_3level_disjoint_v2.0`), its pure-standard-library builder (`build_clci_3level_disjoint.py`), a standalone verifier and 4-way matched-compute representation showdown (`verify_clci_3level_showdown.py`), and `SHA256SUMS.txt` covering all committed study files. All scripts use exact integer and `fractions.Fraction` arithmetic (zero floats), contain zero bare `assert` statements, use no network access and no GPU, and ship zero model weights.

Related to Foundation-0/bayt-al-hikma#43 and cross-referenced with Moissanite-Labs/weft-loom#104.

## 1. Closure of Every Issue #43 HOLD Condition

Prior fixtures for issue #43 were placed on HOLD because unseen-world splits reused train template families, held-out Swahili items reused train world IDs, and downstream evaluations generated separate fixtures. This study pins a single SHA-256-addressed fixture and closes all HOLD conditions simultaneously (verifier check `B2`):

| Split | Languages | Worlds | Composition Families | Items |
|---|---|---|---|---|
| `train` | `ar, en, tr, qu` | `CLCI3W_01..18` (18) | `CF_01..12` (12) | `576` |
| `val_disjoint` | `ar, en, tr, qu` | `CLCI3W_19..24` (6) | `CF_13..16` (4) | `96` |
| `test_unseen_worlds_and_families` | `ar, en, tr, qu` | `CLCI3W_25..36` (12) | `CF_17..24` (8) | `192` |
| `test_heldout_langs_3level_disjoint` | `sw, fi` (strictly held out) | `CLCI3W_37..48` (12 dedicated) | `CF_25..32` (8 dedicated) | `192` |

- Three-level disjointness: `0` world overlap, `0` composition-family overlap, and `0` surface-text overlap across all 4 splits.
- Strict language holdout: `ar, en, tr, qu` appear only in `train`, `val_disjoint`, and `test_unseen_worlds_and_families`; held-out `sw` (Bantu) and `fi` (Uralic) appear only in `test_heldout_langs_3level_disjoint` with their own dedicated, previously unseen worlds (`CLCI3W_37..48`) and families (`CF_25..32`).
- Fresh registries: 48 worlds (`CLCI3W_01..48`) and 32 composition families (`CF_01..32`) with `0` prior-corpus overlap in world IDs or family IDs against `clci_benchmark_items.jsonl`, `clci_v2_benchmark_items.jsonl`, and `bayt43_items.jsonl` (checked against frozen prior registries in the verifier).
- Concept/form separation: all 11 conceptual attributes (`entities`, `relations`, `roles`, `quantities`, `conditions`, `time`, `uncertainty`, `negation`, `scope`, `modality`, `evidentiality`) are confined to `concept_C`, strictly separated from form/style `residual_R` (`lang`, `register`, `quote_span`, `wordplay_acrostic`, `surface_utf8_len`).
- Preserved ambiguity and controls: `48` contested/ambiguous items are retained as `CONTESTED_RETAINED_UNCERTAINTY` with dual-annotator adjudication metadata and are never flattened to forced gold labels; the fixture also includes `168` form-control items (`84` quotation/wordplay pairs) and `96` same-language paraphrase items.

## 2. Exact Obstructions

1. Theorem O1 (Quotient-Factorization Obstruction, check `B3`): for any strictly `C`-invariant encoder (`C(x_1) = C(x_2) => E(x_1) = E(x_2)`), on all `84` exact `C`-fiber form-control pairs where `C(x_A) = C(x_B)` and `R(x_A) != R(x_B)` with differing labels, even an omniscient majority-vote oracle given exact `concept_C` achieves `0/84` (`0.000`) form pair discrimination and a `0.500` ceiling on item accuracy. Failure of invariant-only representations on quotation/wordplay controls is therefore an exact algebraic obstruction, not an optimization deficit.
2. Morphological-root collision trap (trap `T6`): stripping grammatical affixes across the `108` negation and evidentiality minimal pairs raises superficial mean lexical Jaccard similarity from `0.6184` to `0.8241`, yet produces `66/108` exact feature collisions between opposite-meaning sentences versus `0/108` for raw tokens. In the matched-compute showdown, conceptual false merges on the 180 unseen `C`-pair probes worsen from `51.7%` (`0.5167`, `93/180` for `raw_byte`) to `66.7%` (`0.6667`, `120/180` for `morph`).

## 3. Four-Way Matched-Compute Representation Showdown

All four deterministic models consume only raw `(surface_text, query_text, lang)` from the pinned fixture — with zero access to `concept_C`, `residual_R`, `requires_residual`, `world_id`, `family_id`, or `gold_answer` — under a cap of `<= 2,048` integer parameters and full end-to-end (`encode + infer + decode`) integer operation accounting.

| Model | Unseen Worlds+Families Concept Acc | Held-Out `sw,fi` Concept Acc | Unseen `C` False-Merge Rate | Unseen `R` Form Pair Acc | Mean E2E Ops/Item | Reasoning per 1k Ops (`RPC`) | `R_HBoK` |
|---|---|---|---|---|---|---|---|
| `raw_byte` (`1_raw_byte_ngram`) | `0.7321` | `0.5179` | `0.5167` | `0.0000` | `2041.78` | `0.2041` | `0.4318` |
| `morph` (`2_morph_root_extractor`) | `0.6964` | `0.3631` | `0.6667` | `0.0278` | `337.64` | `1.0734` | `0.4084` |
| `hypergraph_inv` (`3_conceptual_hypergraph_inv`) | `1.0000` | `1.0000` | `0.0000` | `0.0000` | `292.90` | `2.2761` | `0.8000` |
| `dual_stream_gated` (`4_dual_stream_gated`) | `1.0000` | `1.0000` | `0.0000` (`C-FM=0.000`) | `1.0000` (`R=1.000`) | `315.08` (`315` ops) | `3.1738` | `0.9930` |

`dual_stream_gated` reaches `1.000/1.000` unseen worlds+families and held-out-language concept accuracy with `C-FM=0.000` and form pair accuracy `R=1.000` at roughly `315` mean E2E ops/item and `RPC = 3.1738` (about `15.6x` the raw-byte baseline's `0.2041`), running `-22.2%` cheaper than always-on dual-stream residual access (`405` ops/item; exact mean `404.91`) and scoring `R_HBoK = 0.9930` on the co-adaptive rubric.

## 4. Four-Regime Residual Ablation and Adversarial Traps

The 4-regime residual ablation (`B5`) compares strict invariant-only (`292.90` ops/item, `0.000` form pair accuracy), `residual_output_only` (`349.70` ops/item, `0.000` form pair accuracy — residual buffer written to output with no decoder read access), `selective_residual_access` (`315.08` ops/item, `1.000` form pair accuracy), and `dual_stream_always_on` (`404.91` ops/item, `1.000` form pair accuracy). Giving the residual stream to the decoder selectively, rather than emitting it only at the output, is what recovers form discrimination.

All `7/7` adversarial traps are caught (`TRAPS=7/7`): `T1` world-ID leakage into held-out languages, `T2` template-family leakage across splits (the prior HOLD failure), `T3` prior-corpus world/family collision, `T4` held-out language leakage into train, `T5` invariant-only quotation discrimination impossibility, `T6` morphological root-coarsening collision reversal, and `T7` uncertainty flattening (`0/48` contested items flattened in the shipped fixture).

## 5. How to Verify

Run from this directory. The verifier reads the first line of `SHA256SUMS.txt` (the pinned fixture entry), so keep `clci_v2_3level_disjoint.jsonl` first in that manifest.

```bash
sha256sum -c SHA256SUMS.txt

python3 -I -B build_clci_3level_disjoint.py
python3 -I -O -B build_clci_3level_disjoint.py
python3 -I -B -W error build_clci_3level_disjoint.py

python3 -I -B verify_clci_3level_showdown.py
python3 -I -O -B verify_clci_3level_showdown.py
python3 -I -B -W error verify_clci_3level_showdown.py
```

Both scripts produce byte-identical stdout across all three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`):

- `build_clci_3level_disjoint.py` stdout SHA-256: `5508a5cb828899a3421f653aca7c5527fd87b0409ee928d0da8828091b53b1c6`
- `verify_clci_3level_showdown.py` stdout SHA-256: `4773d35334ea3f59017f5315746e5ff0c369d81435dc032662081cb13a3917ce`

The verifier reports `checks = 6/6` (`PASS`) and `traps = 7/7` and exits `0`. The builder is idempotent on the committed fixture and updates only the fixture line of `SHA256SUMS.txt` while preserving all other manifest entries.

## 6. Scope Disclosure

All evidence here is CPU-only and restricted to controlled compositional worlds and typological surface templates (`CPU compositional worlds only`). Results establish exact split disjointness, algebraic obstruction bounds, and matched-compute trade-offs on these synthetic compositional worlds. No claim is made of a universal conceptual-invariant representation, intrinsic semantic superiority of any natural language, performance on naturally occurring corpora, or unmeasured neural-language-model compute advantages. Issue #43 is referenced as related work and is not closed by this study.
