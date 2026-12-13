# al-Kāshī's polygons under two later rules

What two extrapolation rules, one from third-century China and one from Edo Japan, give when they are applied to the polygon sequence that [`veins-and-branches/`](../../veins-and-branches/BAYT_AL_HIKMA_VEINS_AND_BRANCHES_REPORT.md) certifies for Jamshīd al-Kāshī.

**Status: exploration. Not reviewed by a person. Novelty `N0`: both rules and the polygon method are known, and nothing here is claimed as new.**

**This is a counterfactual computation.** It does not claim that al-Kāshī knew either rule or could have used it. It does not claim any transmission between the Chinese, Japanese and Persian traditions.

## Labels

| Label | Meaning |
|---|---|
| **Computed** | Recomputed by `verify_kashi_acceleration.py` in whole-number interval arithmetic at 110 decimal digits. No floating point. |
| **Source-checked** | Read in a named source during the study this one comes from, [hist0ria pull request 1](https://github.com/Foundation-0/hist0ria/pull/1). Not re-read here. |
| **Recalled** | From the author's memory. Not checked. |

## The object

The sequence is the one `veins-and-branches/` replays: regular polygons with 6 × 2^k sides in and around a circle of radius 1, from the hexagon (k = 0) to k = 27. The last has 3 × 2^28 = 805,306,368 sides. The quantity is the perimeter, which approaches 2π, the value al-Kāshī states.

Computed, with no shared code: for every k from 1 to 27, the perimeters used here lie inside the bracket that `veins-and-branches/bayt_al_hikma_veins_certifier.py` returns, and within 10⁻¹⁸ of its ends. The two ten-place sexagesimal bounds in the committed `veins-and-branches` certificate are reproduced digit for digit, the upper one after its last place is rounded up as that certificate does.

## The two rules

Write a, b, c for three successive perimeters.

| Rule | Formula | Uses |
|---|---|---|
| **The one-third rule, read into Liu Hui's correction of 263** | c + (c − b) / 3 | the last two polygons |
| **Seki Takakazu, published 1712** | b + (b − a)(c − b) / ((b − a) − (c − b)) | the last three polygons |

Source-checked: in his commentary on the *Nine Chapters* (Chinese Wikisource) Liu Hui takes the areas of two successive polygons, whose difference is 105/625, and adds 36/625 to the larger. One third of the difference is 35/625. Calling this a one-third rule is a reading of that step, and the source study argues that his 36 is the one-third result rounded to hundredths. Below, "Liu Hui's rule" means the formula in the table.

Source-checked: Seki applied his rule to polygons of 2¹⁵, 2¹⁶ and 2¹⁷ sides; it is the rule Aitken published in 1926 (Osada 2009).

## Results

All Computed. Errors are against a bracket of 2π from Machin's arctangent series, computed in the same file and narrower than 10⁻¹⁰⁰.

| Value | Error against 2π | Decimal places right | Sexagesimal places right |
|---|---|---|---|
| Inscribed 805,306,368-gon alone | 1.59 × 10⁻¹⁷ below | 16 | 9 |
| Liu Hui's rule on the last two polygons | 4.85 × 10⁻³⁵ below | 34 | 19 |
| Seki's rule on the last three polygons | 1.94 × 10⁻³⁴ above | 33 | 18 |

- **Either rule doubles the number of correct places.** al-Kāshī states 2π to 9 sexagesimal places. The same polygons, combined by one line of arithmetic, fix 18 or 19.
- **The simpler rule does better here.** Liu Hui's rule assumes the error falls by a factor of 4 at each doubling. Seki's rule estimates that factor from the data. On this sequence the factor is 1/4 to within 2.85 × 10⁻¹⁸, so the assumption costs nothing, and Liu Hui's rule leaves a quarter of the error that Seki's does.
- **Half the doublings would have been enough.** Either rule, applied at 13 doublings, already beats the 805,306,368-gon alone. Seki's rule on the polygons of 12,288, 24,576 and 49,152 sides leaves 1.39 × 10⁻¹⁷, and Liu Hui's on the last two of those leaves 3.49 × 10⁻¹⁸, against 1.59 × 10⁻¹⁷. At 12 doublings neither does.
- **al-Kāshī's stated value is correctly rounded.** The value 6;16,59,28,1,34,51,46,14,50 lies 7.92 × 10⁻¹⁸ above 2π, which is within half a unit of the ninth place, and strictly inside the polygon bracket. The digits are taken from `veins-and-branches/` and were not re-read from a source here.

The study that this comes from reported the errors against π, not 2π. Halved, the figures above agree with it: the polygon alone is between 10⁻¹⁸ and 10⁻¹⁷ from π, and Seki's rule between 10⁻³⁵ and 10⁻³⁴.

On the circumscribed polygons the rules give 7.76 × 10⁻³⁴ (Liu Hui) and 3.10 × 10⁻³³ (Seki).

## The two identities

Computed in exact fractions.

1. If the error shrinks by a fixed ratio at each step, Seki's rule returns the limit exactly, whatever the ratio. Checked on 20 cases, with ratios 1/4, 1/3, −2/5, 9/10 and 1/16.
2. Liu Hui's rule returns the limit exactly when that ratio is 1/4, and not otherwise. On any three numbers the two rules agree exactly when (c − b) / (b − a) = 1/4. Checked on 20 and 45 cases.

The interval forms of both rules, which are the ones applied to the polygons, are checked against the exact forms on the same 45 cases.

## What this does not show

- **It does not show that the gain was within reach.** The rules pass an uncertainty in the perimeters straight through: an uncertainty of δ in each perimeter becomes at most 2δ under Liu Hui's rule and at most 7δ under Seki's (Computed, by widening each perimeter by 10⁻⁴⁰). To get 34 correct decimals out, each perimeter must be known to about 34 decimals. How many places al-Kāshī carried in his working was not checked.
- **It does not show that al-Kāshī had the earlier perimeters.** The rules need the perimeters of the polygons before the last. Whether he recorded them was not checked.
- **It is one sequence.** The claims are about these 28 polygons. The identities are checked on finite sets of cases, not proved in general here. There is no Lean formalisation.

## A second route

The leading terms of the sine series give, for a polygon of n sides, a perimeter of 2π − π³/(3n²) + π⁵/(60n⁴) − …. From this, derived by hand, the three errors in the table should be close to π³/(3n²), π⁵/(240n⁴) and π⁵/(960n⁴), with n the largest, the middle and the smallest of the last three polygons. The test suite checks that each certified error is within one part in a thousand of its prediction.

## How this sits with the pre-registration protocol

[`PREREGISTERED_HYPOTHESES.md`](../../PREREGISTERED_HYPOTHESES.md) governs confirmatory claims on the Arabic corpora. This study reads no corpus, runs no statistical test and makes no claim about unseen or held-out data. Rule 5 of that protocol, novelty `N0` by default, is the one that applies, and it is followed.

## Prior work

- Liu Hui's correction, 263. Source-checked; its reading as a one-third rule is discussed above.
- Seki Takakazu, published 1712; identified with Aitken's process by Osada (2009). Source-checked. The title of the book, *Katsuyō sanpō*, is Recalled.
- A. C. Aitken, 1926, the δ² process. Source-checked through Osada.
- L. F. Richardson's extrapolation to the limit (1911, 1927), of which the one-third rule is the first step for an error in 1/n². Recalled.
- Snell (1621) and Huygens (1654) sharpened the polygon method by combining inscribed and circumscribed figures. Recalled, and not computed here.

No search was made for an earlier application of these rules to al-Kāshī's polygons. "Not searched" is not "new".

## Reproduction

```bash
STUDY=studies/kashi-polygon-acceleration
python3 -I -B "${STUDY}/test_kashi_acceleration_r5.py"
python3 -I -O -B "${STUDY}/test_kashi_acceleration_r5.py"
python3 -I -B -W error "${STUDY}/test_kashi_acceleration_r5.py"
python3 -I -B "${STUDY}/verify_kashi_acceleration.py" --check "${STUDY}/kashi_acceleration_certificate.json"
```

The test file prints nothing when it passes. The last command recomputes everything, compares it with the committed certificate and prints one line of JSON with `"valid":true`. Each takes under two seconds.

| File | What it is |
|---|---|
| `kashi_acceleration_oracle.py` | The computation: interval arithmetic, the polygon sequence, the 2π bracket, the two rules, the identities. |
| `verify_kashi_acceleration.py` | Command line: `--standalone`, `--write`, `--check`. Refuses any certificate that is not canonical JSON or does not replay. |
| `test_kashi_acceleration_r5.py` | Known answers, the cross-check against `veins-and-branches/`, the second route, must-fail controls and tamper refusals. |
| `kashi_acceleration_certificate.json` | The results, with SHA-256 digests. |

This study is standalone, like the other folder under `studies/`. It is not registered in `verify_all_standalone.py` and changes no existing file.
