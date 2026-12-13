<!-- SPDX-License-Identifier: Apache-2.0 -->
# Classical Horology Exact Operators & Heritage Cross-Reference (`horology-operators-v1`)

Classical timekeeping forced artisans and mathematicians to confront six exact control problems in metal and water: averaging out periodic bias without exciting resonance, approximating continuous ratios with finite gear teeth, combining multiple cycles without phase overflow, injecting escapement energy without shifting period, compensating thermal expansion across wide temperature swings, and maintaining conjugate contact under centre-distance error. Stripped to exact algebra, those six horological mechanisms (`O1`–`O6`) form reusable mathematical operators whose failure boundaries are just as sharp as their invariants.

This study contributes `240/240 []` zero-axiom Pure-`Init` Lean `4.36.0` theorems (`lean/HorologyOperators.lean`, `144` domain theorems + `96` axiom-free arithmetic and reflective `ZExpr` polynomial core theorems, zero Mathlib, `leanchecker --fresh` exit `0`), a zero-float exact-$\mathbb{Q}$ oracle (`horology_oracle.py`), benchmarks `H1`–`H4` (`horology_benchmarks.py`), `16` negative-control tests (`test_horology.py`), and a verified six-archive `Bayt al-Ḥikma` primary-source cross-reference.

## Classical `Bayt al-Ḥikma` Heritage Cross-Reference (Strict `N0` Prior-Art Attribution)

Audited directly against the indexed local mirror of `hozifa1/islamic-scientific-heritage` (rev `4698695f`, `2,694` indexed files) and this repository's `polymath-lineage/` records:

| Scholar & Treatise | Archive Status | Exact Mathematical Operator (`N0` Prior Art) | Horology Operator Link |
|---|---|---|---|
| **Banū Mūsā ibn Shākir** (`d. 873 CE`), *Kitāb al-Ḥiyal* | **PRESENT (`17` files)** (100-model corpus) | Constant-head hydraulic regulation & self-balancing flow reservoirs | `O5` constant-output equalization precursor |
| **Abū al-Rayḥān al-Bīrūnī** (`973–1048 CE`), *Istīʿāb al-Wujūh fī Ṣanʿat al-Asṭurlāb* | **PRESENT (`5` files)** (UPenn LJS 478) | Cascaded lunar-solar astrolabe gear train (`7, 10, 19, 24, 48, 59` teeth; `59/2 = 29.5` synodic ratio) and concentric `2:1` wheel slippage obstruction | `O2` rational gear trains & `O3` modular coupling |
| **ʿAbd al-Raḥmān al-Khāzinī** (`fl. 1115–1130 CE`), *Mīzān al-Ḥikmah* | **PRESENT (`29` files)** | Lever-arm torque balance ($r_1 w_1 = r_2 w_2$) & hydrostatic clepsydra regulation | `O5` inverse-lever torque equalization |
| **Badīʿ al-Zamān al-Jazarī** (`1136–1206 CE`), *Kitāb fī Maʿrifat al-Ḥiyal al-Handasiyya* | **PRESENT (`33` files)** (50-machine catalog) | Water/candle clocks (`machine_id 1–10`), programmable camshaft (`12`), oscillating tipping-bucket (`19`), proportional float-valve dynamics $e_{k+1} = (1 - \mu)e_k$ | `O4` impulse scheduling & `O5` constant-head equalization |
| **Naṣīr al-Dīn al-Ṭūsī** (`1201–1274 CE`), *al-Tadhkira fī ʿIlm al-Hayʾa* II.11 | **PRESENT (`6` files)** | `2:1` internal epicyclic hypocycloid (Ṭūsī couple): exact zero transverse residual $r\sin\theta + r\sin(-\theta) = 0$ and rectilinear doubling $2r\cos\theta$ | `O3` Willis epicyclic differential (`R = 2` special case) |
| **Taqī al-Dīn al-Dimashqī** (`1526–1585 CE`), *al-Ṭuruq al-Saniyyah* | **PRESENT (`21` files)** | Weight-driven astronomical and mechanical clocks measuring minutes and seconds via multi-stage gear trains | `O2`/`O3` precision horological gear trains |
| **Ibn Khalaf al-Murādī** (`11th c. CE`), *Kitāb al-Asrār fī Natāʾij al-Afkār* (MS Or. 152, Florence) | **ABSENT (`0` files)** | Classical Andalusian epicyclic & segmental gear trains — **currently absent from the indexed mirror and queued for acquisition** (zero fabricated citations); Taqī al-Dīn's *al-Kawākib al-Durriyya* (1559) is likewise logged as absent and queued for acquisition. | `O3` epicyclic gear heritage (acquisition target) |

## Benchmarks `H1`–`H4` & Honest `PARTIAL` Verdict (`5/6` Kill Gates Pass)

- **`H1` — Tourbillon Cyclic Orbit Averaging (`KG-HO-2: PASS`):** At $N = 8$, non-resonant harmonic residuals collapse to `<= 1e-15` and 4-bit directional quantization bias drops to `0.0`, while DC ($k = 0$) and resonant ($k = N$) modes survive intact (`1.0` / `0.999999999999995`) until doubled to $2N$ (`1e-15`).
- **`H2` — Stern-Brocot Bounded-Denominator Gear Ratios (`KG-HO-3: PASS`):** Exact-$\mathbb{Q}$ Stern-Brocot rationals dominate uniform/dyadic grids on `32/32` targets (`52.52x` geomean gain at `Q = 256`, `197.79x` at `Q = 1024`), preserve exact unit norm (`0/1` residual) on rational Cayley rotations, and expose `7` prime-smoothness inflated targets at `T_max = 64`.
- **`H3` — Airy Escapement Phase Symmetry on $\mathbb{S}^{d-1}$ (`KG-HO-4: PASS`):** Symmetric impulses yield `0.0` period drift (`3.52e13x` cleaner than asymmetric impulses) and `0.0` sphere norm drift, while early/late asymmetry flips drift sign and a `60/40` split leaks `3.41e-4`.
- **`H4` — Harrison Gridiron Nullspace & Quadratic Middle Temperature Error (`KG-HO-5: HONEST FAIL` -> `PARTIAL`):** Exact-$\mathbb{Q}$ arithmetic proves that a realistic Steel/Brass 2-material gridiron (`L1 = 19/8`, `L2 = 11/8`, exact `0/1` linear drift) retains an irreducible quadratic Middle Temperature Error (`51/8000000000` per $\text{K}^2$). Over `[-20, +40] K`, that exact quadratic term caps 2-material gain over steel at **`2240/51 = 43.92x`** (below our a-priori `100x` threshold) and 5% miscalibration degradation at **`4249/1020 = 4.17x`** (below `10x`). Adding a third material (Cramer nullspace) annihilates both linear and quadratic terms identically (`0/1`), and the isomorphic weight-space check confirms that first-order nullspace projection alone leaves strictly positive second-order curvature drift (`4087/128 > 0`).

## Scope & Reproducibility

- Pure-`Init` Lean `4.36.0` certifies exact $\mathbb{Z}/\mathbb{Q}$ algebraic, combinatorial, and $\mathbb{Z}[i]$ identities (`240/240 []`); floating-point ODE/FFT benchmarks (`H1`/`H3`) live outside the kernel. All runs are CPU-only (`$0.00` spend, no GPU/energy claims).

```bash
cd studies/horology-operators-v1
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags horology_oracle.py > /dev/null
  PYTHONDONTWRITEBYTECODE=1 python3 $flags test_horology.py -v
done
PYTHONDONTWRITEBYTECODE=1 python3 -I -B horology_verify.py --check
sha256sum -c SHA256SUMS
```
