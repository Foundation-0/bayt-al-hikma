# Historical Operators: Nine Lineages & Exact-Arithmetic Transfers

A zero-float, pure-stdlib verification suite certifying **9 global historical
mathematical lineages** in exact integer / rational arithmetic, **4 concrete
modern algorithmic & proof transfers**, and **6 adversarial failure ceilings**.

## Files

| File | Purpose |
| :--- | :--- |
| `verify_bayt_historical_operators_transfer.py` | Self-contained oracle (Python 3 stdlib only). Emits canonical JSON; exits non-zero on any failure. |
| `BAYT_HISTORICAL_OPERATORS_TRANSFER_REPORT.md` | Full certified results, receipts, and adversarial ceilings. |
| `SHA256SUMS.txt` | Pinned SHA-256 digests of the files above. |

## Quick start

```bash
python3 -I -B verify_bayt_historical_operators_transfer.py
python3 -I -O -B verify_bayt_historical_operators_transfer.py
python3 -I -B -W error verify_bayt_historical_operators_transfer.py
```

All three modes exit `0` with empty stderr and **byte-identical stdout**
(SHA-256 `622247af7a59e89a94723886fdb93aadb040ce1ed9343e289bdffa1a0f6a92a6`),
reporting **13/13 checks PASS** and **6/6 traps FIRED**. The verifier contains
**0 float literals, 0 `float()` calls, and 0 bare `assert`s** (AST-verified).

## The 9 executable pure-integer / exact-rational lineages

1. **Bharatiya Ganita** — Aryabhata *Kuttaka* (`29x-17y=5 -> (16,27)`), Bhaskara II
   *Chakravala* Pell units for `D=61` (`x=1766319049`) and `D=109` (15-digit), and
   Madhava *antya-samskara* rational tail corrections `R_1..R_4`.
2. **Riyaziyat** — al-Kashi's pure-`isqrt` 824,633,720,832-gon certifying a 20-digit
   pi interval of width `<= 2` ulps at `10^20`, plus al-Samaw'al exact Laurent
   polynomial division and square-root extraction in `Q[x, x^-1]`.
3. **Suanxue / Shuxue** — *Jiuzhang* *Fangcheng* elimination (millet problem
   `(37/4, 17/4, 11/4)`), Qin Jiushao's non-coprime *Da Yan* *dingmu* reduction
   (`[4,9,5]`, `lcm=180`, `x=173`), and *Tianyuanshu* Sylvester resultants `(0, 24)`.
4. **Wasan** — Seki's permutation determinant (matching Bareiss on 3x3..5x5),
   Bernoulli numbers `B_2=1/6, B_4=-1/30, B_6=1/42` with Faulhaber identities, and
   22 integral Apollonian circle-curvature quadruples satisfying Descartes' `Q == 0`.
5. **Toan Hoc** — Luong The Vinh's combinatorial pile sums (exact for `n=1..50`,
   `Delta^3 == (1,2)`) and exact frustum mensuration by cone difference.
6. **Reh-Aha & Nikkassu** — Rhind papyrus unit-fraction decomposition (`2/(2k+1)`,
   50/50) and all **15/15 Plimpton 322** triples generated from 5-smooth `(p, q)`
   pairs with terminating base-60 reciprocals.
7. **Khipu-Yupana & Tupu-Chakana** — carryless Zeckendorf Fibonacci register
   addition (**1000/1000** exact, no long carry chains) and *Khipu* top-cord
   checksum with weighted parity knots recovering **16/16** single-cord errors.
8. **Sona / Hisab / Oware-Ayo** — Chokwe *Lusona* mirror-grid monoid matching
   `gcd(m, n)` components on **144/144** grids, plus Oware modular sowing
   conservation, full-lap shift, and exact ring period.
9. **Quadrivium / Mathematike** — 53-TET continued-fraction temperament
   (`3^53/2^84` comma, >6x tighter than the 12-TET Pythagorean comma) and
   Archimedes' exact 96-gon proof of `3 + 10/71 < pi < 3 + 1/7`.

## The 4 modern algorithmic & proof transfers

- **X01 — RRNS single-channel error correction.** *Da Yan* CRT + *Khipu* checksum
  reasoning proves the sharp Mandelbaum-Watson threshold: check primes
  `[257, 263] > 251` give `d_min = 3` and **50/50 (100%)** bit-exact recovery,
  while `[157, 163] < 251` aliases on the boundary (**48/50**).
- **X02 — Convergence acceleration.** Madhava `R_1..R_4` corrections jump the
  Leibniz tail error from `O(N^-1)` to `O(N^-9)`; at `N=50` the exact rational
  gain reaches **1.75e13x** for `R_4`.
- **X03 — Eulerian tour repair.** Exactly `g-1` *Sona* mirror bridges merge `g`
  non-coprime multi-component splits into **1** closed Eulerian tour (5/5 cases).
- **X04 — Exact NTT & Chebyshev structure.** A 5-smooth `N=60` mixed-radix NTT
  mod `241` matches naive convolution with **0 drift** (361 vs 3600 MACs =
  **9.97x**, Parseval = `126 mod 241`), and Chakravala Pell units satisfy
  `x_k = T_k(x_1)` exactly.

## The 6 adversarial failure ceilings (all fired)

| Trap | Ceiling demonstrated |
| :--- | :--- |
| `T01` | Egyptian greedy `5/121` blows up to a 25-digit denominator (>4.2e21x vs optimal `363`). |
| `T02` | Raw *Lusona* splits into `gcd(m,n) > 1` cycles without mirror bridges. |
| `T03` | Naive 8x8 *Fangcheng* swells to 532 bits vs 33 bits under Bareiss (16x). |
| `T04` | *Chakravala* regulator spike: `D=60` (2d) -> `D=61` (10d), `D=108` (4d) -> `D=109` (15d). |
| `T05` | Inconsistent non-coprime CRT (`gcd=3` system) rejected fail-closed. |
| `T06` | Wrong-sign `-R_3(50)` worsens error ~2x instead of gaining 2.79e10x. |

See `BAYT_HISTORICAL_OPERATORS_TRANSFER_REPORT.md` for the full certified tables.
