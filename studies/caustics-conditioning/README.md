<!-- SPDX-License-Identifier: Apache-2.0 -->
# What can a single place change?

## Three constructions · N0

**Sharaf al-Dīn al-Ṭūsī.** A cube and a number equal a collection of squares. How large can the number be? In the case of *al-Muʿādalāt* considered here, divide a given length into two parts. Multiply the square of the first by the second. The product is greatest when the first takes two thirds of the length. This decides whether there is a positive solution before one attempts to approximate it. See [Hogendijk on the positive roots](https://doi.org/10.1016/0315-0860(89)90099-2) and the [biographical discussion of the maximum](https://mathshistory.st-andrews.ac.uk/DSB/Al-Tusi_Sharaf.pdf). The argument below leaves open how he found the division into thirds.

**Ibn al-Haytham.** Given the eye and a point on the visible object, where on a spherical mirror will the eye see the point by reflection? The two lines make equal angles with the normal. Which face reflects matters. See [Book V of the *Kitāb al-Manāẓir* in the account of the optical works](https://mathshistory.st-andrews.ac.uk/DSB/Al-Haytham.pdf) and [Smith’s edition and translation of Books IV and V of the Latin *De aspectibus*](https://ircps.org/interpretatio-b/b004/). The calculation here takes a circular section through the centre and the two given points.

**Al-Bīrūnī.** From the summit the line to the horizon touches the Earth. The radius to the point of contact, the line of sight and the distance from summit to centre form a right triangle. The excess of the whole sine over the sine of the complement of the dip corresponds to the height of the mountain. [Baloch, *Beruni and His Experiment at Nandana*, pp. 708–709 and 720–721](https://erdem.gov.tr/tam-metin-pdf/899/eng#page=48) distinguishes the *Taḥdīd* account from the fuller *al-Qānūn al-Masʿūdī* V.7 account. I use the latter reading of $34'$ and $652+1/20$ cubits. The [earlier calculation in this repository](../../polymath-lineage/BAYT_AL_HIKMA_POLYMATH_REPORT.md) uses $652.055$ cubits and considers truncation of the cosine. Keeping $R/h$ separate makes the dependence on the chosen height explicit.

## What changes when the input is stored? · N1

Take the dip of $34'$. The excess in the triangle is just under $49$ millionths of the whole sine. Store the cosine in FP16 and the entire height disappears from the proportion. Take the sine of half the dip, double it and multiply by that sine, and the resulting denominator retains ten bits of relative accuracy. Do the same calculation with two fractional sexagesimal places and the product vanishes. Where we discard the places matters as much as which expression we use.

With the cubic and the mirror even the **number of answers** changes. Each row below occurs in both directions in FP16, FP32 and at each of two through five fractional sexagesimal places. All operations after storing the inputs in these two experiments are exact.

| Quantity counted | Exact input → stored input | What was stored |
|---|---|---|
| Positive roots of $x^3+c=ax^2$ | $2\to0$ and $0\to2$ | Both coefficients |
| Reflections on the concave side | $4\to2$ and $2\to4$ | Coordinates of source and eye |

The [analysis](ANALYSIS.md) derives the thresholds, separates a double reflection point from a triple one and gives the error bounds for the dip. The classical problems and established mathematics are `N0`. Only the choice of witnesses, their joint exact verification and the comparison of precision schedules carry `N1`. The notation, discriminants, stationary paths, perturbations and storage rules belong to this analysis. The historical references are secondary accounts or translations. The calculation makes no claim to reproduce the instruments, working precision or a reported radius.

## Replay

From this directory, with Python 3.12 or later, the standard library and `sha256sum`, run

```sh
sh check.sh
```

[verify.py](verify.py) recomputes [certificate.json](certificate.json) offline. Use `python3 -I -B verify.py --standalone` for the bytes on standard output or `python3 -I -B verify.py --check` for comparison. [test_certificate.py](test_certificate.py) reads just the certificate. It checks the cubic in the original variable, evaluates the optical geometry at five parameters, uses a Sylvester determinant and rational sign changes, and obtains the dip bounds from a different identity for $\pi$. It also rejects eight deliberately altered results. The shell script checks hashes and runs both programs in isolated, optimised isolated and warnings-as-errors isolated modes.

Rational numbers are reduced strings or integers. Arrays of dip results start at one arcminute and end at sixty. A `null` radius error means division by zero. `S2` through `S5` truncate towards zero. The [analysis](ANALYSIS.md) gives the order and units of the other entries.
