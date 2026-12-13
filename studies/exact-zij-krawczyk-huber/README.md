# What can one digit in a zīj tell us?

The [Samarkand calculation](../../veins-and-branches/BAYT_AL_HIKMA_VEINS_AND_BRANCHES_REPORT.md) reports agreement through nine places of al-Kāshī’s sine. At the tenth place, extracting digits in binary64 reproduces the discrepancy.

| Quantity | Sexagesimal value |
| --- | --- |
| Unit sine, first 16 fractional places | `0;01,02,49,43,11,14,44,16,26,18,28,49,20,26,50,41` |
| Unit sine, nearest ten places | `0;01,02,49,43,11,14,44,16,26,18` |
| Radius 60, nearest ten places | `1;02,49,43,11,14,44,16,26,18,29` |
| [Comparison value in this repository](../../veins-and-branches/bayt_al_hikma_veins_certifier.py#L1128) | `0;01,02,49,43,11,14,44,16,26,17` |

At unit radius the exact sine exceeds the comparison value by more than 1.480 and less than 1.481 units of $60^{-10}$. Neither truncation nor rounding the exact sine gives 17. Arithmetic alone cannot tell us how that value entered the record.

This companion starts from the cubic of the *Risālat al-Watar wa-l-Jayb* as described in the earlier study and [the contraction witnesses](../exact-classical-harmonic-optical-contraction-witnesses/REPORT.md). It treats the Ptolemaic eccentric and equant geometries as mathematical models for questions about the zīj tradition of al-Battānī and Ibn Yūnus. The [corpus report](../../raw-arabic-scientific-mesh/REPORT.md) identifies al-Battānī’s *Al-Zīj al-Ṣābiʾ*. Here we ask how well second differences, in the tradition of al-Bīrūnī, can control errors between entries.

Every table below is calculated. We chose the eccentricities, substitutions and frequencies for this experiment. No manuscript readings or transcribed values from Ulugh Beg’s tables enter the calculation. The historical methods are prior art (N0).

## Reproduce offline

From the repository root, run

```sh
sh studies/exact-zij-krawczyk-huber/check.sh
```

The script needs Python 3.11+ with its standard library and GCC with the address and undefined behaviour sanitisers on Linux. It compares three isolated Python modes with the committed [certificate](certificate.json) and [per-fit results](results.tsv). Run `python3 -I -B verify.py OUTPUT` from this directory with a fresh output directory name to retain the generated inputs. The proof uses integers and fractions. The only floating-point operations under study are the separate hardware diagnostics in [digits.c](digits.c).

Each of the optimised and sanitised C11 builds replays the nine updates by base-60 convolution, the two binary64 examples, 729 interpolants by Lagrange weights, and the fits and calibration from integer nodes. Python supplies the certified starting digits and nodes. The polynomial and analytic proofs run in Python. The timed region in [engine.c](engine.c) includes the fits, assignment sampling, scoring and Holm adjustment. It counts **120,000 complete random assignments**, each scored for all five methods, against a floor of 500,000 assignments per CPU second. It excludes input, output and the proofs. Timings stay out of the deterministic files.

## Which root?

Put $s=\sin 3^\circ$, $x=\sin 1^\circ$, $S_3(t)=3t-4t^3$, $S_5(t)=5t-20t^3+16t^5$ and $A(t)=1-16t^2+16t^4$. Since $A(\sin 15^\circ)=0$, [cubic.py](cubic.py) forms

$$
P_{16}(t)=\frac{A(S_5(t))}{A(t)}, \qquad P_{48}(t)=P_{16}(S_3(t)).
$$

The division is exact in $\mathbb Z[t]$. The degrees 8 and 24 apply to the **squares** of the sines. Indeed $s=\cos87^\circ$ and $x=\cos89^\circ$ come from primitive roots of unity of orders 120 and 360. The real subfield degrees are $\varphi(n)/2=16,48$. Doubling the angles gives orders 60 and 180.

We identify $s$ independently by enclosing $\sin(18^\circ-15^\circ)$ with integer square roots. Its numerator over 16 is

$$
(\sqrt6+\sqrt2)(\sqrt5-1)-(\sqrt6-\sqrt2)\sqrt{10+2\sqrt5}.
$$

$A$ decreases and stays positive on $[0,1/16]$. On $[0,7/400]$, $S_3$ increases, and $0<x<\pi/180<7/400$. The image of the isolated $x$ cell lies inside the isolated $s$ cell, and $S_3(x)$ is a root of $P_{16}$. This selects the small branch of $4x^3-3x+s=0$.

| Unknown | Cell width | Sturm variations at zero, cell left, cell right, domain end |
| --- | --- | --- |
| $s$ | $60^{-20}$ | 8, 8, 7, 7 |
| $x$ | $60^{-24}$ | 24, 24, 23, 23 |

For each cell $I$, midpoint $m$ and $Y=1/P'(m)$, interval Horner evaluation gives $D\supseteq P'(I)$. We require $\sup|1-YD|<1$ and strict inclusion

$$
m-YP(m)+(1-YD)(I-m)\subset\operatorname{int}(I).
$$

The certificate retains outward bounds on this Krawczyk image. Independent sine series enclose both algebraic cells.

For $T(x)=(s+4x^3)/3$, the interval $[0,B]$ with $B=7/400$ maps into itself. Its exact uniform derivative bound is $L=4B^2=49/40000<1/800$. Starting at zero gives ideal error at most $BL^k$. Taking the lower 20-place endpoint of $s$ and flooring every update to 16 places instead gives

$$
0\le x-q_k\le BL^k+
(60^{-20}/3+60^{-16})\frac{1-L^k}{1-L}.
$$

The code checks the recurrence at every step. At step nine the whole error interval shares the first 14 digits.

### Two ways to lose a place

* Convert the certified unit sine to nearest-even binary64. Multiply by 60 and retain the fractional part nine times. The next product is exactly `75142572765/4294967296`, which rounds to 17. The true tenth-place product after removing the prefix is between 18.480 and 18.481.
* Add $12/60^{10}$ to the unit sine, then scale by $60^9$. The exact result lies strictly above $175880046543386+1/2$ by less than $1/100$. Binary64 rounds onto the tie and nearest-even selects the lower integer. The ninth digit becomes 26 where the exact calculation gives 27.

[The rational simulator](cubic.py) rounds each operation to the binary lattice. The C diagnostic converts the ninth iterate independently by doubling and checks the hardware results against that simulation.

## From eccentric anomaly to a table entry

With the observer at the origin, take a unit circle centred at $(e,0)$, the equant at $(2e,0)$ and the point $(e+\cos E,\sin E)$. For $0\le E\le180^\circ$ write

$$
C(E)=\arctan\frac{e\sin E}{1+e\cos E},\quad
v=E-C(E),\quad M=E+C(180^\circ-E).
$$

Here $E$ is the eccentric anomaly, $v$ the apparent longitude and $M$ the mean angle from the equant. We tabulate the positive corrections $E-v$ and $M-v$. This isolates the eccentric geometry from any epicycle or fitted epoch.

For $e=1/24$ and $M$ equal to 30°, 60°, 120° or 150°, put $\sigma=\operatorname{sign}(\cos M)$ and $t=|\cos E-e|$. Project the ray from the equant onto the horizontal axis to obtain

$$
\cos^2 M\,(1-e^2-2\sigma e t)-t^2=0,
\qquad 0<t<1-\sigma e.
$$

Sturm and Krawczyk isolate $t$ before we restore its sign. Decreasing cosine brackets $E$ by bisection. The derivatives of $M$ and $v$ have positive numerators $1\mp e\cos E$ and positive denominators $1\mp2e\cos E+e^2$. We check that the forward mean straddles the prescribed angle and that both endpoints round to the same nine places for $E,v,M-v$.

### Continuous error of second differences

[interpolation.py](interpolation.py) uses consecutive alternating sums for sine and arctangent, $\pi=16\arctan(1/5)-4\arctan(1/239)$, and outward rounding to a $2^{-96}$ lattice. Each tabular ordinate is certified to round unambiguously to six fractional places. In cell $i$ take the three nodes beginning at $j=\min(i,180/h-2)$, and $t=E/h-j$. Interpolate with $y_j+t\Delta y_j+t(t-1)\Delta^2 y_j/2$.

For $r=h\pi/180$ and a bound $D_3$ on the third derivative with respect to radians, the absolute error over the entire domain is at most

$$
\frac{D_3r^3}{9\sqrt3}+\frac{5}{8\cdot60^6}.
$$

The nodal product has maximum $2/(3\sqrt3)$ on $[0,2]$. The absolute Lagrange weights sum to $1+t(1-t)\le5/4$ on $[0,1]$ and reflect on the other half. This accounts for node rounding even where a weight is negative.

The unit sine and radius-60 chord $120\sin(E/2)$ give $D_3=1,15$. For $z=e\exp(iE)$ the third derivative of $\arg(1+z)$ in radians is $-\Re[z(1-z)/(1+z)^3]$. Adding the reflected correction gives $-2\Re[z(1+6z^2+z^4)/(1-z^2)^3]$. Thus the two degree-valued corrections admit bounds

$$
\frac{180}{\pi}\frac{e(1+e)}{(1-e)^3},\qquad
\frac{180}{\pi}\frac{2e(1+6e^2+e^4)}{(1-e^2)^3}.
$$

Each interval below encloses the supremum in fifths ($60^{-5}$ of the output unit) for $e=1/24$. The lower limit comes from one rational witness and the upper limit from the continuous bound, both rounded outwards.

| Table | 1° | 15′ |
| --- | --- | --- |
| Unit sine | [265.134484, 265.217896] | [4.143731, 4.154284] |
| Chord | [3977.347245, 3978.122606] | [62.150794, 62.168420] |
| $E-v$ | [749.064567, 749.345632] | [11.711370, 11.718780] |
| $M-v$ | [1285.759957, 1286.164104] | [20.092089, 20.106569] |

**A midpoint check misses an error.** At a midpoint the nodal product is $3/8$, so the first term becomes $D_3r^3/16$. With the deliberately chosen $e=1/238$ and $h=15′$, this gives a ceiling of 0.998836 fifths for $C$. All 720 midpoint evaluations give at most 0.995102. Yet at $5037/28$ degrees the last stencil has $t=11/7$ and the error lies in $[1.016548,1.016549]$ fifths.

## What a controlled copy error looks like

[regression.py](regression.py) takes six calculated columns in order, indexed from zero.

| Index | Ordinate | Eccentricity |
| --- | --- | --- |
| 0 | $60\sin E$ | — |
| 1 | $120\sin(E/2)$ | — |
| 2, 3 | $E-v$ | $1/24$, $1/30$ |
| 4 | $M$ | $1/32$ |
| 5 | $M-v$ | $1/24$ |

Every response is the difference between a synthetic entry and its certified reference, in units of $60^{-6}$. For column $j$ and retained row $i=0,\ldots,39$, add $7+i+((7i+3j)\bmod5)-2$ to the nearest six-place reference. This imposes a known intercept of 7, slope of 1 and deterministic jitter of at most two units. The predictor is row index. We estimate the drift in the copy, keeping the astronomical parameters fixed.

Scan angles $k/4$ degrees for $k=1,\ldots,720$ in order. Retain the first 40 eligible rows per column **before** assigning any corruption. A row is eligible if the sixth or, failing that, the fifth digit permits one of the abjad-style substitutions 10 ↔ 50 (ي ↔ ن), 3 ↔ 8 (ج ↔ ح), 20 ↔ 40 (ك ↔ م). The pairs encode possible single-digit changes. Their use here makes no claim about the frequency or palaeographic cause of any confusion. Each selected row undergoes exactly one substitution. The target population is conditional on eligibility.

### Estimation and breakdown

Each fit flags an entry when its absolute residual exceeds four sixth-place units. OLS solves the normal equations. Least absolute deviations (LAD) minimises the sum of absolute residuals over lines through pairs of rows, keeping the first minimiser in lexicographic pair order. A minimum occurs at a vertex because this loss is coercive, convex and piecewise linear. Theil–Sen takes the median pair slope and then the median intercept, averaging the two middle order statistics in each case.

Both Huber fits start at Theil–Sen. [fits.h](fits.h) solves for the active quadratic pieces, clipping the other scores at ±2. A solution must have both weighted scores exactly zero and at least two distinct rows strictly inside the cutoff. Convexity and positive local curvature then give a unique minimum. The solver fails closed on singularity, lack of this certificate or exhaustion of 80 steps.

To see what survives **arbitrary replacement of 25% of the responses**, hold the 40 predictors fixed.

* Theil–Sen retains 435 of 780 clean slopes at ten replacements and 406 at eleven. Both counts exceed half. The median intercept also remains bounded. At twelve replacements the rightmost twelve responses can be set to $Ti$ with $T$ tending to infinity. All 402 slopes touching a replacement diverge. Breakdown occurs at 12/40.
* Ordinary Huber reaches equality at ten. On a clean line, add $T(i-9.5)$ to its last ten responses. Perturbing the fitted line by $t(i-9.5)$ for $4\le t\le T-4$ leaves the first and last ten scores at +2 and the middle twenty at −2. Both moments vanish along the entire segment of minimisers.
* Give rows 10 through 29 weight 5 and the other rows weight 4. For any nonzero affine perturbation $h$, let $R_m$ be the maximum share of $\sum_i w_i|h(i)|$ carried by $m$ rows, maximised over $h$. It suffices to test constants and $h(i)=i-u$ at integer knots $u=0,\ldots,39$. For each subset the numerator and denominator are affine between knots, so the quotient is monotone or constant there. The limits at infinity are the constant case. Sorting the masses gives $R_{10}=1001/2150<1/2$ and $R_{11}=543/1075>1/2$.

Indeed, Huber loss with cutoff 2 is 2-Lipschitz and bounded below by $2|r|-2$. Relative to a fixed line the total loss increase is at least $2(1-2R_m)\sum_i w_i|h(i)|$ minus a constant depending only on clean data and the line. Hence all weighted minimisers remain bounded at ten replacements. At eleven, replace the maximising subset by $Th(i)$. The loss at that line grows strictly more slowly than on any bounded set of coefficients. Breakdown occurs at 11/40. These are properties of the mathematical estimators under vertical contamination. They give no leverage guarantee and no promise of solver convergence on arbitrary inputs.

### What the permutations test

For each column and $m=4,10$, draw $m$ distinct labels uniformly. SplitMix64 starts at $100j+m$ for the observed assignment and $2^{63}+100j+m$ for the null stream. Rejection before reduction modulo 40 avoids residue bias. Drawing the first $m$ distinct labels suffices to permute the binary assignment. The two rates use separate assignments.

Under the sharp null that assignment leaves a method’s flags unchanged, hold its flags fixed and compare the observed overlap to **10,000 permutations**. The five methods share each permuted assignment. These draws calibrate enrichment of flags among assigned rows. There are twelve corrupted columns, with one fit per method per column and rate. For $b$ overlaps at least as large as observed use $(1+b)/10001$, then apply Holm at $1/20$ across all 60 tests. [results.tsv](results.tsv) also gives each unadjusted hypergeometric upper tail exactly. Bit $i$ in each hexadecimal mask refers to retained row $i$. The null hash checks replay order. In the generated `nodes.txt`, each block of 40 lines gives the quarter-degree index and the reference in sixths. The two absolute errors in the certificate are maxima over columns for the intercept and slope respectively. The error rates below pool counts across the six columns at each rate. Holm controls the family of association tests, without an entrywise guarantee.

| Changed | Fit | Recall | Precision | False alarm | Holm rejections |
| --- | --- | --- | --- | --- | --- |
| 4/40 | OLS | 23/24 | 23/217 | 97/108 | 0/6 |
| 4/40 | Each of LAD, Theil–Sen, Huber, weighted Huber | 11/12 | 1 | 0 | 5/6 |
| 10/40 | OLS | 1 | 10/39 | 29/30 | 0/6 |
| 10/40 | LAD and Theil–Sen, each | 13/15 | 1 | 0 | 6/6 |
| 10/40 | Huber and weighted Huber, each | 9/10 | 1 | 0 | 6/6 |

Theil–Sen recovered both drift coefficients exactly in all six 10% cases. At 25%, the largest absolute slope errors were $1/22$ for Theil–Sen and $9926/224877$ for weighted Huber. The latter missed six of 60 planted changes. In column 3 at 10%, each robust fit found only two of four changes and the Holm value rose to $1152/10001$. The smallest digit swap moves a sixth-place entry by five units, so even two units of jitter can make it hard to distinguish from a clean entry.
