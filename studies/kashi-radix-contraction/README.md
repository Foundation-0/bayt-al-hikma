<!-- SPDX-License-Identifier: Apache-2.0 -->
# Where does the last place of the sine come from?

The half of a computed chord ends in `16,30`. Round that half up and we have the **17** recorded for the sine of one degree. One can therefore recover the digit from the sexagesimal operations themselves. And yet both rounding and truncating the mathematical sine give **18**.

## What was divided

The [Samarkand bibliography, item 4](https://www.jphogendijk.nl/samarkand.html) distinguishes the lost *Risālat al-watar wa-l-jayb* from its later witnesses. I used the translated commentary and the editors’ reconstructions in [Rosenfeld and Hogendijk, pp. 40–49, especially nn. 46–49 and 57–61](https://www.jphogendijk.nl/publ/Rosenfeld.pdf#page=9). The local *Miftāḥ al-ḥisāb* catalogue provides no substitute for that text. The two tables have different subjects and different inputs.

Take the radius as 60 parts. Write `a;b,c` for $a+b/60+c/60^2$, with a comma also separating integer places to the left. These are transcriptions of places. The commentary counts minutes, seconds, thirds and higher orders, and raises a place by multiplying by sixty. Thus `45,0` is 2700. The unknown is a length. Lowering the equation by one degree cancels a factor of that nonzero length.

* **Table 1, pp. 41–43.** The commentator solves for the chord $Z$ of two degrees with `Ch 6° = 6;16,49,7,59,8,56,29,40`. Three times the square of the radius times the thing equals the square of the radius times this known chord plus the cube of the thing. Hence $10800 Z=3600\,\mathrm{Ch}\,6^\circ+Z^3$.
* **Table 2, pp. 45–48.** In the calculation attributed to al-Kāshī the thing $Y$ is the Sine itself. With `Sin 3° = 3;8,24,33,59,34,28,14,29` the equation is $2700Y=900\,\mathrm{Sin}\,3^\circ+Y^3$. Its constant is `47,6;8,29,53,37,3,37,15`. The first quotient is 1. Two raised parts remain. Bringing down 6 and adding the cube 1 gives `2,7`, whose division by 45 gives the next digit 2 with remainder 37.

For $DY=A+Y^3$ begin with $p=0$, dividend $v=A$. At place $j=0,1,\ldots$ take $a=\lfloor60^j v/D\rfloor$, subtract $Da/60^j$, and add the **excess** $(p+a/60^j)^3-p^3$ before continuing with the enlarged prefix. The dividend is again $A+p^3-Dp$. This explains why recomputing the whole cube with the original constant gives the same next digit. Adding the whole cube to the running remainder would count part of it twice.

| Quotient | Parts | Minutes | Seconds | Thirds | Fourths | Fifths | Sixths | Sevenths | Eighths | Ninths |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Table 1 chord | 2 | 5 | 39 | 26 | 22 | 29 | 28 | 32 | 52 | 33 |
| Table 2 Sine | 1 | 2 | 49 | 43 | 11 | 14 | 44 | 16 | 19 | 16 |
| Recalculated Sine with bounded input | 1 | 2 | 49 | 43 | 11 | 14 | 44 | 16 | 26 | 18 |

The [certificate](certificate.json) records `[digit, remainder, excess]` in `transmission`. This exact replay recovers the quotient rows. It retains tails that the commentary discusses discarding, so it cannot authenticate every marginal entry or recover the lost author's working precision. Halving the first row gives `1;2,49,43,11,14,44,16,26,16,30`. The reported half is consistent with taking the upper neighbour at the tie. The editors also flag the error in the final digit. The second row already departs in the eighth fractional place of the radius-60 Sine. Even exact arithmetic with that input reproduces the discrepancy.

### How the table entries and circles were used

In al-Bīrūnī’s *al-Qānūn al-Masʿūdī*, Book III, the tabulator takes the remaining arc and the differences opposite the entry and above it. In the passage headed *تدقيق التجييب*, four minutes occur twice as a multiplier. With the remainder counted in minutes, `0;4` is $1/15$. Each multiplication by the remainder and this factor therefore takes a fraction of a quarter-degree interval. The preceding linear instruction uses the correction beside the sine.

The [corpus anchor](../../raw-arabic-scientific-mesh/REPORT.md) matches `al_biruni_qanun_masudi.jsonl` (SHA-256 `9b1a64b861902ba4498670603d46719f02433260f443ca73bf4fd0cc8d605bab`). Count lines from one in the decoded `full_text`. See 9088–9099 for the two rules and 10332–10333 for the quarter degree. The OCR has broken words. I follow [Rashed, *Encyclopedia of the History of Arabic Science*, vol. 2, pp. 58–60, equations (1), (2), (5)](https://islamic-study.org/wp-content/uploads/2023/11/Rashed-R.-Encyclopedia-of-the-History-of-Arabic-Science.-2-Routledge-1996.pdf) for the difference convention and the secondary attribution of a parabolic procedure to Ibn Yūnus. Only the quarter degree is tied to this local passage. The other spacings below are comparison cases. I found no local basis for attributing a decimal division schedule to al-Samawʾal.

[Naṣīr al-Dīn al-Ṭūsī, *Tadhkira* II.11 paragraph 2, trans. Ragep](https://www.davidboeno.org/GROEUVRE/CONIQUES/tusiII11.html) starts with internal tangency. Mark the point of contact on the smaller circle. With half the diameter and twice the contrary motion, it traces the diameter through the original contact, from one endpoint to the other. The local catalogue includes a commentary. The translated lemma supplies the construction.

## The calculation at unit radius

Now write $x=Y/60=Z/120$ for the common mathematical target and $c=\sin 3\theta$. Both ideal equations give $F(x)=3x-4x^3=c$. In the Sine equation the ideal constant is $54000c$. [Earlier work](../exact-zij-krawczyk-huber/README.md) isolates the small root and documents a separate floating-point route to 17. [The contraction study](../../heritage-exact-operators/REPORT.md) and [the proposed rational formalisation](https://github.com/Foundation-0/bayt-al-hikma/pull/28) give relevant interval bounds. Here the question is which grid points survive an update.

For $3^\circ=18^\circ-15^\circ$ the addition identities give

$$
16c=(\sqrt6+\sqrt2)(\sqrt5-1)-(\sqrt6-\sqrt2)\sqrt{10+2\sqrt5}.
$$

Bracket each positive square root with consecutive multiples of $10^{-50}$ by integer square root, taking opposite endpoints in subtraction. The input for $87^\circ$ is $\sqrt{1-c^2}$. Bisect the increasing part of $F$ on a $60^{-22}$ grid. Both input endpoints give the same cell. An independent check uses consecutive alternating sums in Machin’s identity and the sine series. For one degree this gives

`0;01,02,49,43,11,14,44,16,26,18,28,49,20,26,50,41…`.

The excess over the proposed ending 17 lies strictly between $1480/1000$ and $1481/1000$ units of $60^{-10}$. The ten-place integer is **10552802792603178**. The recurrence with the corrected input also returns these first ten digits, then 28 and 49. This prefix agreement is checked at each place. A truncated update need not give a correct new digit in general.

## Contraction, loss of stability and absorption

For $T_c(x)=(c+4x^3)/3$, $T'_c=4x^2$ and $T''_c=8x$. The exact secant factor is $4(x^2+xy+y^2)/3$. Thus every closed symmetric interval of radius $r<1/2$ has sharp Lipschitz constant $q=4r^2$, and is invariant precisely for $|c|\le F(r)$. On the whole open middle branch the derivative is strictly below one but its supremum is one.

For $|c|<1$ there is one attracting middle root. On $(1/2,1)$ the function $F$ decreases from 1 to $-1$, giving a repelling root. Reflection gives the other outer root. For $\sigma=\pm1$,

$$
F(\sigma/2+t)=\sigma-6\sigma t^2-4t^3.
$$

At $c=\sigma$, the middle and same-side outer roots meet at $\sigma/2$ ($\theta=\sigma30^\circ$ on the stated arc). The multiplier is 1, the map curvature is $4\sigma$ and $\partial_c(T_c-x)=1/3$. This is a nondegenerate fold. The positive collision is with the positive outer root, the negative collision with the negative one.

**Error radius.** Suppose an orbit stays in the above interval and each output has additive defect at most $\epsilon$. For the exact root $\alpha$,

$$
|x_j-\alpha|\le q^j|x_0-\alpha|+\epsilon(1-q^j)/(1-q).
$$

Iterate the one-step triangle inequality. The limiting radius $\epsilon/(1-q)$ is optimal given only $q,\epsilon$ (an affine contraction with constant bias attains it). For this cubic there is a sharper exact test. On $[\alpha-r,\alpha+r]$ the largest outward increment of $T$ from $\alpha$ occurs on the side of larger magnitude. Monotonicity gives robust invariance against **all** defects in $[-\epsilon,\epsilon]$ iff

$$
\epsilon\le (1-4\alpha^2)r-4|\alpha|r^2-\tfrac43r^3 .
$$

Equality on the outward endpoint proves necessity. The smallest nonnegative solution of equality gives the tight symmetric radius when it exists. The right side peaks at $r=1/2-|\alpha|$ with value $(1-|c|)/3$. Use $\epsilon=u/2$ for nearest or the conservative $\epsilon=u$ for floor. For one-sided or deterministic errors the grid test below resolves the boundary exactly.

### Which digits can stay fixed?

Set $n=b^k$, $u=1/n$, $b\ge2$, $k\ge1$, and $Q_\beta(t)=u\lfloor nt+\beta\rfloor$. Use $\beta=0$ for floor (truncation on nonnegative inputs) and $\beta=1/2$ for nearest, ties towards positive infinity. Put $F_i=F(iu)$. Then

$$
Q_\beta(T_c(iu))=iu\iff F_i-3\beta u\le c<F_i+3(1-\beta)u.
$$

This is the defining cell inequality multiplied by three. For truncation towards zero on a signed grid reflect the positive rule at negative indices and use $|c|<3u$ at zero. For ties to even include both endpoints for even indices, neither for odd ones.

On $-m\le i\le m$, $m=\lfloor n/2\rfloor$, count the indices with

$$
c-3(1-\beta)u<F_i\le c+3\beta u.
$$

They are consecutive since $F$ increases. Two upper-bound searches give the first and last, $a,z$. If nonempty, the **exact** maximum distance of a lock from $\alpha$ is $\max(|au-\alpha|,|zu-\alpha|)$. There is a unique lock iff $a=z$. Equivalently a candidate must pass its own test and both existing neighbours must fail theirs. A unique lock need not be the correctly rounded root. To conclude global attraction on a finite grid interval, check that both endpoint images lie inside it. This matters for directed rounding and for odd $n$.

The map is nondecreasing. After the first step each orbit continues in that direction by induction, so a finite invariant chain reaches a lock and a two-cycle is impossible even without invariance. Two fixed indices retain distinct initial states forever. To test whether the fixed cells on either side of a fold touch across the grid, take $i=m,j=m+1$ at the positive fold, or their negatives at the other. The exact joint window is

$$
\max(F_i,F_j)-3\beta u\le c<\min(F_i,F_j)+3(1-\beta)u.
$$

This tests adjacency, without implying that two basins become one. For even $n$ near the positive fold $F_m=1$, $F_{m+1}=1-6u^2-4u^3$. The nearest window starts at $1-3u/2$ when nonempty. Floor cannot lock the peak below 1. At $c=1$ the inner nearest locks at distance $t$ from the peak satisfy $6t^2-4t^3<3u/2$. The span is of order $\sqrt u$, with grid spacing $u$. Neither the local multiplier nor a single distance from the fold decides uniqueness. At $n=10$, floor has two central locks at $c=4/5$, one at $9/10$ and three at 1.

### What a guard place protects

These are specified arithmetic experiments. The historical quotient uses a shifted divisor. To test ordinary division by 45 in unit coordinates write $T_c(p)=(15c+60p^3)/45$. At each of the ten corrected prefixes $p$ **before** extending, floor $c$, $p^2$, the stored square times $p$, and the final division to $10+g$ places. Scaling by integers and addition are exact. Compare with the exact operations on that same prefix, floored to ten places. `ten_place_errors[g]` lists every nonzero `[step, quantity, signed error]` in last places.

| Extra places | Incorrect quotients | Incorrect undivided sums |
|---:|---|---|
| 0 | 6, 8, 10 | 1–10 |
| 1 | none | 6, 8, 9 |
| 2 | none | 6 |
| 3 | none | none |

Thus **one** extra place suffices and is necessary for the quotient, square, cube and $4p^3$ together. **Three** are necessary and sufficient if both scaled terms and their sum must also agree. With zero guards the wrong quotient at step ten changes the next digit. Success means the emitted digit is right at each step, so induction justifies reusing the reference prefixes. For larger widths nested floors of these nonnegative operations increase towards the exact expressions, so agreement persists. No number of working places repairs a wrong input. Even the exact chord and Sine recurrences need not produce mutually consistent rounded prefixes.

**Return to the raised divisor.** At radius 60 the ten unit places become parts and nine fractional places. In `raised_errors` we repeat the comparison with the Sine stored at $9+g$ places. Floor the square, the cube formed from it, the division of $900\,\mathrm{Sin}\,3^\circ+Y^3$ by 45, then the shift down one place, all at this same working precision. Compare each with its full-precision counterpart floored to nine places, including the constant and the undivided sum.

| Input | Minimum $g$ for the shifted result | For the quotient before shifting | For all intermediates |
|---|---:|---:|---:|
| Table 2 as transmitted | 0 | 0 | 1 |
| Corrected interval | 0 | 3 | 3 |

For the transmitted input the unguarded cube loses one last place at steps 9 and 10. With the corrected input even two guards leave the unshifted quotient one low at step 6. The shift absorbs that error. These are minima for a fixed working width throughout the prefix calculation. They do not establish how many places any historical calculator kept.

A different experiment fixes the working grid for the entire orbit from zero. **Fused** rounds only $T_c$. **Staged** stores $c$, $p^2$, the product of the stored square with $p$, and the final $(c+4p^3)/3$, each by the specified rule. Both endpoints of the radical bracket give identical paths. After stabilisation apply the same rule to ten places. Errors below are signed differences from the ten-place target, in units of $60^{-10}$. The three entries use $g=0,1,2$. The count belongs to the fused map at $g=0$.

| Arc | Rule | Central locks | Fused errors | Staged errors |
|---|---|---:|---|---|
| 1° | floor | 1 | 0, 0, 0 | −1, 0, 0 |
| 1° | nearest | 1 | 0, 0, 0 | 0, 0, 0 |
| 29° | floor | 17 | −16, 0, 0 | −45, −1, 0 |
| 29° | nearest | 16 | −8, −1, 0 | −12, −1, 0 |

In `branches` each run stores `[strict updates, error]`. The approach from below selects the least accessible lock. No choice of one guard count describes all four experiments.

## How many places can the carry occupy?

Take $k\ge1$ unsigned integer coefficients in $[0,b^d-1]$, $d\ge1$. Measure exponents from the least, so $\min s_i=0$ and $f=\max s_i$. Every contribution is increasing in its coefficient. Setting them all to maximum attains

$$
M=(b^d-1)\sum_i b^{s_i},\qquad
D_b=\lfloor\log_b M\rfloor+1=d+f+g_b.
$$

This is the first width with $M<b^{D_b}$. One largest shift gives $M\ge b^{d+f-1}$ and the sum is strictly below $kb^{d+f}$. Thus $0\le g_b\le h=\lceil\log_b k\rceil$. Integer divisions implement the width without logarithms.

* For $k=1$ both bounds coincide. Otherwise put one term at $f$ and the rest at zero. Taking $b^f>(k-1)(b^d-1)$ gives $g_b=0$.
* Equal shifts maximise $M/b^{d+f}$. The upper bound is attainable at given $b,d,k$ **iff** $k(1-b^{-d})\ge b^{h-1}$. This holds for sufficiently large $d$ at every fixed $b,k>1$, and for $k=b^h$. But $b=2,d=1,k=3$ gives maximum 3 with equal shifts, only one extra bit. This disproves unconditional attainment for every prescribed width.

For a ten-place numerator $N=\sum a_i b^i$, expand $4N^3$ into four copies of the 1,000 terms $a_i a_j a_\ell b^{i+j+\ell}$. Their shifts reach 27. Allocate each product the digit length of $(b-1)^3$. The general bound on these padded coefficients and the actual attainable maximum $4(b^{10}-1)^3$ give the following widths.

| Radix | Product digits | Extra high places over product digits + 27 | Total digits in both calculations |
|---:|---:|---:|---:|
| 2 | 1 | 4 | 32 |
| 10 | 3 | 1 | 31 |
| 60 | 3 | 1 | 31 |

The verifier sums equal-power coefficients and folds them from high to low by $H\gets bH+A_j$. Positivity bounds each intermediate by the final integer. At 60 it checks the corrected ten-place numerator against direct cubing. The one high place prevents overflow for the full input range. The denominator is $b^{30}$ and throwing away low places is a separate operation. This is a modern implementation of the cube, with no attribution of Horner evaluation to the commentator.

## When does a finer sine table help?

Take three consecutive values $y_-,y_0,y_+$, step $h$ radians and $0\le t\le1$ from the centre towards the next entry. Write $d_-=y_0-y_-$, $d_+=y_+-y_0$, $L=y_0+td_+$. Distinguish the three-node parabola $P$ used here for comparison from the reading $B$ of the *Qānūn* procedure above.

$$
P=L+\tfrac12t(1-t)(d_--d_+),\qquad
B=y_0+t[d_-+t(d_+-d_-)]=2P-L.
$$

The factor of two has a consequence. On the data $1,0,1$ at $-1,0,1$ and $t=1/2$, the results $L,P,B$ are $1/2,1/4,0$. Merely using a difference of differences does not guarantee cubic order of the remainder. No identity between every historical parabolic rule and this choice of nodes is assumed.

For a step of $m$ arcminutes put $H=22m/(7\cdot10800)>h$ using $\pi<22/7$. All derivatives of the unit sine have magnitude at most one. The linear remainder has factor $h^2t(1-t)/2$. The quadratic remainder has factor $h^3t(1-t^2)/6$, maximised at $1/\sqrt3$. Since $265^2<3\cdot153^2$, use the rational bounds

$$
A=H^2/8,\qquad C=17H^3/265.
$$

The nodal weights sum to one. The only potentially negative weight, at the preceding entry, is $0,-t(1-t)/2,-t(1-t)$ respectively. The maximum sums of absolute weights are therefore $1,5/4,3/2$. If recorded ordinates have error at most $\eta$ and subsequent arithmetic is exact, then

| Rule | Absolute error bound |
|---|---|
| $L$ | $A+\eta$ |
| $P$ | $C+5\eta/4$ |
| $B$ | $A+2C+3\eta/2$ |

For $B$ apply the triangle inequality to $2P-L$ on exact data. The noise factors are sharp for arbitrary bounded perturbations. The combined bounds need not be attained. Set $\eta=b^{-k}/2$ for nearest, or use $b^{-k}$ conservatively for truncation. A final rounding costs another $\eta$ if required. For nearest the bound for $P$ beats that for $L$ precisely when $8b^k(A-C)>1$.

| Step | First $k$ favouring $P$ in base 2 | Base 10 | Base 60 | First base-60 $k$ with rounding contribution at most analytic bound, $L,P,B$ |
|---|---:|---:|---:|---|
| 1° | 12 | 4 | 2 | 3, 4, 3 |
| 15′ | 16 | 5 | 3 | 3, 5, 4 |
| 1′ | 24 | 8 | 4 | 5, 7, 5 |

`radices` records the fractions, the analogous thresholds for all three bases and total bounds at four places. The comparison applies where the three entries exist. It does not require extrapolating across the beginning of a table.

## Which rotation is doubled?

Let $R>r>0$ be the outer and inner radii. Measure the carrier angle $\theta$ at nonzero constant speed and let $\lambda$ be the inner angular speed **relative to the carrier**, divided by the carrier speed. Start along the common contact radius. The marked point is

$$
(R-r)(\cos\theta,\sin\theta)+r(\cos(w\theta),\sin(w\theta)),\qquad w=1+\lambda.
$$

For zero transverse displacement at all times its first and third derivatives at zero require $R-r+rw=R-r+rw^3=0$. Thus $w<0$ and $w^3=w$, forcing $w=-1$, $r/R=1/2$ and $\lambda=-2$. Conversely these values give $(R\cos\theta,0)$. The absolute frequency ratio is $-1$.

Write $U(\theta)=aI+sJ$ with $J$ a quarter turn, $J^T=-J$, $J^2=-I$, $a=\cos\theta$, $s=\sin\theta$. Then $U^TU=(a^2+s^2)I=I$ and $U(\theta)+U(-\theta)=2aI$. This sum preserves every line. The contact radius selects one line for the trajectory. The matrix itself has rank two unless $a=0$, when it vanishes.

With stored values $\hat a,\hat s$ and exact sign reversal, the transverse error remains **zero**, radial error is at most $R\eta$ and the orthogonality defect is $(\hat a^2+\hat s^2-1)I$. Its scalar magnitude is at most $2\eta(|a|+|s|)+2\eta^2$. With separate signed lookups the exact transverse error is $R(e_++e_-)/2$, hence at most $R\eta$ in the independent error model. For the same lattice and deterministic quantiser it is more specific.

* Nearest with ties up gives zero except at half-grid sines, where it gives $Ru/2$. Odd rounding, including ties to even, cancels exactly.
* Floor gives $-Ru/2$ off-grid and zero on-grid, by adding the two floors. Truncation towards zero is odd.

These statements concern direct evaluation. Repeated multiplication of rounded rotation matrices would require a separate accumulation analysis.

## Reproduce

Run `sh check.sh` from this directory on Linux with Python 3.12 and the standard library. [The verifier](verify_radix.py) emits canonical bytes with `--standalone` and checks the committed [certificate](certificate.json) by default. [The tests](test_radix.py) independently evaluate the sine series, full dividends, grid points, trajectories, carry maxima and interpolation thresholds. The analytic arguments above cover the general statements. The finite witnesses and bounds use integers and rational numbers throughout. The historical methods and underlying mathematics are prior work. The contribution here is the reproducible comparison.
