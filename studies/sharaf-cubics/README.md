<!-- SPDX-License-Identifier: Apache-2.0 -->
# Sharaf al-Dīn al-Ṭūsī and the positive roots of two cubics

## Stage A. Compare a level with a maximum

Given positive rational coefficients, ask how often a positive magnitude
can attain the level $c$. A negative sign test gives no positive roots,
zero gives one double root, and a positive sign gives two distinct roots.

| Equation | Quantity to maximize | Maximizer $m$ | Maximum | Sign test |
| --- | --- | --- | --- | --- |
| $x^3+c=bx^2$ | $bx^2-x^3$ | $2b/3$ | $4b^3/27$ | $4b^3-27c$ |
| $x^3+c=ax$ | $ax-x^3$ | $\sqrt{a/3}$ | $2m^3$ | $4a^3-27c^2$ |

The first polynomial's discriminant includes a further positive factor
$c$. The second test equals its discriminant. Write $f(x)=ax+bx^2-x^3$
with the absent coefficient set to zero. The elementary identity

$$
f(m)-f(x)=(x-m)^2(x+2m-b)
$$

gives both maxima and shows exactly where equality occurs. The final
factor is strictly positive on the positive axis. It equals $x+b/3$
in the first row and $x+2m$ in the second.
The historical question concerns positive roots. The discriminants,
coordinate changes and proof in natural numbers below are a modern
reconstruction.

[Hogendijk's study of positive roots](https://www.sciencedirect.com/science/article/pii/0315086089900992)
and [the MacTutor biography](https://mathshistory.st-andrews.ac.uk/Biographies/Al-Tusi_Sharaf/)
give the historical context and discuss differing interpretations of how
the maxima were found. [Kalantari and Zaare-Nahandi](https://arxiv.org/abs/2201.13282)
discuss the normalized square case and its relation to the discriminant.
The local Arabic catalogue entry for Roshdi Rashed's edition was consulted
as metadata only (1,721 bytes, SHA-256
`f766d65830fb34f02940bc50313d9287ea56d4385c5e05f29237a124e9f507db`).
No manuscript transcription, date of composition or historical use of
calculus is inferred from that record.

### Exact arithmetic and the irrational peak

In [SharafCubics.lean](SharafCubics.lean) integer identities are homogeneous.
A shared denominator clears a rational identity. The predicate `Apart x m t`
means $t=|x-m|$ and permits zero. The lemmas `square_gap` and `linear_gap`
move negative terms across equality. The former sets $b=3u$ and $m=2u$.
The latter sets $a=3m^2$. To handle arbitrary $a$, including an irrational
peak, `linear_peak` works in the squared coordinate. Put $q=x^2$,
$v=a-q$ where $f(x)$ is nonnegative. Then

$$
4(q+v)^3-27qv^2=(2q-v)^2(q+4v).
$$

Thus the squared maximum is $4a^3/27$, attained exactly at $3q=a$.
The regime decision never requires rounding a square root.

### One isolation algorithm for both equations

Clear coefficient denominators and write $Az^3+C=Bz$ with positive
integers. The linear case uses $z=x$. The square case
$Ax^3+C=Bx^2$ uses $z=1/x$ and exchanges $A,C$.
For $z=X/Y$, let $P=AX^3+CY^3-BXY^2$. The key certificate
`discriminant_gap` is

$$
27C^2 P=(27AC^2-4B^3)X^3+(2BX-3CY)^2(BX+3CY).
$$

The split $s=3C/(2B)$ cancels the square for **every** input.
At the threshold it is the double root. In the strict two-root regime,
$P(s)<0$ in affine coordinates. The initial intervals are
$[C/(2B),s]$ and $[s,s+B]$. Their outside endpoints have positive
residual. Invert and reverse endpoints for the square case.
`isolation` and `square_isolation` preserve the sign brackets at every depth.
With initial integers $(l,w,d)$, evaluate `lower A B C l w d n` to obtain
$p_n$. The current interval is

$$
[p_n,p_n+w]/(2^n d).
$$

The width halves in the $z$ coordinate. In the reciprocal coordinate
the exact width is $2^n d w / (p_n(p_n+w))$. An exact midpoint hit
may remain an endpoint. Zero width is permitted.

For example, after eight steps `example_brackets` gives the following
intervals, written here in reduced form.

| Equation | Smaller root | Larger root |
| --- | --- | --- |
| $x^3+1=3x$ | $[133/384,89/256]$ | $[49/32,395/256]$ |
| $x^3+1=3x^2$ | $[256/395,32/49]$ | $[256/89,384/133]$ |

### What a real root means here

`ZeroName` is a constructive nested-interval representation of a positive
real zero. The lower numerator starts positive, the denominator doubles,
the numerator width is fixed, and the intervals nest. At **every** depth
the two increasing expressions $Az^3+C$ and $Bz$ must have overlapping
interval images. This definition also admits a tangency. Any ordinary
positive real solution can be enclosed this way by dyadic rounding, starting
sufficiently fine. Conversely the diameters go to zero, and polynomial
continuity gives equality at the common point. This interpretation in
standard real analysis is external to the kernel. Lean works entirely
with interval names, without importing a real-number library or assuming
an intermediate value theorem.

* `positive_root_iff` proves existence in both directions. For necessity
  the discriminant obstruction grows cubically in the grid scale, while
  the permitted linear interval error grows only quadratically.
* `LeftOf` asks for a strict rational gap at some common depth, including
  between names with different initial denominators. Names for the same
  point cannot count twice. `two_roots_iff` proves the strict criterion.
  `leaves_split` proves separation even though the initial intervals touch.
* `no_three` excludes three ordered roots. At $x<y<z$, the excess of the
  chord over the cubic at $y$ is $A(y-x)(z-y)(x+y+z)$.
  After clearing denominators this dominates interval error for separated
  names. `unique_at_threshold` uses the same argument at a midpoint.
* `square_criterion` gives the swapped coefficient test. The ordered
  names run from larger to smaller $x$ in the reciprocal chart.

## Stage B. Compare the bare operators

On positive rational inputs the scalar polynomial
$G(x,m)=(x-m)^2(x+2m)$ appears unchanged in
the summand of `cubic_bregman_div` in
[continuum](https://github.com/Foundation-0/continuum/tree/d02c95b9885e0f3af26aae043f353433c181da2f/expedition-synthesis).
For matching vector dimensions $3D(p,q)=\sum_i G(p_i,q_i)$.
The factor three and the positive rational domain matter. The match
covers the linear family's gap when $a=3m^2$ with rational $m$.
For $b=3,m=2,x=1$ the square family's gap is 2, while $G=5$.
There is no unchanged transfer of the full root test or isolator in
the operators inspected. For example, [another bisection in continuum](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/expedition-synthesis/tropical_quotient_sheaf_bridge.py#L978-L988)
tests the number of negative eigenvalues of a shifted matrix. Its
midpoint rule agrees, but its decision predicate differs.

The mathematics is prior art (N0). The repository contribution is a
formalization and verification package (N1 ceiling). Earlier work in
`heritage-exact-operators` includes a depressed-cubic cusp identity and
sample discriminant values. This study proves a classification for all
positive rational inputs and constructs intervals to arbitrary depth.

## Reproduce

Use Lean 4.36.0 and Python 3.10 or later. From this directory run
`./verify.sh`. The proof module uses only the implicit Init import.
`Audit.lean` uses Lean metaprogramming separately to enumerate public
theorems (including generated projection and equation lemmas), collect
transitive axioms and check occurrences of top-level proof parameters
after beta and zeta reduction. It checks syntactic use. It cannot
establish the logical necessity of each assumption.

The audit covers 81 written theorems and 10 generated lemmas, all with
empty axiom sets. It finds 99 top-level proof parameters and zero unused
ones. For `ZeroName` we disable generation of the optional constructor
injectivity and size lemmas. The default constructor injection equality
would introduce propositional extensionality.

The script replays `leanchecker --fresh -v SharafCubics` and compares
three isolated runs of [oracle.py](oracle.py), including optimized mode
and warnings as errors. The oracle implements Sturm variation counts over
`Fraction`, computes the irrational peak residual in the quadratic algebra,
and bisects the original two equations directly. It checks 1,080 cases,
11,552 refinement steps and 11 deliberate faults. It reads no Lean code
or generated fixtures.

For the optional cross-repository check, locate the pinned source file
with `git grep -l '^def cubic_bregman_div(' -- expedition-synthesis` in
the linked revision of continuum. Pass its path to `./verify.sh` or run
`python3 -I -B check_transfer.py FILE`. The script
validates the file hash and extracts only the indicated function. It
checks 15,876 scalar pairs, three vectors, four domain exclusions and
the square-family counterexample. No network access is required.
