<!-- SPDX-License-Identifier: Apache-2.0 -->
# Where the answers meet

The [three constructions and their sources](README.md) come first. Here I use modern coordinates and analysis throughout. The proofs concern real lengths and angles. The finite certificates use rational coefficients, rational enclosures and integer comparisons. Counting real roots over a rational input does not require the roots themselves to be rational.

## The largest admissible number

Write the given length as $a>0$ and the number as $c>0$. A positive solution of $x^3+c=ax^2$ lies strictly between $0$ and $a$. Put $f(x)=x^2(a-x)$. The identity

$$
M-f(x)=(x-2a/3)^2(x+a/3),\qquad M=4a^3/27
$$

settles the maximum on this interval. The endpoints give zero and $f'(x)=x(2a-3x)$ gives strict increase and then strict decrease about $x_0=2a/3$. Consequently $\Delta_T=4a^3-27c=27(M-c)$ positive, zero or negative gives respectively two simple positive roots, one double positive root or no positive root. At equality the remaining root is $-a/3$. The discriminant of the monic cubic is $c\Delta_T$. The assumption $c>0$ matters.

At $a=3$ and $c=3,4,5$ the values of $\Delta_T$ are $27,0,-27$. The verifier also counts positive roots by Sturm variation from zero to positive infinity, including for each pair of inputs below.

### How close are the two roots?

Let $\delta=M-c>0$ and write $x=x_0+\sigma y_\sigma$ with $y_\sigma>0$ and $\sigma=\pm1$. Expanding gives

$$
f(x)-c=\delta-a y_\sigma^2-\sigma y_\sigma^3.
$$

Set $z=\sqrt{\delta/a^3}$, $w=y_\sigma/a$ and $H(w)=w^2(1+\sigma w)$. For $0<z\le1/8$ take

$$
L=z-\sigma z^2/2,\qquad U=L+3z^3.
$$

Both lie in $[z/2,2z]$. At the first endpoint

$$
H(L)-z^2=z^4(-5/4+3\sigma z/4-z^2/8)
$$

lies strictly between $-3z^4/2$ and zero. Throughout that interval $H'(w)=w(2+3\sigma w)\ge5z/8$, so the rise from $L$ to $U$ exceeds the deficit. Thus $aL<y_\sigma<aU$, giving

$$
y_\sigma=\sqrt{\delta/a}-\sigma\frac{\delta}{2a^2}+E_\sigma,
\qquad 0<E_\sigma<3\delta^{3/2}/a^{7/2}.
$$

Since $H''>0$ there, differentiating $a^3H(w)=M-c$ at fixed $a$ gives

$$
\frac{2z}{H'(U)} < 2\sqrt{a\delta}\left|\frac{dx}{dc}\right|
 < \frac{2z}{H'(L)},\qquad
\frac{dx}{dc}=\frac{-\sigma}{a^2H'(w)}\sim\frac{-\sigma}{\sqrt{4a\delta}} .
$$

Both bounds tend to one. They are rational whenever $z$ is rational. For other rational $a,\delta$ bracket $z$ by $0<z_-<z<z_+\le1/8$ using dyadic bisection and compare squares with $\delta/a^3$. Since $L,U$ increase, use $L(z_-),U(z_+)$ for the distance in units of $a$. For the scaled slope use $2z_-/H'(U(z_+))$ and $2z_+/H'(L(z_-))$. Taking the dyadic width below $z_-^3$ preserves the order of the distance estimate.

For $z=1/8$ on the right the distance in units of $a$ lies between $15/128$ and $63/512$, and the scaled slope magnitude lies between $65536/76419$ and $4096/4515$. The `brackets` rows give $[1/z,\sigma,L,U,\text{lower ratio},\text{upper ratio}]$ on both sides at denominators $8,64,1024,65536$. The inequalities above supply the limiting argument.

### Where rounding changes the decision

For the cubic and mirror store the inputs once. Recompute everything else exactly. Binary storage rounds to nearest with ties to even. Sexagesimal storage discards the tail after $k$ fractional places towards zero. A cubic row records $[a,c,\Delta_T,\text{distinct positive count}]$.

Fix $a$ and write $\hat a$ for its stored value. In the local uniform grid for $c$ let the spacing be $v$ and $m=4\hat a^3/27$. The last grid index strictly below $m$ is $j=\lceil m/v\rceil-1$ and the first strictly above is $l=\lfloor m/v\rfloor+1$. With $\beta=1/2$ for binary and $0$ for truncation, the two decision boundaries are

$$
T_2=(j+1-\beta)v,\qquad T_0=(l-\beta)v .
$$

Below $T_2$ there are two stored roots, above $T_0$ none, and strictly between them a double root. At a boundary choose the even grid index for binary and the upper one for positive truncation. The two boundaries coincide unless $m$ itself lies on the grid. Thus $(T_0,M)$ loses two roots and $(M,T_2)$ invents two whenever the respective interval is nonempty.

For binary precision $p=11,24$ set $u=4/2^p$ and $v=u/2$. For the two trials take $a=2+2u/5,2+3u/5$. For sexagesimal take $u=v=60^{-k}$ and $a=2+7u/8,1/2+3u/2$. In both schedules take $c=M-u/100$ for the first trial and $c=M+u/100$ for the second, using each trial's own $M$.

| Storage | First trial $[T_2,T_0]$ | Second trial $[T_2,T_0]$ |
|---|---|---|
| FP16 | both $2427/2048$ | both $2435/2048$ |
| FP32 | both $19884107/16777216$ | both $19884115/16777216$ |
| Two places | both $4267/3600$ | both $67/3600$ |
| Three to five places | $[32/27,32/27+u]$ | both $1/54+u$ |

For example, the first FP16 trial takes $\Delta_T$ from $27/51200$ to $-37/1024$. The second takes it from $-27/51200$ to $1051649/33554432$. The tables `thresholds` and `flips` keep the two boundaries and the before and after data in this order.

## Which point on the mirror?

Work in the plane of the centre, source $A=(x,y)$ and eye $B=(b,d)$. For a sphere this section suffices when the three are noncollinear because the incident ray, reflected ray and normal are coplanar. In the collinear case a planar count need not count isolated points on a sphere.

At $P=(u,v)$ take $T=(-v,u)$. For $X=A,B$ put $n_X=1-X\cdot P$ and $w_X=X\cdot T$. The vector from $P$ to $X$ has components $(-n_X,w_X)$. At a nongrazing reflection both endpoints are on the same side of the tangent and the signed tangential slopes are opposite. Hence

$$
F=n_Aw_B+n_Bw_A=0.
$$

For an interior pair both $n$ are positive everywhere. For a convex exterior reflection both must be negative, so both segments stay outside the open disc. Mixed signs can give a polynomial zero without a reflection. Endpoints on the mirror and grazing rays are excluded here.

Indeed the derivative of the path length $|P-A|+|P-B|$ with respect to polar angle is $-w_A/|P-A|-w_B/|P-B|$. For equal nonzero normal signs its vanishing is equivalent to $F=0$ by strict monotonicity and oddness of $s/\sqrt{1+s^2}$ applied to $s=w_X/|n_X|$. This is Fermat stationarity in the present geometry. A stationary path through the disc may still be hidden by a convex mirror.

### From slopes to a quartic

With $t=\tan(\theta/2)$ write $P=((1-t^2)/(1+t^2),2t/(1+t^2))$. For $A$ the numerators of $n_A,w_A$ are $(1-x)-2yt+(1+x)t^2$ and $y-2xt-yt^2$. Use the same expressions for $B$. On multiplying $F$ by $(1+t^2)^2$ we obtain $Q=\sum_{i=0}^4 q_i t^i$. With $m=xd+yb$ and $n=xb-yd$,

$$
(q_0,q_1,q_2,q_3,q_4)=
(y+d-m,\,4n-2(x+b),\,6m,\,-4n-2(x+b),\,-y-d-m).
$$

The missing point $(-1,0)$ has $F=q_4$. If $q_4=0$ one must test that point separately and use the reverse polynomial for its multiplicity, or rotate the chart. All reported fixtures require $q_4\ne0$.

Writing the coefficients in descending order as $a,b,c,d,e$ just for this formula, set

$$
I=12ae-3bd+c^2,\quad J=72ace+9bcd-27ad^2-27b^2e-2c^3,\quad
\Delta_4=(4I^3-J^2)/27 .
$$

The independent check evaluates $\det\operatorname{Syl}(Q,Q')/a$. For each table entry the Sturm chain starts at $Q,Q'$ and appends the negative rational remainder until the remainder vanishes. `sturm` records $[V(-\infty),V(+\infty),\deg\gcd(Q,Q')]$. At infinity use the leading sign with the appropriate parity. At a finite endpoint omit zero entries when counting sign changes. The difference counts distinct real roots, including at a collision. A positive quartic discriminant alone could also mean no real roots.

### A transverse crossing of the catacaustic

Fix $A$. For each $P$, $F=0$ is linear in the eye coordinates and describes the reflected line. Its envelope satisfies $F=\partial_\theta F=0$. On an admissible ray these conditions give the catacaustic. Eliminating the contact parameter gives a repeated root condition $\Delta_4=0$. One must still check the real point, its multiplicity and the ray direction.

Take $P=(1,0)$, $A=(1-r,3r/4)$ and $B=(1-s,-3s/4)$. The normal and tangent lengths have ratio $4:3$, giving distances $5r/4$ and $5s/4$. Then $q_0=0$ and $q_1=0$ precisely when $1/r+1/s=25/8$. Take $r=1/2,s=8/9$ and move the eye vertically,

$$
A=(1/2,3/8),\qquad B=(1/9,-2/3+\eta).
$$

At zero the polynomial is $t^2(-7/4-22t/9+7t^2/12)$. The quadratic has two distinct nonzero real roots. Since $q_0=\eta/2$ and $Q_{tt}(0)=-7/2$ at contact, the equation locally gives $\eta=7t^2/2+O(t^3)$. The two additional points really do meet and disappear. All points in the following rows reflect on the interior face.

| $\eta$ | $\Delta_4$ | Sturm data | Distinct points |
|---|---|---|---:|
| $-1/900$ | $-38450085650709097/314928000000000000$ | $[3,1,0]$ | 2 |
| $0$ | $0$ | $[3,0,1]$ | 3 |
| $1/900$ | $37009660168582103/314928000000000000$ | $[4,0,0]$ | 4 |

These are the outside, boundary and inside of the local region with four rays. The fourth `fold` row uses $r=4/5,s=8/15$, giving $C=(1/5,3/5)$ and $D=(7/15,-2/5)$. Its polynomial is $t^2(6/5-8t/3-2t^2/5)$.

### Symmetry changes the multiplicity

In axes along and across the bisector let $A=(h,d),B=(-h,d)$ with $h,d>0$ and $\rho^2=h^2+d^2$. Now

$$
Q=2(1-t^2)\bigl(d(1+t^2)-2\rho^2 t\bigr),\qquad
\Delta_4=2^{14}(\rho^4-d^2)^3 .
$$

The last identity follows by multiplying the two quadratic discriminants and the square of their resultant, accounting for the factor $2$. Besides $t=\pm1$ the roots are $(\rho^2\pm\sqrt{\rho^4-d^2})/d$. At $d=\rho^2$ both meet $t=1$, giving a **triple** root. For $(h,d)=\rho(3/5,4/5)$ the threshold is $\rho=4/5$.

| $\rho$ | Sturm data | Real points | Visible on the specified face |
|---|---|---:|---:|
| $3/5$ | $[3,1,0]$ | 2 | 2 interior |
| $4/5$ | $[2,0,2]$ | 2 | 2 interior |
| $9/10$ | $[4,0,0]$ | 4 | 4 interior |
| $2$ | $[4,0,0]$ | 4 | 1 exterior |

In the last row $d=8/5$. Only the top has both normal components towards the exterior. The bottom is occluded. At each off-axis point $v=d/\rho^2$ and $n_A n_B=h^2(1/\rho^2-1)<0$. Counting every quartic zero as a visible stationary ray would have quadrupled the answer.

### Two missing reflections

The `flips` rows give the full rational coordinates, polynomial, discriminant, variations and physical count before and after storage. Take $A,B$ at the first fold. For FP16 and FP32 subtract $(5,3)2^{-p}/16$ from the eye to lose two reflections, or add it to gain two. In the first FP16 case the eye moves from $(32723/294912,-65545/98304)$ to $(909/8192,-683/1024)$. The constant coefficient goes from $3/262144$ to $-7/65536$.

For each $k=2,3,4,5$ subtract $(1,1)60^{-k}/16$ from the eye at the second fold to lose two, or at the first fold to gain two. All these endpoints remain strictly inside. In every trial the four-root side has alternating polynomial signs at $-10,-1/8,0,1/8,10$. The other side has negative discriminant, hence exactly one nonreal conjugate pair. This checks the change independently of the Sturm calculation.

## The excess corresponding to the height

On a sphere neglecting refraction, the tangent triangle gives $(R+h)\cos\theta=R$ for a dip $0<\theta<\pi/2$ and height $h>0$. Put $C=\cos\theta$, $S=\sin\theta$, $D=1-C$. Then

$$
R=h\,\frac{C}{D}=h\,\frac{C}{2\sin^2(\theta/2)} .
$$

Differentiating with respect to the angle in radians at fixed height gives

$$
\frac{d\ln R}{d\theta}
=-\tan\theta-\frac{S}{1-C}
=-\tan\theta-\cot(\theta/2)
=-\frac{S}{C(1-C)}
=-\frac{1+C}{SC}.
$$

Indeed $S^2=(1-C)(1+C)$. Omitting the $C$ in $1+C$ would halve the leading term. Multiplication by $\theta$ gives the logarithmic sensitivity $-2\theta(1+C)/\sin(2\theta)$. As the dip tends to zero the slope is $-2/\theta+O(\theta)$ and the logarithmic sensitivity tends to $-2$. The height elasticity is exactly one. The unit in which we specify an angular error therefore matters.

### What is lost in the subtraction?

Define the exponent gap $g=-\lfloor\log_2 D\rfloor$ relative to one. This measures the shift of the leading bit. For a particular computed denominator $d$ the `bits` entry is the largest integer $b$ satisfying $|d-D|\le2^{-b}D$. A zero denominator scores zero and is counted separately. Negative scores are possible when a grid step exceeds the quantity several times over. A particularly close grid point can score above the nominal precision.

Let $q$ denote the chosen storage rule. Each minute's row lists scores in this order, with $s=q(\sin(\theta/2))$.

1. Direct subtraction $d_1=1-q(C)$.
2. Half angle $d_2=q((2s)s)$, doubling first.
3. Half angle $d_3=2s^2$ with the product retained exactly.

The first subtraction is exact on these grids. Its relative error is $|q(C)-C|/D$. In binary, $p=11,24,53$ includes the leading bit, and the least normal exponents are $-14,-126,-1022$ respectively. The spacing below one is $2^{-p}$. Thus $d_1=0$ precisely for $D\le2^{-p-1}$ here. In particular FP16 loses the denominator throughout $[1',60']$ since even $D(60')<2^{-12}$. The FP16 product can be subnormal, with spacing $2^{-24}$. Squaring before doubling would change some of these results.

For truncation $d_1=\lceil60^k D\rceil/60^k$. With two places the smallest positive step exceeds $D(60')$, so $d_2$ vanishes throughout. If $s=(1+e)\sin(\theta/2)$ then $d_3/D=(1+e)^2$. This removes amplification by $1/D$ but still requires enough places for the sine itself. At $1'$ even $s$ truncates to zero with two places.

The exponent gap goes from 25 places at $1'$ to 13 at $60'$, with 15 at $34'$. The certificate gives all 60 integer arcminutes and the following triples of exact scores. Counts in the final column refer to the same three calculations.

| Storage | $1'$ | $34'$ | $60'$ | Zero denominators out of 60 |
|---|---|---|---|---|
| FP16 | 0, 1, 13 | 0, 10, 10 | 0, 11, 11 | 60, 0, 0 |
| FP32 | 1, 23, 24 | 10, 25, 25 | 13, 25, 24 | 0, 0, 0 |
| FP64 | 32, 51, 52 | 43, 52, 52 | 42, 53, 53 | 0, 0, 0 |
| Two places | −13, 0, 0 | −3, 0, 3 | 0, 0, 5 | 0, 60, 1 |
| Three places | −7, 0, 5 | 4, 4, 11 | 8, 5, 9 | 0, 10, 0 |
| Four places | 0, 0, 9 | 11, 9, 17 | 13, 11, 15 | 0, 1, 0 |
| Five places | 8, 5, 17 | 16, 16, 21 | 17, 18, 29 | 0, 0, 0 |

At $34'$ the FP16 denominators are $0,205/4194304,6561/134217728$. At three sexagesimal places they are $11/216000,1/21600,7921/162000000$. For each nonzero denominator `radius_relative` encloses $(q(C)/d_i)/(C/D)-1$. This isolates storage and cancellation. We divide exactly and include no final rounding, overflow of the radius, angle conversion error or error from a particular trigonometric library.

### How are the digits certified?

The generator uses $\pi/4=4\arctan(1/5)-\arctan(1/239)$, the checker $\pi/4=\arctan(1/2)+\arctan(1/3)$. The tangent addition formula verifies both with angles in the first quadrant. Consecutive alternating sums bracket each arctangent. The generator rounds the resulting bounds outwards to multiples of $10^{-40}$ and uses $\theta=m\pi/10800$ for $m$ minutes. Ten and eleven alternating terms enclose cosine and half-angle sine at their respective monotone endpoints. The checker obtains $D$ directly from twelve and thirteen terms for the half-angle sine and its square. All term magnitudes decrease on the interval used.

Both endpoints must select the same storage cell. For the bit calculation the candidate lies outside the enclosure of $D$, so the relative error is monotone there. Both endpoints must imply the same integer score. Ambiguity stops verification. The rational values in the tables therefore certify decisions about the transcendental quantities without treating a finite approximation as exact.

### Nandana and an error budget

For the $34'$ reading the enclosures give

$$
0.0000489076204013332524090\le D\le0.0000489076204013332524091,
$$

$$
20445.711408039377\le R/h\le20445.711408039378.
$$

At $652+1/20$ cubits the resulting radius lies in $[13331626.123612,13331626.123613]$ cubits. This is a recalculation using the mathematical angle. It need not match a computation with tabulated sines. The log slope per radian lies in $[-202.228640434,-202.228640433]$ and the elasticity in $[-2.000081517,-2.000081516]$.

For relative height error at most $\epsilon<1$ and absolute angular error at most $\alpha$ with both endpoints in the domain, write $G(\theta)=C/D$. Since $G$ decreases, the full finite error satisfies

$$
(1-\epsilon)\frac{G(\theta+\alpha)}{G(\theta)}-1
\le \frac{\widetilde R-R}{R}\le
(1+\epsilon)\frac{G(\theta-\alpha)}{G(\theta)}-1 .
$$

These extremes are attained at opposite corners of the uncertainty rectangle. For a **hypothetical** $\alpha=1'$ and $\epsilon=1/10000$ the exact outward rational bounds, written as terminating decimals, are

| Perturbation | Relative error enclosure |
|---|---|
| Height alone | $[-0.0001,0.0001]$ |
| Dip alone | $[-0.056328827,0.061526842]$ |
| Both | $[-0.056423194,0.061632995]$ |

Either full angular displacement changes the result by over 500 times the allowed height contribution. This comparison depends on the proposed errors. At comparable relative input precision the factor is about two. Nothing in the calculation estimates the accuracy of the historical instrument, the local horizon or atmospheric refraction.

## Why? From a lost answer to its cause

**Why can one place remove two lengths?** The level can cross the largest product. Why two together? At contact the linear term vanishes and the first surviving change is quadratic. Inverting it takes a square root, so the two inverse slopes grow without bound as $\Delta_T$ approaches zero.

**Why can the eye lose two images?** Two stationary paths meet on the envelope of the reflected rays. Why are these paths stationary? A tangential displacement of the point of contact changes the two segment lengths by opposite projections of equal magnitude. At a simple fold the stationarity equation itself has a double zero, $\Delta_4=0$. Symmetry can remove the quadratic term too. The signs of the normals still decide whether the ray reaches the reflecting face.

**Why does the height disappear with a nonzero dip?** Storing a number close to one may erase its difference from one. Why does the difference get so small? Tangency makes the first change of cosine at zero vanish. The ratio $(1-\cos\theta)/\theta^2$ has a removable $0/0$ limit of $1/2$, exposed by the half angle. For fixed positive height the radius itself has a genuine second-order pole. Extra arithmetic precision can preserve the excess. It cannot supply a more accurate observation of the dip.

BEDROCK_MARKER: YES
