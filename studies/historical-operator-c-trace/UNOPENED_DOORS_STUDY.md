# Six historical operators under exact algebraic tests

## What survived the comparisons

A shared label suggests a question. Law 5 requires an explicit map, an invariant with stated hypotheses, and a test that can break the proposed identification. The input screen found zero Holm rejections at \(1/20\) among \(59\cdot18=1062\) pairs after 100000 permutations. Its smallest adjusted value was \(11682/100001\). The leading optics comparison itself scored \(81697/100001\). Neither the rank nor a shared historical name enters a proof below.

| Door | Exact conclusion | Verdict |
|---|---|---|
| 1 | A weighted square identity on the simplex and two distinct kinds of collision of critical values | `OPENED_EXACT_THEOREM` |
| 2 | Three real folds share a local mechanism. The arithmetic groups separate, and the proposed six-equilibrium starting count fails. | `PARTIAL_WITH_EXACT_OBSTRUCTION` |
| 3 | A rational matrix correction has an exact spectral error ratio and a sharp convergence boundary. | `OPENED_EXACT_THEOREM` |
| 4 | The first lost monomial direction is \(t^p-t\). The binomial direction reads a new digit. | `OPENED_EXACT_THEOREM` |
| 5 | Independent gap data permit stable evaluation. Symmetrization and isotropic damping act differently. | `PARTIAL_WITH_EXACT_OBSTRUCTION` |
| 6 | Parallelograms and kites admit factored defects. The metric defect fails to determine the radius defect. | `OPENED_EXACT_THEOREM` |

An opening means a proved statement for the proposed problem. This classification makes no priority claim and attributes no modern theorem to a historical author. Rational identities extend to real inputs on the indicated domains by algebra. Analytic convergence and ordering use the real embedding. All computed certificates use integers, rational numbers or finite fields.

## 1. Quartic margins and the two kinds of repeated spectrum

**Theorem.** Let \(\lambda_i\geq0\) sum to one and write \(m=1/4\), \(x_i=\lambda_i-m\). Use the unscaled centered convention
\[
 q=r^2=\tfrac12\sum x_i^2=-e_2(x),\qquad d=D_3=e_3(x),\qquad h=D_4=e_4(x).
\]
The characteristic polynomial of the centered spectrum is \(F(X)=X^4-qX^2-dX+h\). Translation gives
\[
 (e_2,e_3,e_4)(\lambda)
 = (3/8-q,\ 1/16-q/2+d,\ 1/256-q/16+d/4+h).
\]
For two pairs of entries \(A,B\) and \(C,D\), set \(U=(A+B)/2,\ V=(C+D)/2\). The full margin is
\[
 \boxed{\frac1{256}-ABCD =
 \frac{(U-V)^2}{4}(m^2+UV)+\frac{(A-B)^2}{4}V^2
 +AB\frac{(C-D)^2}{4}.}
\]
Insert \(U^2V^2\) and \(ABV^2\) between \(m^4\) and \(ABCD\), using \(U+V=2m\). Equality first forces \(U=V=m\), then \(A=B\) and \(C=D\). This is a polynomial weighted sum of squares on the simplex. Substituting squares for the nonnegative coordinates makes every weight a sum of squares over the rationals. Positive rational constants here can also be expanded as sums of rational squares, for example \(1/24=(1/6)^2+2(1/12)^2\).

### Both axial strata

| Multiplicities | Physical parameter | \((e_2,e_3,e_4)\) | \((q,d,h)\) |
|---|---|---|---|
| \(3+1\) | \(a=m-t,\ -1/12\le t\le1/4\) | \((3a-6a^2,\ 3a^2-8a^3,\ a^3(1-3a))\) | \((6t^2,8t^3,-3t^4)\) |
| \(2+2\) | \(b=m+t,\ c=m-t,\ -1/4\le t\le1/4\) | \((1/4+2bc,\ bc,\ b^2c^2)\) | \((2t^2,0,t^4)\) |

Direct multiplication yields
\[
 M_{31}=t^2\left[3(t-1/3)^2+1/24\right],\qquad
 M_{22}=(t/4)^2+(m+t)(m-t)t^2 .
\]
The second identity needs the interval weight. Its leading coefficient is negative, excluding a global unweighted polynomial SOS in \(t\). For \(b=u^2,c=v^2,\ u^2+v^2=1/2\) it becomes \((t/4)^2+(uvt)^2\). This branch has a literal isoperimetric interpretation. A rectangle with sides \(b,c\) and perimeter one has squared area \(b^2c^2\). The square attains \(1/256\). The interpretation uses squared area and extends to this paired spectrum.

### Discriminant and the actual boundary

Taking the resultant with \(F'\) gives
\[
 G(h)=\operatorname{disc}_X F
 =256h^3-128q^2h^2+(16q^4-144qd^2)h+4q^3d^2-27d^4.
\]
A second discriminant separates the two mechanisms
\[
 \boxed{\operatorname{disc}_h G=2^{16}d^2(8q^3-27d^2)^3.}
\]
One can verify the first identity by the Sylvester determinant and the second by the cubic discriminant. The verifier also certifies the identities by exact interpolation. The weights of \(q,d,h\) are \(2,3,4\) and the first discriminant has weight 12. The second has weight 18. Thus ten \(q\) values, nine \(d\) values and four \(h\) values suffice.

Indeed a repeated root \(z\) forces \(d=4z^3-2qz,\ h=3z^4-qz^2\). The other roots are \(-z\pm\sqrt{q-2z^2}\). Keeping real roots at least \(-m\) gives the curved boundary, including the generic \(2+1+1\) part. The other boundary is \(e_4(\lambda)=0\) subject to the same real spectrum and positivity conditions. Distinct positive roots persist under small perturbations. At a multiple root, arbitrarily small real coefficient perturbations can produce a complex pair by replacing a repeated factor with \((X-z)^2+\epsilon\).

For a complete membership test require \(q\ge0,\ 8q^3\ge27d^2\), so \(F'\) has three real roots \(z_1\le z_2\le z_3\) counted with multiplicity. Require \(F(z_1)\le0,\ F(z_2)\ge0,\ F(z_3)\le0\) and all three translated coefficients \(e_2,e_3,e_4\ge0\). The signs give four real roots by monotonicity, including coincident critical points. The uncentered polynomial evaluated at \(-s\) is strictly positive for \(s>0\), excluding negative eigenvalues. This avoids treating a positive discriminant alone as sufficient.

* At \(27d^2=8q^3\), two stationary points merge. A real spectrum then forces a triple root and \(h=-q^2/12\). The upper sign \(d>0\) runs to \(q=3/8\). The lower sign runs only to \(q=1/24\), where the singleton vanishes.
* At \(d=0,\ q>0\), the two minima have equal value. Here \(G=16h(4h-q^2)^2\). The double critical value \(h=q^2/4\) gives \(F=(X^2-q/2)^2\) and is physical up to \(q=1/8\). The simple value \(h=0\) gives a central double root. The two special strata meet only at \(q=0\). At equal positive \(q\) their centered heights differ by \(q^2/3\).

For completeness, at fixed \(q>0\) the product extrema in the positive interior satisfy \(1/\lambda_i=\alpha+\beta\lambda_i\) by multipliers on trace and squared norm. Hence at most two values occur. Where both triple signs exist, the paired product lies strictly between them since \(q^2/3<\sqrt{8q^3/27}/4\) for \(0<q\le1/8\). A zero is feasible exactly from \(q=1/24\) onward by varying the remaining three entries from uniform to concentrated. Consequently the upper product is always the positive triple branch, and the lower one follows the negative branch to zero and stays there. The paired collision belongs to the three-invariant boundary even when its product is intermediate.

## 2. Optical and electrostatic folds

**Theorem.** The models below have a simple double root with a transverse parameter. They exhibit a two-root change. Their defining fields depend on the observable. In particular the squared incidence is rational, the sample signed sines have degree two, the two mirror quartics have group \(S_4\), and the sampled axial sextics away from the fold have group \(S_6\).

For a polynomial \(P(X,s)\), a simple fold requires \(P=P_X=0,\ P_{XX}P_s\ne0\). Solving locally for \(s\) gives a nondegenerate extremum with second derivative \(-P_{XX}/P_s\). A zero discriminant alone also permits higher contact and nonreal collisions. All Sturm counts below count distinct roots after removing the gcd with the derivative.

For arithmetic certificates, a list such as \((1,2,3)\) denotes degrees of irreducible factors at a prime preserving degree and separability. The verifier computes \(\deg\gcd(f,X^{p^j}-X)\) and subtracts degrees already accounted for by proper divisors of \(j\). Frobenius gives the corresponding cycle type over the rationals. A full cycle proves transitivity. An additional cycle fixing one point and cycling all others proves double transitivity. In degree six the cube of type \((1,2,3)\) is a transposition, whose conjugates then generate \(S_6\). In degree four a 4-cycle and a 3-cycle force order divisible by 12 and exclude \(A_4\), giving \(S_4\).

### Al-Farisi. Which equation folds?

Write \(M=k+1,\ n\sin r=\sin i,\ 1<n<M\), and use the deviation \(2i-2Mr\) up to a constant and orientation. Since \(r'=\cos i/(n\cos r)\), the stationary equation in \(u=\sin^2 i\) is
\[
 (M^2-1)u=M^2-n^2 .
\]
It is linear with discriminant 1. The positive sign before squaring is fixed by acute angles. The right side for \(u\) increases with \(M\). At \(n=M\) the stationary point reaches the endpoint, and \(n>M\) gives no interior solution. For reduced \(u=A/B\), the polynomial in the signed sine is \(BX^2-A\), with discriminant \(4AB\). It splits over the rationals precisely for square \(u\), and at odd good primes precisely for a square residue of \(AB\).

| \(k\) at \(n=4/3\) | \(u\) | Discriminant in sine | Split prime | Inert prime |
|---|---|---|---|---|
| 1 | \(20/27\) | 2160 | 7 | 13 |
| 2 | \(65/72\) | 18720 | 7 | 17 |
| 3 | \(128/135\) | 69120 | 7 | 11 |

To see the **actual outgoing fold**, use \(w=\cos i/(n\cos r)\), so \(u=(1-n^2w^2)/(1-w^2)\), \(0<w<3/4\) for this sample. The critical point is \(w_*=1/M\). Let \(v=1-2u/n^2\). The cosine of the deviation is the rational function
\[
 Z_M(w)=(1-2u)T_M(v)+4u w(n^2-u)U_{M-1}(v)/n^2
\]
by the angle addition identities for Chebyshev polynomials. Clear the reduced denominator of \(Z_M(w)-z\) and take primitive integer coefficients at each rational level. At \(z_*=Z_M(1/M)\) the polynomial has exactly the factor \((Mw-1)^2\) times a squarefree residual. The denominator is nonzero there, so the level parameter is transverse.

| \(M\) | \(z_*\) | Degree | Sturm counts at \(z_*+j/1000,\ j=-1,0,1\) | Residual group |
|---|---|---|---|---|
| 2 | \(361/486\) | 4 | \(0,1,2\) | \(C_2\) |
| 3 | \(-742727/1179648\) | 6 | \(0,1,2\) | \(S_3\) |
| 4 | \(-7009/9375\) | 8 | \(3,2,1\) | \(S_6\) |

All three full critical discriminants vanish. On \((w_*-1/20,w_*+1/20)\) the last row is \(2,1,0\). The extra cosine preimage outside that interval persists. In increasing coefficient order the residuals and their discriminants are

| \(M\) | Residual coefficients | Discriminant |
|---|---|---|
| 2 | \(251,1020,916\) | \(120736\) |
| 3 | \(44225,77320,-20314,-15720,59641\) | \(-44381875176125637256544256000\) |
| 4 | \(-266043,-916680,261584,2474560,611136,-1018880,232448\) | \(-18148917171627645543996121348596905803776000000000000000000\) |

For \(M=2\) use inert prime 13. For \(M=3\) the factor \(43w+29\) leaves \(1387w^3-1301w^2+405w+1525\). Types \((1,3)\) at 11 and \((1,1,2)\) at 29 give \(S_3\) on the cubic. For \(M=4\), primes \(11,23,71\) give \((6),(1,5),(1,2,3)\). These groups concern all algebraic preimages. The physical critical \(w_*\) itself is rational in every row.

### Ibn al-Haytham. Two different mirrors in the arithmetic record

For the unit circle, points \((a,0),(c,d)\), and mirror parameter \(((1-t^2)/(1+t^2),2t/(1+t^2))\), the conic equation gives
\[
 f=d(a+1)t^4+(4ac+2a+2c)t^3-6ad t^2+(2a+2c-4ac)t+d(a-1).
\]
For coefficients \(A,B,C,D,E\) in descending order use the scaled Ferrari resolvent
\[
 R(Y)=Y^3-CY^2+(BD-4AE)Y+4ACE-AD^2-B^2E.
\]
Its roots are \(A(t_i t_j+t_k t_l)\) for the three pairings, so its discriminant equals that of \(f\). Scaling the original polynomial matters for this normalization.

| \((a,c,d)\) | \(f(t)\) | \(R(Y)\) | Common discriminant |
|---|---|---|---|
| \((2,1,2)\) | \(6t^4+14t^3-24t^2-2t+2\) | \(Y^3+24Y^2-76Y-1568\) | 76884736 |
| \((2,0,3)\) | \(9t^4+4t^3-36t^2+4t+3\) | \(Y^3+36Y^2-92Y-4080\) | 569290496 |

Both quartics have four real roots and both resolvents have three. In the first row the quartic has types \((4),(1,3)\) at \(13,5\) respectively, in the second at \(7,11\). The corresponding resolvent types are \((1,2),(3)\) in each row. Both cubics therefore have group \(S_3\). At 3 the **first** resolvent is \(Y^3-Y+1\) without a root. The second reduces to \(Y^3+Y\) of type \((1,2)\). Both quartics lose degree modulo 3, so neither supplies a good quartic cycle at this prime.

A separate deformation exhibits a genuine polynomial fold. Set \(a=1/7,\ c=-11/75,\ d=2/75+s\). At zero the primitive polynomial is \((2t-1)^2(t-3)(t+1)\). The original \(f_s(1/2,0)=-1\). At \(s=-1/100,0,1/100\) its discriminant signs are \(+,0,-\) and real-root counts \(4,3,2\). This counts conic intersections. Selecting visible specular rays would require additional geometric inequalities.

### Maxwell. An exact physical slice

The historical change from six to four concerns **upper bounds** for three positive charges. It does not specify a one-parameter polynomial with six physical equilibria. We use an explicit specialization of the isosceles charge map. This also distinguishes the degree of an eliminant from the count of equilibria.

Put unit base charges at \((\pm1,0)\) and charge \(\sqrt Q>0\) at \((0,3)\). The potential is the sum of charges divided by Euclidean distance. On the axis, force balance gives
\[
 \sqrt Q=\frac{2y(3-y)^2}{(1+y^2)^{3/2}},\qquad
 P_Q(y)=4y^2(3-y)^4-Q(1+y^2)^3=0,\quad 0<y<3.
\]
The derivative of the right hand side of the first equation has numerator \(2(3-y)(3-3y-6y^2)\) over \((1+y^2)^{5/2}\). Its physical maximum occurs at \(y=1/2,\ Q=20\). The second stationary location \(-1\) is inadmissible. As a formal sextic the discriminant is
\[
 -1194393600000000\, Q^4(Q-20)(Q-128).
\]
It has degree at most ten in the parameter by homogeneity in the coefficients, so eleven independent Sylvester evaluations certify the identity. At \(Q=4\) the leading coefficient vanishes and the affine degree changes. At \(128\) the double root is \(-1\). At \(20\)
\[
 P_{20}=-4(2y-1)^2(y^4+4y^3-6y^2+20y+5).
\]
The monic residual has discriminant \(-13824000\), resolvent \(Y^3+6Y^2+60Y-600\) and quartic types \((4),(1,3)\) at \(7,17\). Its group is \(S_4\). The neighboring sextics have group \(S_6\) by types \((6),(1,5),(1,2,3)\) at \(13,11,7\) for 19 and \(11,13,23\) for 21. These claims are over \(\mathbb Q\) for the squared equation and the indicated parameter values.

| \(Q\) | Real axial polynomial roots | Admissible axial equilibria | Off-axis equilibria | Total |
|---|---|---|---|---|
| 19 | 4 | 2 | 2 | 4 |
| 20 | 3 | 1 | 2 | 3 |
| 21 | 2 | 0 | 2 | 2 |

**Independent count away from the axis.** Write \(r_i\) for distances and \(\mu_i\) for normalized weights proportional to charge divided by \(r_i^3\). Force balance says the point is their barycenter. Conversely the charge ratios are proportional to \(\mu_i r_i^3\). All equilibria are strictly inside the triangle.

On \(x>0\), put \(L=1-y/3\) and \(r_{\rm left}/r_{\rm right}=(1+z)/(1-z)\), with \(0<z<1\). Write \(s=z^2,\ H=1+3s,\ J=3+s\). Equal base charges imply \(x=LzJ/H\), with \(x<L\) because \(H-zJ=(1-z)^3\). Subtracting squared base distances gives \(r_{\rm right}^2=(1-z)^2 LJ/H\). Define
\[
 K=sJ^2+9H^2,\qquad B=18H+(1+s)J,\qquad T=LK/H.
\]
Substitution in \(1+x^2+y^2=(1+s)LJ/H\) and the squared apex charge ratio yields
\[
 T^2-BT+10K=0,\qquad 4T(K-HT)^2-QJ^3(1-s)^6=0.
\]
All distances and charges are positive on the admissible branch, making the squaring reversible there. For \(E=HB-2K\), reduction of the second equation modulo the first leaves \(CT+D\) where
\[
 C=4[K^2+H(EB-10HK)],\qquad D=-40HEK-QJ^3(1-s)^6.
\]
Thus \(D^2+BCD+10KC^2=0\). Divide out \((s-1)^4\), an excluded endpoint factor. For each of the three values of \(Q\) the resulting degree-14 polynomial has exactly one root in \((0,1)\) by Sturm division. It changes sign on \((1/25,3/50)\). Throughout this bracket \(-HD,\ KC,\ KC+HD\) are positive, certified by left endpoint signs and zero Sturm counts. Hence \(C\ne0\) and \(0<L=-HD/(KC)<1\). Recovery is unique and reflection gives precisely one more point. This count does not rely on a global upper bound.

**What the phase tag misses.** With displacement angles \(\phi_i\), put \(Z=\sum\mu_i e^{2\mathrm i\phi_i}\) and \(S=\sum\mu_i u_i u_i^\top\) for unit displacements \(u_i\). Then \(2S-I\) has diagonal entries \(\pm\Re Z\) and off-diagonal entry \(\Im Z\). The normalized planar Hessian satisfies \(\det(3S-I)=(1-9|Z|^2)/4\). At the axial fold the weights are \((5/12,5/12,1/6)\). Reflection cancels the imaginary parts, and \(Z=(5/6)(3/5)-1/6=1/3\). Thus the Hessian has eigenvalues \(1,0\). Complete phase cancellation \(Z=0\) instead gives determinant \(1/4\). Optical stationarity alone supplies neither these barycentric weights nor a splitting-field identification. Even equal abstract groups on some residual factors would not establish such an identification.

## 3. Madhava and Nilakantha. Two uses of a telescoping defect

**Theorem.** The three scalar defects extend to positive definite matrix arguments. For the geometric tail a related residual identity gives explicit rational corrections with a sharp spectral norm ratio.

Let \(x=N>0,\ y=x+1\), and use the sign \(E=C(x)+C(y)-1/(2x+1)\). Clearing denominators gives

| \(C(x)\) | \(E\) |
|---|---|
| \(1/(4x)\) | \(1/[4xy(2x+1)]\) |
| \(x/(4x^2+1)\) | \(-4/[(4x^2+1)(4y^2+1)(2x+1)]\) |
| \((x^2+1)/(4x^3+5x)\) | \(9/[xy(4x^2+5)(4y^2+5)(2x+1)]\) |

These orders are \(3,5,7\). The unsigned integral tail \(I_N=\int_0^1 t^{2N}/(1+t^2)\,dt\) satisfies \(I_N+I_{N+1}=1/(2N+1)\) by adding integrands. Thus \(I_N-C(N)\) is the alternating sum starting with \(-E(N)\), bounded by \(|E(N)|\) by monotonicity. The rational identities hold unchanged with \(x=X\succ0,\ y=X+I\) and scalar constants multiplied by \(I\). Every factor is a function of \(X\), so the denominators commute and are invertible.

### Changing the summand changes the recurrence

Let \(A=A^\top\succeq0\), \(G=(I+A)^{-1}\), \(S_N=\sum_{k=0}^{N-1}(-A)^k\). For any correction \(C\) the error is
\[
 G-[S_N+(-A)^N C]=(-A)^N G[I-(I+A)C].
\]
The same bracket measures the step difference of the corrected sums after removing the factor \((-A)^N\). More generally the recurrence involves \(C_N+A C_{N+1}\). This is the shared telescoping operation. Substitution of \(A\) for the historical index alone does not produce a geometric tail.

Take \(B=(2I+A)^{-1}\), \(T=AB\). Since \(I+T=2(I+A)B\), a truncated series in \(-T\) gives
\[
 C_j=2B\sum_{\ell=0}^{j-1}(-T)^\ell,\qquad
 C_1=2B,\quad C_2=4B^2,\quad I-(I+A)C_j=(-T)^j.
\]
No evaluation of \(G\) is needed in these corrections. They require shifted solves, so an error bound alone gives no cost advantage.

For \(N\ge1,\ j\ge0,\ C_0=0,\ \rho=\|A\|_2\), the exact error norm is
\[
 \boxed{\|G-S_N-(-A)^N C_j\|_2
 =\frac{\rho^{N+j}}{(1+\rho)(2+\rho)^j}.}
\]
Diagonalization gives this expression mode by mode. Both \(x^N/(1+x)\) and \(x/(2+x)\) are increasing for \(x\ge0\). The largest mode therefore realizes the bound. Each correction gains the factor \(\rho/(2+\rho)\), hence at most \(\rho/2\). For fixed \(j\) the limit in \(N\) is zero exactly for \(\rho<1\). The unit mode alternates with amplitude \(1/(2\cdot3^j)\), and any larger mode diverges. At fixed \(N\), increasing \(j\) instead converges for every finite PSD matrix.

The witnesses are
\[
 A_2=\tfrac14\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
 A_3=\tfrac1{15}\begin{pmatrix}7&1&4\\1&7&4\\4&4&4\end{pmatrix}.
\]
Their spectra are \((3/4,1/4)\) and \((4/5,2/5,0)\). The verifier uses orthogonal modes \((1,1),(1,-1)\) and \((1,1,1),(1,-1,0),(1,1,-2)\), checking full matrices at \(N=1,2,5,12\). For instance at \(A_2,N=2\) the three norms are \(9/28,\ (9/28)(3/11),\ (9/28)(3/11)^2\).

For \(H_a=(H+a\bar h I)/(1+a)\), take \(a\ge0,\ \bar h=\operatorname{tr}(H)/n\). Its largest PSD mode crosses below one exactly when \(\lambda_{\max}(H)-1<a(1-\bar h)\). With \(H=\frac34\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)\), weights \(0,2,3\) yield \(3/2,1,15/16\). The shift preserves the mean, so a mean at least one prevents convergence in this model. No assertion about a nonlinear diffusion trajectory follows from these fixed operator identities.

## 4. Shen Kuo, power sums and the first lost direction

**Verdict** `OPENED_EXACT_THEOREM`

**Theorem.** On integer nodes \(0,\ldots,b\), binomial evaluation retains rank \(b+1\) modulo every prime \(p\). Monomial evaluation and its conversion to binomial coefficients first lose rank at \(b=p\). The kernel there is exactly the line spanned by \(t^p-t\).

Write \(B_d(t)=\binom td\) for \(d\ge0\), with negative subscripts giving zero, and \(\Delta f(t)=f(t+1)-f(t)\). Pascal's identity gives \(\Delta^b B_d=B_{d-b}\) over the integers. Summing first differences yields Shen Kuo's stacked sum and, after expanding \(t^4=B_1+14B_2+36B_3+24B_4\), the fourth-power sum associated with Ibn al-Haytham,
\[
 \sum_{j=1}^n\binom{j+k-1}{k}=\binom{n+k}{k+1},\qquad
 \sum_{j=1}^n j^4=B_2(n+1)+14B_3(n+1)+36B_4(n+1)+24B_5(n+1).
\]
The latter equals \(n(n+1)(2n+1)(3n^2+3n-1)/30\) over \(\mathbb Q\). The integral sum still reduces directly when \(p\) divides 30.

For indices from 0 to \(b\), set \(P_{tk}=B_k(t)\), \(V_{tj}=t^j\) and \(C_{kj}=(\Delta^k t^j)(0)\). Expanding the shift \((1+\Delta)^t\) at zero gives \(V=PC\). The lower triangular \(P\) has unit diagonal. Each difference lowers a positive degree by one and multiplies the leading coefficient by that degree, so \(C\) is upper triangular with diagonal \(j!\). Thus
\[
 \det P=1,\qquad \det V=\det C=\prod_{j=0}^b j!,\qquad
 \Delta^b t^b=b!,\qquad \Delta^b B_b=1 .
\]
At \(b=p\) the leading \(p\)-row and \(p\)-column minor of \(V\) remains invertible, while \(t^p=t\) at every residue. This proves the kernel claim for both \(V\) and \(C\).

| \(p\) | Ranks of \((P,V,C)\) at \(b=p\) |
|---|---|
| 3 | \((4,3,3)\) |
| 5 | \((6,5,5)\) |
| 7 | \((8,7,7)\) |
| 11 | \((12,11,11)\) |

The extra column has a precise meaning. For \(t=\sum_i t_i p^i\), reduce \((1+X)^t\) modulo \(p\) to \(\prod_i(1+X^{p^i})^{t_i}\). The coefficient of \(X^p\) gives the Lucas digit
\[
 B_p(t)\equiv t_1=\lfloor t/p\rfloor\bmod p.
\]
In particular \(0,p\) give values \(0,1\). The binomial column distinguishes integer lifts of the same field element. It cannot define a function of that residue alone. Evaluating over the integers before reduction is essential.

## 5. Cancellation, independent gap data and planar symmetry

**Verdict** `PARTIAL_WITH_EXACT_OBSTRUCTION`

### 5a. Al-Kashi's cancellation wall

**Verdict** `OPENED_EXACT_THEOREM`

For a unit-circle chord \(s\) subtending a minor arc and \(c=\sqrt{4-s^2}\), the squared half-angle chord is \(2-c=s^2/(2+c)\). The matrix counterpart uses \(F=I-B\) and \(D=I-B^2\). Whenever both \(I\pm B\) are invertible,
\[
 F=D(I+B)^{-1},\qquad R=F^{-1}=(I+B)D^{-1}.
\]
**Theorem.** In the following two-mode family the subtraction loses the entire small gap one fractional bit below its exact grid. Supplying the small eigenvalue of \(D\) independently recovers the gap from inputs rounded to that coarser grid.

Take \(B=\frac b2\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)\), \(b=1-g\), \(g=2^{-m}\), \(z=1-b^2=g(2-g)\). On the sum and difference modes, \(F,D,R\) have eigenvalue pairs \((g,1),(z,1),(1/g,1)\). The schedule \(m=2k+2\) for \(k=1,5,10,26,31\) gives `[4, 12, 22, 54, 64]` fractional bits. This is a dyadic model of two bits per step.

Let \(Q_j\) round to multiples of \(2^{-j}\) with ties to even. At \(j=m-1\) the grid spacing is \(2g\). The midpoint \(b\) rounds to 1, while \(z=2g-g^2\) rounds to \(2g\). Hence
\[
 Q_m(b)=b,\qquad 1-Q_{m-1}(b)^2=0,\qquad
 \frac{Q_{m-1}(z)}{1+Q_{m-1}(b)}=g.
\]
At \(m=54\) this separates the two inputs at 53 fractional bits. The quotient uses exact arithmetic after input rounding. Computing \(z\) from the rounded \(b\) loses the same information as direct subtraction.

**Sharp relative errors.** Put \(\eta=g/8\) and perturb the inputs independently to \(u=1+e_u,\ v=b(1+e_b),\ w=z(1+e_z)\), with each \(|e_i|\le\eta\). Write \(\kappa=(1+b)/g=2^{m+1}-1\).

| Target | Direct expression | Worst relative error | With independent \(z\) | Worst relative error |
|---|---|---|---|---|
| \(g\) | \(u-v\) | \(\eta\kappa\) | \(w/(u+v)\) | \(2\eta/(1-\eta)\) |
| \(1/g\) | \(1/(u-v)\) | \(\eta\kappa/(1-\eta\kappa)\) | \((u+v)/w\) | \(2\eta/(1-\eta)\) |

Indeed \((u-v)/g\) ranges from \(1-\eta\kappa\) to \(1+\eta\kappa\), with positive lower endpoint. Both \((u+v)/(1+b)\) and \(w/z\) range independently over \([1-\eta,1+\eta]\). Opposite endpoints attain the quotient bounds. The verifier checks all eight sign choices. The improved bound depends on the supplied data. The inverse still has norm \(1/g\). Shifting to \(R_\tau=(F+\tau I)^{-1}\) caps the norm at \(1/(g+\tau)\) for \(\tau>0\) and introduces the exact bias \(R-R_\tau=\tau R R_\tau\), checked at \(\tau=1/8\).

### 5b. Nasir al-Din al-Tusi's planar couple

**Verdict** `LAW5_REJECTED_DISANALOGY`

Averaging opposite rotations gives \(S(R_\theta)=\cos\theta\,I\), where \(S(M)=(M+M^\top)/2\). The rational rotation with cosine \(3/5\) and sine \(4/5\) gives \(3I/5\). Decompose a planar matrix as \(M=hI+T+K\) with \(h=\operatorname{tr}(M)/2\), \(T\) symmetric traceless and \(K\) skew. The two maps act by
\[
 S(M)=hI+T,\qquad H_a(M)=hI+\frac{T+K}{1+a}.
\]
They commute. Symmetrization kills \(K\) and fixes all of \(T\). Finite positive damping retains a fraction of each. For a symmetric Hessian the skew part already vanishes.

For \(M=\left(\begin{smallmatrix}3&-1\\3&1\end{smallmatrix}\right)\), put \(H=S(M)=\left(\begin{smallmatrix}3&1\\1&1\end{smallmatrix}\right)\). Then
\[
 S(H)=H,\qquad H_1(H)=
 \begin{pmatrix}5/2&1/2\\1/2&3/2\end{pmatrix},\qquad
 H_1(H_1(H))=H_3(H)\ne H_1(H).
\]
Idempotence separates the maps even under an invertible change of coordinates.

## 6. Wasan and the Japanese theorem on inradii

**Verdict** `OPENED_EXACT_THEOREM`

For a strictly convex quadrilateral \(ABCD\) in boundary order, write \(r_{ABC}\) for the inradius of triangle \(ABC\). Fix the signed difference
\[
 W=(r_{ABC}+r_{ACD})-(r_{ABD}+r_{BCD}).
\]
For the metric comparison suggested by the al-Kindi example, sort the three sums \(AB+CD,\ BC+DA,\ AC+BD\) as \(s_1\le s_2\le s_3\). The Gromov four-point defect is \(\delta=(s_3-s_2)/2\). The diagonals cross, so applying triangle inequalities at their intersection gives \(s_3=AC+BD\).

**Theorem.** Cyclicity forces \(W=0\). Within parallelograms and within the kites below, the converse holds. Even the magnitude of \(W\) cannot be recovered from \(\delta\).

### Why the cyclic sums agree

In a triangle with angles \(\alpha,\beta,\gamma\) and circumradius \(R\),
\[
 r=R(\cos\alpha+\cos\beta+\cos\gamma-1).
\]
Indeed the bracket equals \(4\sin(\alpha/2)\sin(\beta/2)\sin(\gamma/2)\) by angle addition. The half-angle formulas and Heron's identity give the stated radius. For a cyclic quadrilateral all four triangles have the same \(R\). In either triangulation the two angles opposite the diagonal are supplementary, so their cosines cancel. The four remaining cosines, one for each boundary edge, agree across triangulations by the inscribed angle theorem. Both sums therefore coincide, including on every rectangle.

### Factoring the defect

For a parallelogram with sides \(a,b\), area \(K\) and diagonals \(d=AC,\ e=BD\), each triangle on \(AC\) has area \(K/2\) and semiperimeter \((a+b+d)/2\). The same calculation on \(BD\) gives
\[
 W=\frac{2K(e-d)}{(a+b+d)(a+b+e)}.
\]
Equality requires equal diagonals, equivalent to perpendicular adjacent sides by expanding squared lengths. In a rhombus put \(d=2v,\ e=2u,\ c=\sqrt{u^2+v^2}\). The two radii are \(uv/(c+v)\) and \(uv/(c+u)\), so
\[
 W=\frac{2uv(u-v)}{(c+u)(c+v)}.
\]
Only the square has zero defect among nondegenerate rhombi.

For a kite take \(A=(0,p), B=(-w,0), C=(0,-q), D=(w,0)\) with \(p,q,w>0\). Set \(a=\sqrt{w^2+p^2},\ b=\sqrt{w^2+q^2},\ x=p/(a+w),\ y=q/(b+w)\). The two radii on \(BD\) are \(wx,wy\). Each radius on \(AC\) is
\[
 \frac{w(p+q)}{a+b+p+q}=\frac{w(x+y)}{(1+x)(1+y)},\qquad
 W=\frac{w(x+y)(1-x-y-xy)}{(1+x)(1+y)}.
\]
Here \(p/w=2x/(1-x^2)\) and \(q/w=2y/(1-y^2)\). Since \(0<x,y<1\), factoring
\[
 (1-x^2)(1-y^2)-4xy=(1-xy-x-y)(1-xy+x+y)
\]
shows that \(W=0\) exactly when \(pq=w^2\). This is the intersecting chords criterion at the origin. Equivalently the circle through \(A,B,D\) meets the negative vertical axis at depth \(w^2/p\).

### Six exact witnesses

The radius tuples follow the order \(ABC,ACD,ABD,BCD\). For each triangle the verifier checks integer side lengths, positive orientation, Heron's identity and the three distances from the side-weighted incenter. It compares the circle determinant with Ptolemy equality.

| Shape | Vertices in order | Radii | \((W,\delta)\) | Cyclic |
|---|---|---|---|---|
| Rectangle | \((0,0),(3,0),(3,4),(0,4)\) | \((1,1,1,1)\) | \((0,1)\) | Yes |
| Trapezoid | \((-7,0),(7,0),(2,12),(-2,12)\) | \((4,3/2,4,3/2)\) | \((0,2)\) | Yes |
| Rhombus | \((0,4),(-3,0),(0,-4),(3,0)\) | \((4/3,4/3,3/2,3/2)\) | \((-1/3,2)\) | No |
| Kite | \((0,9),(-12,0),(0,-5),(12,0)\) | \((4,4,4,12/5)\) | \((8/5,5)\) | No |
| Parallelogram | \((0,0),(28,0),(36,15),(8,15)\) | \((5,5,6,6)\) | \((-2,4)\) | No |
| Scalene | \((0,0),(0,-28),(21,0),(15,8)\) | \((7,7/2,5,4)\) | \((3/2,4)\) | No |

**Obstruction.** The trapezoid has sorted sums \((18,26,30)\) and the rhombus has \((10,10,14)\). Both give \(\delta=2\), yet their absolute radius defects are \(0\) and \(1/3\). Even among noncyclic examples, \(\delta=4\) gives magnitudes \(2\) and \(3/2\). Thus no function of the metric defect alone determines \(|W|\) or \(W\). Moving the first vertex to the end also reverses \(W\) while preserving \(\delta\). Doubling all coordinates doubles both quantities.

## 7. T1-T4 false-bedrock sieve and verification summary

**T1. Prototype and convention.** The historical comparisons supply questions. The proof in Door 1 fixes the centered normalization and simplex domain. Door 2 counts admissible equilibria separately from polynomial roots. Door 3 transfers the telescoping residual with the recurrence appropriate to each summand. The bit schedule in Door 5 describes a specified rounding model. These restrictions delimit the theorems.

**T2. Basis, coordinate and representation changes.** Squaring the signed sine changes the arithmetic observable in Door 2. Orthogonal diagonalization preserves the operator norm in Door 3. The Newton conversion in Door 4 is invertible modulo \(p\) only below degree \(p\) on the tested range. Door 6 fixes a diagonal order because exchanging the two triangulations changes the sign.

**T3. Duals, quotients and obstructions.** In Door 4 the dual functional \(f\mapsto\Delta^p f(0)\) annihilates every monomial of degree at most \(p\) modulo \(p\), yet takes value 1 on \(B_p\). Evaluation on residues factors through \(\mathbb F_p[t]/(t^p-t)\), which discards the next digit. Door 5 separates loss of input data from inverse sensitivity and distinguishes a projection from damping by idempotence. Door 6 gives unequal radius defects on a single level set of the metric defect.

**T4. Exact certificate.** Integer, \(\mathbb Q\) and \(\mathbb F_p\) calculations passed 10,390 checks. All 19 corrupted claims failed for distinct expected reasons, with at least two per door. R4 produced byte-identical stdout under `-I -B`, `-I -O -B` and `-I -B -W error`. The SHA-256 prefix is `2fe91de14f197ac5` for the JSON excluding its final newline and `1536c8530fbd4efd` for raw stdout including it.

**Final verdict.** Doors 1, 3, 4 and 6 open with exact theorems. Doors 2 and 5 open in part. The local fold survives the arithmetic and physical distinctions, and independent gap data permit stable evaluation. The proposed identification of planar symmetrization with isotropic damping fails.
