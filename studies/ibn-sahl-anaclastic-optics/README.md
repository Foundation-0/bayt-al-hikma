# Ibn Sahl’s anaclastic optics

For $0<q<p$, put $n=p/q$ and $B=p^2-q^2$. Every axial ray from glass meeting the sheet
$Bu^2-q^2(y^2+z^2)=q^2B$ at $(-u,y,z)$ with $u\ge q$ reaches $(p,0,0)$ with the same optical path. Its unnormalised margin against total internal reflection (TIR) is **exactly $q^4B^2$**, independent of aperture. The sphere matching the vertex and curvature loses both properties.

## Provenance and scope

**N0 · Historical prior art.** Abū Saʿd al-ʿAlāʾ ibn Sahl, Baghdad, c. 984 CE, *Kitāb al-Ḥarrāqāt* (*On Burning Instruments*). The geometric ratio and anaclastic construction precede the modern sine notation. For right triangles with common opposite leg $h>0$, hypotenuses $H_i$ and adjacent legs $a_i$, clearing the denominators gives $pH_1=qH_2$ and hence
$q^2(a_2^2-a_1^2)=B(a_1^2+h^2)>0$.

The source pin identifies Roshdi Rashed’s 1996 critical Arabic edition and commentary, *Geometry and Dioptrics in the 10th Century: Ibn Sahl, al-Qūhī and Ibn al-Haytham*, [Internet Archive elshandawily478](https://archive.org/details/elshandawily478). The catalogue record is `ibn_sahl_dioptrique_refraction_rashed` at
`04_optics_mechanics_chemistry/ibn_sahl_wa_al_quhi_4th_century_h/al_handasa_wa_al_dioptrique/02_critical_arabic_edition/roshdi_rashed_dioptrique_edition/schema_metadata.json`.
The certificate pins this metadata, with no network dependency or claim of manuscript authentication.

**N0 · Unified certification and computation.** The contribution here is a single formalised treatment of the triangle ratio, hyperboloid, critical cone, dual and conjugate surfaces, spherical obstruction, index obstructions and rational generator. The optics is classical; the novelty is packaging, not a new mechanism. The integer proofs, rational oracle and fixed-point implementation share cleared equations. The constructive integer arithmetic and polynomial checker are adapted from the repository’s horology study. No historical priority is claimed for the modern vector formulation or the comparison metrics.

## Geometry

Write $d=(1,0,0)$, $N=(Bu,q^2y,q^2z)$, $v=(u+p,-y,-z)$ and $r=pu+q^2$. On the physical sheet,

$$q^2\|v\|^2=r^2,\qquad q^2(v\times N)=pr(d\times N),\qquad v\cdot N=Br>0.$$

The cleared optical path length (OPL) from $x=-X_0$ is $p(X_0-u)+r=pX_0+q^2$. The margin factors even off the surface,

$$q^2\|N\|^2-p^2\|d\times N\|^2=q^2B[Bu^2-q^2(y^2+z^2)].$$

The asymptotic cone is therefore exactly critical away from its apex. The normalised angular margin approaches zero as the normal grows. Perturbing $B$ to $C$ in the normal changes the cleared transverse Snell residual by $(C-B)q^2yu$. Equal indices collapse the surface normal on the locus, and $0<p<q$ excludes $u>q$.

For air entering glass, $Bu^2+p^2(y^2+z^2)=p^2B$ gives focus $(q,0,0)$ and cleared OPL $qX_0+p^2$. Joining reversed and forward hyperboloids of scales $s_1,s_2$ about a centre plane gives $p(D_1+D_2)+q^2(s_1+s_2)$ wherever both faces exist with non-negative glass thickness.

The osculating sphere has radius $R=B/q$, centre $(-p^2/q,0)$ and vertex $(-q,0)$. At height $y$ its hyperbolic residual is $p^2(u-q)^2$. For $v=(p+u,-y)$ and $N_s=(p^2-qu,qy)$ the squared Snell discrepancy is

$$q^2[p^2\|v\|^2(qy)^2-q^2\det(v,N_s)^2]=2p^3q^3y^2(p+q)(u-q).$$

This is strictly positive off axis for $u>q$. Transmitted rays cross the axis early. Beyond $p|y|=B$ the margin $q^2(B^2-p^2y^2)$ is negative and no transmitted ray exists.

## Comparison in vertex radii

Set $t=y/R$, $g=n^2-1$, $f=1/(n-1)$ and let $s$ denote sag in units of $R$. The normal is proportional to $(c,t)$. For the hyperbola $c=\sqrt{1+gt^2}$ and $s=(c-1)/g$. For the sphere $c=\sqrt{1-t^2}$ and $s=1-c$. For the paraboloid $c=1$ and $s=t^2/2$. With $L=f+s$ the axial distance to the intercept is $A=(c+n\sqrt{c^2-gt^2})/g$. The signed errors are

$$\delta f=A-L,\qquad \delta y=t-tL/A,\qquad \Delta\mathrm{OPL}=\sqrt{L^2+t^2}-f-ns.$$

The certificate records outward-rounded integer endpoint pairs divided by $10^{36}$. Integer square roots first bracket radicals at spacing $10^{-48}$. Every reported interval has width below $10^{-30}$. Hyperbolic errors are exactly zero by cancellation. For trapped rays both intercept fields are null. OPL still measures the geometric path to the reference focus. Zero discriminant counts as limiting transmission.

Each entry counts surviving rays out of 25 equally spaced heights $t=i/25$. The indices are rational modelling choices, independent of wavelength.

| Medium | Index | Hyperbola | Sphere | Paraboloid |
|---|---:|---:|---:|---:|
| Water | 4/3 | 25 | 18 | 25 |
| Crown glass | 3/2 | 25 | 16 | 22 |
| Pythagorean Flint | 5/3 | 25 | 15 | 18 |
| Dense Pythagorean Flint | 17/15 | 25 | 22 | 25 |
| Sapphire | 7/4 | 25 | 14 | 17 |
| Diamond | 12/5 | 25 | 10 | 11 |
| BK7 approximation | 73/48 | 25 | 16 | 21 |

All 21 additional hyperbolic rays at $t=3/2,2,3$ transmit. The sphere has no intersection there. For crown glass at $t=2/5$, the measured errors in units of $R$ are rounded below.

| Surface | Transverse | Longitudinal | OPL |
|---|---:|---:|---:|
| Hyperbola | 0 | 0 | 0 |
| Sphere | −0.092197 | −0.390273 | −0.003693 |
| Paraboloid | −0.044133 | −0.206687 | −0.001888 |

## Reproduction and bounds

Run from the repository root with Lean 4.36.0, Python 3.12 or later, GCC, flock and GNU core utilities.

```sh
sh studies/ibn-sahl-anaclastic-optics/check.sh
```

The pure Init library has **46 domain theorems and 107 arithmetic and reflection theorems**. All 153 give literal empty dependencies under `#print axioms`. The script builds and replays the library in temporary directories, checks three isolated Python modes, and tests both optimised and address/undefined-behaviour sanitiser builds. The mutation suite kills 80/80 changes across the oracle, verifier and proofs. The manifest covers every study file except itself.

From the study directory, `python3 -I -B oracle.py --emit-cert FILE` writes canonical JSON. The conjugate samples list radius, dual distance numerator, both scales and total cleared OPL. Sphere samples list $u,y$, discrepancy and margin. Use `--emit-c-inputs DIR` to generate the two inputs and expected output for `kernel bench.txt rays.txt`.

* The 672 bench rows contain $\alpha,\beta,k,m,p,q,b,U,Y,W,D_x,D_y,r$. Euclid gives $(p,q,b)=(\alpha^2+\beta^2,\alpha^2-\beta^2,2\alpha\beta)$. Set $(U,Y,W)=(q(k^2+m^2),2bkm,k^2-m^2)$. Then $(D_x,D_y)=(q(U+pW),-qY)$ has norm $r=pU+q^2W$ without a square root. The kernel bounds $0<\beta<\alpha\le16$, $p\le256$ and $|m|<k\le32$ before checking each identity with two-word products.
* The 546 ray rows contain shape (0, 1 or 2 in table order), $p,q,a,d$ and $\lfloor2^{32}a/d\rfloor$. Require $0<q<p\le256$, $1\le d\le25$ and $0<a/d\le1$ (up to 3 for the hyperbola). The output appends transmission, absolute miss (−1 when trapped) and signed OPL error. Integer divisions floor positive intermediates. TIR uses the exact fraction before rounding. The oracle checks bit equality and bounds the sampled errors against the rational intervals to within 512 Q32.32 units. This numerical check applies to the sampled grid. The Lean proofs cover the algebra, without claiming formal verification of the C implementation.
* Exit codes are 2 for invocation or file errors, 3 for malformed or empty streams, 4 for invalid bench vectors and 5 for invalid rays.

One sampled, hardware-dependent optimised run over a million crown-glass rays per surface measured 2,337,940 hyperbolic and 1,985,159 spherical rays per CPU second (the CI runner reports different rates). These timings are illustrative and are not a benchmark or a headline claim. At $p=2^{27},q=2^{26}$ the exact spherical margin signs one Q32.32 step below, at and above cutoff were $+1,0,-1$. The separate binary64 diagnostic returned zero in all three cases.
