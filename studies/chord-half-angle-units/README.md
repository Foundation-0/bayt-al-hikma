# Two quadratic units from chord halving

The rationalised chord identity gives the half-angle tangent as a quotient of chords. This lets us carry the same operation into two quadratic fields, where the Ising and free-field Hagedorn critical values arise as exact units.

For an acute angle $\theta$ on the unit circle, put $C=2\sin\theta$ and $S=2\cos\theta$. Then $C^2+S^2=4$, and

$$
(2-S)(2+S)=C^2.
$$

This is the circle-factorisation part of the stored al-Kāshī theorem at radius one, with $S/2$ as the cosine coordinate. The chord for the angle $\theta$ has square $2-S$, and its complementary chord has square $2+S$. Both chords are positive, so their quotient is

$$
u=\sqrt{\frac{2-S}{2+S}}=\frac{C}{2+S}.
$$

[Al-Kāshī chord theorem](../classical-laurent-biruni-kashi-lean4/ClassicalAlgebraAndOpticsHeritage.lean)

Writing $t=C/S$ gives $S=2/\sqrt{1+t^2}$, hence $u=t/(1+\sqrt{1+t^2})$. The same $u$ is the Cayley coordinate of $(\cos\theta,\sin\theta)$. Inverting the chart gives $((1-u^2)/(1+u^2),2u/(1+u^2))$ and recovers $t=2u/(1-u^2)$. The acute-angle signs select the positive half-angle. The same chart takes the dip ratio $\cos\theta/(1-\cos\theta)$ to $(1-u^2)/(2u^2)$, as in the repository’s al-Bīrūnī reconstruction. [Dip ratio](../../heritage-exact-operators/REPORT.md)

| $t$ | $\sqrt{1+t^2}$ | $u$ | Field norm of $u$ |
|---|---|---|---|
| $1$ | $\sqrt2$ | $\sqrt2-1$ | $-1$ |
| $1/\sqrt3$ | $2/\sqrt3$ | $2-\sqrt3$ | $+1$ |

The first row evaluates the chord quotient in the field of the Ising fixed point. The second evaluates it in the field of the Hagedorn root and recovers the tangent already used in the circumscribed 12-gon check. The contribution here is the shared operator identity with its sign choice and the exact norms of both outputs. [Ising fixed point](https://github.com/Foundation-0/physics0/pull/24), [Hagedorn root](https://github.com/Foundation-0/continuum/pull/83), [12-gon check](../kashi-polygon-acceleration/test_kashi_acceleration_r5.py)

Run `python3 -I -B verify.py --repository ../..` from this directory. [CERT.json](CERT.json) records both exact field evaluations and hashes of the source files. The 1,514 checks include symbolic identities in a free Cayley coordinate and produce identical bytes under `-I -B`, `-I -O -B` and `-I -B -W error`.
