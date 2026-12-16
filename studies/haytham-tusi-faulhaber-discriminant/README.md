# Ibn al-Haytham's power sums and al-Ṭūsī's cubic maximum, in Lean 4

Two pieces of exact algebra from the eleventh and twelfth centuries, each proved on its own terms in Lean 4 with no library beyond the core, and each carried one step towards a modern reading: Ibn al-Haytham's power sums to the mod-p behaviour of Faulhaber sums, and Sharaf al-Dīn al-Ṭūsī's maximum to the discriminant of the cubic.

**Status: exploration. Not reviewed by a person. Nothing here is claimed as new mathematics; the contribution is the axiom-free formal check and the independent exact replay.**

The modern bridges are readings, not attributions. Neither author is claimed to have known Fermat's little theorem or the discriminant as such.

## What is proved

Lean `v4.36.0`, `Init` only, no Mathlib. 183 theorems, every one reporting `does not depend on any axioms` (no `propext`, `Quot.sound`, `Classical.choice` or `sorryAx`), and the library re-checked by `leanchecker --fresh`. Ring identities go through a small reflective polynomial normaliser in `HaythamTusi/Core.lean`, so no tactic that pulls in axioms is needed.

### Ibn al-Haytham (`HaythamTusi/HaythamFaulhaber.lean`)

With S_m(n) = 1^m + … + n^m:

- **Telescoping, for all m and n:** (n + 1) S_m(n) = S_{m+1}(n) + Σ_{p=1}^{n} S_m(p). This is the step he uses to climb from one power to the next.
- **Closed forms for m = 0 to 4:** S_0 = n, 2S_1 = n(n+1), 6S_2 = n(n+1)(2n+1), 4S_3 = n²(n+1)², 30S_4 = n(n+1)(2n+1)(3n²+3n−1). The fourth power is the one his paraboloid needs.
- **The paraboloid pinch:** with slices (n² − i²)², the lower sum satisfies 30·L(n) < 16n⁵ and the upper sum 16n⁵ < 30·U(n), and U(n) = L(n) + n⁴. So the solid sits at 8/15 of its cylinder, squeezed by a gap of 1/n.

### The p − 1 wall (`HaythamTusi/FaulhaberWall.lean`)

- **For every prime p** (defined by divisors, nothing imported), p divides S_m(p − 1) for m = 1 when p > 2, m = 2 when p > 3, m = 3 when p > 2 and m = 4 when p > 5. Each follows from the closed form above by cancelling the small denominators 2, 3, 5 against p.
- **For p = 3, 5, 7, 11, 13, 17, 19 by kernel evaluation:** p divides S_m(p − 1) for every 1 ≤ m ≤ p − 2, while S_{p−1}(p − 1) ≡ p − 1 (mod p), and a^{p−1} ≡ 1 (mod p) for every term, which is why the sum jumps at the wall.

### al-Ṭūsī (`HaythamTusi/TusiDiscriminant.lean`)

For the cubic family f(x) = x²(a − x):

- **Master identity, for all integers a and x:** 4a³ − 27x²(a − x) = (3x − 2a)²(3x + a). This is the derivative-free reason the maximum is 4a³/27.
- **Bound and equality:** for a, x ≥ 0, 27x²(a − x) ≤ 4a³; for a > 0 and x ≥ 0, equality holds exactly when 3x = 2a.
- **Tangency margin:** writing 3x = 2a + d, the gap is d²(3a + d), and at x = 2a/3 + δ it is 27(aδ² + δ³). The gap is quadratic in the distance from the critical point, which is what makes 4a³/27 a cliff for the number of positive roots.
- **Discriminant factor:** 0 < c and 27c < 4a³ give c(4a³ − 27c) > 0.
- **Duality and forms:** x²(a − x) agrees with y(a − y)² at y = a − x, and x³ + c = ax² is equivalent to x²(a − x) = c.
- **Witnesses:** a = 3, x = 2 attains the maximum; a = 7, c = 36 has the paired roots 3 < 14/3 < 6.

## Independent replay

`verify_haytham_tusi.py` shares no code with the Lean sources and uses only `int` and `fractions.Fraction`. It checks the telescoping identity for 0 ≤ m ≤ 12 and 0 ≤ n ≤ 60, the closed forms to n = 200, the paraboloid pinch and the 1/n gap to n = 200, the wall for every prime p ≤ 97 and every 1 ≤ m ≤ p − 1, and al-Ṭūsī's identities on the grid −30 ≤ a, x ≤ 30, plus the δ-form in exact fractions. 51,025 checks, 0 failures. Its output is committed as `haytham_tusi_certificate.json` and is byte-identical under `python3 -I -B`, `-I -O -B` and `-I -B -W error`.

## Reproduce

```sh
lake build                                  # also runs Audit.lean: every theorem axiom-free
lake env leanchecker --fresh HaythamTusi
python3 -I -B verify_haytham_tusi.py | diff - haytham_tusi_certificate.json
sha256sum -c SHA256SUMS
```

## Sources

Recalled, not re-read for this study: Ibn al-Haytham's treatise on the measurement of the paraboloid (*Maqāla fī misāḥat al-mujassam al-mukāfi'*, c. 1020), and Sharaf al-Dīn al-Ṭūsī's *al-Mu'ādalāt* (c. 1170) as presented by Rashed. The Lean statements are modern restatements of the arithmetic, not translations of either text.
