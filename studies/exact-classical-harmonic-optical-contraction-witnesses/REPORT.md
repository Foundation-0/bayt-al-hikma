# Exact Classical Harmonic, Optical, Geodesic & Contraction Witnesses (Pure-$\mathbb{Q}$)

This study archives a self-contained, zero-float (`int` and `fractions.Fraction` only) Python 3 standard-library verification suite for six classical mathematical witness pillars and their structural non-isomorphism boundaries.

## Novelty & Scope Boundary (`N0` Prior Art vs. `N1` Unified Certification)
- **Prior Art (`N0`):** All classical theorems, numerical tables, and primary treatises (al-Fārābī, Ibn al-Haytham, Abū al-Wafāʾ al-Būzjānī, al-Bīrūnī, Jamshīd al-Kāshī, al-Karajī, al-Samawʾal al-Maghribī, Thābit ibn Qurra, Qin Jiushao, Ibn al-Nafīs, Ibn Sīnā, and al-Kindī) are historical prior art (`N0`).
- **Unified Pure-$\mathbb{Q}$ Verification (`N1`):** Consolidates all six exact witness pillars with fail-closed R5 must-fail negative controls, strict Zone-B I/O & canonical JSON verification, and bit-identical three-mode isolated execution (`-I -B`, `-I -O -B`, `-I -B -W error`).

---

## Six Exact Pure-$\mathbb{Q}$ Pillars

1. **al-Fārābī (*Kitāb al-Mūsīqā al-Kabīr*) — Exact Harmonic Ratios & `12-TET` Obstruction:**
   - Exact rational intervals: fifth `3/2`, fourth `4/3`, whole tone `9/8`, neutral three-quarter tone `12/11`, Zalzal neutral third `27/22 = (9/8)(12/11)`, tetrachord closures `(9/8)(12/11)(88/81) = 4/3` and `(12/11)(11/10)(10/9) = 4/3`, limma `256/243`, apotome `2187/2048`, and Pythagorean comma `(3/2)^12 / 2^7 = 531441/524288 > 1`.
   - Exact number-theoretic proof via prime factorization that `6/6` classical intervals (`9/8`, `12/11`, `27/22`, `88/81`, `4/3`, `3/2`) lie strictly outside the equal-temperament grid `2^(k/12)`.

2. **Ibn al-Haytham (*Kitāb al-Manāẓir*, *On Isoperimetric Figures*) & Abū al-Wafāʾ al-Būzjānī — Optics, Symplectic `GRIN`, Isoperimetry & Quartics:**
   - Homogeneous spherical longitudinal focal aberration defect `Delta_f = f(1/4) - f(3/4) = 3/8 > 0` (`R=1`, `n=4/3`, paraxial `f_0 = 4`) vs discrete symplectic Cayley gradient-index (`GRIN`) propagator (`a = 1/3`, `cos = 4/5`, `sin = 3/5`, `det = 1`, `16`-step quadratic phase-space drift `= 0`).
   - Exact polygonal isoperimetric squared ratios `(A_6/P_6^2)^2 / (A_4/P_4^2)^2 = 4/3` and `(A_6/P_6^2)^2 / (A_3/P_3^2)^2 = 9/4` alongside `C_[16,11,4]` (`2,048` codewords, `A_4 = 140`), `A_16` theta-series ball bounds, and exact `Block-H4` / `Sylvester H_16` / `Sloane Had.16.3` (`t=6` minimax margin `-3/7` vs `-1/3`) orthogonality.
   - Alhazen spherical reflection quartic rational-root obstructions (`(9, 4, -36, 4, 3)` and `(3, 7, -18, -1, 1)` have `0` rational roots vs symmetric `t = 0`) and Haytham–Khayyām quadrilateral curvature trichotomy (`5/16 > 0`, `0`, `-3/13 < 0`).

3. **al-Bīrūnī (*al-Qānūn al-Masʿūdī* & *Taḥdīd Nihāyāt al-Amākin*) — Geodesic Earth Radius:**
   - Exact rational mountain-dip formula at Nandana (`h = 652055/1000` cubits, `cos(34')` 3-sexagesimal-place `59/60 + 59/3600 + 49/216000`): `R = 28167341479/2200` cubits (`12803337.0359` cubits, `|R - 12803337| = 79/2200 < 1`, `within_1_cubit = True`), contrasting against 2-place truncation (`> 1000` cubits error).

4. **Jamshīd al-Kāshī (*Risāla al-Watar wa-l-Jayb*) — Contractive Cubic Fixed Point & Rationalized Chords:**
   - Exact `sin(1°)` cubic fixed-point Lipschitz contraction factor `L = 3 * B^2 / p = 1/625` (`p = 45/60 = 3/4`, `B = 1/50`) with 4 pure-`isqrt` rational Banach contraction steps pinning `sin(1°) = 0.017452406437` (`12` decimal places) + rationalized chord identity `c_{2n}^2 = c_n^2 / (2 + s_n)` avoiding subtraction cancellation.

5. **al-Karajī & al-Samawʾal (*al-Bāhir*), Thābit ibn Qurra, Qin Jiushao & Ibn al-Nafīs:**
   - Exact non-Archimedean order valuation `v_0` on the Laurent polynomial ring $\mathbb{Q}[x, x^{-1}]$ (`v_0(f+g) = min(v_0(f), v_0(g)) = -2`, `v_0(fg) = v_0(f) + v_0(g) = -3`, exact geometric inverse identity) paired with the explicit Archimedean `x = 2` negative control (`|(f+g)(2)| > max(|f(2)|, |g(2)|)`).
   - Thābit ibn Qurra amicable boundary (`n=2` `(11, 5, 71) -> (220, 284)` and `n=4` `(47, 23, 1151)` all prime vs `n=3` composite `287 = 7 * 41`), Qin Jiushao coprime `(4, 5) -> 20` vs non-coprime `(4, 6) -> 12` generalized CRT + Pisano `(1, 2, 1)` collapse, and Ibn al-Nafīs `2×2` grounded pulmonary Schur determinant `97/5` (`w_s = 3/5, w_1 = 2, w_2 = 7`) vs intact-septum boundary (`14`).

6. **Honest Boundary Certificate (Ibn Sīnā *al-Qānūn* `3×3` & al-Kindī *Quwā* / *Kitāb Kīmiyāʾ al-ʿIṭr* `2^k`):**
   - Pinned primary-corpus provenance (`sina_qanun` `703,603` tokens + OpenITI SHA-256 digests), pure-$\mathbb{Z}$ `3×3` Cartesian taste-temperament table (`9` cells), `2^k` compounding ladder (`1, 2, 4, 8, 16`), and 2-adic tree $\mathbb{Z}/8\mathbb{Z}$ (`Gromov delta = 0`) vs $C_4$ cycle (`delta = 1`).
   - Formal non-isomorphism obstruction (`EXACT_SCOPE_OBSTRUCTION`, `isomorphic_to_modern_hyperbolic_olfaction = false`): proves classical finite combinatorial medicinal/aromatic taxonomies carry zero negative sectional curvature ($\mathbb{H}^3$), zero SMILES graph Betti/Wiener topology, and zero asymmetric evolutionary receptor minimax risk.

---

## Reproduction

```bash
python3 -I -B studies/exact-classical-harmonic-optical-contraction-witnesses/test_classical_witnesses_r5.py
python3 -I -O -B studies/exact-classical-harmonic-optical-contraction-witnesses/test_classical_witnesses_r5.py
python3 -I -B -W error studies/exact-classical-harmonic-optical-contraction-witnesses/test_classical_witnesses_r5.py
python3 -I -B studies/exact-classical-harmonic-optical-contraction-witnesses/verify_classical_witnesses.py --check studies/exact-classical-harmonic-optical-contraction-witnesses/classical_witnesses_certificate.json
```
