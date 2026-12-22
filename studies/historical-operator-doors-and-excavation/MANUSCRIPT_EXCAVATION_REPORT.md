# Wave 2 Manuscript Excavation: Primary-Source Operator Extraction from the Classical Arabic Scientific Corpus

## 1. Scope and method

This report documents a primary-source sweep of the classical Arabic scientific corpus on disk, targeting mathematical, optical and mechanical operators not already represented in the 22-object historical baseline. Every candidate below is grounded in an actual file read on disk, with a relative corpus path, line numbers, a verbatim Arabic quotation and an English translation. Where a scholar's folder contains only bibliographic metadata, a README or a short catalog, that is stated plainly and no equation is attributed to it.

Two OCR conventions must be kept in view when reading the verbatim quotations. In the critical Arabic text of al-Khwarizmi al-Katib the superscript numerals are printed normally, while in the OCR text of Fuat Sezgin's *Geschichte des arabischen Schrifttums* (Arabic translation, Vol. V) exponents, square signs and radical signs are frequently flattened. Each such case is marked in the dossier and the mathematical content is confirmed independently by the numbers that the same passage states.

All exact integer objects were generated and validated by Python against the schema accepted by the compiled C11 algebraic sieve (`hist_alg_sieve`): ascending integer coefficients for polynomials, strictly symmetric square integer matrices, and exact integer sequences of length 8 to 16.

## 2. Corpus inventory: what is actually on disk

### 2.1 Overall structure of the three target directories

The three directories inspected contain 403 files in total: 171 CSV files, 171 JSON files, 20 JSONL files and 41 Markdown files.

- The 171 CSV files and 171 JSON files are archival manifests and `schema_metadata.json` records (titles, shelfmarks, editors, publication data, PDF filenames). They contain no mathematical text.
- 36 of the 41 Markdown files are `README.md` pages describing the archival tiers. The remaining 5 Markdown files duplicate the full text stored in the corresponding JSONL records.
- Only 9 of the 20 JSONL files carry a non-empty `full_text` field. The other 11 JSONL files are structured catalogs (chapter lists, machine lists, manuscript lists, specific-gravity table).

### 2.2 Works that exist as full primary or scholarly text on disk

| Work | Relative path | Full text length | Author / date |
|---|---|---|---|
| *Kitab al-Madkhal ila Ilm al-Adad* (Nicomachus, trans. by Thabit ibn Qurra) | `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl` | 154,480 characters | Thabit ibn Qurra (d. 288 AH / 901 CE), 9th to 10th c |
| *Makhrutat Abullunus* (Apollonius, *Conics* V, trans. Thabit ibn Qurra) | `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/makhrutat_abollonius/thabit_ibn_qurra_makhrutat.jsonl` | 13,127 characters | Thabit ibn Qurra, 9th to 10th c |
| *Mafatih al-Ulum* | `03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/al_khwarizmi_mafatih_al_ulum.jsonl` | 164,374 characters | Abu Abdallah al-Khwarizmi al-Katib (d. after 387 AH / 997 CE), 10th c |
| *Istikhraj al-Awtar fi al-Da'ira* | `03_mathematics/abu_al_rayhan_al_biruni_362_440h/istikhraj_al_awtar/al_biruni_istikhraj_al_awtar.jsonl` | 118,354 characters | al-Biruni (d. 440 AH / 1048 CE), 11th c |
| *Ifrad al-Maqal fi Amr al-Zilal* | `03_mathematics/abu_al_rayhan_al_biruni_362_440h/ifrad_al_maqal_amr_al_zilal/al_biruni_amr_al_zilal.jsonl` | 230,178 characters | al-Biruni, 11th c |
| *Tahqiq ma li-l-Hind* | `03_mathematics/openiti_classical_mathematics/full_texts/01_تحقيق_ما_للهند_من_مقولة_مقبولة_في_ا.md` (same text in `openiti_classical_mathematics.jsonl`) | 587,510 characters | al-Biruni, 11th c |
| *Geschichte des arabischen Schrifttums*, Vol. V: Mathematik | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md` (same text in `fuat_sezgin_gas_mathematics.jsonl`) | 981,633 characters | Fuat Sezgin, 20th c (secondary scholarly survey) |
| *Kitab al-Manazir* | `04_physics_optics/openiti_classical_physics_optics/full_texts/02_كتاب_المناظر.md` | 760,258 characters | Ibn al-Haytham (d. 430 AH / 1039 CE), 11th c |
| *Tabi'iyyat Kitab al-Shifa* | `04_physics_optics/openiti_classical_physics_optics/full_texts/01_طبيعيات_كتاب_الشفاء__السماع_الطبيعي.md` | 166,347 characters | Ibn Sina (d. 428 AH / 1037 CE), 11th c |
| *Geschichte des arabischen Schrifttums*, Vol. IV: Chemie | `04_physics_optics/fuat_sezgin_gas_alchemy_chemistry/full_texts/Fuat_Sezgin_GAS_Vol_04.md` | 867,718 characters | Fuat Sezgin, 20th c |

### 2.3 Structured catalogs only (no treatise text)

| Folder | What is present | What is absent |
|---|---|---|
| `03_mathematics/abu_al_wafa_al_buzjani_328_388h/` | README and metadata CSV/JSON | No text, no PDF; the *Kitab fima yahtaju ilayhi al-sani* is metadata only |
| `03_mathematics/abu_bakr_al_karaji_d410h/` | README and metadata CSV/JSON for *al-Fakhri* and *Inbat al-Miyah* | No text, no PDF |
| `03_mathematics/ghiyath_al_din_al_kashi_d832h/` | README and metadata for *Miftah al-Hisab* | No text, no PDF |
| `03_mathematics/ghiyath_al_din_omar_khayyam_439_515h/` | README, metadata and a 4-line catalog of equation counts (6, 6, 14, 4) | No text, no PDF |
| `03_mathematics/nasir_al_din_al_tusi_597_672h/` | README, metadata and a 5-line catalog of *Kitab Shakl al-Qatta'* | No text, no PDF |
| `03_mathematics/ibrahim_ibn_sinan_ibn_thabit_296_335h/` | Metadata CSV/JSON only | No text, no PDF |
| `03_mathematics/abu_nasr_mansur_ibn_ali_ibn_iraq_d427h/` | Metadata only | No text, no PDF |
| `03_mathematics/ibn_al_banna_al_marrakushi_654_721h/` | Metadata only | No text, no PDF |
| `03_mathematics/ibn_al_haim_al_ishbili_753_815h/`, `ibn_al_yasmin_al_fasi_d601h/`, `ibn_durayhim_wa_ibn_dunaynir_7th_8th_h/` | Metadata only | No text, no PDF |
| `03_mathematics/kushyar_ibn_labban_al_jili_d420h/` | README and metadata | No text, no PDF |
| `04_optics_mechanics_chemistry/ibn_sahl_wa_al_quhi_4th_century_h/` | README and metadata for the Roshdi Rashed edition of *al-Handasa wa-al-Dioptrique* | No text, no PDF; no equation is recoverable from this folder |
| `04_optics_mechanics_chemistry/abd_al_rahman_al_khazini_480_550h/` | 7-line specific-gravity catalog `mizan_al_hikmah_specific_gravity_catalog.jsonl` | No treatise text |
| `04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/` | 7-line maqala catalog of *Kitab al-Manazir* | The actual text is in `04_physics_optics/openiti_classical_physics_optics/` |
| `04_optics_mechanics_chemistry/kamal_al_din_al_farisi_665_718h/` | 4-line catalog of *Tanqih al-Manazir* | No text |
| `04_optics_mechanics_chemistry/badi_al_zaman_al_jazari_530_602h/`, `banu_musa_ibn_shakir_d265h/`, `taqi_al_din_al_dimashqi_932_993h/` | Machine or chapter catalogs (50, 4 and 5 records) | No mathematical text |
| `04_physics_optics/british_library_optics_mechanics/` and `03_mathematics/british_library_mathematics_manuscripts/` | Bibliographic catalogs (7 and 23 records) | No text |
| `04_physics_optics/fuat_sezgin_gas_alchemy_chemistry/` | Sezgin GAS Vol. IV full text (chemistry, mineralogy) | No mathematical treatises; not used for candidates |

### 2.4 Honest negative findings

- No primary text of Ibn Sahl, al-Quhi, al-Khazini, Ibn al-Banna, Ibrahim ibn Sinan, al-Buzjani, al-Kashi, Sharaf al-Din al-Tusi, al-Karaji, Omar Khayyam, Nasir al-Din al-Tusi, Kushyar ibn Labban, Ibn al-Haim, Ibn al-Yasmin or Ibn Durayhim exists in these three directories. Their folders contain only manifests, READMEs, or short catalogs.
- The *Kitab al-Manazir* full text and the *Tabi'iyyat al-Shifa* full text are present, but they are qualitative physics and geometry: no numerical parameter, polynomial or table with exact figures is stated in them. The optical caustic and refraction material therefore yielded no exact-integer object beyond the existing baseline entries.
- `Ifrad al-Maqal fi Amr al-Zilal` is a complete prose treatise on shadows, tangents and cotangents, with explicit rational scale conversions (for example 12 fingers = 60 parts, 7 feet, 6.5 feet), but its numerical tables are not present in the OCR text. It yielded no numeric sequence or matrix that is not already a trivial rational ratio.
- *Istikhraj al-Awtar* is complete and contains the famous 10-case classification of spherical triangles (four lines of table, lines 724 to 746), but the 10 cases are a combinatorial list (one of each angle-type multiset) with no numerical coefficients. It yielded no polynomial, matrix or sequence beyond uniform counts.

## 3. Candidate dossiers

The 14 candidates are numbered C01 to C14. Each dossier gives the source path (relative to the heritage corpus root), line numbers, the verbatim quotation, a translation, the bare coordinate-free operator, the integer encoding, invariants, and the match against the 14 modern objects in the baseline.

### C01 `biruni_nonagon_cubic`

- Scholar: Abu Rayhan al-Biruni (11th century CE).
- Source file: `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L8189.
- Context: Sezgin reports al-Biruni's construction of the regular nonagon from *al-Qanun al-Mas'udi*; the *Qanun* itself is not in the corpus.
- Verbatim quotation (L8189):

> واستخراج جذور التربيع (()) . هذا ويرجع البيروني استخراج أضلاع متسع منتظم إلى المعادلة التكعيبية : س" = 1 +۳ س (حيث س الوتر إلى ٢ من محيط الدائرة). ومما يؤسف له أننا لا نملك أن نعلم كيف حل البيروني هذه المعادلة (٢).

- Translation: "And the extraction of square roots (()). Now al-Biruni reduces the extraction of the sides of a regular nonagon to the cubic equation: x^3 = 1 + 3x (where x is the chord corresponding to 2 of the circumference of the circle). And it is regrettable that we are not in a position to know how al-Biruni solved this equation (2)."
- OCR note: the superscript 3 of the first `س` is printed as a quotation-like mark (`س"`). The equation `س^3 = 1 + 3 س` is unambiguous in context and is the nonagon cubic.
- Stage A to Stage B: from the chord construction of the regular nonagon, strip the geometric terminology and move all terms to one side: `x^3 - 3x - 1 = 0`.
- Integer encoding: `kind = "poly"`, `coeffs = [-1, -3, 0, 1]`.
- Invariants: degree 3, primitive, irreducible over Q, discriminant `81 = 3^4` (a perfect square), hence Galois group `A_3 = C_3` (cyclic). The three real roots are `2 cos(pi/9) = 1.8793852415718169`, `2 cos(5 pi/9) = -0.3472963553338607`, `2 cos(7 pi/9) = -1.532088886237956`. Modulo 3 the polynomial is `x^3 - 1 = (x - 1)^3`, so `p = 3` is the only ramified prime; for `p != 3` the polynomial splits completely exactly when `p = +/- 1 (mod 9)`, otherwise it stays irreducible with a 3-cycle.
- Predicted modern frontier target and sieve result: `c7_spectral_minimal_cubic` (`x^3 + x^2 - 2x - 1`, minimal polynomial of `2 cos(2 pi/7)`, also cyclic `C_3`). Sieve score 68, 4 of 12 comparable primes with equal Frobenius type, 3 of 3 real roots, Holm-adjusted p = 0.019598 (pooled and stratified).
- Disanalogy and honest warning: this is the same Galois type and the same cyclotomic-real-cubic mechanism as the modern C7 object, but with a different ramification prime (3 instead of 7) and a different discriminant (81 instead of 49). It is also affinely equivalent to one object that is already in the 22-object historical baseline, namely the trisection cubic `8x^3 - 6x + 1` (substitute `x = -y/2` to get `-(y^3 - 3y - 1)`). It is therefore a new documented provenance and a new explicit polynomial, but not a new isomorphism class; the sieve should be read as linking it to the same cyclic-cubic family rather than as discovering an independent family.

### C02 `karaji_square_minus_10x_plus_21`

- Scholar: Abu Bakr al-Karaji (d. 410 AH / 1019 CE, 11th century).
- Source file: `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L6825-L6826.
- Verbatim quotation (L6825-L6826):

> أما في المعادلة س + ۲۱ = ۱۰س فيأخذ المجهول قيمتين مختلفتين (هماس = ۷
> وس, = ٣)

- Translation: "As for the equation x^2 + 21 = 10x, the unknown takes two different values (one of them = 7, and the other = 3)."
- OCR note: the superscript 2 of `س` is flattened in the OCR, so the line prints `س + ۲۱ = ۱۰س`; the same passage immediately gives the two values 7 and 3, and both satisfy `x^2 - 10x + 21 = 0` (49 - 70 + 21 = 0 and 9 - 30 + 21 = 0).
- Stage A to Stage B: from the equation with two positive roots, move all terms to one side: `x^2 - 10x + 21 = 0`.
- Integer encoding: `kind = "poly"`, `coeffs = [21, -10, 1]`.
- Invariants: degree 2, primitive, discriminant `16 = 4^2`, roots 3 and 7, Galois group trivial (`C_1`), splits over Q. The only ramified prime is `p = 2`. Sieve report: repeated-root degree 0, 2 distinct real roots, no negative roots.
- Predicted modern frontier target and sieve result: closest modern object is `clebsch_2k2_gram_9x`, score 16, class `B_one_step_lift`, Holm-adjusted p = 1.000000.
- Disanalogy: a split quadratic with rational spectrum is structurally much simpler than the 3x3 Gram matrices it matches weakly; the match is a low-score one-step lift, not a genuine frontier coincidence.

### C03 `khwarizmi_square_plus_10x_minus_39`

- Scholar: Muhammad ibn Musa al-Khwarizmi (9th century).
- Source file: `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L4187.
- Verbatim quotation (L4187, two contiguous excerpts from the same line):

> وعلى سبيل المثال تعلل طريقة حل المعادلة التربيعية س + ب س=ح - في المثال العددي س+ ۱۰ س = ۳۹ - بإنشائيين تربيعيين مختلفين .

> فمساحة المربع الكبير المنشأ تساوي س ٢ + ١٠ س ٢٥٠ أو تساوي ٦٤ حيث إن س ۲-۱۰ س=۲۹ . وضلع المربع الكبير إذن ٦٤٧ - ٨ وضلع المربع الصغير س = ٨-٥-٣ .

- Translation: "For example, he explains the method of solving the quadratic equation x^2 + b x = c, in the numerical example x^2 + 10x = 39, by two different square constructions. ... The area of the constructed large square equals x^2 + 10x + 25, or equals 64, since x^2 + 10x = 39. Hence the side of the large square is sqrt(64) = 8, and the side of the small square is x = 8 - 5 = 3."
- OCR note: the OCR has flattened `x^2` to `س` in some places and has merged `+ 25` and `39` into `٢٥٣٩`; it also renders the square-root sign as `٦٤٧ - ٨` for `sqrt(64) = 8`. The final `x = 8 - 5 = 3` is intact and fixes the meaning.
- Stage A to Stage B: from the worked example `x^2 + 10x = 39`, move the constant to the left: `x^2 + 10x - 39 = 0`.
- Integer encoding: `kind = "poly"`, `coeffs = [-39, 10, 1]`.
- Invariants: degree 2, primitive, discriminant `256 = 16^2`, roots 3 and -13, Galois group `C_1`, splits over Q. Only `p = 2` ramifies. Sieve report: 2 distinct real roots, 1 negative root.
- Predicted modern frontier target and sieve result: closest modern object `clebsch_2k2_gram_9x`, score 16, class `B_one_step_lift`, Holm-adjusted p = 1.000000.
- Disanalogy: same remark as C02: a rational-spectrum quadratic, no repeated root and no cusp; the weak match is not significant.

### C04 `ibnturk_square_minus_10x_plus_30`

- Scholar: Abd al-Hamid ibn Turk (9th century), *Kitab al-Jabr wa-al-Muqabala* (partially preserved), as reported by Sezgin.
- Source file: `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L4358.
- Verbatim quotation (L4358):

> ومن الجدير بالذكر معالجة المعادلة س + ح = ب س لدى ابن ترك، التي يعرضها في الأمثلة س٢ + ٢١ = ١٠س، س + ٢٥ = ١٠ س، س + ٩ = ٦س، س + ٣٠ = ١٠س. فالمثال الأول استخدم للإيضاح بالنسبة للجذرين الموجبين . أما الثاني والثالث فقد استخدما بالنسبة للحالة الخاصة س = - أما المثال الرابع فقد استخدم لبيان

- Translation: "Worthy of note is Ibn Turk's treatment of the equation x^2 + c = b x, which he presents in the examples x^2 + 21 = 10x, x^2 + 25 = 10x, x^2 + 9 = 6x, x^2 + 30 = 10x. The first example was used to explain the case of two positive roots. The second and third were used for the special case x = ... As for the fourth example, it was used to show ..."
- OCR note: only the first item of the list explicitly carries the superscript (`س٢`); the remaining items are understood as the same family `x^2 + c = b x` by the sentence that introduces them. The fourth example `x^2 + 30 = 10x` is the one chosen here because its discriminant is negative.
- Stage A to Stage B: from the fourth example `x^2 + 30 = 10x`, move all terms to one side: `x^2 - 10x + 30 = 0`.
- Integer encoding: `kind = "poly"`, `coeffs = [30, -10, 1]`.
- Invariants: degree 2, primitive, discriminant `100 - 120 = -20 = -4 * 5`, no real roots, complex conjugate roots `5 + i*sqrt(5)` and `5 - i*sqrt(5)`, Galois group `C_2` over R (nontrivial complex conjugation), ramified primes 2 and 5. Sieve report: 0 distinct real roots.
- Predicted modern frontier target and sieve result: closest modern object `clebsch_2k2_gram_9x`, score 4, class `none`, Holm-adjusted p = 1.000000.
- Disanalogy: no modern object in the baseline has a non-real conjugate pair at such low degree with no real roots; the sieve's weak score reflects the absence of any genuine spectral partner.

### C05 `ibnturk_square_minus_6x_plus_9`

- Scholar: Abd al-Hamid ibn Turk (9th century), *Kitab al-Jabr wa-al-Muqabala*, as reported by Sezgin.
- Source file: `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L4358.
- Verbatim quotation (L4358):

> ومن الجدير بالذكر معالجة المعادلة س + ح = ب س لدى ابن ترك، التي يعرضها في الأمثلة س٢ + ٢١ = ١٠س، س + ٢٥ = ١٠ س، س + ٩ = ٦س، س + ٣٠ = ١٠س. فالمثال الأول استخدم للإيضاح بالنسبة للجذرين الموجبين . أما الثاني والثالث فقد استخدما بالنسبة للحالة الخاصة س = - أما المثال الرابع فقد استخدم لبيان

- Translation: "Worthy of note is Ibn Turk's treatment of the equation x^2 + c = b x, which he presents in the examples x^2 + 21 = 10x, x^2 + 25 = 10x, x^2 + 9 = 6x, x^2 + 30 = 10x. The first example was used to explain the case of two positive roots. The second and third were used for the special case x = ... As for the fourth example, it was used to show ..."
- Stage A to Stage B: from the third example `x^2 + 9 = 6x`, move all terms to one side: `x^2 - 6x + 9 = (x - 3)^2`.
- Integer encoding: `kind = "poly"`, `coeffs = [9, -6, 1]`.
- Invariants: degree 2, primitive, discriminant 0, a double rational root at 3, Galois group `C_1`. Modulo every prime `p != 3` the reduction is a square with a double root; at `p = 3` it is `x^2`. Sieve report: repeated-root degree 1, 1 distinct real root.
- Predicted modern frontier target and sieve result: `k14_apex_gram_3x` (3x3 scalar spectrum 1,1,1, triple root). Sieve score 64, 12 of 12 comparable primes with equal Frobenius type, class `B_one_step_lift`, lift score 30, Holm-adjusted p = 0.019598 (pooled and stratified).
- Disanalogy: the match is driven by the all-repeated-root (cusp) structure, but the historical object is a 2x2 degenerate quadratic form while `k14_apex_gram_3x` is a 3x3 Gram matrix with a triple eigenvalue. The lift is one step, not an exact spectral equality.

### C06 `khwarizmi_katib_square_eq_4_roots`

- Scholar: Abu Abdallah al-Khwarizmi al-Katib (10th century, *Mafatih al-Ulum*).
- Source file: `03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/al_khwarizmi_mafatih_al_ulum.jsonl`, L1 (embedded `full_text` lines 2041 to 2046).
- Verbatim quotation (embedded lines 2041 to 2046):

> في المسئة مال إلا ثلاثة أجذاره يعدل جذرا فجبره أن تقول مال يعدل أربعة
> أجذار وذلك ستة عشر لأنك تممت المال وزدت عليه ما كان مستثنى منه فصار مالا
> تاما ثم احتجت أن تزيد مثل ذلك المستثنى على معادله فصار المعادل أربعة
> أجذار وأما مثال المقابلة فمثل أن يقع في المسئلة مال وجذران تعدل خمسة
> أجذار فتلقي الجذرين الذين مع المال وتلقي مثل ذلك من معادله فيحصل مال
> يعدل ثلاثة أجذار وذلك تسعة حساب الخطاءين أيضا من تدابير الحساب لاستخراج

- Translation: "In the problem: a mal less three of its roots equals a root. Its al-jabr is to say: a mal equals four roots, and that is sixteen, because you completed the mal and added to it what had been excepted from it, so it became a complete mal; then you needed to add the like of that excepted term to its equal, so the equal became four roots. And an example of al-muqabala is that there should occur in the problem: a mal and two roots equals five roots; you cancel the two roots that accompany the mal and cancel the like of that from its equal, so there results: a mal equals three roots, and that is nine. The method of the two errors is also among the devices of arithmetic for extracting ..."
- Stage A to Stage B: from the worked equation `x^2 - 3x = x`, applying al-jabr gives `x^2 = 4x`, and the mal is 16 with root 4. Move all terms to one side: `x^2 - 4x = 0`.
- Integer encoding: `kind = "poly"`, `coeffs = [0, -4, 1]`.
- Invariants: degree 2, primitive, discriminant `16 = 4^2`, roots 0 and 4, Galois group `C_1`. Only `p = 2` ramifies. Sieve report: 2 distinct real roots, none negative.
- Predicted modern frontier target and sieve result: closest modern object `clebsch_2k2_gram_9x`, score 16, class `B_one_step_lift`, Holm-adjusted p = 1.000000.
- Disanalogy: the constant term vanishes, so the object is a degenerate rank-1 quadratic form with rational roots; the sieve match is weak and not significant.

### C07 `thabit_perfect_number_seq`

- Scholar: Thabit ibn Qurra, translator of Nicomachus, *Kitab al-Madkhal ila Ilm al-Adad* (9th to 10th century CE).
- Source file: `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl`, L1 (embedded `full_text` lines 604 to 611 and 625 to 631; generation of 496 at lines 651 to 655).
- Verbatim quotation (embedded lines 604 to 611):

> واما الاعداد التامة فانها توجد قليلة العدد لازمة للنظام والترتيب وحسن
> التاليف الذى يجب فيها وذلك انه انما يوجد فى الاحاد عدد واحد تام فقط وهو
> الستة وانما يوجد بين العشرات عدد واحد اخر فقط وهو الثمانية والعشرون
> ويوجد العدد الثالث من الاعداد التامة واحدا فى الميين وهو عدد الاربعماية
> وستة وتسعين والعدد الرابع من هذه الاعداد فى حدود الالاف وهو الثمانية
> الاف وماية وثمانية وعشرين وهذه الاعداد التامة يتلو بعضها بعضا على لزوم
> منها لا نقصان فى عدد الستة وفى عدد الثمانية عدد هكذا وعدد هكذا وهذه
> الاعداد بالجملة ازواج

- Verbatim quotation of the generation rule (embedded lines 625 to 631):

> الاعداد التامة كلها على الولآ من غير ان يشذ عنك شى منها مثال ذلك انا
> اذا جمعنا الواحد مع الاثنين ونظرنا اى عدد هو المجتمع منهما وهو الثلثة
> وجدناه بالمذهب الذى تقدم وصفه عددا اول ليس مركبا وذلك انه
> ليس له جز مخالف له فى التسمية لكن انما له الجز الذى يشتق اسمه من اسم
> ذلك العدد فقط فلما كان ذلك كذلك ضاعفناه بعدد الاحاد التى فى اخر العدد من
> الاعداد التى جمعت وهو عدد الاثنين فكان من ذلك عدد الستة وذلك ان الثلثة
> مرتين تكون ستة فيكون هذا العدد اول الاعداد التامة بالفعل وله من الاجزا

- Translation: "As for perfect numbers, they are found few in number, adhering to order, arrangement and good composition, as is required in them. For in the units there is found only one perfect number, namely six; and among the tens there is found only one other, namely twenty-eight; and the third of the perfect numbers is found alone among the hundreds, namely the number four hundred and ninety-six; and the fourth of these numbers is in the range of thousands, namely eight thousand one hundred and twenty-eight. These perfect numbers follow one another by necessity, with no deficiency in the number six, and in the number twenty-eight, in this manner, and these numbers are all even."
- Translation of the rule: "All perfect numbers are generated in succession, without any of them escaping you. Its example: if we add one to two and look at the number that results from them, namely three, we find it, by the method already described, a prime, not composite, because it has no part differing from it in name, but only the part whose name is derived from the name of that number only. Since that is so, we doubled it by the number of units in the last of the numbers that were collected, which is the number two; the result was the number six, for three doubled is six. This is the first perfect number in act."
- Stage A to Stage B: the sequence of perfect numbers generated by the rule `2^(m-1) * (2^m - 1)` whenever `2^m - 1` is prime. The first four are stated explicitly; the rule generates all later terms.
- Integer encoding: `kind = "sequence"`, `terms = [6, 28, 496, 8128, 33550336, 8589869056, 137438691328, 2305843008139952128]`.
- Invariants: length 8. The sequence has no finite-difference vanishing over Z (`z_vanish_order = -1`). Berlekamp-Massey degree 4 modulo 101 and 103; modulo 3 it has degree 2; modulo 5 and 7 degree 4; modulo 2 all terms are even so the reduction is identically zero. All terms fit in signed 64-bit integers (the largest is 2305843008139952128, below 2^63 - 1 = 9223372036854775807). The exponents used are `m = 2, 3, 5, 7, 13, 17, 19, 31` (the first eight Mersenne-prime exponents).
- Predicted modern frontier target and sieve result: no modern sequence in the baseline is a match; the best pair score is 0 with class `none` and Holm-adjusted p = 1.000000.
- Disanalogy: this is a genuinely non-polynomial, non-linear sequence with a prime-condition recurrence, unlike the polynomial and monomial sequences in the baseline. Its sieve score of zero is expected and confirms that it sits outside the 14 modern objects.

### C08 `thabit_pentagonal_seq`

- Scholar: Thabit ibn Qurra, translator of Nicomachus.
- Source file: `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl`, L1 (embedded `full_text` lines 1349 to 1351 and 1359 to 1361).
- Verbatim quotation (embedded lines 1349 to 1351):

> واما العدد المخمس فهو الذى اذا بسطت احاده ووضعت فى سطح كان منه شكل
> مخمس متساوى الاضلاع مثل الواحد والخمسة والاثنى عشر والاثنين وعشرين
> والخمسة وثلاثين والواحد وخمسين والسبعين وما اشبه ذلك الا ان ضلع المخمس

- Verbatim quotation of the generation rule (embedded lines 1359 to 1361):

> توخذ من ذلك السطر فيجمع ويتولد منها الاعداد المخمسة هى التى يبتدى فيها
> من الواحد فياخذ عددا ويترك عددين الى اى موضع اردنا وهذه الاعداد هى التى
> تكون على تزيد ثلثة ثلثة والواحد هو الاول من التى شكلها هذا الشكل بالقوة

- Translation: "As for the pentagonal number, it is the one whose units, when spread out and placed on a plane, form an equilateral pentagon, such as one, five, twelve, twenty-two, thirty-five, fifty-one and seventy, and the like. ... generated from the natural-number line by taking one number and leaving two; these are the numbers that increase by threes."
- Stage A to Stage B: cumulative sums of the arithmetic progression 1, 4, 7, 10, 13, ... ; the closed form is `n(3n - 1)/2`.
- Integer encoding: `kind = "sequence"`, `terms = [1, 5, 12, 22, 35, 51, 70, 92, 117, 145, 176, 210]`. The first seven terms are explicit in the text; the rest follow from the stated skip-two rule.
- Invariants: length 12, first differences 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34; constant second difference 3; `z_vanish_order = 3` (Delta^3 = 0), degree 2 polynomial sequence. Berlekamp-Massey degrees: mod 2 = 3, mod 3 = 2, mod 5 = 3, mod 7 = 3.
- Predicted modern frontier target and sieve result: closest modern object `fp_monomial_cubic_seq`, score 8, class `B_one_step_lift`, Holm-adjusted p = 1.000000.
- Disanalogy: a degree-2 polynomial sequence is structurally simpler than the cubic monomial sequence it weakly matches; the match is not significant.

### C09 `thabit_hexagonal_seq`

- Scholar: Thabit ibn Qurra, translator of Nicomachus.
- Source file: `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl`, L1 (embedded `full_text` lines 1381 to 1384).
- Verbatim quotation (embedded lines 1381 to 1384):

> منها وتتولد عنها فيما تقدم واذا وضعت على هذا المثال الاعداد المسدسة التى
> تولد عنها كانت الاعداد الاصلية التى عن تركيبها تتولد الاعداد المسدسة
> بهذه الاعداد ا ه ط يج يز كا وما بعد ذلك وتكون الاعداد المسدسة التة تتولد
> عنها ا و يه كح مه سو وما بعد ذلك الى اى موضع اراد المريد واما الاعداد

- Translation: "And if you proceed in this manner with the hexagonal numbers, the originating numbers from whose composition the hexagonal numbers are generated are these numbers: 1, 5, 9, 13, 17, 21 ..., and the hexagonal numbers generated from them are 1, 6, 15, 28, 45, 66, and so on to whatever place the seeker wishes."
- Note on the quotation: the originating numbers are printed in abjad notation (`ا ه ط يج يز كا`), which evaluates to 1, 5, 9, 13, 17, 21; the generated hexagonal numbers are printed as `ا و يه كح مه سو`, which evaluates to 1, 6, 15, 28, 45, 66.
- Stage A to Stage B: cumulative sums of 1, 5, 9, 13, 17, ... ; closed form `n(2n - 1)`.
- Integer encoding: `kind = "sequence"`, `terms = [1, 6, 15, 28, 45, 66, 91, 120, 153, 190, 231, 276]`. The first six are explicit (in abjad notation in the OCR); the rest follow from the stated skip-three rule (constant difference 4, second difference 4).
- Invariants: length 12, first differences 5, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45; constant second difference 4; `z_vanish_order = 3` (Delta^3 = 0). Berlekamp-Massey degrees: mod 2 = 2, mod 3 = 3, mod 5 = 3, mod 7 = 3.
- Predicted modern frontier target and sieve result: best pair score 0, class `none`, Holm-adjusted p = 1.000000.
- Disanalogy: differs from the baseline triangular sequence (second difference 1) by having second difference 4; the sieve finds no close modern partner.

### C10 `thabit_heptagonal_seq`

- Scholar: Thabit ibn Qurra, translator of Nicomachus.
- Source file: `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl`, L1 (embedded `full_text` lines 1385 to 1389).
- Verbatim quotation (embedded lines 1385 to 1389):

> المسبعة التى تتلو هذه فان الاعداد الاصلية التى عنها تتولد التى تتفاضل ما
> بينها بخمسة خمسة وتترك فيما بينها اربعة اعداد مثل والواحد والستة ويا و
> يو و كا وكو ولا ولو وما بعد ذلك على هذا المثال واما نفس الاعداد التى
> تتولد منه ذلك فهى الواحد والسبعة والثمانية عشرة والاربعة وثلاثون
> والخمسة وخمسون والواحد وثمانون والماية واثنا عشر والماية وثمانية واربعون

- Translation: "As for the heptagonal numbers that follow these: the originating numbers from which they are generated differ by five and leave four numbers between them, such as one, six, eleven, sixteen, twenty-one, twenty-six, thirty-one, thirty-six, and so on in this manner. As for the numbers themselves that are generated from them, they are one, seven, eighteen, thirty-four, fifty-five, eighty-one, one hundred and twelve, and one hundred and forty-eight."
- Stage A to Stage B: cumulative sums of 1, 6, 11, 16, ... ; closed form `n(5n - 3)/2`.
- Integer encoding: `kind = "sequence"`, `terms = [1, 7, 18, 34, 55, 81, 112, 148, 189, 235, 286, 342]`. The text states 8 terms explicitly; the last four follow from the stated constant second difference 5.
- Invariants: length 12, first differences 6, 11, 16, 21, 26, 31, 36, 41, 46, 51, 56; constant second difference 5; `z_vanish_order = 3` (Delta^3 = 0). Berlekamp-Massey degrees: mod 2 = 3, mod 3 = 3, mod 5 = 2, mod 7 = 3.
- Predicted modern frontier target and sieve result: closest modern object `fp_monomial_quintic_seq`, score 8, class `none`, Holm-adjusted p = 1.000000.
- Disanalogy: a degree-2 sequence with no close modern partner.

### C11 `thabit_square_pyramidal_seq`

- Scholar: Thabit ibn Qurra, translator of Nicomachus.
- Source file: `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl`, L1 (embedded `full_text` lines 1494 to 1510).
- Verbatim quotation (embedded lines 1497 to 1510, with the square-number row beginning at line 1497):

> المبتدية من الواحد على مراتبها وهى الواحد والاربعة والتسعة والستة عشرة
> والخمسة وعشرون والستة وثلاثون والتسعة واربعون والاربعة وستون والواحد
> وثمانون والماية وما بعد ذلك فاذا جمعنا هذه الاعداد بعضها مع بعض على
> الولآ فجعلنا الواحد فى السمك فوق الاربعة كان من ذلك مخروط الخمسة الذى هو
> المخروط الاول بالفعل من المخروطات التى قواعدها مربعة وذلك ان المخروط
> الاول بالقوة هاهنا ايضا هو الواحد وايضا فانا اذا زدنا على هذا المخروط
> الذى ذكرنا كميته عدد التسعة المربع كان لنا من ذلك عدد مخروط قاعدته مربعة
> وهو الاربعة عشرة واضلاعه من كل ناحية ثلثة واضلاع المخروط الاول وهو
> الخمسة قد كانت اثنين اثنين واما المخروط الاول بالقوة فان
> ضلعه الواحد فيجب من هذه الجهة ان يكون ما فى كل واحد من اضلاع مخروط من
> هذه المخروطات اى مخروط كان من عدد الاحاد مثل عدة الاشكال ذوات الاضلاع
> التى عن اجتماعها كان ذلك المخروط الذى اخذنا قاعدته المربعة تسعة وهو
> الاربعة عشرة فزدنا عليه عدد الستة عشرة المربع كان لنا من ذلك المخروط
> الرابع بالفعل الذى قاعدته مربعة وعلى هذه السبيل والنظام يجرى الامر فى

- Translation: "The square numbers beginning from one, in their ranks, are one, four, nine, sixteen, twenty-five, thirty-six, forty-nine, sixty-four, eighty-one, one hundred, and so on. If we add these numbers to one another in succession, making the one above the four in depth, we get the cone of five, which is the first cone in act among the cones with square bases, since the first cone in potential here is also one. And if we add to this cone the number nine, the square, we get a cone with a square base, namely fourteen, whose sides in each direction are three, while the sides of the first cone, five, were two and two. And the first cone in potential has side one. Hence it is necessary that the number of units in each side of any of these cones should equal the number of polygonal figures whose combination produced that cone. We took its square base as nine, and it is fourteen; then we added to it sixteen, the square, and got the fourth cone in act with square base. In this way the matter proceeds."
- Stage A to Stage B: the figure is the plane-square pyramid whose number of units is the cumulative sum of squares of side lengths; closed form `n(n+1)(2n+1)/6`.
- Integer encoding: `kind = "sequence"`, `terms = [1, 5, 14, 30, 55, 91, 140, 204, 285, 385, 506, 650]`.
- Invariants: length 12, first differences 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144 (the squares); second differences 5, 7, 9, 11, 13, 15, 17, 19, 21, 23; `z_vanish_order = 4` (Delta^4 = 0), polynomial degree 3. Berlekamp-Massey degrees: mod 2 = 3, mod 3 = 4, mod 5 = 4, mod 7 = 4.
- Predicted modern frontier target and sieve result: `fp_monomial_cubic_seq` (`n^3`, Delta^3 = 6, Delta^4 = 0). Sieve score 48, class `A_same_difference_order`, Holm-adjusted p = 0.019598 pooled (1.000000 stratified).
- Disanalogy: both sequences have exact finite-difference vanishing order 4 over Z, but the actual polynomials are different: `n(n+1)(2n+1)/6` has degree 3 with leading coefficient 1/3, whereas `n^3` has leading coefficient 1. Mod 3 the square-pyramidal sequence keeps order 4 while `n^3` drops to order 2, which is exactly what the sieve reports (fd3 = 4 versus 2). They share the difference order, not the sequence.

### C12 `thabit_powers_of_two_seq`

- Scholar: Thabit ibn Qurra, translator of Nicomachus.
- Source file: `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl`, L1 (embedded `full_text` lines 1765 to 1767).
- Verbatim quotation (embedded lines 1765 to 1767):

> الاعداد المتناسبة التى تبتدى من الواحد مثل الاعداد المتناسبة بنسبة الضعف
> وهى الواحد والاثنان والاربعة والثمانية والستة عشر والاثنان والثلثون
> والاربعة وستون والماية والثمانية وعشرون والمايتان وستة وخمسون ومثل

- Translation: "The proportional numbers that begin from one, such as the numbers proportional in the ratio of the double, which are one, two, four, eight, sixteen, thirty-two, sixty-four, one hundred and twenty-eight, two hundred and fifty-six ... and the like."
- Stage A to Stage B: geometric progression with ratio 2, `a_k = 2^k` for `k = 0, 1, 2, ...`.
- Integer encoding: `kind = "sequence"`, `terms = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]`.
- Invariants: length 12, first differences equal the preceding terms, no finite-difference vanishing (`z_vanish_order = -1`). Berlekamp-Massey degree 1 modulo 2, 3, 5 and 7. Exact linear recurrence `a_{n} = 2 a_{n-1}` (characteristic polynomial `(x - 2)(x - 1)` with constant-term seed).
- Predicted modern frontier target and sieve result: best pair score 0, class `none`, Holm-adjusted p = 1.000000.
- Disanalogy: a pure geometric sequence is minimal in recurrence order; none of the 14 modern objects is a geometric sequence, so the zero score is honest and expected.

### C13 `khazini_specific_gravity_diag`

- Scholar: Abd al-Rahman al-Khazini (d. 550 AH / 1155 CE, 12th century), *Kitab Mizan al-Hikma*.
- Source file: `04_optics_mechanics_chemistry/abd_al_rahman_al_khazini_480_550h/mizan_al_hikmah/mizan_al_hikmah_specific_gravity_catalog.jsonl`, L1-L4.
- Verbatim quotation (L1-L4):

> {"material": "الذهب الإبريز الخالص (Gold)", "specific_gravity_khazini": 19.05, "modern_value": 19.32, "accuracy": "98.6%"}
> {"material": "الزئبق (Mercury)", "specific_gravity_khazini": 13.56, "modern_value": 13.55, "accuracy": "99.9%"}
> {"material": "الفضة الخالصة (Silver)", "specific_gravity_khazini": 10.3, "modern_value": 10.49, "accuracy": "98.2%"}
> {"material": "النحاس الأحمر (Copper)", "specific_gravity_khazini": 8.66, "modern_value": 8.96, "accuracy": "96.7%"}

- Translation: "Pure refined gold, specific gravity 19.05; mercury, 13.56; pure silver, 10.3; red copper, 8.66." The file also has three further entries on L5-L7 (iron 7.74, ruby 3.99, emerald 2.73). The catalog is metadata and contains no treatise text; the actual *Mizan al-Hikma* is not on disk. The values are attributed to al-Khazini's hydrostatic balance.
- Stage A to Stage B: the specific-gravity table is a diagonal weight operator; the exact integer encoding multiplies the four exact hundredths values by 100: `diag(1905, 1356, 1030, 866)`.
- Integer encoding: `kind = "sym_matrix"`, `dim = 4`, row-major entries `[1905, 0, 0, 0, 0, 1356, 0, 0, 0, 0, 1030, 0, 0, 0, 0, 866]`.
- Invariants: strictly symmetric, positive definite, square-free characteristic polynomial `(x - 1905)(x - 1356)(x - 1030)(x - 866)`, four distinct positive integer eigenvalues, trace 5157, determinant 1905 * 1356 * 1030 * 866.
- Predicted modern frontier target and sieve result: closest modern object `rank4_axial_3plus1_gram` (4x4, spectrum 5,1,1,1), score 20, class `none`, Holm-adjusted p = 1.000000.
- Disanalogy: a diagonal matrix with four distinct integer eigenvalues is far from the repeated-root strata of the modern 4x4 Gram envelope; the weak score is expected. Also, the source is a catalog record rather than a primary treatise page, and this limitation is stated openly.

### C14 `khwarizmi_platonic_faces_diag`

- Scholar: Abu Abdallah al-Khwarizmi al-Katib (10th century), *Mafatih al-Ulum*.
- Source file: `03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/al_khwarizmi_mafatih_al_ulum.jsonl`, L1 (embedded `full_text` lines 2120 to 2125).
- Verbatim quotation (embedded lines 2120 to 2125):

> الشكل الناري هو جسم يحيط به أربعة سطوح مثلثات متساوية الأضلاع الشكل
> الأرضي هو المكعب وهو جسم يحيط به ستة سطوح مربعات متساوية الأضلاع
> والزوايا على هيئة كعب النرد الشكل الهوائي هو جسم يحيط به ثمانية سطوح
> مثلثات متساوية الأضلاع والزوايا الشكل المائي هو جسم يحيط به عشرون مثلثا
> متساوية الأضلاع والزوايا الشكل الفلكي هو جسم يحيط به اثنا عشر سطحا
> مخمسات متساوية الأضلاع والزوايا الشكل اللبني جسم مربع يكون بعدان من

- Translation: "The fiery figure is a body enclosed by four equilateral triangular surfaces. The earthy figure is the cube, a body enclosed by six square equilateral surfaces, its angles like the faces of a die. The airy figure is a body enclosed by eight equilateral triangular surfaces. The watery figure is a body enclosed by twenty equilateral triangles. The heavenly figure is a body enclosed by twelve equilateral pentagonal surfaces. The milky figure is a rectangular body two of whose dimensions are equal ..."
- Stage A to Stage B: the face counts of the five regular solids named in the text, in the order in which the text names them: tetrahedron 4, cube 6, octahedron 8, icosahedron 20, dodecahedron 12. Encode as the diagonal operator `diag(4, 6, 8, 20, 12)`.
- Integer encoding: `kind = "sym_matrix"`, `dim = 5`, row-major entries `[4, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 12]`.
- Invariants: strictly symmetric, positive definite, square-free characteristic polynomial `(x - 4)(x - 6)(x - 8)(x - 12)(x - 20)` (the diagonal order is 4, 6, 8, 20, 12), five distinct positive integer eigenvalues, trace 50, determinant 46080. Euler's formula for the five solids (`V - E + F = 2`) is compatible: (4, 6, 8, 12, 20) are the face counts.
- Predicted modern frontier target and sieve result: closest modern object `horn_copositive_5x5`, score 12, class `none`, Holm-adjusted p = 1.000000.
- Disanalogy: an all-positive diagonal 5x5 matrix cannot mimic the Horn copositive witness (which has negative entries and is not PSD); the match is a dimension coincidence only.

## 4. Summary table

| ID | Kind | Exact integer payload | Source (relative path, lines) | Best modern partner | Sieve verdict |
|---|---|---|---|---|---|
| `biruni_nonagon_cubic` | poly | `[-1, -3, 0, 1]` | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L8189 | `c7_spectral_minimal_cubic` | score 68, Holm p = 0.019598 |
| `karaji_square_minus_10x_plus_21` | poly | `[21, -10, 1]` | same file, L6825-L6826 | `clebsch_2k2_gram_9x` | score 16, Holm p = 1.0 |
| `khwarizmi_square_plus_10x_minus_39` | poly | `[-39, 10, 1]` | same file, L4187 | `clebsch_2k2_gram_9x` | score 16, Holm p = 1.0 |
| `ibnturk_square_minus_10x_plus_30` | poly | `[30, -10, 1]` | same file, L4358 | `clebsch_2k2_gram_9x` | score 4, Holm p = 1.0 |
| `ibnturk_square_minus_6x_plus_9` | poly | `[9, -6, 1]` | same file, L4358 | `k14_apex_gram_3x` | score 64, Holm p = 0.019598 |
| `khwarizmi_katib_square_eq_4_roots` | poly | `[0, -4, 1]` | `03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/al_khwarizmi_mafatih_al_ulum.jsonl`, L1 (full_text 2041-2046) | `clebsch_2k2_gram_9x` | score 16, Holm p = 1.0 |
| `thabit_perfect_number_seq` | sequence | 6, 28, 496, 8128, 33550336, 8589869056, 137438691328, 2305843008139952128 | `03_mathematics/thabit_ibn_qurra_al_harrani_221_288h/madkhal_niqumakhus/thabit_ibn_qurra_niqumakhus_arithmetic.jsonl`, L1 (full_text 604-611, 625-631) | none (score 0) | Holm p = 1.0 |
| `thabit_pentagonal_seq` | sequence | 1, 5, 12, 22, 35, 51, 70, 92, 117, 145, 176, 210 | same file, full_text 1349-1351, 1359-1361 | `fp_monomial_cubic_seq` | score 8, Holm p = 1.0 |
| `thabit_hexagonal_seq` | sequence | 1, 6, 15, 28, 45, 66, 91, 120, 153, 190, 231, 276 | same file, full_text 1381-1384 | none (score 0) | Holm p = 1.0 |
| `thabit_heptagonal_seq` | sequence | 1, 7, 18, 34, 55, 81, 112, 148, 189, 235, 286, 342 | same file, full_text 1385-1389 | `fp_monomial_quintic_seq` | score 8, Holm p = 1.0 |
| `thabit_square_pyramidal_seq` | sequence | 1, 5, 14, 30, 55, 91, 140, 204, 285, 385, 506, 650 | same file, full_text 1494-1510 | `fp_monomial_cubic_seq` | score 48, Holm p = 0.019598 pooled |
| `thabit_powers_of_two_seq` | sequence | 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048 | same file, full_text 1765-1767 | none (score 0) | Holm p = 1.0 |
| `khazini_specific_gravity_diag` | sym_matrix | diag(1905, 1356, 1030, 866), dim 4 | `04_optics_mechanics_chemistry/abd_al_rahman_al_khazini_480_550h/mizan_al_hikmah/mizan_al_hikmah_specific_gravity_catalog.jsonl`, L1-L4 | `rank4_axial_3plus1_gram` | score 20, Holm p = 1.0 |
| `khwarizmi_platonic_faces_diag` | sym_matrix | diag(4, 6, 8, 20, 12), dim 5 | `03_mathematics/abu_abdallah_al_khwarizmi_al_katib_320_387h/mafatih_al_ulum/al_khwarizmi_mafatih_al_ulum.jsonl`, L1 (full_text 2120-2125) | `horn_copositive_5x5` | score 12, Holm p = 1.0 |

Count by kind: 6 polynomials, 2 symmetric matrices, 6 sequences. Total 14 candidates.

## 5. Unexcavated doors

The following passages were seen in the corpus text but are not included as candidates, either because the OCR is corrupted at the decisive symbol or because the primary text is not on disk.

| Door | Where it was seen | Why it is left open |
|---|---|---|
| Quartic of the trapezoid with three equal sides 10 and area 90 | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L769 (also L775 notes) | The OCR equation is corrupted (`س +۲۰۰ س= ۲۰س۳+۱۹۰۰`); the accompanying hyperbola and circle equations are also partially garbled, so the exact quartic cannot be fixed without a fresh collation. A candidate reconstruction from the geometry gives a different polynomial, and no unverified reconstruction is reported. |
| Abu al-Jud's cubic for dividing 10 into two parts | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L627 and L7547 | The printed equation is garbled (`س۳ + ١٣١س + ٥ = ١٠ س`); the underlying problem is described, but the exact coefficient string is not trustworthy from this OCR. |
| Fourteen-gon cubic `x^3 - x^2 - 2x + 1 = 0` | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L629 | The line prints only `س - س - ۲ س + ۱ = ۰`; the cubic is the companion of the heptagon cubic and is affinely related to the baseline, so it was not included as a separate candidate. |
| al-Khujandi's impossibility of `x^3 + y^3 = z^3` | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L6251 | It is a ternary cubic form, not a univariate polynomial, and the line is a historical remark, not a full proof. |
| Ibn Sahl refraction and al-Quhi paraboloid center of gravity | `04_optics_mechanics_chemistry/ibn_sahl_wa_al_quhi_4th_century_h/` | The folder contains only the README and the Roshdi Rashed edition metadata; the PDF and text are absent. No equation can be quoted. |
| Ibn Sahl / al-Quhi / al-Farisi optical caustic polynomials | `04_optics_mechanics_chemistry/` | No treatises on disk; only catalog lines and READMEs. The *Kitab al-Manazir* text that is on disk contains qualitative geometry only. |
| al-Karaji's sum of cubes identity | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L6806 | The text reports the existence of al-Karaji's proof for the sum of cubes, but the numerical identity `(n(n+1)/2)^2` is not printed as a sequence in the on-disk text, so no sequence was fabricated. |
| al-Kashi fourth-degree power-sum and higher sequences | `03_mathematics/fuat_sezgin_gas_mathematics/full_texts/Fuat_Sezgin_GAS_Vol_05.md`, L1061 | The text mentions al-Kashi's fourth-degree series, but the numerical table is not present in the OCR. The *Miftah al-Hisab* text is not on disk. |
| Ibn al-Haytham's optical/mathematical quartics and Ibn al-Banna's algebra | `04_optics_mechanics_chemistry/al_hasan_ibn_al_haytham_354_430h/`, `03_mathematics/ibn_al_banna_al_marrakushi_654_721h/` | Only metadata and READMEs; the existing baseline already has the Alhazen specular quartic and its resolver, and no new text is present to support a new object. |

## 6. Validation summary

The candidates file `NEW_MANUSCRIPT_CANDIDATES.json` was checked by Python:

- It parses as UTF-8 JSON and carries schema `lpi294.new_manuscript_candidates.v1`.
- It has 14 candidates: 6 `poly`, 2 `sym_matrix`, 6 `sequence`.
- Zero ID collisions with the 22 historical and 14 modern objects in `ALGEBRAIC_OBJECTS_PURE_MATH.json`.
- Every `poly` has `len(coeffs) >= 2`, `coeffs[-1] != 0`, integer coefficients with absolute value at most 10^6, and content 1.
- Every `sym_matrix` has dimension in 2..8, `len(entries) == dim * dim`, and is exactly symmetric.
- Every `sequence` has 8 to 16 exact integers, all fitting in signed 64-bit range.
- Every `source_file` exists under the heritage corpus root.
- The compiled C11 sieve accepted the whole 14-candidate file in a probe run against the 14 modern baseline objects (14 historical, 14 modern, 196 pairs) with exit status 0.

The hygiene audit of this Markdown file returned `ok=True` with zero hits for paths, internal identifiers and dash characters.
