# Al-Kashi's sine of one degree

The verifier constructs the degree-48 minimal polynomial of sin 1° from the 360th cyclotomic polynomial and isolates its small positive root using exact rational arithmetic and Sturm sequences. An independent radical enclosure for sin 3° selects the root through the triple-angle identity. No floating-point arithmetic is used.

The Sturm variations at 0, the two endpoints of the final cell, and 1/16 are `(24, 24, 23, 23)`. All 40 nested sexagesimal cells are checked; the final lower endpoint is:

`0;01,02,49,43,11,14,44,16,26,18,28,49,20,26,50,41,13,06,46,25,26,26,34,06,40,18,50,31,06,35,20,44,06,39,18,05,38,58,02,00`

At ten fractional places both truncation and rounding give 18 as the last digit. The historical value obtained by halving the chord in *Risalat al-Watar wa'l-Jayb* has 17. The verifier checks the comparison as well as the isolation; it does not establish the historical transmission independently.

Run with Python 3:

```sh
python3 -I -B studies/al-kashi-sin1deg-cyclotomic-sturm/verify_alkashi_sin1deg_sturm_radix60.py
```
