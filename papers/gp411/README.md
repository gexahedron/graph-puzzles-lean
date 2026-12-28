# Programs for "Orientable 2-bisections of snarks of oddness 2"

The proof is computer-assisted at seven steps. Each of them is a finite enumeration, and the objects and the tests are specified in the paper. The programs in this folder carry out these enumerations.

They need Python 3 (standard library only) and a C++17 compiler (standard library only). The running times below were measured on one core of an Apple M2 Pro with Python 3.11 and `clang++ -O2`; all steps together take less than two minutes. The largest intermediate file has 35 MB.

| statement of the paper | files | what is enumerated and tested | running time |
|---|---|---|---|
| Section 5, "The patterns" | `section5/patterns.py` | All patterns of links between the six pins. The properties (i)–(vi) of Lemma 5.15 are tested for each pattern, and the test (T1)–(T5) for each remaining pattern and each non-empty set C of pins. | 1 s |
| Lemma 6.8 | `lemma6_8/words.py`, `lemma6_8/patterns.py`, `lemma6_8/weights.txt` | All words of length 5, 6, 8, 9 in three colours and all patterns up to rotation and reflection. The sum in (i) is computed for every admissible word, and every positive pattern is tested for being protected or direct. | 3 s |
| Lemma 8.4 | `lemma8_4/words_families.py`, `lemma8_4/weights.txt` | All 6^6 words of six pairs of colours and all families of triples. Statement (i) is tested for every admissible word, and (ii), (iii) for every admissible family with positive total. | 9 s |
| Lemma 10.6 | `lemma10_6/rows.py` | All rows of the ten local tables for a first star of type I, J or K. The assertions (i)–(vii) are tested for each row. | 3 s |
| Lemma 14.7 and Table 4 | `lemma14_7/stages.py`, `layouts.py`, `direct.cpp`, `table.py` | Contact patterns, geometries (G1)–(G5) with the wall counts (W1)–(W4), assignments (I1)–(I4), layouts (L1)–(L3) and possible layouts (D1)–(D4). For each possible layout a direct change is sought with (S1)–(S3), the bound ω and the properties (V1)–(V4). | 67 s |
| Lemma 15.9 and the numbers after Theorem 15.3 | `lemma15_9_16_2/common.py`, `second_stars.py`, `second_rows.cpp` | All choices of one of the 214 geometries of Lemma 14.7 and a pin q. For the 328 second stars of type L or M all rows are listed, and the assertions (i)–(vi) are tested for each row. | 12 s |
| Lemma 16.2 | `lemma15_9_16_2/common.py`, `hom_cases.py`, `hom_sets.cpp`, `verify_sets.py` | The cases (E1)–(E4) for the 214 geometries, with their graphs Δ. In each case that is not excluded, all sets S of movable vertices with sum one are tested for (M1)–(M4), for the bound 2 + e₁ − e₂ and for the second criterion. | 7 s |

Each subfolder contains a file `output.txt` with the commands and everything they print to the terminal. The files `weights.txt` contain the integers of Table 1 (Lemma 6.8) and the weights of Table 2 (Lemma 8.4), one word per line.

## Commands

Each block starts in this folder. The order of the commands within a block matters.

Section 5:

    cd section5
    python3 patterns.py

Lemma 6.8:

    cd lemma6_8
    python3 words.py
    python3 patterns.py

Lemma 8.4:

    cd lemma8_4
    python3 words_families.py

Lemma 10.6:

    cd lemma10_6
    python3 rows.py

Lemma 14.7:

    cd lemma14_7
    python3 stages.py
    python3 layouts.py
    clang++ -O2 -std=c++17 direct.cpp -o direct
    ./direct > residual.txt
    python3 table.py

Here `stages.py` writes the 1700 geometries that remain after the wall counts to `geometries.json`, and `layouts.py` writes the graphs of the possible layouts to `layouts.txt`, the input of `direct`. The file `residual.txt` lists the layouts without a direct change with the numbers of their geometries.

Lemmas 15.9 and 16.2 use the 214 geometries of Lemma 14.7. The programs read them from `../lemma14_7/geometries.json` and `../lemma14_7/residual.txt`. These two files are not included, so the commands for Lemma 14.7 have to be run first.

Lemma 15.9:

    cd lemma15_9_16_2
    python3 common.py
    python3 second_stars.py
    clang++ -O2 -std=c++17 second_rows.cpp -o second_rows
    ./second_rows

Lemma 16.2:

    cd lemma15_9_16_2
    python3 hom_cases.py
    clang++ -O2 -std=c++17 hom_sets.cpp -o hom_sets
    ./hom_sets > sets.txt
    python3 verify_sets.py

The file `sets.txt` contains one set S for each of the 537 cases. The numbering of the vertices is given in `cases_names.txt`, which `hom_cases.py` writes. The program `verify_sets.py` tests these sets again. It uses the same graphs Δ.

## Expected numbers

**Section 5.** There are 21900 patterns, and 79 of them have the six properties of Lemma 5.15. The test succeeds for 67 patterns. The remaining 12 are one pattern (R1), one pattern (R2) and ten patterns (R3); in two of the ten the pins with a letter O do not all have the same sign, and in eight they do.

**Lemma 6.8.**

| n | admissible words | least sum in (i) | positive patterns | protected | direct, not protected |
|---|---|---|---|---|---|
| 5 | 30 | 2 | 1 | 1 | 0 |
| 6 | 120 | 2 | 2 | 2 | 0 |
| 8 | 1386 | 2 | 29 | 15 | 14 |
| 9 | 4410 | 3 | 103 | 67 | 36 |

**Lemma 8.4.** There are 10872 admissible words, and 27 of them have k_c ≠ 0 for all six contacts. There are 9233 families up to the exchange group; 5597 are admissible and 547 of these have positive total. The first alternative of (iii) holds for 502 families and the second for the other 45. There are no violations.

**Lemma 10.6.** There are 344064 rows, and 67 of them have equality in (i). The hypotheses of (iii), (iv), (vi) and (vii) hold for 482, 247, 229 and 17 rows. There are no violations.

**Lemma 14.7.** The numbers of contact patterns are 1195, 224 and 162, and the numbers of geometries are 6867 and 1700. There are 45944 assignments and 295493 layouts. Of the 64559 possible layouts 61372 have a direct change. The other 3187 belong to 215 geometries. One of these is the exceptional geometry (52), and the other 214 are distributed as in Table 4:

| pattern | I | J | K | all |
|---|---|---|---|---|
| 1 | 8 | 1 | 29 | 38 |
| 2 | 5 | 1 | 11 | 17 |
| 3 | 4 | 2 | 18 | 24 |
| 4 | 8 | 3 | 35 | 46 |
| 5 | 8 | 3 | 19 | 30 |
| 6 | 8 | 3 | 20 | 31 |
| 7 | 7 | 3 | 18 | 28 |
| sum | 48 | 16 | 150 | 214 |

If two links X of different kinds at one pin are not distinguished, 202 geometries remain (`unordered double links`).

**Lemma 15.9.** There are 572 choices of a geometry and a pin q. The second star is standard in 244 of them, of type L in 268 and of type M in 60. The set R has between 11 and 16 vertices, there are 1214 starts, and there are 663 cases for (iii), including 407 possible identifications of a released mate with a recorded singleton. Equality in (i) occurs for 1790 choices, in 214 of them with both ends of an exterior wall in X. There are 13449 rows with λ ≥ μ. The number m exists for 5896 of them, and for 5218 of these the edges counted by c form a matching. Among these there are 973 rows with c + m = 3, and 96 of them start at a target. No assertion fails.

**Lemma 16.2.** There are 407 cases (E1) and 89 cases each of (E2), (E3) and (E4), in total 674. Of these 137 are excluded. In the other 537 cases the bound is at most five for some set S in 468 cases, and the second criterion is needed in 69 cases. The number of movable vertices is 16, 17 or 20. There is a set S in every case.

These programs and their reference outputs accompany Graph Puzzles IV.11. Nikolay Ulyanov also makes the files in this directory available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
