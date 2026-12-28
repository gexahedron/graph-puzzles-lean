# Programs for "Frank number of non-strong snarks"

The paper uses one computation, the finite interval lemma of Section 5 (Lemma 5.12).

| file | content |
|---|---|
| `interval_lemma.cpp` | C++17, standard library only, no input. For each order 2k+1 with 3 ≤ k ≤ 11 it runs through the k! orders of the blocks, builds the holed matching that passes the path test, tests the conditions (C1), (C2), (C3) for each of its pairs, determines the attainable states for each candidate and tests whether the pairs of terminals that are not states contain a circuit. For orders up to 17 it also finds the passing matchings by testing every matching with one hole and reports the two counts for comparison. |
| `interval_output.txt` | the output of `./interval_lemma 8 11` |

Compile and run:

    c++ -O3 -std=c++17 interval_lemma.cpp -o interval_lemma
    ./interval_lemma 8 11

The run takes about seven minutes on one core. The columns of the output are the method (`all-matchings` or `block-orders`), the order 2k+1, the number of matchings that pass the path test, the number of pairs with (C1) and (C2), the number of candidates, and the number of candidates for which the pairs that are not states contain a circuit. The last number is zero in every row, and the `block-orders` rows are the table in the proof of Lemma 5.12; the candidates sum to 4243.

The independent Lean computation runs from the repository root with `python3 papers/gp410/native.py`. See the [formalization guide](../../GraphPuzzles/FrankNonStrong/README.md) for the exact inputs of the theorem.
