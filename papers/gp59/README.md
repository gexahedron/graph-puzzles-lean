# Graph Puzzles V.9 · Circular flow numbers of permutation snarks

## Version 2

The [revised paper](https://hexagonmath.org/2612.11619v2) proves the sharp
upper bound 9/2 for all cycle permutation graphs except the Petersen graph.
The article contains its finite tables and their derivations.
[Replay the revised tables](nine_halves/) with Python and the standard library.

The [Lean formalization](../../GraphPuzzles/NineHalves/README.md) checks
the proof and sharpness independently of these programs.

## Version 1

The [original article](https://hexagonmath.org/2612.11619v1)
and its [pinned code](https://github.com/gexahedron/graph-puzzles-lean/tree/d407e84ee3956069b08472261a98a33d1dbc5cdb/papers/gp59)
remain available. The instructions below apply to its 14/3 bound.

Every cycle permutation graph other than the Petersen graph has a circular
nowhere-zero 14/3-flow. The proof uses five finite enumerations. None of them
depends on the number of vertices of the graph, and none involves a list of
graphs.

### Replay the version 1 computations

From this directory, with Python 3.10 or later and a C++17 compiler compatible
with GCC or Clang, run

```sh
cd programs
python3 verify.py
```

Set `CXX` to the compiler executable if needed. The programs use no further
libraries. Leave Python assertions enabled. The script reruns `small.py`,
`corners.py` and the compiled `orders.cpp` and compares their output with
`small.log`, `corners.log` and `orders.log`. A successful run ends with
`All local checks passed.` The search of `orders.cpp` runs in a single thread
and visits 98,804,339,348 search nodes including completed bijections, so a full replay takes between
one and a few hours on a laptop.

The fifth enumeration is replayed separately.

```sh
python3 -B fourcut.py | cmp - fourcut.log
```

| Program | Computation of the paper |
|---|---|
| [orders.cpp](programs/orders.cpp) | Section 14.1, Lemma 14.1: the 193,894,672 listed placements of boundary 6, 8, 10 and 12 |
| [small.py](programs/small.py) | Section 14.2, Lemmas 14.2 and 14.3: the 1,295 placements of boundary ten and sizes 7 to 11, and the sides of violations |
| [corners.py](programs/corners.py) | Sections 14.3 and 14.4, Lemmas 14.4 and 14.5: the configurations with their tests, and the 54,621 combinations of records |
| [fourcut.py](programs/fourcut.py) | Section 14.5, Lemma 13.8: the words of the shores of the Petersen graph |

### Further checks for version 1

Three further programs repeat parts of the computations in a different way.
Run them from the `programs` directory.

```sh
python3 -B crosscheck/cert.py > computed.cases
c++ -O3 -std=c++17 crosscheck/alternating.cpp -o alternating
./alternating < computed.cases
./alternating < crosscheck/matching.cases
python3 -B independent.py | cmp - independent.log
```

* [crosscheck/cert.py](programs/crosscheck/cert.py) decides the sign conditions
  of Lemma 14.3 by trying all sign assignments, and prints the choice of active
  ports for each of the 82 placements that need the extension test. Its rows
  are those of [crosscheck/matching.cases](programs/crosscheck/matching.cases),
  possibly in a different order.
* [crosscheck/alternating.cpp](programs/crosscheck/alternating.cpp) reads these
  rows, rebuilds the graphs and repeats the extension test in the opposite
  order: for each pairing of the active ports it enumerates the signs first and
  then looks for the matching. All 188 pairings pass.
* [independent.py](programs/independent.py) computes the twelve sets of Lemma
  13.8 from the Petersen graph itself, by a search over the edges.

## Licence

This directory has its own licence. It takes precedence over the repository default. Nikolay Ulyanov releases this README, the programs and all accompanying data in this directory under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
