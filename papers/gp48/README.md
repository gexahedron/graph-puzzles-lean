# Graph Puzzles IV.8 · Pfaffian orientations of cycle permutation graphs

A Pfaffian cycle permutation graph has a proper 3-edge-colouring. The argument
uses finite computations on partially specified orders and windows. It has no
bound on the size of the original graph.

## Check the mathematical proof in Lean

From the repository root with the pinned Lean toolchain and Mathlib installed, run

```sh
lake exe cache get
lake --wfail build GraphPuzzles.PfaffianPermutation.Audit
python3 papers/gp48/native.py
```

[Claims.lean](../../GraphPuzzles/PfaffianPermutation/Claims.lean) gives the
theorem statements. [The proof guide](../../GraphPuzzles/PfaffianPermutation/README.md)
maps sections to files. The Lean kernel checks the deductions from five Boolean
equalities, including the reduction of the theorem to those equalities. The
axiom checks alone do not evaluate the Booleans. The separate native run uses
the Lean compiler and C toolchain, requires no Mathlib, and fails unless it sees
all five lines below. It runs in a temporary directory unless a new directory
is supplied as an argument. Compilation and evaluation take about 14 minutes
on a laptop.

```text
Search.checkA = true
Search.checkB = true
WinSpec.easy9a = true
WinSpec.easy13 = true
WinSpec.records = true
```

## Replay the paper's computations

From this directory, with Python 3.10 or later and a C++17 compiler on Linux or
macOS, run

```sh
cd programs
python3 verify.py
```

Set `CXX` to the compiler executable if needed. No input files or external
solvers are required. Leave Python assertions enabled. A successful run takes
about a minute and ends with `All requested checks passed.`

| Programs | Computation |
|---|---|
| [holes.py](programs/holes.py) | Section 3, including 3,367 word tuples up to rotation |
| [supports.cpp](programs/supports.cpp) | Section 4, with 86,971 and 11,908,977 visited states, respectively |
| [windows.cpp](programs/windows.cpp) and [core.hpp](programs/core.hpp) | Sections 5, 6 and 9, including 861 records and the fifteen remaining types |
| [terminal.py](programs/terminal.py) | Sections 7 and 8, including the cuts, codes and inversions |

## Independent checks

From the same `programs` directory, run the second implementations separately.

```sh
python3 triangle.py
python3 cuts.py
for p in second_search second_easy second_windows small
do
  c++ -std=c++17 -O3 "$p.cpp" -o "$p" || exit 1
done
./second_search a
./second_search b
./second_easy
./second_windows
for n in 5 7 9
do
  ./small all "$n" lin || exit 1
done
for n in 5 7 9 11 13 15 17
do
  ./small pf "$n" || exit 1
done
```

Compare the two search tables, component lists (including both exceptional
components for the 13-label case) and the table of rounds with the paper.
The final loop enumerates position vectors with a distinguished root and
ordered, directed rows. Its counts are 6, 50, 394, 2,795, 18,214, 111,548 and
654,501. All are Tait-colourable. Allow about an hour for the last order.
These small-order checks are independent of the proof for arbitrary order.

## Attribution

Nikolay Ulyanov, *Graph Puzzles IV.8-preview: Pfaffian orientations of cycle
permutation graphs*. The IV.8 sources in this directory and
`GraphPuzzles/PfaffianPermutation` are also available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The repository's
[Apache 2.0 licence](../../LICENSE) remains available.
