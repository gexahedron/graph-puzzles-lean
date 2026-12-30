# Berge–Fulkerson covers of cycle permutation graphs

These are the Python checks for Nikolay Ulyanov, *Berge–Fulkerson covers of cycle permutation graphs*, Graph Puzzles I.2, version 2 ([Hexagon record and version history](https://hexagonmath.org/2612.10000#history)).

For either chosen odd rim the cover has two entries with exactly one spoke each. Their distinct spokes meet the chosen rim at the ends of an arc of length 1, 3, 5 or 7. The cover may depend on the chosen rim.

## Reproduce the finite calculation

Use Python 3 with the standard library. Run from this directory with assertions enabled.

```sh
python3 -B blocks.py
```

[blocks.py](blocks.py) computes the sets in Section 5 from the two width-2 patterns. It joins overlapping records, filters by (A1) and (A2), tests all orders of the outer marks using (R1)–(R4), propagates forced comparisons and prunes the overlap graph. This is the finite calculation used in Lemma 5.4. The retained set sizes for widths 3 to 11 are 10, 32, 146, 268, 600, 112, 58, 84 and 242. The program checks (C1) and (C2) and ends with `ALL CHECKS PASS`. The two orientations at width 11 account for 121 records each.

## Check the printed data and examples

Unpack the version 2 source from Hexagon. The following commands assume the TeX file is one level above the programs, as in the source archive. Adjust the argument if you are running the programs from this repository.

```sh
python3 -B blocks.py ../berge_fulkerson_cycle_permutation.tex
python3 -B graphs.py examples ../berge_fulkerson_cycle_permutation.tex
```

The first command also compares every row of the printed table with the computed counts. [graphs.py](graphs.py) checks the marked words, the 9-label example and the two 13-label orders. The last two graphs have 60 and 58 perfect matchings. Every complement contains an odd circuit. With the colour of the first edge fixed, the two counts of extendible colourings of the single-edge circuit are 0 and 24. Without that normalisation the counts are 0 and 96.

## Further checks

```sh
for n in 3 5 7 9
do
  python3 -B graphs.py small "$n"
done
python3 -B graphs.py rules 60 20261230
```

The first runs exhaust all cyclic orders of the second rim up to reversal for each of the four lengths. The last run tests the word reconstruction on random displays. Neither check replaces the proof for arbitrary rim length.

The [Lean formalization of version 2](../../GraphPuzzles/BergeFulkersonPermutation/Unsigned/README.md) proves the two theorems without importing the results of these programs.

## Licence

Nikolay Ulyanov releases this directory, including both programs and this README, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This licence takes precedence here over the repository default.
