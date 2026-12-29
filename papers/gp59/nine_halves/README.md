# Graph Puzzles V.9 · The 9/2 bound

The [paper](https://hexagonmath.org/2612.11619v2) proves that every cycle
permutation graph other than the Petersen graph admits a circular
nowhere-zero 9/2-flow. The bound is attained by an 18-vertex Blanuša snark.
The proof includes the finite tables. The scripts here reproduce them.

## Reproduce the tables

Run these commands from this directory with Python 3.10 or later.
All four scripts use only the standard library. Leave assertions enabled.

~~~sh
python3 -B checks/verify.py > result.txt
diff -u checks/replay.txt result.txt
~~~

The last line of a successful run is “All checks passed.” The default input
[tables.txt](tables.txt) contains the five tabular environments and final array
copied from the TeX source. To check the actual manuscript, supply the
[source ZIP](https://hexagonmath.org/src/2612.11619v2) downloaded from Hexagon
or the extracted TeX file as the sole argument, for example

~~~sh
python3 -B checks/verify.py circular_flow_permutation_snarks.tex
~~~

* [terminals.py](checks/terminals.py) computes the minority positions,
  the 19 disjoint pairs of palettes, the tests with the shores interchanged
  and the last two moves in Section 5.
* [lifts.py](checks/lifts.py) enumerates the sign patterns and colourings
  of the replacement path in Section 8. It also checks the sliding lemma
  on all partial pairings with three omissions on odd lists up to length 11.
  The proof for arbitrary lengths is in Section 6.
* [fourcut.py](checks/fourcut.py) checks conservation at each vertex for
  every displayed spoke assignment in Section 9. It also enumerates boundary
  values for the ten odd and two even Petersen permutations.
* [verify.py](checks/verify.py) compares the computed entries with the six
  extracted tables and checks the assignments used in the reverse tests.

The calculations check finite portions of the proof. They do not certify its
general graph arguments. The programs for the [earlier 14/3 bound](https://github.com/gexahedron/graph-puzzles-lean/tree/d407e84ee3956069b08472261a98a33d1dbc5cdb/papers/gp59)
are separate.

## Licence

Nikolay Ulyanov releases this README, the table data, the programs and their
recorded output under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
This licence takes precedence over the repository default for these files.
