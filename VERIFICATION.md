# Checking Graph Puzzles in Lean

The project uses Lean and Mathlib 4.37.1. The exact revisions are in
[`lake-manifest.json`](lake-manifest.json). The CDC dependency is a
[port](https://github.com/gexahedron/cdc-lean/tree/8d3633d799400c4a2e0c2ae4366e533f60966a15) of
[OpenAI’s development](https://github.com/openai/cdc-lean/tree/577e9d9ea326d520f80672ee69b830bf1d513df5).

## Library and axiom checks

```sh
python3 tools/publication.py check --public-tree
lake exe cache get
lake build GraphPuzzles.Audit SabidussiSolution
for check in checks/*.lean; do lake env lean "$check" || exit 1; done
```

The audit imports every proof family, including the auxiliary cost and algorithm
modules for III.4. The guards check the axiom lists of the recorded declarations.
The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
The source scan also checks the import closure and rejects proof placeholders
in the production library and the solutions.

## Statement comparisons

Each `Challenge.lean` imports only library modules and states the theorems with
deliberate proof holes. Each `Solution.lean` imports the proofs separately.
Use a fresh checkout on Linux with Bubblewrap for a sandboxed comparison.
For example, to check II.3 after obtaining the Mathlib cache, run

```sh
lake comparator --config Palomar/GP23/comparator.json
```

The metadata for each comparison is the `formalization.yaml` beside its configuration.
The project directory is the repository root. The Palomar preflight workflow checks
each configuration independently against a fixed commit. A successful CI run alone
does not establish registration.

| Paper | Configuration | Statements checked |
| --- | --- | --- |
| I.2 | `Palomar/GP12/comparator.json` | Six perfect matchings covering each edge twice in every cycle permutation graph, with one of two spoke patterns for either chosen odd rim. |
| II.3 | `Palomar/GP23/comparator.json` | A fixed 64-element set, Seymour’s six-flow theorem and the E₆ extension. |
| III.4 | `Palomar/GP34/comparator.json` | The line graph results. The program and its cost model have separate axiom checks in the library. |
| III.5 | `Palomar/GP35/comparator.json` | The six-tree theorem and both connectivity corollaries. |
| IV.1 | `Palomar/GP41/comparator.json` | Unique multisets of terminal factors in each class and their intersection. |
| IV.2 | `Palomar/GP42/comparator.json` | The prescribed matching, the exact index and the permutation corollary for proper snarks other than Petersen. |
| IV.3 | `Palomar/GP43/comparator.json` | The five obstructions, Problem 7.9 and the critical-snark criterion. |
| IV.7 | `Palomar/GP47/comparator.json` | Removable circuits for displays and prisms, the classification of minimal contra pairs and the weighted Petersen example. |
| IV.9 | `Palomar/GP49/comparator.json` | Frank pairs, bipartizing matchings and their joint construction for permutation snarks. The comparison excludes running times. |
| V.2 | `Palomar/GP52/comparator.json` | The sharp value, optimal flows up to symmetry and triangle expansions. |
| V.3 | `Palomar/GP53/comparator.json` | The colouring theorems, the Möbius–Kantor formulation and the configuration counts. |
| V.4 | `Palomar/GP54/comparator.json` | The lower golden inequality, the planar equality case and divisibility. Strictness for snarks assumes the four-colour theorem in Tait’s form. |
| V.6 | `Palomar/GP56/comparator.json` | Nowhere-zero integer 5-flows for weak oddness and ordinary oddness at most four, and the cyclic cut bound for a minimum counterexample. |
| V.8 | `Palomar/GP58/comparator.json` | The two classifications by switching and isomorphism, the Petersen flow numbers and the gap bound for signed permutation snarks. |
| V.9, v2 | `Palomar/GP59/comparator.json` | A 9/2-flow outside the Petersen class, the least feasible parameter and its bounds, sharpness on 18 vertices and exclusion of 14/3. |

The library audit for IV.7 also checks the rooted reduction and chord diagram results.
To run the full Palomar preflight on one paper, select its number in the workflow
dispatch form. For example, choose `47` for IV.7.

The separate Sabidussi comparison uses `comparator/sabidussi_compatibility.json`.
The [previous verification record](https://github.com/gexahedron/graph-puzzles-lean/blob/v0.5.0/VERIFICATION.md)
describes the earlier release.
