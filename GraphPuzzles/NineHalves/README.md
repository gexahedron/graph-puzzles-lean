# Circular flow numbers of permutation snarks

[Graph Puzzles V.9, version 2](https://hexagonmath.org/2612.11619v2) proves
that every cycle permutation graph except the Petersen graph admits a
circular nowhere-zero $9/2$-flow. The proof covers all cyclic edge
connectivities. An 18-vertex Blanuša snark attains the bound.

## Statements

The namespace is `GraphPuzzles.NineHalves`. A display consists of two
disjoint induced circuits covering all vertices. The ambient graph
records two numbered ends of each edge. Simplicity and degree three
are explicit hypotheses. A negative real flow value reverses the
reference orientation of its edge. Each magnitude lies in $[1,r-1]$,
and the flow has zero divergence at each vertex.

| Declaration | Conclusion |
| --- | --- |
| [`theorem_1_1`](Main.lean) | A $9/2$-flow exists outside the Petersen isomorphism class. |
| [`flow_number`](Claims.lean) | The least feasible $r$ exists. It equals five precisely on the Petersen graph and is at most $9/2$ otherwise. It exceeds four on graphs without a proper 3-edge-colouring. |
| [`sharpness`](Sharp.lean) | An 18-vertex Blanuša snark has a $9/2$-flow and no smaller feasible parameter. |
| [`no_fourteen_thirds`](Main.lean) | Even as an infimum, $14/3$ is impossible for any cycle permutation graph. |

[`Attainment.lean`](Attainment.lean) specializes the compactness argument
in [Graph Puzzles V.2](../ComplexFlow/Attain.lean) to real flows.
A display supplies an edge, so every feasible parameter is at least two.

## Following the proof

The argument uses two descriptions of the same graph. In a
[frame](Defs.lean), both ends of a spoke have the same label and each
rim orders those labels independently. In the permutation model, each
rim is numbered in cyclic order and the spokes carry the permutation.
[`S13IsoMain`](S13IsoMain.lean) transfers the flow and signing conditions.
The numbered file prefixes retain the organization of the
[earlier development](https://hexagonmath.org/2612.11619v1).
The section numbers below refer to version 2.

* **Sections 2–3.** A signing assigns $+1$ or $-1$ to each vertex.
  The target inequality is $9|s(X)|\le 5|\delta(X)|$ for every vertex
  set $X$. [`S2JaeMain`](S2JaeMain.lean) turns such a signing into a flow.
  The [matching theorem of IV.9](../FrankPermutation/README.md) supplies
  a bipartizing matching missing two vertices.
  [`Cells`](Cells.lean) records the signs and the incident matching
  edges. [`Traps`](Traps.lean) and [`Boundary`](Boundary.lean) localize
  a possible obstruction to a smallest substantial five-cut shore.
* **Sections 4–5.** The five exits of a shore carry boundary data.
  [`ShorePalette`](ShorePalette.lean) relates these data to
  3-edge-colourings. [`Gluing`](Gluing.lean) rules out compatible
  patterns in a counterexample. [`Nineteen`](Nineteen.lean) checks
  the reduction from pairs of six-bit palettes to nineteen possibilities.
  The proofs of the forward and backward tests feed
  [`Classifier`](Classifier.lean). [`Chart.classify`](Eliminate.lean)
  leaves a triangle or a four-cycle.
* **Sections 6–8.** [`Walk`](Walk.lean) and [`Sliding`](Sliding.lean)
  follow an alternating path as the exposed position moves two places
  along a row. At a change of endpoint the proof constructs signs for
  both pairings. [`Cases`](Cases.lean) and
  [`SquareSlides`](SquareSlides.lean) give the needed boundary patterns.
  [`ReplacementTables`](ReplacementTables.lean) and
  [`Replacements`](Replacements.lean) check the small replacements and
  lift the patterns back to the original graph. [`noCounter`](Eliminate.lean)
  completes the cyclically 5-edge-connected case.
* **Section 9.** [`S13FinMain`](S13FinMain.lean) inducts on rim length
  at a cyclic four-cut. [`S13ModMain`](S13ModMain.lean) proves the
  equivalence with flows taking values in $\{2,3,4,5,6,7\}$ modulo nine.
  The two shores must have opposite boundary words.
  [`PetersenWords`](PetersenWords.lean) supplies explicit witnesses
  for the exceptional closures. Lean checks the path recurrences and
  the coverage of the words, including all twenty pairs of exceptional
  permutations. [`S13TopMain`](S13TopMain.lean) transfers the result
  back to arbitrary displays.

## A sharp example

[`SharpGraph`](SharpGraph.lean) uses two nine-cycles with the spoke
permutation $(0,2,4,1,3,6,8,5,7)$ in one-line notation, starting at zero.
For a hypothetical flow with $r<9/2$, take the divergence of its edge
signs. [`SharpLower`](SharpLower.lean) proves that each vertex receives
a sign and that $9|s(X)|<5|\delta(X)|$ whenever $s(X)\ne0$.
A three-vertex path cannot have three equal signs. This leaves 78 possible
words on each rim. [`SharpRows`](SharpRows.lean) proves coverage and
[`SharpCases`](SharpCases.lean) excludes all $78^2$ pairs using paths
through the spokes, balance and fourteen further cuts.

[Sharp.twiceFlow](Sharp.lean) gives an independent upper certificate.
Read each rim forward and each spoke from the first rim to the second.
Divide the signed entries by two.

| Edges | Twice the flow in index order |
| --- | --- |
| First rim | `4, 2, 4, −3, 3, −2, 3, −3, 2` |
| Second rim | `−5, 2, 4, −2, −4, 2, 7, 2, −3` |
| Spokes | `−2, 2, −2, 7, −6, 5, −5, 6, −5` |

This directly proves the sharpness assertion for which the paper cites
[Goedgebeur, Mattiolo and Mazzuoccolo, Theorem 4.2](https://doi.org/10.1016/j.disc.2020.112026).
[Blanusa.lean](Blanusa.lean) identifies this witness with their
Petersen dot product for $k=2$. From the first copy delete edges
4–0 and 5–7. From the second delete vertices 0 and 5. The proof checks
the vertex bijection and both directions of adjacency for the resulting
graph, including the four new edges.
[`Sharp.four_cut`](Claims.lean) checks the cyclic four-cut around the
first five positions of both rims. Conjecture 1.2 about cyclically
5-edge-connected permutation snarks remains open.

## Verification

Run the following from the repository root with its pinned Lean toolchain.

```sh
lake exe cache get
lake --wfail build GraphPuzzles.NineHalves.Audit Palomar.GP59.Solution
lake comparator --config Palomar/GP59/comparator.json
```

The last command needs Linux with Bubblewrap. The standalone
[Challenge](../../Palomar/GP59/Challenge.lean) has four deliberate
statement holes. The [Solution](../../Palomar/GP59/Solution.lean)
imports the proofs independently. [Audit](Audit.lean) checks fifteen
dependency lists against `propext`, `Classical.choice` and `Quot.sound`.
The [Python checks](../../papers/gp59/nine_halves/) are a separate
replay of the paper. No result or output file from them is a premise
of the Lean proof.

The [metadata](../../Palomar/GP59/formalization.yaml) records sources,
AI contributions and review. The Lean code uses the repository's
[Apache 2.0 licence](../../LICENSE).
