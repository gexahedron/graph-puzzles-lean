# Removable circuits and minimal contra pairs (Graph Puzzles IV.7)

Lean formalization of *Graph Puzzles IV.7-preview: Removable circuits in cycle permutation graphs
and minimal contra pairs*.

```
lake build GraphPuzzles.RemovableCircuits.Audit --wfail
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used; the facts
about explicit small graphs (the Petersen graph, the displays with rims of length two and three)
are checked by `decide` and `decide +kernel`. Every claim is unconditional.

## The claims (`Claims.lean`, namespace `GraphPuzzles.RemovableCircuits.Claims`)

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | a display of a loopless cubic graph has a removable circuit iff it is not the standard Petersen display |
| Corollary 1.2 (prism conjecture) | `corollary_1_2_prism` | the prism of such a display has a removable circuit of length at least three iff the display is not the standard Petersen display |
| Corollary 1.2 (displays) | `corollary_1_2_displays` | a display of a loopless cubic graph has a removable circuit iff the graph is not the Petersen graph |
| Theorem 1.3 (Fleischner–Jackson) | `theorem_1_3` | a minimal contra pair on a bridgeless cubic graph with weights in {1, 2} is the standard weighted Petersen pair |
| Theorem 1.3, conditions listed separately | `theorem_1_3_eulerian` | the same for an Eulerian weight without a faithful cover and without a removable circuit whose edges of weight two are deletable; `admissible_of_eulerian` shows that such a weight on a bridgeless graph is admissible |
| Theorem 1.3, the exception | `theorem_1_3_petersen` | the standard weighted Petersen pair is a minimal contra pair on a bridgeless cubic graph |
| Theorem 2.1 (rooted reduction) | `theorem_2_1` | a valid marked pair without a success is reducible |
| Corollary 3.4 | `corollary_3_4` | light Hamilton circuit, no success avoiding the distinguished chord: the chords form a tree and the diagram reduces to one chord by contractions of triangles |

The underlying statements (`DisplayStatement`, `PetersenDisplayStatement`,
`PetersenUniqueDisplayStatement`, `PrismStatement`, `PetersenPrismStatement`, `WeightedStatement`,
`PetersenPairStatement`, `RootedStatement`, `ChordStatement`) are in `Defs.lean` and
`RootedDefs.lean`, and are proved in `Rooted.lean` and `Main.lean`.

## Model

* Graphs are `LoopMultigraph V E` (`GraphPuzzles/Graph/Model.lean`): finite types of vertices and
  edges and the two ends of each edge, so parallel edges are allowed. Circuits are
  `OrdinaryCircuit`s: connected edge sets with all degrees zero or two; two parallel edges form a
  circuit.
* `deleteEdges G X` keeps every vertex. `IsTwoConnected`: at least three vertices, connected, and
  connected after the deletion of any vertex.
* `Display G`: two vertex-disjoint induced circuits covering the vertices. `D.rim` is the set of
  rim edges; `D.Removable C` says that the deletion of the rim edges of the circuit `C` leaves a
  2-connected graph. `D.IsPetersen`: an isomorphism to `petersen` carrying the rims to the outer
  circuit and the inner pentagram. `prism G D` doubles every spoke.
* Weights are functions `E → ℕ`. `IsEulerianWeight`, `IsAdmissibleWeight`, `IsFaithfulCover`
  (a list of circuits containing each edge `e` exactly `w e` times), `HasWeightedRemovableCircuit`
  and `IsMinimalContraPair` follow Zhang, *Cycle covers (I)*; the deletion of an edge `s` of
  weight two is expressed by the weight `Function.update w s 0`.
* `permGraph π` is the model display with rims of length `n` and spokes given by a permutation
  `π` of `Fin n`. `BridgeStatement` says that every display of a loopless cubic graph is
  isomorphic to a model display with `n ≥ 2`.
* A marked pair is `MarkedPair S`: the sites are the elements of `S`, the slots are `S × Bool`,
  and `p`, `q` give the other end of the `P` link and of the `Q` link at each slot.
  `MarkedPair.IsValid` says that the links are loopless edges and that the heavy edges with the
  links of `P`, and with the links of `Q`, form one circuit through all slots. `Success`,
  `Reduction` and `Reducible` are the notions of Section 2. `Geo N` is the normal form used in
  Sections 2 and 3: the two orders of the sites as a permutation with signs.
* `Chords k` is a chord diagram on a circuit with `2k` points; `Chords.toMarkedPair` takes the
  light edges of even index as the links of `P` and those of odd index as the links of `Q`.

## The parts of the proof

Each part proves the statements listed, which are defined in `RootedDefs.lean`, `Defs.lean` and
`ChainDefs.lean`. The file prefix is the name of the part.

| Paper | Part (file prefix) | Statements |
| --- | --- | --- |
| §2.1, Lemma 2.2 | `Lift` | `ReductionStatement`, `ReductionExistsStatement` |
| §2.2, Lemma 2.3 | `Tree` | `TreeStatement` |
| §2.3, Lemma 2.4 | `Compress` | `CompressQuadStatement`, `CompressRectStatement` |
| §2.4, Lemma 2.5; constraints (a)–(c) of §3 | `Minimal` | `MinimalStatement` |
| §3, Lemmas 3.1–3.3 and the three configurations | `Geometry` | `GeometryStatement` |
| normal form, symmetries, the successes of §3.4 | `Normal` | `NormalFormStatement`, `SymStatement`, `ConfigStatement`, … |
| Theorem 2.1 | `Rooted.lean` | `RootedStatement` |
| Corollary 3.4 | `Chord` | `ChordStatement` |
| §4.1, Lemmas 4.1 and 4.2, the two phases | `Path`, `Tait`, `Chain` | `LayerCoverStatement`, `FullCoverStatement`, `PathStatement`, `PhaseStatement`, `TwoStatement`, `TaitStatement`, `ChainStatement` |
| §4.2, Lemma 4.3 | `Ham` | `HamStatement` |
| §4.2, Lemma 4.4 | `Insert` | `InsertStatement` |
| §4.3, Lemma 4.5 and the cube argument | `Dist` | `DistStatement` |
| §4.3, Lemma 4.6 | `Marks` | `MarksStatement` |
| §5.1, Lemma 5.1 | `Long` | `PatternStatement`, `LongStatement` |
| §5.2 | `Short` | `ShortStatement`, `ArithStatement` |
| Sections 4 and 5 together | `Main.lean` | `ModelStatement` |
| displays as model displays; §6.2 | `Bridge` | `BridgeStatement`, `ModelStatement → DisplayStatement`, `DisplayStatement → PrismStatement` |
| §6, reduction of minimal contra pairs to displays | `Weighted` | `DisplayStatement → WeightedStatement` |
| §6.1, the Petersen exception | `Petersen` | `PetersenDisplayStatement`, `PetersenUniqueDisplayStatement`, `PetersenPrismStatement`, `PetersenPairStatement` |

`ChainDefs.lean` encodes the chain `C_1, …, C_t` of Section 4 by a level function on the labels:
`lev j = l` means that the spoke `j` lies on `C_l` and `C_{l+1}`. `IsChain` collects the
properties of the chosen cover, and `Marks` the conclusions of Lemma 4.6.

## Where the formal proof is phrased differently

The route is the paper's. The following steps are arranged differently, with the same content.

* In `Insert`, the expansion of a success is treated as a nonempty edge set with even degrees;
  one circuit of it is removable, since it deletes no more rim edges than the whole set.
* In `Path`, the absence of a further edge of the intersection graph is read off from a shortest
  walk between the two end circuits, which uses every node.
* In `Short`, `n ≡ 1 (mod 4)` is read off from the level of the last position of the first rim,
  and the symmetry of the autocorrelation from the symmetry of the product of two rows.
* The inequalities `|X_1| ≤ |X_2|` and `|X_{t-1}| ≤ |X_{t-2}|` of Lemma 4.6 are not stated
  separately; `Long` and `Short` derive what they need from the marks.

## Palomar comparison

The [independent statements](../../Palomar/GP47/Challenge.lean) cover Theorems 1.1 and 1.3
and both forms of Corollary 1.2. The [solution](../../Palomar/GP47/Solution.lean) uses
the proofs in this directory. Theorem 2.1 and Corollary 3.4 are also proved and checked
by the library audit.
