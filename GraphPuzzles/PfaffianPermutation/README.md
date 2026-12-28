# Pfaffian orientations of cycle permutation graphs (Graph Puzzles IV.8)

Lean formalization of *Graph Puzzles IV.8-preview: Pfaffian orientations of cycle permutation
graphs*: a Pfaffian cubic graph with a 2-factor of two induced circuits has a Tait colouring.

```
lake build GraphPuzzles.PfaffianPermutation.Audit --wfail
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used; the finite
checks inside the proofs are done by `decide` and `decide +kernel`.

**The paper is computer-assisted, and its computations are the only hypotheses.** The main theorem
takes the hypothesis `Computations` (`Final.lean`): five closed Boolean terms are `true`. Every
argument of the paper around the computations is proved, including Lemma 3.1, Kotzig's theorem and
Lemma 5.1. See the [programs and replay instructions](../../papers/gp48/README.md).

## The five computations

Each is a closed term of type `Bool` in a specification file that imports nothing (core Lean
only), so it can be compiled and run without Mathlib.

| Lean | File | Paper | What `= true` says |
| --- | --- | --- | --- |
| `Search.checkA` | `SearchSpec.lean` | Section 4, search (a) | from each of the 16 initial states the search ends, and every complete state is equivalent to `H_5`, `H_{9a}`, `H_{9b}` or `H_{13}` |
| `Search.checkB` | `SearchSpec.lean` | Section 4, search (b) | from each of the 64 initial states the search ends, and no state that passes the tests is complete |
| `WinSpec.easy9a` | `WinSpecBase.lean`, `WinSpecEasy.lean` | Lemma 5.2 for `H_{9a}` | the given colouring of the cubic graph of `H_{9a}` is a Tait colouring, the window graph of length four passes its check, and for each component with an arc some colour is absent from the links of the gaps of its labels |
| `WinSpec.easy13` | the same | Lemma 5.2 for `H_{13}` | the same for `H_{13}` |
| `WinSpec.records` | `WinSpecLength.lean`, `WinSpecRecords.lean` | Sections 6 and 9 | the four window graphs for `H_{9b}` pass their checks, the records of all cyclic states are numbered and the initial relation contains the pairs of (P1); after six rounds no record of the diagonal has a label in the gaps `A2`, `A5`, `A6`, `B1`, `B9`; after nine rounds the centres of the records of the diagonal have the fifteen types of Table 1 |

The kernel is never asked to evaluate these terms. Compiled code evaluates all five to `true`:

```
python3 papers/gp48/native.py
```

The script copies the five specification files to a temporary directory, compiles them with
`lean -c` and `leanc -O3` and checks that all five values are true. Allow about fourteen minutes
on a laptop, ten of them for search (b). The specification is written for Lean and is
independent of the programs that accompany the paper; the numbers of states, windows, records and
pairs that it produces agree with the paper.

The specification contains helper functions whose results are not trusted: the component map of a
graph, the pairs of records that occur in one state, and the hash tables for the numbering. The
computation checks their results itself (`compOK`, with all states in one class if the check
fails; `nearOK`; `recordsNumbered`), and the proofs use these checks only.

## The claims (`Claims.lean`, namespace `GraphPuzzles.PfaffianPermutation.Claims`)

| Paper | Lean | Depends on |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | `Computations` |
| Corollary 1.2 | `corollary_1_2` | `Computations` |
| Theorem 1.1 for the model graph | `theorem_1_1_model` | `Computations` |
| Theorem 1.1 for arrangements with the sign rule | `theorem_1_1_arrangement` | `Computations` |
| supports and perfect matchings (Section 2) | `supports_are_matchings` | – |
| Lemma 2.1 | `lemma_2_1`, `lemma_2_1_converse` | – |
| Lemma 2.2(i)–(iv) | `lemma_2_2_i`, `lemma_2_2_ii`, `lemma_2_2_iii`, `lemma_2_2_iv` | – |
| Lemma 2.3 | `lemma_2_3` | – |
| Lemma 3.1 | `lemma_3_1` | – |
| Kotzig's theorem (used in Section 4) | `kotzig` | – |
| Proposition 4.1 | `proposition_4_1` | `Search.checkA`, `Search.checkB` |
| Lemma 5.1 | `lemma_5_1` | – |
| Lemma 5.2 | `lemma_5_2` | `WinSpec.easy9a`, `WinSpec.easy13` |
| Proposition 6.1 | `proposition_6_1` | `WinSpec.easy9a`, `WinSpec.easy13`, `WinSpec.records` |
| Lemma 7.1 | `lemma_7_1` | – |
| Lemma 8.1 | `lemma_8_1` | – |
| the Petersen graph is not Pfaffian (`Examples.lean`) | `Examples.petersen_not_pfaffian` | – |
| the prism is Pfaffian (`Examples.lean`) | `Examples.prism_pfaffian` | – |

The two examples are consequences of Lemma 2.1 and test the definitions of `IsPfaffian` and
`SignRule` in both directions.

`theorem_1_1`: for a loopless cubic `G : LoopMultigraph V E` with a `Display G`,
`Computations → IsPfaffian G → ∃ c : E → Fin 3, IsTait G c`.

## Model

* Graphs are `LoopMultigraph V E` (`GraphPuzzles/Graph/Model.lean`): finite types of vertices and
  edges and the two ends of each edge. A perfect matching is an edge set `M` with
  `G.degreeIn M v = 1` at every vertex. `Display G` (`GraphPuzzles/RemovableCircuits/Defs.lean`):
  two vertex-disjoint induced circuits covering the vertices.
* `IsPfaffianOrientation G o`: an orientation is `o : E → Bool` (`false` directs an edge from its
  end `0` to its end `1`). For some numbering `ν : V ≃ Fin (2 * N)`, all listings
  `τ : Fin (2 * N) ≃ V` of all perfect matchings (`τ (2k) → τ (2k+1)` an edge of the matching
  along the orientation) give permutations `τ.trans ν` of the same sign. `IsPfaffian G`: some
  orientation is Pfaffian. `IsTait G c`: two distinct edges with a common end have different
  colours.
* An arrangement with `n` labels is `π : Equiv.Perm (Fin n)`: the label `x` has the slot `x` on
  the row `A` and the slot `π x` on the row `B`; its graph is `permGraph π`. `off x y` is the
  forward distance. `IsSupport π S`, `inv π S` and `SignRule π` are the supports, the number of
  inversions on a support (both rows cut at the slot `0`) and the sign rule (1) of the paper.
  `Arrow`, `Agree`, `HasTriangleIn`: arrows and the agreement graph. `Link`, `AltSquare`, and
  `NoCommonAdjacency` (no common link). `Colourable π`: `permGraph π` has a Tait colouring.
* `IsVariant π π' σ`: `π'` is `π` after reversing both rows, exchanging the rows, or both, the
  label `x` becoming `σ x`. `Reads π f q`: the labels `f 0, …, f m` stand in this cyclic order on
  `A` and `f (q 0), …, f (q m)` on `B`. `EquivTo π S q`: the restriction to `S` is equivalent to
  the arrangement whose row `B` is `q`; `rowB9a`, `rowB9b`, `rowB13`.
* A copy of `H_{9b}` is `f : Fin 9 → Fin n` with `Reads π f rowB9b` and
  `IsSupport π (univ.image f)`. `OccA`, `OccB`: occupied gaps; `GapStmt π f I J`: the statement
  `I/J` with the gap numbers of the paper; `HasCodeA`, `HasCodeB`: slot codes; `fifteenTypes`,
  `AllFifteen`: Table 1.
* Windows (`WinStatements.lean`): `Anchored π f q` (the anchors form a support that reads `q`),
  `Occurs π f q y c` (the configuration `c` is read from the distinct outside labels `y 0, y 1, …`),
  `WinOccurs` (a window: successive labels are mates), `Describes` (the lists of slots of a row
  cut at an arbitrary slot). Outside circuits are traversals `IsTraversal π f q r z`
  (`StatementsCircuit.lean`).

## The parts of the proof

The part with prefix `X` proves its statements in `XMain.lean` (helper files `X*.lean`); the
statements are the definitions `…Statement : Prop` of the files `Statements*.lean`,
`SearchStatements.lean`, `WinStatements.lean` and `RecStatements.lean`. `Main.lean` applies the
parts of Sections 2, 7 and 8, and `Final.lean` gives the theorem from the five computations.

| Paper | Part (file prefix) | Statements |
| --- | --- | --- |
| Section 2, supports and matchings; Lemma 2.2 | `Basic` | `SupportMatchingStatement`, `AgreementStatement`, `AgreementSignStatement`, `TripleStatement`, `NoDirectedTriangleStatement` |
| Lemma 2.1 | `Sign` | `SignStatement`, `SignConverseStatement` |
| Lemma 2.3 | `Square` | `SquareStatement` |
| Section 2, restrictions | `Restrict` | `RestrictStatement` |
| reversing and exchanging the rows | `Variant` | `VariantStatement` |
| Lemma 3.1: an odd cycle or a triangle | `TriIndep` | `OddCycleStatement` |
| Lemma 3.1: induced odd cycles have length at most seven | `TriLong` | `LongCycleStatement` |
| Lemma 3.1: the orders of the labels of an induced cycle | `TriOrders` | `CycleOrdersStatement` |
| Lemma 3.1: cycles of length seven and five | `TriSeven`, `TriFive` | `SevenStatement`, `FiveStatement` |
| Lemma 3.1 | `TriAssemble`, `TriMain.lean` | `AgreeVariantStatement`, `TriangleStatement` |
| Kotzig's theorem | `Kotzig` | `KotzigStatement` |
| Section 4: the search and the deduction of Proposition 4.1 | `SearchSpec.lean`, `SearchStatements.lean`, `SearchMain.lean` | `Search.checkA`, `Search.checkB`; `RootedStatement`, `UncoveredStatement` |
| Section 4: placed labels, candidates, formula (4.2) | `SPoints` | `PointsStatement`, `DistStatement` |
| Section 4: the group test, candidates of every parity | `STests` | `GroupStatement`, `RepresentedStatement` |
| Section 4: the tests (T1)–(T3) discard no label | `SCand` | `CandStatement` |
| Section 4: the four patterns and the covered arrows | `SCover` | `PatternStatement`, `SweepStatement` |
| Section 4: the unique perfect matching and its bridge | `SUnique` | `UniqueStatement`, `BridgeStatement` |
| Section 4: the divisions (4.1), the steps (R2) and (R3) | `SChildren` | `InsertStatement`, `SingleStatement'`, `DoubleStatement'`, `StepStatement'` |
| Section 4: initial and complete states, position vectors | `SEnds` | `InitAStatement`, `InitBStatement`, `CompleteStatement`, `VectorStatement`, `EquivTriangleStatement` |
| Proposition 4.1 | `SmallMain.lean` | `SmallStatement` |
| Lemma 5.1 | `Missing` | `MissingStatement` |
| mates and outside circuits | `Circuit` | `MatesStatement`, `CircuitStatement` |
| Section 5.1: the windows computation and the deduction of Lemma 5.2 | `WinSpecBase.lean`, `WinSpecEasy.lean`, `WinStatements.lean`, `WinMain.lean` | `WinSpec.easy9a`, `WinSpec.easy13` |
| Section 5.1: reading configurations and windows | `WinRead` | `ReadStatement`, `PickStatement`, `WindowPartsStatement`, `WindowWalkStatement` |
| Section 5.1: the rows of a configuration | `WinRows` | `RowsStatement` |
| Section 5.1: supports and the sign rule in a window | `WinSupp` | `SupportsStatement`, `SupportSignStatement` |
| Section 5.1: extension of a window | `WinExt` | `ExtendStatement` |
| Section 5.1: the window graph, colours, variants | `WinGraph` | `ClassesStatement`, `ClassGapsStatement`, `ColouringStatement`, `ChooseStatement`, `VariantAnchorsStatement` |
| Lemma 5.2 | `EasyMain.lean` | `EasyStatement` |
| Sections 6 and 9: the computation and the deduction of Proposition 6.1 | `WinSpecLength.lean`, `WinSpecRecords.lean`, `RecStatements.lean`, `RecMain.lean` | `WinSpec.records` |
| Section 6: the least copy, naming of copies | `RecCopy` | `MinimalStatement`, `VariantSupportStatement`, `NamingStatement` |
| Section 6: elementary intervals, the comparison of lengths | `RecLen` | `IntervalStatement`, `UnitsStatement`, `LexStatement` |
| Section 9: records of triples, (P1), (P2) | `RecTriple` | `RecordAtStatement`, `RecordUniqueStatement`, `ShareStatement`, `MergesStatement`, `PairStatement`, `OccupiedStatement` |
| Section 9: states along a circuit, cyclic states | `RecState` | `RankedStatement`, `CyclicStatement` |
| Lemma 9.1 and the replacement (9.1) | `RecRound` | `OperateStatement`, `RoundStatement` |
| Section 9: the initial relation, cases (ii), (iii) | `RecSpec` | `InitialStatement`, `GapsOfStatement`, `ExcludedStatement` |
| Proposition 6.1 | `ReductionMain.lean` | `ReductionStatement` |
| Lemma 7.1 | `Cuts` | `CutsStatement` |
| Lemma 8.1 | `Fifteen` | `FifteenStatement` |
| isomorphisms, the model and the graph | `Bridge` | `PfaffianIsoStatement`, `TaitIsoStatement`, `TaitOfColourableStatement`, `RevColourStatement` |
| the proof of Theorem 1.1 | `Assemble`, `Final.lean` | `ArrangementStatement`, `ModelStatement`, `MainStatement` |

## Where the formal proof is phrased differently

* Lemma 2.3, the case in which the four paths pair the labels in the same way on both rims: the
  paper uses a circuit of length eight and the criterion for Pfaffian orientations. The formal
  proof compares the numbers of inversions on the support of all labels and on the support
  without the four labels of the square; the sign rule makes them congruent modulo 2, and they
  differ by an odd number. In the other case the colouring is given by the parity of the
  positions and no Hamilton circuit is constructed.
* Lemma 2.2(i) is an induction on the set; (iii) counts descents along `x, y, z, x`.
* Lemma 3.1: the paper's enumerations (the orders of the labels of an induced cycle, the words of
  the cycles of lengths seven and five) are done by the kernel (`decide +kernel`) inside the
  proof; they are not hypotheses. For the cycle of length five, any four consecutive words
  already force an alternating square, so the proof does not use the parity of the number of
  labels or the list of five-tuples.
* Kotzig's theorem is proved directly, by induction: no non-matching edge is a bridge, the
  removal of a non-matching edge creates a matching bridge, a minimal side of such a cut of two
  edges is a vertex of degree two, and this vertex and its mate are removed, the other neighbour
  of the vertex being joined to the neighbours of the mate. The paper cites the theorem.
* Section 4: the search of the specification tries every distribution of the labels of a group
  over its gaps, so the bound of six paths per group is not used and a group need not be
  connected; only the bridge is needed. The class `H_5` appears in the test of the complete
  states, and the deduction uses only that it has five labels. The steps (R2) and (R3) are proved
  with the invariant that all group numbers are smaller than the number of placed labels
  (`SChildren.GroupsBelow`); without it the statement of step (R3) is false
  (`SChildren.not_doubleStatement`).
* Lemma 5.2 and Proposition 6.1: a configuration is read from an arbitrary list of distinct
  outside labels, and a window is a configuration whose successive labels are mates. The colour
  of an outside label is chosen for its whole outside circuit, which is a traversal of period at
  least six.
* Section 6: the least vector (6.2) is taken over the finite set of all copies in all variants.
  The comparison of lengths is proved for arbitrary positive lengths of the elementary intervals
  that equal one on the known units.
* Lemma 7.1: the exchange of two colours is made on a set of edges of the two colours that is
  closed at the vertices outside `K` and has exactly two terminals; paths are not followed. The
  words are not normalised, and the colourings at `K` are recomputed for the words that occur.
* Lemma 8.1, the four pairs of types: the parity of the inversions of the eleven labels is
  computed on the row `B` directly.
