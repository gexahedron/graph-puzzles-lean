# Primitive snarks (Graph Puzzles IV.5)

Lean formalization of *Graph Puzzles IV.5-preview: The Petersen graph is the only 2-connected primitive snark*.

```
lake build GraphPuzzles.PrimitiveSnark.Audit --wfail
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used; the facts
about explicit graphs are checked by `decide +kernel`.

## The claims (`Claims.lean`, namespace `GraphPuzzles.PrimitiveSnark.Claims`)

| Paper | Lean | Hypotheses |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1 : SmallSnarkCensus → MainStatement` | census |
| Corollary 1.2 | `corollary_1_2 : SmallSnarkCensus → CorollaryStatement` | census |
| Proposition 1.3 | `proposition_1_3 : BridgesStatement` | none |
| Remark after Prop. 1.3 | `remark_loopless_factors : SmallSnarkCensus → NoDumbbellStatement` | census |
| Lemma 2.1 (Parity Lemma) | `lemma_2_1` | none |
| irreducible ⇔ bicritical | `irreducible_iff_isBicritical` | none |
| Lemma 2.3 | `lemma_2_3` | none |
| Lemma 3.1 | `lemma_3_1` | none |
| Proposition 3.2 | `proposition_3_2` | none |
| Lemma 4.2 | `lemma_4_2` | none |
| Proposition 4.1 | `proposition_4_1` | none |
| facts on `P`, `Db`, Blanuša snarks | `petersen_dumbbell_facts`, `blanusa_facts` | none |

The statements (`MainStatement`, `CorollaryStatement`, `BridgesStatement`,
`NoDumbbellStatement`) and all definitions are in `Defs.lean`.

## The one input: the census of small snarks

`SmallSnarkCensus` (in `Defs.lean`) is a hypothesis of Theorem 1.1, Corollary 1.2 and the remark.
It is folklore, cited in the paper, and easy to re-verify by computer, so it is taken as an input
rather than formalized. It says:

1. among the connected cubic graphs of girth at least five in which every edge cut with at least
   two vertices on each side has at least four edges, the only snarks with at most 18 vertices
   are the Petersen graph and the two Blanuša snarks. This is the paper's citation of
   Nedela–Škoviera 1996, p. 276, and the enumeration of Brinkmann–Goedgebeur–Hägglund–Markström
   (2013), in the form in which the enumeration states it; `Claims.lean` derives girth five and
   the cut condition for 2-connected irreducible snarks (Lemma 2.3);
2. every bridgeless cubic graph with fewer than ten vertices is colourable: the Petersen graph is
   the smallest bridgeless snark. The paper uses this folklore fact without a citation.

Part 1 is used in the proof of Theorem 1.1 below 20 vertices, part 2 in the proof that `P` is
primitive (Corollary 1.2). Proposition 1.3 and all the lemmas do not use the census.

## Model

* Graphs and multipoles are `FinGraph`s (`GraphPuzzles/FinGraph/`): vertex labels `Vs`, edge
  labels `Es`, and the two ends of each edge. An end not at a vertex is a free end, so dangling
  edges, isolated edges, loops and parallel edges are all allowed. Colourings take values in
  `𝔽₂ × 𝔽₂ ∖ {0}`.
* `junction M N σ` is the junction of the paper for any bijection `σ` of free ends. Its edges are
  the threads of glued edges; circles without vertices are discarded. `attachPole` is an explicit
  form of `M_X * M'`, and `attachPole_iso` shows that it is isomorphic to the junction.
* Reductions, decompositions, primitive snarks and admissibility follow Karabáš–Máčajová–Nedela
  (2013), Section 2, and Definition 2.2 of the paper. The Blanuša snarks are defined as the two dot
  products `P · P` of the paper (Ghebleh 2008).

## Where the formal route differs from the paper

* **Irreducible ⇔ bicritical.** With the definitions of KMN13 this is proved directly from the
  definitions (`JunctionMain.lean`), instead of citing Nedela–Škoviera, Theorem 4.4(c) and
  Corollary 4.6.
* **Explicit graphs** (`Small*.lean`). That `P`, `Db`, `Q` and the Blanuša snarks are snarks,
  bicritical, 2-connected and so on is checked by kernel computation with certificates (a
  verified backtracking colouring search, explicit colourings, explicit isomorphisms). The paper
  cites Nedela–Škoviera for the irreducibility of `P` and `Db`.
* **Lemma 2.3(i).** The project's girth-five lemma for bicritical snarks needs at least six
  vertices. A bicritical snark on four vertices would be `K₄`, which is colourable
  (`AssemblySmallOrder.lean`).
* **Section 3** (`Completion*.lean`). The mathematics is the paper's. Bridges are handled as
  one-edge cuts; the depth-first order of Lemma 3.4 is built directly; Lemma 3.5 minimises the
  number of ordered pairs of parallel edges. The 2-connectivity of `J⁺` is proved through cuts:
  `P − p` is 2-edge-connected, checked by `decide`.
* **Section 4** (`Cut*.lean`). The mathematics is the paper's. Lemmas 4.5 and 4.6 take a smallest
  set cut off by at most one edge, and a cyclic component with a largest branch, instead of
  leaves of the bridge tree. Lemma 4.4 gives a partition of size at least `s + 1`, which is all
  that is used.
* **Lemma 4.2** (`StNum*.lean`). The st-numbering of Lempel–Even–Cederbaum is proved by ear
  insertion with rational labels.
* **Remark after Proposition 1.3.** The statement is the paper's "the decomposition remains
  available even if all factors with loops are excluded": every 2-connected irreducible snark has
  a proper decomposition with loopless factors, none isomorphic to `Db`.
* **Simplicity under isomorphism** needs a graph without free ends (`Iso.isSimple_iff_of_isClosed`).
  `FinGraph.Iso` ignores the labels of free ends, and `IsoMain.lean` has a counterexample for
  multipoles.

## Files

`Defs` (definitions, statements, census input), `Iso*` (isomorphism invariance, Parity Lemma),
`Junction*` (junctions, reductions, irreducible ⇔ bicritical), `StNum*` (Lemma 4.2), `Cut*`
(Section 4), `Completion*` (Section 3), `Small*` (explicit graphs, Proposition 1.3, Blanuša data),
`Assembly*` (glue lemmas), `Claims`, `Audit`.
