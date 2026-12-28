# Nowhere-zero 5-flows on cubic graphs of weak oddness at most four (Graph Puzzles V.6)

Lean formalization of *Graph Puzzles V.6-preview: Nowhere-zero 5-flows on cubic graphs of weak
oddness at most four*.

```
lake build GraphPuzzles.FiveFlowOddness.Audit --wfail
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used. Every claim
is unconditional: Jaeger's theorem on balanced valuations, Tutte's passage from `ℤ₅`-flows to
integer flows and Kochol's linear form of the flow counts are proved here and are not
hypotheses.

## The claims (`Claims.lean`, namespace `GraphPuzzles.FiveFlowOddness.Claims`)

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | a bridgeless cubic graph with an even edge set `F` such that `(V, F)` has at most four components of odd order has a nowhere-zero integer 5-flow |
| Corollary 1.2 | `corollary_1_2` | the same for a 2-factor `F` with at most four circuits of odd length (oddness at most four) |
| Proposition 5.1 | `proposition_5_1` | a counterexample with the fewest vertices has no cyclic cut with fewer than six edges |

## Model

* Graphs are `LoopMultigraph V E` (`GraphPuzzles/Graph/Model.lean`): finite types of vertices and
  edges and the two ends of each edge, so loops and parallel edges are allowed. `G.degree`
  counts a loop twice; `G.IsBridgeless` is the cut form of bridgelessness.
* An even factor is an edge set `F` with `G.IsEvenEdgeSet F` (all degrees in `F` even).
  `oddComponents G F` is the set of components of the spanning subgraph `(V, F)` with an odd
  number of vertices; an isolated vertex is a component. In Corollary 1.2 the 2-factor is given
  by `∀ v, G.degreeIn F v = 2`.
* A nowhere-zero 5-flow is `φ : E → ℤ` with `SixFlow.IsFlow G φ` (zero divergence at every vertex,
  for the orientation from end `0` to end `1`) and `0 < |φ e| < 5`. Inside the proof
  `HasFiveFlow G` is a nowhere-zero `ZMod 5`-flow.
* `cutCard G X` is the number of edges with exactly one end in `X`; `HasCycle G X` says that some
  nonempty even edge set has all its ends in `X`; `IsCyclicCut G X` asks this of `X` and `Xᶜ`;
  `NoCyclicCutBelow G d` says that every cyclic cut has at least `d` edges.
* `MinCounter G`: `G` is bridgeless and cubic with an even edge set having at most four odd
  components, it has no nowhere-zero `ZMod 5`-flow, and every such graph with fewer vertices
  (in the same universes) has one.

## Files

* `Defs.lean` — the definitions; `Statements.lean` — every step of the proof as a
  `def …Statement : Prop`.
* Flows and counts: `SignMain` (Jaeger's balanced valuations for cubic graphs and flow number
  five), `ShoreFlowMain` (gluing, port tuples, integer flows from `ZMod 5`-flows), `CountAMain`
  and `CountBMain`, `CountBFamily` (the flow count on a shore as a linear form in indicator
  functions of the opposite pairs), `Arith4Main`, `Arith5Main` (the four-port and five-port
  lemmas).
* Shores and caps: `ForestMain`, `ShoreMain`, `ConnMain` (cuts, forests, shores of a small
  cyclic cut, girth), `SuppressBasic`, `SuppressComp`, `SuppressMain` (vertices of degree two),
  `CapBasic`, `CapMain` (caps and their flows), `FactBasic`, `FactPartner`, `FactCap`, `FactCore`,
  `FactMain` (the factor in a cap).
* Cuts with fewer than six edges: `D23Main`, `D4ABasic`, `D4AMain`, `D4Main`, `D5ACap`,
  `D5AMain`, `D5BMain`, `D5Basic`, `D5Main`.
* The cyclically 6-edge-connected case: `FrameBasic`, `FrameChoice`, `FrameArc`,
  `FrameTerminal`, `FrameMain` (frames, avoiding frames), `IsoBasic`, `IsoSwitch`, `IsoMain`
  (at most one isolated vertex), `ValBasic`, `ValMain` (the two valuations and their bad sets),
  `SmallMain`, `CornerAMain`, `CornerBBasic`, `CornerBMain` (two bad sets), `EndgameMain`.
* `Main.lean` assembles the theorem by strong induction on the number of vertices;
  `Claims.lean` restates the results of the paper; `Audit.lean` guards the axioms.

## Where the Lean proof differs from the paper

The mathematical route is the paper's. The differences are in how single steps are carried out.

* The paper cites Jaeger's Proposition 4, Tutte's theorem on `ℤ_k`-flows and Kochol's Lemma 2.
  Here they are proved: `Sign.signStatement` (from Hoffman's circulation theorem in
  `GraphPuzzles/SixFlow`), `ShoreFlow.integerStatement` (from `SixFlow.tutte_lift_zmod`), and
  `CountB.linearFormStatement` (inclusion–exclusion over the pairs of cut edges with opposite
  values, for cuts with at most five edges).
* A cap is built in two steps: new vertices of degree two are added, and the induction
  hypothesis is extended to graphs with vertices of degree two (`Suppress.suppressStatement`).
  The paper joins two cut edges by one new edge.
* The admissible orientations of Section 7 are obtained from Hoffman's theorem
  (`Val` lane); the paper orients the components of `H` directly.
* "At most one isolated vertex" (`Iso.isoStatement`) counts the edges of `H` that lie in no
  even subset of `H`; the paper counts the leaves of a tree. Both rest on the switching lemma.
* The tree cap and the path cap are used only for a shore without odd components of the factor
  (`r = 0`); the paper states the lemmas for `r ≤ 3`. The proof needs the case `r = 0` only.
* Girth at least six is derived, as in the paper, from the existence of four terminals
  (`Small.smallStatement`, `Shore.girthStatement`).
