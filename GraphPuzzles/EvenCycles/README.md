# `GraphPuzzles.EvenCycles` — GP III.4, strongly even-cycle decomposable cubic line graphs

Formalization of *Strong even-cycle decompositions of cubic line graphs*
([GP III.4](https://hexagonmath.org/2612.02524v1)). Every statement listed below is proved without
`sorry`. `Audit.lean` guards that each claim in `Claims.lean` depends only on `propext`,
`Classical.choice` and `Quot.sound`. The cycle double cover theorem used by Lemma 4.1 is the
project's `GraphPuzzles.LoopMultigraph.exists_ordinaryCycleDoubleCover`. Thomassen–Toft
(in the form of Lyngsie–Merker, Lemma 4.1) is proved in `BridgePath2.lean`
(`Frame.thomassen_toft`). There are no kernel computations beyond small `decide`s on `Fin 3`
and `Fin 2` and the degrees and edge count of `K₅` (`K5.lean`).

The Palomar challenge covers Theorem 1.1, Corollary 1.2 and Theorem 2.2 with no marks.
The full development also proves the marked and algorithmic results. `AlgoFinalAudit.lean`
checks the axioms of Theorem 1.3 and Lemma 7.1. `AlgoAudit.lean` checks Lemma 7.2.

## Paper ↔ Lean

| Paper | Lean (`Claims.lean`) | Proof |
| --- | --- | --- |
| §1: an even-cycle decomposition forces even degrees and an even number of edges | `Claims.even_cycle_decomposition_necessary` | `K5.lean` |
| §1: the converse fails for `K₅` | `Claims.k5_converse_fails` | `K5.lean` |
| §1: MM13 Question 1 needs `G` connected | `Claims.question_1_connected_necessary` | `Necessity.lean`, `connected_necessary` |
| Theorem 1.1 (`thm:main`) | `Claims.theorem_1_1` | `Main.lean`, `thm_main` |
| §1: bridgelessness is necessary in Theorem 1.1 | `Claims.theorem_1_1_bridgeless_necessary` | `Necessity.lean`, `bridge_necessary` |
| Corollary 1.2 (`cor:markstrom`) | `Claims.corollary_1_2` | `Main.lean`, `cor_markstrom` |
| §1: Corollary 1.2 applied to each component | `Claims.corollary_1_2_components` | `Components.lean` |
| §1: the `3`-graphs are the bridgeless cubic graphs | `Claims.three_graphs_iff` | `Components.lean` |
| §1: the case `r = 3` of the Diko–Mazák conjecture | `Claims.diko_mazak_r3` | `Components.lean` |
| HKOV17 / LWCY21 Obs. 2.1 (§2) | `Claims.observation_2_1` | `Bridge4.lean`, `obs_2_1` |
| Theorem 2.2, `M = ∅` (MM13 Question 1) | `Claims.theorem_2_2_line_graph` | `Main.lean` |
| `|E(L(G))| = 3|V| = 2|E|` | `Claims.card_edges_lineGraph` | `Main.lean`, `card_lEdge` |
| Definition 2.1 | `Frame`, `Pres`, `Pres.GWF`, `Pres.HG` (`Pres.WF`, `Pres.HH` for `k_e ∈ {1, 2}`) | `Frame.lean`, `General.lean` |
| Lemma 2.1 (i), (ii) (`lem:mark-traversal`) | `Claims.lemma_2_1_i`, `Claims.lemma_2_1_ii` | `MarkTraversal.lean` |
| Lemma 2.1, the forms used in the induction | `Claims.lemma_2_1_i_twoTrack`, `Claims.lemma_2_1_ii_restore` | `Chains.lean` |
| Theorem 2.2 (`thm:decorated`), any `k_e ≥ 1` | `Claims.theorem_2_2_general` | `General.lean` |
| Theorem 2.2, `k_e ∈ {1, 2}` (the induction) | `Claims.theorem_2_2` | `Thm22.lean` |
| Lemma 2.3 (`lem:digon-cycle`) | `Claims.lemma_2_3` | `Chains.lean`, `hasECD_cyclic_chain` |
| Lemma 2.4 (`lem:subcubic`), any `k_e ≥ 1` | `Claims.lemma_2_4` | `GeneralSub.lean` from `SubStep`, `SubCaseA/B`, `Subcubic.lean` |
| Lemma 2.4, `k_e ∈ {1, 2}` | `Claims.lemma_2_4_k12` | `Subcubic.lean` |
| Theorem 2.2 with Lemma 2.4 (degrees `2`, `3`), any `k_e ≥ 1` / `k_e ∈ {1, 2}` | `Claims.theorem_2_2_subcubic` / `Claims.theorem_2_2_subcubic_k12` | `GeneralSub.lean` / `Thm22.lean` |
| Lemma 3.1 (`lem:3ec`) | `Claims.lemma_3_1` | `TwoCut1–5.lean` |
| Lemma 4.1 (`lem:all-marked`), any `k_e ≥ 1` | `Claims.lemma_4_1` | `GeneralSub.lean` from `AllMarked1–5.lean` |
| Lemma 4.1, `k_e ∈ {1, 2}` | `Claims.lemma_4_1_k12` | `AllMarked1–5.lean` |
| Lemma 4.2 (`lem:simple-odd`) | `Claims.lemma_4_2` | `Identify`, `Split`, `SplitId`, `SimpleOdd.lean` |
| Lemma 5.1 (`lem:bridge-path`) | `Claims.lemma_5_1` | `BridgePath1–5.lean` |
| §6 (`sec:cap`), proof of Thm 2.2 | `Claims.section_6` | `Cap1–11.lean` |
| Induction hypotheses `Thm22Below`, `Thm22BelowG` hold for every `n` | `Claims.thm22_below`, `Claims.thm22_below_general` | `Thm22.lean`, `GeneralSub.lean` |
| Lemma 7.1 (`lem:algo-cycle`) | `AlgoCycleClaims.lemma_7_1` (cost `≤ 866 (n+m+1)⁶`) | `AlgoCycle1–12`, `AlgoCycleT1–5` |
| Lemma 7.2 (`lem:algo-cdc`) | `AlgoClaims.lemma_7_2` (cost `≤ 19000 (n+2m+8)¹³`) | `AlgoCDC1–9`, `AlgoKaiser*`, `AlgoF2`, `AlgoGraph` |
| Theorem 1.3 (`thm:algo`) (a), (b) | `AlgoFinal.theorem_1_3_signing`, `AlgoFinal.theorem_1_3_subdivision` | `AlgoRec1–9`, `AlgoStep{Supp,Cut,All,Red,Cap}*`, `AlgoAssemble*`, `AlgoFinal` |

Claims of §1 that are cited from the literature (Seymour, Zhang, Markström's Lemma 3.3, the
results of MM13, LWCY21, LWWY24, BGHM13, DM26) are not formalized.

The model of the statements (`LineGraph.lean`): `lineGraph G : LoopMultigraph E (LEdge G)`,
an edge being an unordered pair of distinct half-edges of `G` at a common vertex;
`subdivide H ℓ` (edge `x` replaced by a path of length `ℓ x`); `HasSignedECD H σ` and
`HasEvenCycleDecomposition H` are partitions into `LoopMultigraph.OrdinaryCircuit`s
(connected `2`-regular edge sets = the paper's cycles) of parity `0`, resp. of even length;
`StronglyEvenCycleDecomposable H` quantifies over all `ℓ ≥ 1` with `∑ ℓ` even.

The internal lemmas (2.1–5.1, §6) are stated, as in the paper's induction, over the frame
model of Definition 2.1. `Thm22Below V N n` is the statement of Theorem 2.2 for cubic graphs
with fewer than `n` vertices and marks of `k_e ∈ {1, 2}`; it is the induction hypothesis of
the paper (`Claims.lemma_2_4_k12` is stated with it, Lemmas 3.1 and 4.2 are about a minimum
counterexample), and `Claims.thm22_below` proves it for every `n`. `Thm22BelowG V N n` is the same statement for marks of any length, the hypothesis of
Lemma 2.4 as stated in the paper (`Claims.lemma_2_4`).

Lemma 2.1 is stated over any frame and marks of any length. "Two distinct cycles
`C₁, C₂ ∈ 𝒞`" is a rearrangement `cs ~ C₁ :: C₂ :: rest` of the list of cycles; a path is a
list of steps with distinct vertices (`IsPath`), with edges `pathEdges` and parity
`pathParity`; "the intersection of `Cᵢ` with `D` is `Qᵢ`" is `Cᵢ = Qᵢ + Rᵢ` with
`H = D + (R₁ + R₂ + rest)`.

## Route

The proof follows the paper. Bridges between the labelled multigraphs of the statements and the
multiset-of-signed-edges model of the induction: `Bridge1.lean` (an even-cycle decomposition of
the signed multiset gives one of the labelled graph), `Bridge2.lean` (subdividing a
decomposition, `HasECD.subdivide` once per new vertex: the argument of §2), `Bridge3.lean`
(a loopless cubic `LoopMultigraph` as a frame with `M = ∅`, `L(G)` as its signed marked line
graph, connectivity and bridgelessness transferred), `Bridge4.lean` (the converse bridge through
Euler tours of circuits, suppression of degree-2 vertices, Observation 2.1).

## Deviations

* **Marks.** The induction (`Pres.HH`) uses marks of `k_e ∈ {1, 2}` odd digons
  (`P.kp e = k_e mod 2`; one odd digon of signs `ε d, ε (mate d)`, or two digons `0, 1` through
  a middle vertex `μ d`), the marks it creates. Definition 2.1 with arbitrary `k_e ≥ 1`
  (`Pres.HG F P ch`, `Pres.GWF`) is reduced to it by Lemma 2.1, one mark at a time:
  `General.lean` for cubic frames (`thm22_general`), `GeneralSub.lean` for frames with
  vertices of degree `2` (`Pres.hasECD_HG_of_canon`, giving Lemmas 2.4 and 4.1 for marks of
  any length); `gwf_of_wf` and `HG_edgeChain` show that the `k_e ∈ {1, 2}` presentations are
  instances of the general definition. Theorem 1.1, Corollary 1.2 and Observation 2.1 do not
  involve marks.
* **Eulerian** (§1) is read as "every vertex has even degree", which for a connected graph is
  equivalent by Euler's theorem; the project has no general Euler-tour existence theorem.
* **Diko–Mazák, `r = 3`** is proved for loopless `3`-graphs (parallel edges allowed), which
  include the simple ones. The two prose claims on necessity (bridgeless, connected) are
  proved by one lemma (`not_hasSignedECD_of_sides`): for a two-colouring of `V(G)` with at
  most one bichromatic edge, every cycle of `L(G)` lies on one side.
* **Signed graphs** inside the induction are multisets of signed edges (parallel edges of equal
  sign are not distinguished); the bridge to labelled edges is `hasECD_iff_hasSignedECD`.
* **Subdivisions** are parametrized by the path lengths `ℓ`; every subdivision of `H` is
  isomorphic to one of them.
* **Empty graph**: `G` with no vertices is allowed (the statements hold trivially).
* **Lemma 2.4** suppresses the degree-2 vertices one at a time; each step is the paper's
  treatment of a path with one internal vertex (odd chain → canonical mark via Lemma 2.1;
  even chain → identification with a sign shift, LWCY21 Operation II), and the private vertex
  of `v` is suppressed in the same step.
* **Lemma 3.1**: the cyclic structure `B_1, …, B_m` of the `2`-edge cuts through `e_0` is
  obtained from a cyclic decomposition with the maximum number of parts instead of from `E_0`
  and the tree of components of `K − e_0`; the structure used afterwards is the paper's.
* **Lemma 4.1** assumes `K` connected and bridgeless (the paper: `3`-edge-connected; the proof
  uses only these). The parity correction along the spanning tree is done with the project's
  T-join lemma `LoopMultigraph.exists_boundary_eq`, which constructs the same correction.
* **Lemma 4.2** is assembled in `Thm22.lean` / `Claims.lemma_4_2` from its three parts
  (`reduce_unmarked`, `no_marks`, `no_parallel`), with the two-vertex theta graph handled by
  Lemma 2.3 (`theta_hasECD`).
* **Lemma 5.1**: cycles are vertex sets of minimum degree `2`; in Thomassen–Toft the two
  exchange steps find the cycle avoiding `w` by edge counting instead of drawing it from the
  chord or a path through `R'` (same choice of `C₀`, same exchange of `w` into `R`). In the last
  step the leaf `ℓ*` itself is deleted (`B' = G − V(ℓ*)`) instead of its pendant path; that
  `B'` is connected and bridgeless is shown with cuts and `3`-edge-connectivity. The
  bridge-block tree is not built: "Θ is a path" is "no three pairwise disjoint sides of
  bridges", and §6 uses the consequence `lemma_5_1_attach` (two attachment edges whose ends in
  `O` are separated by every bridge of `O`). The arcs of `C` are obtained as a smallest set `P`
  with `P + u + v` connected.
* **§6**: Case 1 with `|A| = 3` (`G = K_4`) is handled by the Case 3 construction (the theta
  graph on `u` and `w`, Lemma 2.4) instead of the cyclic chain of three digons; Case 1 with
  `|A| = 2` follows the paper. The new vertex `w` of Case 3 is represented by a vertex of `C`.
  `L_2` is suppressed by repeated vertex removal and the resulting digon or triangle is
  identified by its vertex set.

## Theorem 1.3 and §7: the algorithm

**Cost model.** An algorithm is a named computable Lean program (`def`, no `noncomputable`,
no `partial`, explicit fuel, first-order data) in the step-counting writer monad `Timed` of
`AlgoCost.lean`; `.val` is the output and `.cost` the number of steps. A list costs its length
for each traversal, get or set; a bit vector costs its width for each operation; index
arithmetic costs one step. Under this discipline a program is a RAM program whose running time
is at most a constant times its cost, so a polynomial bound on `.cost` is a polynomial
running-time bound. Some short scans are charged in bulk; each such charge is documented at its
definition. The discipline is checked by reading the program text, not by the kernel.
Mathlib's Turing-machine notion `TM2ComputableInPolyTime` is not used: Mathlib has no
composition or loop rules for it.

**Statements.** `theorem_1_3_signing`: for a connected bridgeless loopless cubic multigraph
`G` of order `n` and `σ : E(L(G)) → F₂` with sum `0`, the program `signingT steps` returns a
partition of `E(L(G))` into cycles of `σ`-sum `0` in at most `(4·10¹⁶+5)(20(n+1))¹⁶` steps.
`theorem_1_3_subdivision`: for the subdivision of `L(G)` given by path lengths `ℓ ≥ 1` with
even sum, `subdivT steps` returns an even-cycle decomposition in at most
`(4·10¹⁶+6)(20(|E(H)|+1))¹⁶` steps. The programs run (`#eval`) on the theta graph and `K₄`.

**Deviations from §7.**
* The polynomial degrees are explicit and crude (6 in Lemma 7.1 instead of 3, 13 in Lemma 7.2,
  16 in Theorem 1.3), because lists are charged as linked lists and closures are recomputed.
* Lemma 7.2, step (i): three disjoint spanning trees of the doubled graph by Kaiser's exchange
  (the improving swap is found by search and verified by cdc_lean's exchange theorem) instead
  of Edmonds' matroid partition algorithm; step (ii) solves a linear system for the even sets
  instead of summing fundamental cycles (same sets).
* Lemma 4.1 step: the exchange set of digons is a T-join computed by Gaussian elimination
  over `F₂` (the T-join of the formal proof of Lemma 4.1) instead of processing a spanning tree
  of the cycle graph from its leaves.
* Lemma 3.1 step: the parts `B₁, …, B_m` are found by refining along bridges of parts; they
  have the property the proof uses.
* The recursion suppresses one vertex of degree `2` per call (measure `|V| + |V₃|`) instead of
  storing whole chains; the call tree is still polynomial.
* Lemma 7.1: the depth-first search is its first descent (with minimum degree `≥ 2` this finds
  the paper's cycle); the bridge-block tree is represented by its family of sides.
