module

public import GraphPuzzles.EvenCycles.Bridge4
public import GraphPuzzles.EvenCycles.General
public import GraphPuzzles.EvenCycles.GeneralSub
public import GraphPuzzles.EvenCycles.Components
public import GraphPuzzles.EvenCycles.K5

@[expose] public section

/-!
# Claims of GP III.4, *Strong even-cycle decompositions of cubic line graphs*

Paper numbering in the docstrings.

**Graphs.** Where the paper talks about graphs, they are `GraphPuzzles.LoopMultigraph`s: a
finite multigraph `G : LoopMultigraph V E` with labelled edges `e : E` and ends
`G.endAt e 0, G.endAt e 1`. *Cubic* is `∀ v, G.degree v = 3`, *loopless* is
`∀ e, G.endAt e 0 ≠ G.endAt e 1`, *connected* and *bridgeless* are the project's
`LoopMultigraph.IsConnected` and `LoopMultigraph.IsBridgeless`. The line graph `lineGraph G`
has vertex set `E`; its edges are the unordered pairs of distinct half-edges of `G` at a
common vertex (`LEdge G`), so two edges with `m` common ends are joined by `m` edges.
A *cycle* is a connected `2`-regular subgraph (`LoopMultigraph.OrdinaryCircuit`); an
even-cycle decomposition is a partition of the edges into cycles of even length
(`HasEvenCycleDecomposition`), or of `σ`-parity `0` for a signing `σ` (`HasSignedECD`).
`StronglyEvenCycleDecomposable H`: every subdivision `subdivide H ℓ` (edge `x` replaced by a
path of length `ℓ x ≥ 1`) with an even number `∑ ℓ x` of edges has an even-cycle
decomposition.

**Signed marked line graphs** (Definition 2.1) are presented over *frames* (`Frame V`, a graph
with vertices of degree `2` or `3` given by darts `V × Fin 3`, with marked edges) by a
presentation `P : Pres V N` (names of the vertices of `H`, signs; `Pres.WF F P` says that the
names are those of a signed marked line graph) and `Pres.HH F P` is the signed graph, a
multiset of signed edges (`SGraph N`); `HasECD` is the existence of an even-cycle
decomposition. In `Pres.HH` the marks consist of `k_e ∈ {1, 2}` odd digons (`P.kp` is the
parity); marks of any length `k_e ≥ 1` are given by chains `ch e` of odd digons
(`Pres.HG F P ch`, conditions `Pres.GWF F P ch`). The claims of §2 and §4 are stated for marks
of any length; the forms with `k_e ∈ {1, 2}` used inside the induction are kept with the
suffix `_k12`.

**Paths and cycles of `H`.** A cycle of an even-cycle decomposition is an `SCycle` (a cyclic
list of steps with distinct vertices); "two distinct cycles `C₁, C₂ ∈ 𝒞`" is rendered as a
rearrangement `cs ~ C₁ :: C₂ :: rest` of the list `cs` of cycles. A path is a list `Q` of
steps (vertex, sign of the next edge) with distinct vertices (`IsPath Q A B`), its edges are
`pathEdges Q B` and its parity is `pathParity Q`.
-/

namespace GraphPuzzles.EvenCycles.Claims

open GraphPuzzles LoopMultigraph EvenCycles

open scoped BigOperators

section Graphs

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.1** (`thm:main`). For every finite connected bridgeless loopless cubic
multigraph `G`, the line graph `L(G)` is strongly even-cycle decomposable. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    StronglyEvenCycleDecomposable (lineGraph G) :=
  thm_main G hcub hloop hcon hbr

/-- **Corollary 1.2** (`cor:markstrom`, Markström's conjecture). For every finite connected
bridgeless loopless cubic multigraph `G`, the line graph `L(G)` admits an even-cycle
decomposition. -/
theorem corollary_1_2 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless) :
    HasEvenCycleDecomposition (lineGraph G) :=
  cor_markstrom G hcub hloop hcon hbr

/-- **Theorem 2.2 with `M = ∅`** (the question of Máčajová and Mazák, Question 1 of
LWCY21): for a finite connected bridgeless loopless cubic multigraph `G` and every signing
`σ` of `L(G)` whose values sum to `0`, the edges of `L(G)` can be partitioned into cycles on
each of which `σ` sums to `0`. -/
theorem theorem_2_2_line_graph (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) : HasSignedECD (lineGraph G) σ :=
  lineGraph_hasSignedECD G hcub hloop hcon hbr σ hσ

/-- `L(G)` has `3|V(G)| = 2|E(G)|` edges (used for Corollary 1.2). -/
theorem card_edges_lineGraph (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3) :
    Fintype.card (LEdge G) = 2 * Fintype.card E :=
  card_lEdge G hcub

/-- **Bridgelessness is necessary in Theorem 1.1** (§1, after Theorem 1.1). If a loopless
cubic multigraph `G` has a bridge, some signing `σ` of `L(G)` with `σ(L(G)) = 0` admits no
partition of `E(L(G))` into cycles of parity `0`; so `L(G)` is not strongly even-cycle
decomposable. -/
theorem theorem_1_1_bridgeless_necessary (G : LoopMultigraph V E)
    (hcub : ∀ v, G.degree v = 3) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hbr : ¬ G.IsBridgeless) :
    (∃ σ : LEdge G → F₂, ∑ q, σ q = 0 ∧ ¬ HasSignedECD (lineGraph G) σ) ∧
      ¬ StronglyEvenCycleDecomposable (lineGraph G) :=
  bridge_necessary G hcub hloop hbr

/-- **Question 1 of Máčajová–Mazák needs connectedness** (§1). If a cubic multigraph `G` is
not connected, the signing that takes the value `1` on one edge of the line graph of each of
two components has `σ(L(G)) = 0` and admits no partition of `E(L(G))` into cycles of parity
`0`; for loopless `G`, `L(G)` is not strongly even-cycle decomposable. -/
theorem question_1_connected_necessary (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hcon : ¬ G.IsConnected) :
    (∃ σ : LEdge G → F₂, ∑ q, σ q = 0 ∧ ¬ HasSignedECD (lineGraph G) σ) ∧
      ((∀ e, G.endAt e 0 ≠ G.endAt e 1) → ¬ StronglyEvenCycleDecomposable (lineGraph G)) :=
  connected_necessary G hcub hcon

/-- **Corollary 1.2 applied to each component** (§1): for every finite bridgeless loopless cubic
multigraph `G`, connected or not, `L(G)` has an even-cycle decomposition. -/
theorem corollary_1_2_components (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hbr : G.IsBridgeless) :
    HasEvenCycleDecomposition (lineGraph G) :=
  cor_markstrom_components G hcub hloop hbr

/-- **The `3`-graphs are the bridgeless cubic graphs** (§1). An `r`-graph is an `r`-regular
graph in which every set of vertices of odd size is joined to its complement by at least `r`
edges (`IsRGraph G r`, the joining edges are `cutEdges G X`). -/
theorem three_graphs_iff (G : LoopMultigraph V E) :
    IsRGraph G 3 ↔ (∀ v, G.degree v = 3) ∧ G.IsBridgeless :=
  isRGraph_three_iff G

/-- **The case `r = 3` of the Diko–Mazák conjecture** (§1): the line graph of every finite
simple `3`-graph has an even-cycle decomposition; proved for loopless `3`-graphs, parallel
edges allowed. -/
theorem diko_mazak_r3 (G : LoopMultigraph V E) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (h : IsRGraph G 3) : HasEvenCycleDecomposition (lineGraph G) :=
  diko_mazak_three G hloop h

end Graphs

section Observation

variable {W X : Type*} [Fintype W] [Fintype X] [DecidableEq W] [DecidableEq X]

/-- **The equivalence of §2** (Huynh–King–Oum–Verdian-Rizi; Liu–Wang–Cui–Yang,
Observation 2.1): a loopless multigraph `H` is strongly even-cycle decomposable if and only if
`(H, σ)` has an even-cycle decomposition for every signing `σ` with `σ(H) = 0`. -/
theorem observation_2_1 (H : LoopMultigraph W X) (hloop : ∀ x, H.endAt x 0 ≠ H.endAt x 1) :
    StronglyEvenCycleDecomposable H ↔ ∀ σ : X → F₂, ∑ x, σ x = 0 → HasSignedECD H σ :=
  obs_2_1 H hloop

/-- **Necessary conditions** (§1): a graph with an even-cycle decomposition has every degree
even (a connected one is Eulerian) and an even number of edges. -/
theorem even_cycle_decomposition_necessary (H : LoopMultigraph W X)
    (h : HasEvenCycleDecomposition H) :
    (∀ v, Even (H.degree v)) ∧ Even (Fintype.card X) :=
  ⟨even_degree_of_hasEvenCycleDecomposition H h, even_card_of_hasEvenCycleDecomposition H h⟩

end Observation

/-- **The converse fails for `K₅`** (§1): `K₅` is connected, every degree is `4` and it has
`10` edges, but it has no even-cycle decomposition. -/
theorem k5_converse_fails :
    K5.IsConnected ∧ (∀ v, K5.degree v = 4) ∧ Fintype.card K5Edge = 10 ∧
      ¬ HasEvenCycleDecomposition K5 :=
  ⟨k5_connected, k5_degree, k5_card_edges, k5_not_hasEvenCycleDecomposition⟩

section Model

variable {α : Type*} [DecidableEq α]

/-- Auxiliary form of **Lemma 2.1(i)** used in the induction. A chain of digons from `A`
containing an odd digon, in a signed graph with an even-cycle decomposition, may be replaced
by two parallel edges `A B` of signs `t, t'` with `t + t'` the parity of the chain, lying on
two distinct cycles of an even-cycle decomposition (`TwoTrack`). -/
theorem lemma_2_1_i_twoTrack (L : List (F₂ × F₂ × α)) {A : α} {R : SGraph α}
    (h : HasECD (chainFrom A L + R)) (hodd : HasOddDigon L) (hnd : (A :: chainTail L).Nodup)
    (hint : ∀ v ∈ (chainTail L).dropLast, ¬ VMem v R) :
    ∃ t t', t + t' = chainParity L ∧ TwoTrack R A (chainEnd A L) t t' :=
  TwoTrack.of_chain L h hodd hnd hint

/-- Auxiliary form of **Lemma 2.1(ii)** used in the induction: by (i) and (ii), a chain may be
replaced by any chain of digons with the same ends and parity. -/
theorem lemma_2_1_ii_restore {R : SGraph α} {A : α} {L L' : List (F₂ × F₂ × α)}
    (h : HasECD (chainFrom A L + R)) (hodd : HasOddDigon L) (hnd : (A :: chainTail L).Nodup)
    (hint : ∀ v ∈ (chainTail L).dropLast, ¬ VMem v R)
    (hodd' : HasOddDigon L') (hnd' : (A :: chainTail L').Nodup)
    (hint' : ∀ v ∈ (chainTail L').dropLast, ¬ VMem v R)
    (hend : chainEnd A L' = chainEnd A L) (hpar : chainParity L' = chainParity L) :
    HasECD (chainFrom A L' + R) :=
  HasECD.chain_restore h hodd hnd hint hodd' hnd' hint' hend hpar

/-- **Lemma 2.3** (`lem:digon-cycle`). A cyclic chain of `r ≥ 2` digons of parity `0` admits an
even-cycle decomposition (the cyclic chain is a chain from `A` back to `A`). -/
theorem lemma_2_3 {A : α} {L : List (F₂ × F₂ × α)} (h2 : 2 ≤ L.length)
    (hend : chainEnd A L = A) (hnd : (chainTail L).Nodup) (hpar : chainParity L = 0) :
    HasECD (chainFrom A L) :=
  hasECD_cyclic_chain h2 hend hnd hpar

end Model

section Frames

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

open Pres Frame

/-- **Lemma 2.1(i)** (`lem:mark-traversal`). Let `(H, σ)` be a signed marked line graph over
`(S, M)` (`HG F P ch`, any frame), and let `e = uv ∈ M` have mark `D` (the chain `ch e` of
`k_e` odd digons from `(u, e) = P.ν e` to `(v, e) = P.ν (mate e)`). In any even-cycle
decomposition `cs` of `(H, σ)`, the edges of `D` are partitioned between two distinct cycles
`C₁, C₂` of `cs`, whose intersections with `D` are edge-disjoint `(u,e)`–`(v,e)` paths
`Q₁, Q₂` with `σ(Q₁) + σ(Q₂) = k_e mod 2`: `D = Q₁ + Q₂`, `Cᵢ = Qᵢ + Rᵢ`, and the parts `Rᵢ`
lie in `H - E(D)`. -/
theorem lemma_2_1_i {F : Frame V} {P : Pres V N} {ch : F.EK → List (F₂ × F₂ × N)}
    (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true) {cs : List (SCycle N)}
    (hcs : IsECD (HG F P ch) cs) :
    ∃ (c₁ c₂ : SCycle N) (rest : List (SCycle N)), cs.Perm (c₁ :: c₂ :: rest) ∧
    ∃ (Q₁ Q₂ : List (N × F₂)) (R₁ R₂ : SGraph N),
      IsPath Q₁ (P.ν e.1) (P.ν (F.mate e.1)) ∧ IsPath Q₂ (P.ν e.1) (P.ν (F.mate e.1)) ∧
      (pathEdges Q₁ (P.ν (F.mate e.1)) : SGraph N) + pathEdges Q₂ (P.ν (F.mate e.1)) =
        chainFrom (P.ν e.1) (ch e) ∧
      c₁.edges = pathEdges Q₁ (P.ν (F.mate e.1)) + R₁ ∧
      c₂.edges = pathEdges Q₂ (P.ν (F.mate e.1)) + R₂ ∧
      HG F P ch = chainFrom (P.ν e.1) (ch e) + (R₁ + R₂ + (rest.map SCycle.edges).sum) ∧
      pathParity Q₁ + pathParity Q₂ = ((ch e).length : F₂) :=
  Pres.mark_traversal hG e hm hcs

/-- **Lemma 2.1(ii)** (`lem:mark-traversal`). For every pair `(s₁, s₂)` with
`s₁ + s₂ = k_e mod 2`, the mark `D` of `e` is partitioned into two edge-disjoint
`(u,e)`–`(v,e)` paths `Q₁, Q₂` with `σ(Q₁) = s₁` and `σ(Q₂) = s₂`. -/
theorem lemma_2_1_ii {F : Frame V} {P : Pres V N} {ch : F.EK → List (F₂ × F₂ × N)}
    (hG : GWF F P ch) (e : F.EK) (hm : F.mkd e.1 = true) (s₁ s₂ : F₂)
    (hs : s₁ + s₂ = ((ch e).length : F₂)) :
    ∃ Q₁ Q₂ : List (N × F₂),
      IsPath Q₁ (P.ν e.1) (P.ν (F.mate e.1)) ∧ IsPath Q₂ (P.ν e.1) (P.ν (F.mate e.1)) ∧
      (pathEdges Q₁ (P.ν (F.mate e.1)) : SGraph N) + pathEdges Q₂ (P.ν (F.mate e.1)) =
        chainFrom (P.ν e.1) (ch e) ∧
      pathParity Q₁ = s₁ ∧ pathParity Q₂ = s₂ :=
  Pres.mark_paths hG e hm s₁ s₂ hs

/-- **Theorem 2.2** (`thm:decorated`). Let `K` be a connected bridgeless cubic graph and
`M ⊆ E(K)`. Every signed marked line graph `(H, σ)` over `(K, M)` with `σ(H) = 0` admits an
even-cycle decomposition (marks of `k_e ∈ {1, 2}` odd digons). -/
theorem theorem_2_2 [Infinite N] (F : Frame V) (P : Pres V N) (hcub : F.Cubic)
    (hcon : F.Connected) (hbr : F.Bridgeless) (hP : WF F P) (hs : sgn (HH F P) = 0) :
    HasECD (HH F P) :=
  thm22 F P hcub hcon hbr hP hs

/-- **Theorem 2.2** (`thm:decorated`) as stated, with marks of any lengths `k_e ≥ 1`
(Definition 2.1): the mark on a marked edge `e` of `K` is the chain `ch e` of odd digons. -/
theorem theorem_2_2_general [Infinite N] (F : Frame V) (P : Pres V N)
    (ch : F.EK → List (F₂ × F₂ × N)) (hcub : F.Cubic) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hG : GWF F P ch) (hs : sgn (HG F P ch) = 0) :
    HasECD (HG F P ch) :=
  thm22_general F P ch hcub hcon hbr hG hs

/-- **Lemma 2.4** (`lem:subcubic`), as stated in the paper. Suppose that Theorem 2.2 holds for
every connected bridgeless cubic graph with fewer than `n` vertices (`Thm22BelowG V N n`,
marks of any length). Let `S` be a connected bridgeless graph in which every vertex has degree
`2` or `3` and fewer than `n` vertices have degree `3` (a frame `F` with `F.deg3.card < n`),
and let `(H, σ)` be a signed marked line graph over `(S, M)` (marks of any length) with
`σ(H) = 0`. Then `(H, σ)` admits an even-cycle decomposition. -/
theorem lemma_2_4 [Infinite N] {n : ℕ} (hIH : Thm22BelowG V N n) (F : Frame V) (P : Pres V N)
    (ch : F.EK → List (F₂ × F₂ × N)) (hcon : F.Connected) (hbr : F.Bridgeless)
    (h3 : F.deg3.card < n) (hG : GWF F P ch) (hs : sgn (HG F P ch) = 0) :
    HasECD (HG F P ch) :=
  Pres.lemma_2_4_general hIH F P ch hcon hbr h3 hG hs

/-- **Lemma 2.4** for marks of `k_e ∈ {1, 2}` odd digons, the form used in the induction. -/
theorem lemma_2_4_k12 {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V) (P : Pres V N)
    (hcon : F.Connected) (hbr : F.Bridgeless) (h3 : F.deg3.card < n) (hP : WF F P)
    (hs : sgn (HH F P) = 0) : HasECD (HH F P) :=
  Pres.lemma_2_4 hIH _ F P rfl hcon hbr h3 hP hs

/-- **Theorem 2.2 for graphs with vertices of degree `2` or `3`** (Theorem 2.2 with Lemma 2.4,
unconditional), marks of any length `k_e ≥ 1`. -/
theorem theorem_2_2_subcubic [Infinite N] (F : Frame V) (P : Pres V N)
    (ch : F.EK → List (F₂ × F₂ × N)) (hcon : F.Connected) (hbr : F.Bridgeless)
    (hG : GWF F P ch) (hs : sgn (HG F P ch) = 0) : HasECD (HG F P ch) :=
  Pres.thm22_subcubic_general F P ch hcon hbr hG hs

/-- **Theorem 2.2 for subcubic frames**, marks of `k_e ∈ {1, 2}` odd digons. -/
theorem theorem_2_2_subcubic_k12 [Infinite N] (F : Frame V) (P : Pres V N) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hP : WF F P) (hs : sgn (HH F P) = 0) : HasECD (HH F P) :=
  thm22_subcubic F P hcon hbr hP hs

/-- **Lemma 3.1** (`lem:3ec`). The cubic graph `K` in a minimum counterexample is
`3`-edge-connected. -/
theorem lemma_3_1 [Infinite N] {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V) (P : Pres V N)
    (hcub : F.Cubic) (hcon : F.Connected) (hbr : F.Bridgeless) (hn : F.vs.card = n)
    (hP : WF F P) (hs : sgn (HH F P) = 0) (hcex : ¬ HasECD (HH F P)) : F.ThreeEC := by
  by_contra h3
  exact hcex (Pres.lemma_3_1 hIH F P hcub hcon hbr hn hP hs h3)

/-- **Lemma 4.1** (`lem:all-marked`). Let `K` be a cubic graph in which every edge is marked
(connected and bridgeless; the paper assumes `3`-edge-connected), and `(H, σ)` a signed marked
line graph over `(K, E(K))` with `σ(H) = 0`, marks of any length `k_e ≥ 1`. Then `(H, σ)`
admits an even-cycle decomposition. The proof uses the cycle double cover theorem
(`GraphPuzzles.LoopMultigraph.exists_ordinaryCycleDoubleCover`). -/
theorem lemma_4_1 [Infinite N] (F : Frame V) (P : Pres V N) (ch : F.EK → List (F₂ × F₂ × N))
    (hcub : F.Cubic) (hcon : F.Connected) (hbr : F.Bridgeless)
    (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true) (hG : GWF F P ch)
    (hs : sgn (HG F P ch) = 0) : HasECD (HG F P ch) :=
  Pres.lemma_4_1_general F P ch hcub hcon hbr hM hG hs

/-- **Lemma 4.1** for marks of `k_e ∈ {1, 2}` odd digons, the form used in the induction. -/
theorem lemma_4_1_k12 (F : Frame V) (P : Pres V N) (hcub : F.Cubic) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hP : WF F P) (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true)
    (hs : sgn (HH F P) = 0) : HasECD (HH F P) :=
  Pres.lemma_4_1 F P hcub hcon hbr hP hM hs

/-- **Lemma 4.2** (`lem:simple-odd`). In a minimum counterexample `(H, σ)` over `(K, M)`, the
graph `K` is simple and `3`-edge-connected, `M = ∅`, and `z_v = 1` for every vertex `v`. -/
theorem lemma_4_2 [Infinite N] {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V) (P : Pres V N)
    (hcub : F.Cubic) (hcon : F.Connected) (hbr : F.Bridgeless) (hn : F.vs.card = n)
    (hP : WF F P) (hs : sgn (HH F P) = 0) (hcex : ¬ HasECD (HH F P)) :
    F.ThreeEC ∧ F.Simple ∧ (∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) ∧
      ∀ v ∈ F.vs, z P v = 1 := by
  classical
  have h3 := lemma_3_1 hIH F P hcub hcon hbr hn hP hs hcex
  obtain ⟨d₀, hd₀, hd₀m⟩ : ∃ d : Dart V, d.1 ∈ F.vs ∧ F.mkd d = false := by
    by_contra hall
    push Not at hall
    exact hcex (Pres.lemma_4_1 F P hcub hcon hbr hP (fun d hd ↦ by simpa using hall d hd) hs)
  have hred : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false →
      z P d.1 ≠ 0 ∧ ∀ i, F.mkd (d.1, i) = false := by
    intro d hdv hd
    by_contra h
    apply hcex
    refine reduce_unmarked hIH F P hcub h3 hn hP hs hdv hd ?_
    by_cases hz : z P d.1 = 0
    · exact Or.inl hz
    · right
      push Not at h
      obtain ⟨i, hi⟩ := h hz
      exact ⟨i, by simpa using hi⟩
  obtain ⟨hM0, hz1⟩ := no_marks F P hcon hred hd₀ hd₀m
  refine ⟨h3, fun v hv i j hij ↦ ?_, hM0, hz1⟩
  have h2 := two_le_card_of_cubic hcub hcon
  by_cases hv2 : F.vs.card = 2
  · obtain ⟨u, w, huw, hvs⟩ := Finset.card_eq_two.mp hv2
    exact absurd (theta_hasECD F P hcub hP huw hvs hM0 hs) hcex
  · exact no_parallel F hcub h3 (by omega) hv hij

/-- **Lemma 5.1** (`lem:bridge-path`). Every simple `3`-edge-connected cubic graph `G`
contains an induced cycle `C` (vertex set `Z`) such that `O = G - V(C)` is nonempty and
connected and the bridge-block tree of `O` is a path: `O` has no three pairwise disjoint
sides of bridges (`IsSide O X`: `X ⊆ O` is joined to `O \ X` by exactly one edge). -/
theorem lemma_5_1 {F : Frame V} (hcub : F.Cubic) (h3 : F.ThreeEC) (hs : F.Simple)
    (hn : 2 ≤ F.vs.card) :
    ∃ Z ⊆ F.vs, F.ICyc Z ∧ (F.vs \ Z).Nonempty ∧ F.RConn (F.vs \ Z) ∧
      ∀ X₁ X₂ X₃, F.IsSide (F.vs \ Z) X₁ → F.IsSide (F.vs \ Z) X₂ → F.IsSide (F.vs \ Z) X₃ →
        Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False :=
  Frame.lemma_5_1 hcub h3 hs hn

/-- **§6** (`sec:cap`), the proof of Theorem 2.2 for a minimum counterexample: a simple
`3`-edge-connected cubic `G` with `M = ∅` and `z ≡ 1` is not a counterexample. -/
theorem section_6 {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V) (P : Pres V N)
    (hcub : F.Cubic) (h3 : F.ThreeEC) (hs : F.Simple) (hn : F.vs.card = n)
    (h2 : 2 ≤ F.vs.card) (hP : WF F P) (hsg : sgn (HH F P) = 0)
    (hM0 : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) (hz : ∀ v ∈ F.vs, z P v = 1) :
    HasECD (HH F P) :=
  lemma_cap hIH F P hcub h3 hs hn h2 hP hsg hM0 hz

/-- The induction hypothesis of the paper holds for every `n`. -/
theorem thm22_below [Infinite N] (n : ℕ) : Thm22Below V N n := Pres.thm22_below n

/-- The hypothesis of Lemma 2.4 (Theorem 2.2 below `n`, marks of any length) holds for every
`n`. -/
theorem thm22_below_general [Infinite N] (n : ℕ) : Thm22BelowG V N n := Pres.thm22BelowG_all n

end Frames

end GraphPuzzles.EvenCycles.Claims
