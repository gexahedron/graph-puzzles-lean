module

public import GraphPuzzles.Planarity.TwoSum
public import GraphPuzzles.Planarity.Kuratowski
public import GraphPuzzles.Planarity.Cubic3

@[expose] public section

/-!
# Planarity results for Graph Puzzles V.4

Graphs are `GraphPuzzles.LoopMultigraph`s (finite, loops and multiple edges allowed).  A
multigraph is **planar** (`GraphPuzzles.Planarity.IsPlanar`) if it has a rotation system — a
cyclic order of the half-edges at every vertex — whose faces (the cycles of `rotation ∘ end
reversal`, plus one face for each isolated vertex) satisfy Euler's formula
`|V| − |E| + F = 2·c`, with `c` the number of components.  Every rotation system satisfies
`|V| − |E| + F ≤ 2·c` (genus `≥ 0`); planar means genus `0` on every component (Mohar–Thomassen,
*Graphs on Surfaces*, §3.2 and Theorem 3.2.4, combinatorial form of the plane).

The labels P1–P8 follow the table in the planarity README.

Minors (`GraphPuzzles.Planarity.MinorModel K G`): disjoint connected branch sets of `G`, one for
each vertex of `K`, and an injective choice of an edge of `G` between the branch sets for each
edge of `K` (Diestel, §1.7).  Kuratowski's theorem is proved in Wagner's form for 3-connected
graphs (Diestel, Lemma 4.4.3), the form needed for the 3-edge-connected cubic graphs of gp5_4.
-/

namespace GraphPuzzles.Planarity.Claims

open GraphPuzzles GraphPuzzles.LoopMultigraph GraphPuzzles.Planarity

universe u₁ u₂ u₃ u₄

set_option linter.unusedSectionVars false

section General

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Euler's inequality** for rotation systems: `|V| − |E| + F ≤ 2·c`. -/
theorem euler_inequality (G : LoopMultigraph V E) (ρ : RotationSystem G) :
    (Fintype.card V : ℤ) - Fintype.card E + ρ.numFaces ≤ 2 * numComponents G :=
  ρ.euler_le

/-- Planarity as a combinatorial map of genus `0`: `#V + #F = #E + 2·#C` on the half-edges. -/
theorem isPlanar_iff_map (G : LoopMultigraph V E) :
    IsPlanar G ↔ ∃ ρ : RotationSystem G, IsPlanarMap ρ.rot (endFlip E) :=
  Planarity.isPlanar_iff_map

/-- **P1, P8.** Subgraphs of planar multigraphs are planar. -/
theorem isPlanar_of_subgraph {V₁ : Type u₃} {E₁ : Type u₄} [Fintype V₁] [Fintype E₁]
    {H : LoopMultigraph V₁ E₁} {G : LoopMultigraph V E} (hG : IsPlanar G)
    (f : SubgraphEmbedding H G) : IsPlanar H :=
  hG.of_embedding f

/-- Planarity is invariant under isomorphism (relabelling vertices, edges and ends). -/
theorem isPlanar_congr {V₁ : Type u₃} {E₁ : Type u₄} [Fintype V₁] [Fintype E₁] [DecidableEq V₁]
    [DecidableEq E₁] {H : LoopMultigraph V₁ E₁} {G : LoopMultigraph V E} (f : EndpointIso H G) :
    IsPlanar H ↔ IsPlanar G :=
  Planarity.isPlanar_congr f

/-- Deleting an edge keeps planarity. -/
theorem isPlanar_deleteEdge {G : LoopMultigraph V E} (hG : IsPlanar G) (e : E) :
    IsPlanar (Planarity.deleteEdge G e) :=
  hG.deleteEdge e

/-- **P1, P4.** If `W` is a union of components, `G` is planar iff its parts on `W` and on the
complement of `W` are planar.  In particular a component of a planar multigraph is planar, and a
multigraph is planar as soon as all its components are. -/
theorem isPlanar_iff_union_of_components (G : LoopMultigraph V E) (W : V → Prop)
    [DecidablePred W] (hW : IsClosedSet G W) :
    IsPlanar G ↔ IsPlanar (induce G W hW) ∧ IsPlanar (induce G (fun v ↦ ¬ W v) hW.compl) :=
  isPlanar_iff_induce G W hW

/-- Multigraphs without edges are planar. -/
theorem isPlanar_of_edgeless [IsEmpty E] (G : LoopMultigraph V E) : IsPlanar G :=
  isPlanar_of_isEmpty G

/-- Planarity does not see isolated vertices. -/
theorem isPlanar_iff_of_vertex_injective {V' : Type u₃} [Fintype V'] [DecidableEq V']
    (G : LoopMultigraph V E) (G' : LoopMultigraph V' E) (f : V → V') (hf : Function.Injective f)
    (hG : ∀ e i, G'.endAt e i = f (G.endAt e i)) : IsPlanar G ↔ IsPlanar G' :=
  Planarity.isPlanar_iff_of_vertex_injective G G' f hf hG

/-- **P3, P7.** Contracting a non-loop edge keeps planarity (in particular suppressing a vertex
of degree two, which is the contraction of one of its edges). -/
theorem isPlanar_contract {G : LoopMultigraph V E} (hG : IsPlanar G) (e : E) (i : Fin 2)
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) : IsPlanar (Planarity.contract G e i he) :=
  hG.contract e i he

/-- Drawing a new edge through a face keeps planarity. -/
theorem isPlanar_addEdge_of_face {G : LoopMultigraph V E} (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (c₁ c₂ : HalfEdge E)
    (hc : (ρ.rot * endFlip E).SameCycle (endFlip E c₁) (endFlip E c₂)) :
    IsPlanar (addEdge G (G.vertex c₁) (G.vertex c₂)) :=
  ρ.isPlanar_addEdge hρ c₁ c₂ hc

/-- Adding an edge parallel to an existing one keeps planarity. -/
theorem isPlanar_addEdge_parallel {G : LoopMultigraph V E} (hG : IsPlanar G) (e : E) :
    IsPlanar (addEdge G (G.endAt e 0) (G.endAt e 1)) :=
  hG.addEdge_parallel e

/-- Adding a loop keeps planarity. -/
theorem isPlanar_addEdge_loop {G : LoopMultigraph V E} (hG : IsPlanar G) (v : V) :
    IsPlanar (addEdge G v v) :=
  hG.addEdge_loop v

/-- Adding an edge to an isolated vertex keeps planarity. -/
theorem isPlanar_addEdge_isolated {G : LoopMultigraph V E} (hG : IsPlanar G) (u : V) {w : V}
    (hw : IsIsolated G w) : IsPlanar (addEdge G u w) :=
  hG.addEdge_isolated u hw

/-- **P3.** `Θ₃`, two vertices joined by three parallel edges, is planar. -/
theorem isPlanar_Theta3 : IsPlanar Theta3 := Planarity.isPlanar_Theta3

/-- The two sides of an edge that is not a bridge lie on different faces of a planar map. -/
theorem faces_of_notBridge {G : LoopMultigraph V E} (ρ : RotationSystem G)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) {e : E} (he : NotBridge G e) :
    ¬ (ρ.rot * endFlip E).SameCycle (e, 0) (e, 1) :=
  ρ.not_sameCycle_of_notBridge hρ he

/-- **Edge bound** (Diestel, Corollary 4.2.10): a planar simple multigraph with an edge and no
vertex of degree one has `|E| + 6 ≤ 3|V|`. -/
theorem card_edges_add_six_le {G : LoopMultigraph V E} (hG : IsPlanar G) (hs : IsSimple G)
    (hdeg : ∀ h : HalfEdge E, ∃ h', h' ≠ h ∧ G.vertex h' = G.vertex h) [Nonempty E] :
    Fintype.card E + 6 ≤ 3 * Fintype.card V :=
  hG.card_edges_add_six_le hs hdeg

/-- **Edge bound, bipartite case** (Diestel, Corollary 4.2.10): `|E| + 4 ≤ 2|V|`. -/
theorem card_edges_add_four_le {G : LoopMultigraph V E} (hG : IsPlanar G) (hs : IsSimple G)
    (hdeg : ∀ h : HalfEdge E, ∃ h', h' ≠ h ∧ G.vertex h' = G.vertex h) (c : V → Bool)
    (hc : ∀ e, c (G.endAt e 0) ≠ c (G.endAt e 1)) [Nonempty E] :
    Fintype.card E + 4 ≤ 2 * Fintype.card V :=
  hG.card_edges_add_four_le hs hdeg c hc

end General

/-- **P7.** `K₃,₃` is not planar (Diestel, Corollary 4.2.11). -/
theorem not_isPlanar_K33 : ¬ IsPlanar K33 := Planarity.not_isPlanar_K33

/-- `K₅` is not planar (Diestel, Corollary 4.2.11). -/
theorem not_isPlanar_K5 : ¬ IsPlanar K5 := Planarity.not_isPlanar_K5

/-- **P5.** Gluing along a two-edge cut: the 2-sum of two planar multigraphs is planar when the
first gluing edge is not a bridge (gp5_4, proof of Theorem `thm:golden`). -/
theorem isPlanar_twoSum {V₁ : Type u₁} {E₁ : Type u₂} {V₂ : Type u₃} {E₂ : Type u₄}
    [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂] [DecidableEq V₁] [DecidableEq E₁]
    [DecidableEq V₂] [DecidableEq E₂] {G₁ : LoopMultigraph V₁ E₁} {f₁ : E₁}
    {G₂ : LoopMultigraph V₂ E₂} {f₂ : E₂} (h₁ : IsPlanar G₁) (h₂ : IsPlanar G₂)
    (hf₁ : NotBridge G₁ f₁) : IsPlanar (twoSum G₁ f₁ G₂ f₂) :=
  Planarity.isPlanar_twoSum h₁ h₂ hf₁

section Minors

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Minor closure** (Diestel, Proposition 4.4.1): a loopless minor of a planar multigraph is
planar. -/
theorem isPlanar_of_minor {W : Type u₃} {F : Type u₄} [Fintype W] [Fintype F] [DecidableEq W]
    [DecidableEq F] {K : LoopMultigraph W F} {G : LoopMultigraph V E} (hG : IsPlanar G)
    (M : MinorModel K G) (hK : ∀ f, K.endAt f 0 ≠ K.endAt f 1) : IsPlanar K :=
  hG.of_minorModel M hK

/-- **P7.** A multigraph with a `K₃,₃` minor (e.g. containing a subdivision of `K₃,₃`) is not
planar. -/
theorem not_isPlanar_of_minor_K33 {G : LoopMultigraph V E} (M : MinorModel K33 G) :
    ¬ IsPlanar G :=
  Planarity.not_isPlanar_of_minor_K33 M

/-- A multigraph with a `K₅` minor is not planar. -/
theorem not_isPlanar_of_minor_K5 {G : LoopMultigraph V E} (M : MinorModel K5 G) :
    ¬ IsPlanar G :=
  Planarity.not_isPlanar_of_minor_K5 M

/-- **Contractible edges** (Diestel, Lemma 3.2.1): a 3-connected multigraph with more than four
vertices has an edge whose contraction is 3-connected. -/
theorem exists_contractible_edge {G : LoopMultigraph V E} (hG : IsThreeConnected G)
    (h4 : 4 < Fintype.card V) :
    ∃ e, ∃ he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0), IsThreeConnected (Planarity.contract G e 0 he) :=
  exists_contractible hG h4

/-- `K₄` is planar. -/
theorem isPlanar_K4 : IsPlanar K4 := Planarity.isPlanar_K4

/-- **P6. Kuratowski's theorem** (hard direction, Wagner's form, for 3-connected multigraphs;
Diestel, Lemma 4.4.3, Thomassen's proof): a loopless 3-connected multigraph with no `K₃,₃` minor
and no `K₅` minor is planar. -/
theorem kuratowski {V E : Type u₁} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : IsThreeConnected G)
    (hK33 : IsEmpty (MinorModel K33 G)) (hK5 : IsEmpty (MinorModel K5 G)) : IsPlanar G :=
  isPlanar_of_threeConnected_of_no_minor G hloop h3 hK33 hK5

/-- **P6**, contrapositive form: a non-planar loopless 3-connected multigraph has a `K₃,₃` minor
or a `K₅` minor. -/
theorem exists_minor_of_not_isPlanar {V E : Type u₁} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (h3 : IsThreeConnected G) (hG : ¬ IsPlanar G) :
    Nonempty (MinorModel K33 G) ∨ Nonempty (MinorModel K5 G) := by
  by_contra h
  rw [not_or, not_nonempty_iff, not_nonempty_iff] at h
  exact hG (kuratowski G hloop h3 h.1 h.2)

end Minors

section Cubic

/-- **P3, P7.** Suppressing a vertex of degree two reflects planarity: if `w = endAt e (rev i)`
has degree two and the other end of the non-loop edge `e` has degree at least two, then `G` is
planar when `G / e` (`G` with `w` suppressed) is. -/
theorem isPlanar_of_isPlanar_suppress {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : LoopMultigraph V E} {e : E} {i : Fin 2}
    (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) (hw : G.degree (G.endAt e (Fin.rev i)) = 2)
    (hq : 2 ≤ G.degree (G.endAt e i)) (hH : IsPlanar (Planarity.contract G e i he)) :
    IsPlanar G :=
  isPlanar_of_isPlanar_contract_of_degree_two he hw hq hH

/-- **P6.** A simple 3-edge-connected cubic multigraph is 3-connected. -/
theorem isThreeConnected_of_cubic {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V] {G : LoopMultigraph V E}
    (hcub : ∀ v, G.degree v = 3) (hs : IsSimple G) (h3 : IsThreeEdgeConnected G) :
    IsThreeConnected G :=
  Planarity.isThreeConnected_of_cubic hcub hs h3

/-- **P6, the edge choice of gp5_4.** A non-planar loopless 3-connected cubic multigraph is
isomorphic to `K₃,₃` or has an edge `g` such that `G − g` is non-planar. -/
theorem exists_not_isPlanar_deleteEdge {V E : Type u₁} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : IsThreeConnected G) (hG : ¬ IsPlanar G) :
    (∃ g, ¬ IsPlanar (Planarity.deleteEdge G g)) ∨ Nonempty (EndpointIso K33 G) :=
  Planarity.exists_not_isPlanar_deleteEdge hcub hloop h3 hG

/-- **P6, as used in gp5_4.** A non-planar simple 3-edge-connected cubic multigraph is
isomorphic to `K₃,₃` or has an edge `g` with `G − g` non-planar. -/
theorem cubic_edge_choice {V E : Type u₁} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty V] {G : LoopMultigraph V E} (hcub : ∀ v, G.degree v = 3)
    (hs : IsSimple G) (h3 : IsThreeEdgeConnected G) (hG : ¬ IsPlanar G) :
    (∃ g, ¬ IsPlanar (Planarity.deleteEdge G g)) ∨ Nonempty (EndpointIso K33 G) :=
  Planarity.exists_not_isPlanar_deleteEdge hcub hs.1
    (Planarity.isThreeConnected_of_cubic hcub hs h3) hG

end Cubic

end GraphPuzzles.Planarity.Claims
