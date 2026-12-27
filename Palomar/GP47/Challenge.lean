module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

/-!
# Graph Puzzles IV.7 — Removable circuits and minimal contra pairs

A display consists of two disjoint induced circuits covering all vertices. In a
loopless cubic graph each vertex also lies on one spoke joining the two rims.
A removable circuit permits the deletion of its rim edges while preserving
2-connectivity. In the prism, each spoke has two copies, and the deletion
removes the entire chosen circuit. The Petersen graph gives the unique
exception in both formulations.

The weighted result classifies minimal contra pairs on bridgeless cubic
graphs with weights one and two. Here removability asks whether deleting
the weight-one edges of a circuit preserves bridgelessness. Setting the
weight of a single edge to zero forbids it in a faithful cover, which
expresses deletion of that edge.

We compare Theorems 1.1 and 1.3 and Corollary 1.2. The rooted reduction and
the chord diagram results are intermediate steps outside this comparison.
All graphs are finite. Parallel edges have distinct labels, and two parallel
edges may form a circuit. Isomorphisms may reverse individual edges.
-/

@[expose] public section

namespace GraphPuzzles

/-- A finite multigraph with two numbered ends per edge. The ends may coincide. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The vertex of a half-edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- Half-edges incident with a vertex. A loop contributes both of its numbered ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

/-- A vertex has finitely many incident half-edges. -/
instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

universe u_5 u_6

variable {V : Type u_5} {E : Type u_6} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

/-- The degree in an edge set counts the ends at `v`, including both ends of a loop. -/
def degreeIn (F : Finset E) (v : V) : ℕ :=
  ((F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ G.endAt h.1 h.2 = v).card

/-- Two labelled edges meet if some numbered end of one has the same vertex as an end
of the other. -/
def EdgeAdjacent (e f : E) : Prop :=
  ∃ i j : Fin 2, G.endAt e i = G.endAt f j

/-- Edge-chain connectivity of a nonempty edge-supported subgraph. -/
def EdgeConnected (F : Finset E) : Prop :=
  ∃ root ∈ F, ∀ e ∈ F,
    Relation.ReflTransGen
      (fun x y : E ↦ x ∈ F ∧ y ∈ F ∧ G.EdgeAdjacent x y) root e

/-- The vertices incident with at least one edge of `F`. -/
def edgeSupport (F : Finset E) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ e ∈ F, ∃ i : Fin 2, G.endAt e i = v

/-- An ordinary circuit is a nonempty connected edge set of degree two on its support. -/
structure OrdinaryCircuit where
  edges : Finset E
  nonempty : edges.Nonempty
  connected : G.EdgeConnected edges
  twoRegular : ∀ v : V, v ∈ G.edgeSupport edges → G.degreeIn edges v = 2

end LoopMultigraph

namespace LoopMultigraph

variable {V₁ E₁ V₂ E₂ : Type*}
  [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
  [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]

/-- Graph isomorphism by relabelling vertices and edges, allowing each edge to reverse. -/
structure EndpointIso (G₁ : LoopMultigraph V₁ E₁) (G₂ : LoopMultigraph V₂ E₂) where
  vertexEquiv : V₁ ≃ V₂
  edgeEquiv : E₁ ≃ E₂
  endEquiv : ∀ _e : E₁, Fin 2 ≃ Fin 2
  map_endAt : ∀ (e : E₁) (i : Fin 2),
    vertexEquiv (G₁.endAt e i) = G₂.endAt (edgeEquiv e) (endEquiv e i)

/-- The Petersen graph with an outer pentagon, five spokes and an inner pentagram. -/
def petersen : LoopMultigraph (Fin 10) (Fin 15) :=
  ⟨![![0, 1], ![1, 2], ![2, 3], ![3, 4], ![4, 0],
     ![0, 5], ![1, 6], ![2, 7], ![3, 8], ![4, 9],
     ![5, 7], ![6, 8], ![7, 9], ![8, 5], ![9, 6]]⟩

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

-- The original modules generate separate proofs for numerals in Fin 2.
-- Limit each instance to its own declaration to preserve those proof names.
section
set_option linter.auxLemma false
theorem IsBridgeless._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsBridgeless._proof_1

/-- The ends of every edge receive the same colour under every two-colouring
constant along the other edges. Loops satisfy this condition automatically. -/
def IsBridgeless (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)

end

variable (H : LoopMultigraph V E)

section
set_option linter.auxLemma false
theorem IsConnected._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsConnected._proof_1

/-- In a connected graph every vertex two-colouring constant along edges is constant. -/
def IsConnected : Prop :=
  ∀ c : V → Bool, (∀ e, c (H.endAt e 0) = c (H.endAt e 1)) → ∀ u w, c u = c w

end

end LoopMultigraph

namespace RemovableCircuits

open LoopMultigraph

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Delete a set of edges, retaining every vertex. -/
def deleteEdges (G : LoopMultigraph V E) (X : Finset E) : LoopMultigraph V {e // e ∉ X} :=
  ⟨fun e i ↦ G.endAt e.1 i⟩

/-- A 2-connected graph has at least three vertices and remains connected after
the deletion of any single vertex. -/
def IsTwoConnected (G : LoopMultigraph V E) : Prop :=
  3 ≤ Fintype.card V ∧ G.IsConnected ∧
    ∀ (v : V) (c : V → Bool),
      (∀ e, G.endAt e 0 ≠ v → G.endAt e 1 ≠ v → c (G.endAt e 0) = c (G.endAt e 1)) →
      ∀ x y, x ≠ v → y ≠ v → c x = c y

/-- The two induced circuits of a display partition the vertices. -/
structure Display (G : LoopMultigraph V E) where
  A : G.OrdinaryCircuit
  B : G.OrdinaryCircuit
  disjoint : ∀ v, v ∈ G.edgeSupport A.edges → v ∉ G.edgeSupport B.edges
  cover : ∀ v, v ∈ G.edgeSupport A.edges ∨ v ∈ G.edgeSupport B.edges
  inducedA : ∀ e, (∀ i, G.endAt e i ∈ G.edgeSupport A.edges) → e ∈ A.edges
  inducedB : ∀ e, (∀ i, G.endAt e i ∈ G.edgeSupport B.edges) → e ∈ B.edges

namespace Display

variable {G : LoopMultigraph V E} (D : Display G)

/-- The rim edges. -/
def rim : Finset E := D.A.edges ∪ D.B.edges

/-- A circuit is removable for the display if the deletion of its rim edges leaves a
2-connected graph. -/
def Removable (C : G.OrdinaryCircuit) : Prop :=
  IsTwoConnected (deleteEdges G (C.edges ∩ D.rim))

end Display

/-- The standard Petersen rims are the outer pentagon and the inner pentagram. -/
def petersenRim : Finset (Fin 15) := {0, 1, 2, 3, 4, 10, 11, 12, 13, 14}

/-- The standard Petersen display, up to isomorphism. -/
def Display.IsPetersen {G : LoopMultigraph V E} (D : Display G) : Prop :=
  ∃ f : EndpointIso G petersen, ∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ petersenRim

/-- The prism doubles every spoke and keeps each rim edge once. -/
def prism (G : LoopMultigraph V E) (D : Display G) :
    LoopMultigraph V (E ⊕ {e // e ∉ D.rim}) :=
  ⟨fun e i ↦ match e with
    | .inl e => G.endAt e i
    | .inr e => G.endAt e.1 i⟩

/-! ### Weights -/

/-- The edges with exactly one end in `X`. -/
def cutEdges (G : LoopMultigraph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦
    (G.endAt e 0 ∈ X ∧ G.endAt e 1 ∉ X) ∨ (G.endAt e 0 ∉ X ∧ G.endAt e 1 ∈ X)

/-- A weight is Eulerian if every cut has even total weight. -/
def IsEulerianWeight (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  ∀ X : Finset V, Even (∑ e ∈ cutEdges G X, w e)

/-- An admissible weight is Eulerian, and no edge exceeds half the weight of any cut
containing it. -/
def IsAdmissibleWeight (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  IsEulerianWeight G w ∧
    ∀ (X : Finset V) (e : E), e ∈ cutEdges G X → 2 * w e ≤ ∑ f ∈ cutEdges G X, w f

/-- A faithful cover uses every edge exactly as often as its weight. Circuits may repeat. -/
def IsFaithfulCover (G : LoopMultigraph V E) (w : E → ℕ) (L : List G.OrdinaryCircuit) : Prop :=
  ∀ e, (L.filter fun C ↦ e ∈ C.edges).length = w e

/-- Some circuit can have its edges of weight one deleted leaving a bridgeless graph. -/
def HasWeightedRemovableCircuit (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  ∃ C : G.OrdinaryCircuit, (deleteEdges G (C.edges.filter fun e ↦ w e = 1)).IsBridgeless

/-- A minimal contra pair has an admissible weight, no faithful cover and no removable
circuit. Deleting any one edge of weight two permits a faithful cover. -/
structure IsMinimalContraPair (G : LoopMultigraph V E) (w : E → ℕ) : Prop where
  admissible : IsAdmissibleWeight G w
  noCover : ¬ ∃ L, IsFaithfulCover G w L
  noRemovable : ¬ HasWeightedRemovableCircuit G w
  deletable : ∀ s, w s = 2 → ∃ L, IsFaithfulCover G (Function.update w s 0) L

/-- The Petersen spokes have weight two and the rims have weight one. -/
def petersenWeight : Fin 15 → ℕ := fun e ↦ if e ∈ petersenRim then 1 else 2

/-- The standard weighted Petersen pair, up to isomorphism of weighted graphs. -/
def IsStandardPetersenPair (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  ∃ f : EndpointIso G petersen, ∀ e, w e = petersenWeight (f.edgeEquiv e)

end Defs

namespace GP47

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.1.** A display of a loopless cubic graph has a removable circuit if and only if
it is not the standard Petersen display. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : G.OrdinaryCircuit, D.Removable C) ↔ ¬ D.IsPetersen := by sorry

/-- **Corollary 1.2, the prism conjecture.** The prism of a display of a loopless cubic graph has
a circuit of length at least three whose deletion leaves a 2-connected graph if and only if the
display is not the standard Petersen display. -/
theorem corollary_1_2_prism (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : (prism G D).OrdinaryCircuit,
        3 ≤ C.edges.card ∧ IsTwoConnected (deleteEdges (prism G D) C.edges)) ↔ ¬ D.IsPetersen := by sorry

/-- **Corollary 1.2, displays.** A display of a loopless cubic graph has a removable circuit if
and only if the graph is not the Petersen graph. -/
theorem corollary_1_2_displays (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : G.OrdinaryCircuit, D.Removable C) ↔ ¬ Nonempty (EndpointIso G petersen) := by sorry

/-- **Theorem 1.3, the conjecture of Fleischner and Jackson.** A minimal contra pair on a
bridgeless cubic graph with weights one and two is the standard weighted Petersen pair. -/
theorem theorem_1_3 (G : LoopMultigraph V E) (w : E → ℕ) (h3 : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) :
    IsStandardPetersenPair G w := by sorry

/-- **Theorem 1.3** with the hypotheses listed separately. For weights one and two on a
bridgeless graph, the Eulerian condition implies admissibility. -/
theorem theorem_1_3_eulerian (G : LoopMultigraph V E) (w : E → ℕ) (h3 : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hw : ∀ e, w e = 1 ∨ w e = 2) (hE : IsEulerianWeight G w)
    (hC : ¬ ∃ L, IsFaithfulCover G w L) (hR : ¬ HasWeightedRemovableCircuit G w)
    (hD : ∀ s, w s = 2 → ∃ L, IsFaithfulCover G (Function.update w s 0) L) :
    IsStandardPetersenPair G w := by sorry

/-- **Theorem 1.3, the exception.** The standard weighted Petersen pair is a minimal contra pair
on a bridgeless cubic graph. -/
theorem theorem_1_3_petersen :
    (∀ v, petersen.degree v = 3) ∧ petersen.IsBridgeless ∧
      IsMinimalContraPair petersen petersenWeight := by sorry

end GP47
end RemovableCircuits
end GraphPuzzles
