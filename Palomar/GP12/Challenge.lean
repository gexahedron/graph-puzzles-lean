module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation

/-!
# Graph Puzzles I.2 — Berge–Fulkerson covers of cycle permutation graphs

A cycle permutation graph is a finite loopless cubic graph with a display.
Its two induced circuits, the rims, partition the vertices. Each vertex
lies on one further edge, a spoke to the opposite rim. Thus the spokes
form a perfect matching between the rims, which have the same length.
Parallel edges are distinct, and a pair of them can form a rim of length two.

We compare Theorems 1.1 and 1.2 for arbitrary graphs with a display.
A Berge–Fulkerson cover is an indexed family of six perfect matchings
containing each edge exactly twice. Matchings may repeat. Theorem 1.1
includes permutation snarks since no edge-colourability assumption is needed.

For odd rims, Theorem 1.2 prescribes how two of the matchings use spokes
along a chosen rim. The cover may depend on that choice. The general
Berge–Fulkerson conjecture for all bridgeless cubic graphs lies outside
this comparison.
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

namespace RemovableCircuits

open LoopMultigraph

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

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

end Display
end Defs
end RemovableCircuits

namespace BergeFulkersonPermutation

open LoopMultigraph RemovableCircuits

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- `v` is an end of the edge `e`. -/
def EndOf (G : LoopMultigraph V E) (e : E) (v : V) : Prop := ∃ i, G.endAt e i = v

/-- The vertices `w 0, …, w ℓ` are distinct and consecutive on the circuit `U`. -/
def IsArc (G : LoopMultigraph V E) (U : G.OrdinaryCircuit) (ℓ : ℕ) (w : Fin (ℓ + 1) → V) : Prop :=
  Function.Injective w ∧
    ∀ k : Fin ℓ, ∃ e ∈ U.edges, EndOf G e (w k.castSucc) ∧ EndOf G e (w k.succ)

/-- In the first form, each matching uses one spoke, at opposite ends of an arc of
length 1, 3, 5 or 7. In the second, four consecutive vertices carry a single spoke of
`P` at the first vertex and three spokes of `Q` at the others. The arc may be read in
either direction, so the single spoke may be at either end of the four vertices. -/
def SpokeFormOn (G : LoopMultigraph V E) (D : Display G) (U : G.OrdinaryCircuit)
    (P Q : Finset E) : Prop :=
  (∃ (ℓ : ℕ) (w : Fin (ℓ + 1) → V), (ℓ = 1 ∨ ℓ = 3 ∨ ℓ = 5 ∨ ℓ = 7) ∧ IsArc G U ℓ w ∧
      ∀ e, e ∉ D.rim → ((e ∈ P ↔ EndOf G e (w 0)) ∧ (e ∈ Q ↔ EndOf G e (w (Fin.last ℓ))))) ∨
  (∃ w : Fin 4 → V, IsArc G U 3 w ∧
      ∀ e, e ∉ D.rim → ((e ∈ P ↔ EndOf G e (w 0)) ∧
        (e ∈ Q ↔ EndOf G e (w 1) ∨ EndOf G e (w 2) ∨ EndOf G e (w 3))))

end Defs

end BergeFulkersonPermutation
end GraphPuzzles

namespace GraphPuzzles.BergeFulkersonPermutation.GP12

open LoopMultigraph RemovableCircuits

universe u v

/-- **Theorem 1.1.** Every cycle permutation graph has a Berge–Fulkerson cover.
The degree-one condition states that each matching covers each vertex once.
Counting the indices containing an edge counts repetitions with multiplicity. -/
theorem theorem_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      ∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2 := by sorry

/-- **Theorem 1.2.** When the rims have odd length, for each choice of rim `U` there
is a cover whose first two entries have one of the two spoke patterns along `U`.
It suffices to test the parity of the first rim. A loopless odd rim has length at
least three. -/
theorem theorem_2 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hodd : D.A.edges.card % 2 = 1)
    (U : G.OrdinaryCircuit) (hU : U = D.A ∨ U = D.B) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧ SpokeFormOn G D U (M 0) (M 1) := by sorry

end GraphPuzzles.BergeFulkersonPermutation.GP12
