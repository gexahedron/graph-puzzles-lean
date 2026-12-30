module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Basic

/-!
# Graph Puzzles V.9, version 2 — Circular flow numbers of permutation snarks

Two disjoint induced circuits cover the vertices of a simple cubic graph.
Except for the Petersen graph, there is a nowhere-zero circular 9/2-flow.
The least parameter is five precisely for the Petersen graph, and exceeds
four whenever a proper three-edge-colouring is impossible. A Blanuša snark
on eighteen vertices attains the bound of 9/2. The last statement
rules out 14/3 even as an infimum of feasible flow parameters.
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
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (H : LoopMultigraph V E)

-- Each original module gives its own name to the proof that 2 is nonzero.
-- Local instances preserve those names in this single comparison module.
section
set_option linter.auxLemma false
theorem Joins._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] Joins._proof_1

/-- `e` joins `a` and `b`, in either orientation. -/
def Joins (e : E) (a b : V) : Prop :=
  (H.endAt e 0 = a ∧ H.endAt e 1 = b) ∨ (H.endAt e 0 = b ∧ H.endAt e 1 = a)

end

/-- A simple graph has no loops or parallel edges. -/
structure IsSimple : Prop where
  loopless : ∀ e, H.endAt e 0 ≠ H.endAt e 1
  no_parallel : ∀ e f, H.Joins f (H.endAt e 0) (H.endAt e 1) → e = f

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

end Defs
end RemovableCircuits

namespace SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

section Divergence

variable (G : LoopMultigraph V E)

set_option linter.auxLemma false
theorem div._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] div._proof_1

/-- The divergence (outflow minus inflow) of an edge function at a vertex, for the reference
orientation `endAt e 0 → endAt e 1`. -/
def div {A : Type*} [AddCommGroup A] (f : E → A) (v : V) : A :=
  (∑ e, if G.endAt e 0 = v then f e else 0) - ∑ e, if G.endAt e 1 = v then f e else 0

/-- A flow is an edge function of divergence zero at every vertex. -/
def IsFlow {A : Type*} [AddCommGroup A] (f : E → A) : Prop := ∀ v, div G f v = 0

end Divergence

end SixFlow

namespace Frank

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- A proper colouring of the edges by three colours. -/
def IsEdgeColouring (G : LoopMultigraph V E) (c : E → Fin 3) : Prop :=
  ∀ e e' : E, e ≠ e' → ∀ i j : Fin 2, G.endAt e i = G.endAt e' j → c e ≠ c e'

/-- The graph has a proper colouring of its edges by three colours. -/
def IsColourable (G : LoopMultigraph V E) : Prop := ∃ c : E → Fin 3, IsEdgeColouring G c

end Frank

namespace NineHalves

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Orient each edge from end zero to end one. A negative real value
reverses this reference orientation. -/
def HasCircularFlow (G : LoopMultigraph V E) (r : ℝ) : Prop :=
  ∃ φ : E → ℝ, IsFlow G φ ∧ ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ r - 1

end NineHalves

namespace NineHalves

open LoopMultigraph

-- Keep the same numeral instance as the separate module defining the product.
set_option linter.auxLemma false
theorem blanusaKept._proof_1 : @NeZero ℕ Zero.ofOfNat0 (9 + 1) := @Nat.instNeZeroSucc 9
attribute [local instance] blanusaKept._proof_1

/-- All vertices in the first copy and the eight survivors in the second. -/
def blanusaKept (u : Bool × Fin 10) : Prop :=
  u.1 = false ∨ (u.2 ≠ 0 ∧ u.2 ≠ 5)

/-- The four new edges, listed from the first copy to the second. -/
def blanusaLink (a b : Fin 10) : Prop :=
  (a = 4 ∧ b = 1) ∨ (a = 0 ∧ b = 4) ∨ (a = 7 ∧ b = 8) ∨ (a = 5 ∧ b = 7)

/-- Adjacency on the surviving labels. Edges 4 and 10 of the Petersen
edge list are 4–0 and 5–7. -/
def blanusaAdj (u v : Bool × Fin 10) : Prop :=
  if u.1 = v.1 then
    ∃ e, (u.1 = true ∨ (e ≠ 4 ∧ e ≠ 10)) ∧ petersen.Joins e u.2 v.2
  else if u.1 = false then blanusaLink u.2 v.2 else blanusaLink v.2 u.2

/-- A vertex bijection onto the surviving labels preserving and reflecting
adjacency. The graph in the sharpness theorem is simple. -/
def IsBlanusa {V E : Type*} [Fintype V] [Fintype E] (G : LoopMultigraph V E) : Prop :=
  ∃ name : V → Bool × Fin 10, Function.Injective name ∧
    (∀ p, (∃ x, name x = p) ↔ blanusaKept p) ∧
    ∀ x y, (∃ e, G.Joins e x y) ↔ blanusaAdj (name x) (name y)

end NineHalves
end GraphPuzzles

namespace GraphPuzzles.NineHalves.GP59

open LoopMultigraph RemovableCircuits Frank

universe u v

/-- Theorem 1.1. No restriction on cyclic edge connectivity. -/
theorem theorem_1_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) (hp : ¬ Nonempty (EndpointIso G petersen)) :
    HasCircularFlow G (9/2) :=
  by sorry

/-- Existence of the least parameter, the Petersen exception, and the bounds
for permutation snarks. -/
theorem flow_number {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) :
    ∃ r : ℝ, IsLeast {x : ℝ | HasCircularFlow G x} r ∧ 2 ≤ r ∧
      (r = 5 ↔ Nonempty (EndpointIso G petersen)) ∧
      (¬ Nonempty (EndpointIso G petersen) → r ≤ 9/2) ∧ (¬ IsColourable G → 4 < r) :=
  by sorry

/-- Sharpness. The Blanuša snark on eighteen vertices defined above attains the bound. -/
theorem sharpness :
    ∃ G : LoopMultigraph (Bool × Fin 9) ((Bool × Fin 9) ⊕ Fin 9),
      Nonempty (Display G) ∧ (∀ v, G.degree v = 3) ∧ G.IsSimple ∧
      ¬ Nonempty (EndpointIso G petersen) ∧ ¬ IsColourable G ∧ IsBlanusa G ∧
      HasCircularFlow G (9/2) ∧ ∀ r : ℝ, r < 9/2 → ¬ HasCircularFlow G r :=
  by sorry

/-- In particular, no permutation snark has circular flow number 14/3. -/
theorem no_fourteen_thirds {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) :
    ¬ IsGLB {r : ℝ | HasCircularFlow G r} (14 / 3) :=
  by sorry

end GraphPuzzles.NineHalves.GP59
