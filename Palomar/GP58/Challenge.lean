module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Basic

/-!
# Graph Puzzles V.8 — Nowhere-zero 5-flows on signed permutation snarks

A display partitions the vertices of a loopless cubic graph into two induced
circuits. An admissible signature has an integer nowhere-zero flow for some bound.
We compare the existence of a nowhere-zero 5-flow up to one signed Petersen
exception in two cases. Theorem 1.2 excludes proper 3-edge-colourings.
Theorem 1.4 instead requires cyclic edge-connectivity at least five and odd rims.

Corollary 1.3 bounds the difference between the two flow numbers by one.
Its proof includes the Petersen case of Kompišová and Máčajová (2022), Theorem 5.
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

-- Keep the source module's name for the proof that 2 is nonzero.
set_option linter.auxLemma false
theorem IsTwoConnected._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsTwoConnected._proof_1

/-- The edges with exactly one end in `X`. -/
def cutEdges (G : LoopMultigraph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦
    (G.endAt e 0 ∈ X ∧ G.endAt e 1 ∉ X) ∨ (G.endAt e 0 ∉ X ∧ G.endAt e 1 ∈ X)

end Defs
end RemovableCircuits

namespace SignedFlowSix

open LoopMultigraph

/-- A finite signed graph, bundled with its vertex type and its edge type.
`neg e = true` says that the edge `e` is negative. -/
structure SG where
  /-- The vertices. -/
  V : Type
  /-- The edges. -/
  E : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fE : Fintype E]
  [dE : DecidableEq E]
  /-- The underlying multigraph. -/
  graph : LoopMultigraph V E
  /-- The negative edges. -/
  neg : E → Bool

attribute [instance] SG.fV SG.dV SG.fE SG.dE

namespace SG

variable (S : SG)

/-- The sign of an edge as a real number. -/
def sgn (e : S.E) : ℝ := if S.neg e then -1 else 1

/-- The sum of the values of `φ` on the edge ends incident with `v`.
A loop at `v` contributes both of its ends. -/
def sumAt (φ : S.E → Fin 2 → ℝ) (v : S.V) : ℝ :=
  ∑ h ∈ (Finset.univ : Finset (S.E × Fin 2)).filter (fun h ↦ S.graph.endAt h.1 h.2 = v),
    φ h.1 h.2

/-- A flow: a real function on the ends of the edges with `φ(t') = -σ(e) φ(t)` for the two ends
of every edge `e` (F1) and with zero sum at every vertex (F2). `φ e i` is the contribution of
`e` at its end number `i`. -/
structure IsFlow (φ : S.E → Fin 2 → ℝ) : Prop where
  ends : ∀ e, φ e 1 = -(S.sgn e) * φ e 0
  vertex : ∀ v, S.sumAt φ v = 0

/-- A circular `r`-flow exists (`r ≥ 2`): a flow with all absolute values in `[1, r - 1]`. -/
def HasCircularFlow (r : ℝ) : Prop :=
  2 ≤ r ∧ ∃ φ, S.IsFlow φ ∧ ∀ e, 1 ≤ |φ e 0| ∧ |φ e 0| ≤ r - 1

/-- A nowhere-zero `k`-flow exists (`k ≥ 2`): a circular `k`-flow with integer contributions. -/
def HasNZFlow (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ φ, S.IsFlow φ ∧
    ∀ e, (∃ z : ℤ, φ e 0 = z) ∧ 1 ≤ |φ e 0| ∧ |φ e 0| ≤ (k : ℝ) - 1

/-- Flow-admissible: some nowhere-zero `k`-flow exists. -/
def FlowAdmissible : Prop := ∃ k, S.HasNZFlow k

/-- `k` is the flow number: the least `k` with a nowhere-zero `k`-flow. -/
def IsFlowNumber (k : ℕ) : Prop := IsLeast {k | S.HasNZFlow k} k

/-- `r` is the circular flow number: the infimum of the `r` with a circular `r`-flow. -/
def IsCircularFlowNumber (r : ℝ) : Prop := IsGLB {r | S.HasCircularFlow r} r

/-- Cubic: every vertex is incident with exactly three edge ends. -/
def IsCubic : Prop := ∀ v, S.graph.degree v = 3

/-- A proper 3-edge-colouring: two different edge ends at the same vertex belong to edges of
different colours. -/
def IsProperEdgeColouring (col : S.E → Fin 3) : Prop :=
  ∀ h h' : S.E × Fin 2, h ≠ h' → S.graph.endAt h.1 h.2 = S.graph.endAt h'.1 h'.2 →
    col h.1 ≠ col h'.1

/-- Switching at the vertices of `X`: the sign of an edge changes if and only if exactly one of
its ends lies in `X`. Loops keep their signs. -/
def switch (X : S.V → Bool) : SG where
  V := S.V
  E := S.E
  graph := S.graph
  neg := fun e ↦ xor (S.neg e) (xor (X (S.graph.endAt e 0)) (X (S.graph.endAt e 1)))

end SG

/-- An isomorphism of signed graphs. The two ends of an edge may be exchanged. -/
def SignIso (S T : SG) : Prop :=
  ∃ f : EndpointIso S.graph T.graph, ∀ e, T.neg (f.edgeEquiv e) = S.neg e

/-- `T` is isomorphic to a signed graph switching equivalent to `S`. -/
def SwitchIso (S T : SG) : Prop := ∃ X : S.V → Bool, SignIso (S.switch X) T

end SignedFlowSix

namespace SignedPermutationSnarks

open LoopMultigraph SignedFlowSix RemovableCircuits

-- The corresponding proof for the signed permutation definitions.
set_option linter.auxLemma false
theorem HasF5Flow._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] HasF5Flow._proof_1

/-- No loops. -/
def Loopless (S : SG) : Prop := ∀ e, S.graph.endAt e 0 ≠ S.graph.endAt e 1

/-- `S` has no proper `3`-edge-colouring. -/
def Uncolourable (S : SG) : Prop := ¬ ∃ col, S.IsProperEdgeColouring col

/-- Cyclically `5`-edge-connected: at least five edges leave every vertex set `X` such that
both `X` and its complement span a circuit. -/
def IsCyc5 (S : SG) : Prop :=
  ∀ X : Finset S.V,
    (∃ C : S.graph.OrdinaryCircuit, ∀ e ∈ C.edges, ∀ i, S.graph.endAt e i ∈ X) →
    (∃ C : S.graph.OrdinaryCircuit, ∀ e ∈ C.edges, ∀ i, S.graph.endAt e i ∉ X) →
    5 ≤ (cutEdges S.graph X).card

/-- The signed graph `P^σ`: the Petersen graph whose negative edges are the five edges
`0, …, 4` of the outer circuit. -/
def pSigma : SG where
  V := Fin 10
  E := Fin 15
  graph := petersen
  neg := fun e ↦ decide (e.val < 5)

/-- `S` is the Petersen graph with a signature switching equivalent to that of `P^σ`. -/
def IsPSigma (S : SG) : Prop := SwitchIso S pSigma

namespace GP58

/-- Theorem 1.2 gives an equivalence even with the literal endpoint model. -/
theorem theorem_1_2 (S : SG) (D : Display S.graph) (hc : S.IsCubic) (hl : Loopless S)
    (hu : Uncolourable S) (hadm : S.FlowAdmissible) : ¬ S.HasNZFlow 5 ↔ IsPSigma S := by sorry

/-- Both flow numbers of the exceptional signing equal six (Kompišová and Máčajová, Theorem 5). -/
theorem petersen_values : pSigma.IsFlowNumber 6 ∧ pSigma.IsCircularFlowNumber 6 := by sorry

/-- The gap has no external arithmetic or existence assumptions. -/
theorem corollary_1_3 (S : SG) (D : Display S.graph) (hc : S.IsCubic) (hl : Loopless S)
    (hu : Uncolourable S) (hadm : S.FlowAdmissible) :
    ∃ (k : ℕ) (r : ℝ), S.IsFlowNumber k ∧ S.IsCircularFlowNumber r ∧ (k : ℝ) - r ≤ 1 := by sorry

/-- Theorem 1.4 gives the same equivalence for cyclically 5-edge-connected graphs. -/
theorem theorem_1_4 (S : SG) (D : Display S.graph) (hc : S.IsCubic) (hl : Loopless S)
    (hcyc : IsCyc5 S) (ho : Odd D.A.edges.card) (hadm : S.FlowAdmissible) :
    ¬ S.HasNZFlow 5 ↔ IsPSigma S := by sorry

end GP58
end SignedPermutationSnarks
end GraphPuzzles
