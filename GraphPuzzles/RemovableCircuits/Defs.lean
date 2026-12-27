module

public import GraphPuzzles.Graph.Connectivity
public import GraphPuzzles.Graph.Bridgeless
public import GraphPuzzles.Graph.Petersen
public import GraphPuzzles.Graph.LoopMultigraphIso
public import GraphPuzzles.RemovableCircuits.RootedDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Removable circuits in cycle permutation graphs and minimal contra pairs: definitions

The statements of the two main theorems in the endpoint-multigraph model of this project.

* `Display G`: two disjoint induced circuits of `G` covering its vertices (the *rims*).
* `Display.Removable`: a circuit whose rim edges can be deleted leaving a 2-connected graph.
* `IsMinimalContraPair G w`: the minimal contra pairs of Zhang's *Cycle covers (I)*.
* `permGraph π`: the model display with rims of length `n` and spokes given by `π`.
* `DisplayStatement`, `WeightedStatement`, `PrismStatement`: the theorems.
-/

namespace GraphPuzzles
namespace RemovableCircuits

open LoopMultigraph

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Delete a set of edges, retaining every vertex. -/
def deleteEdges (G : LoopMultigraph V E) (X : Finset E) : LoopMultigraph V {e // e ∉ X} :=
  ⟨fun e i ↦ G.endAt e.1 i⟩

/-- 2-connected: at least three vertices, connected, and still connected after the deletion of
any one vertex. -/
def IsTwoConnected (G : LoopMultigraph V E) : Prop :=
  3 ≤ Fintype.card V ∧ G.IsConnected ∧
    ∀ (v : V) (c : V → Bool),
      (∀ e, G.endAt e 0 ≠ v → G.endAt e 1 ≠ v → c (G.endAt e 0) = c (G.endAt e 1)) →
      ∀ x y, x ≠ v → y ≠ v → c x = c y

/-- A display of a cubic graph: two disjoint induced circuits covering the vertices. -/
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

/-- The rim edges of the standard display of the Petersen graph: the outer circuit and the inner
pentagram. -/
def petersenRim : Finset (Fin 15) := {0, 1, 2, 3, 4, 10, 11, 12, 13, 14}

/-- The standard Petersen display, up to isomorphism. -/
def Display.IsPetersen {G : LoopMultigraph V E} (D : Display G) : Prop :=
  ∃ f : EndpointIso G petersen, ∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ petersenRim

/-- The prism of a display: every spoke is doubled. -/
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

/-- Eulerian weight: every cut has even total weight. -/
def IsEulerianWeight (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  ∀ X : Finset V, Even (∑ e ∈ cutEdges G X, w e)

/-- Admissible weight: Eulerian, and no edge exceeds half the weight of a cut containing it. -/
def IsAdmissibleWeight (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  IsEulerianWeight G w ∧
    ∀ (X : Finset V) (e : E), e ∈ cutEdges G X → 2 * w e ≤ ∑ f ∈ cutEdges G X, w f

/-- A faithful cover: a family of circuits containing every edge `e` exactly `w e` times. -/
def IsFaithfulCover (G : LoopMultigraph V E) (w : E → ℕ) (L : List G.OrdinaryCircuit) : Prop :=
  ∀ e, (L.filter fun C ↦ e ∈ C.edges).length = w e

/-- Some circuit can have its edges of weight one deleted leaving a bridgeless graph. -/
def HasWeightedRemovableCircuit (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  ∃ C : G.OrdinaryCircuit, (deleteEdges G (C.edges.filter fun e ↦ w e = 1)).IsBridgeless

/-- A minimal contra pair: an admissible weight without a faithful cover and without a removable
circuit such that the deletion of each edge of weight two leaves a faithfully coverable pair. -/
structure IsMinimalContraPair (G : LoopMultigraph V E) (w : E → ℕ) : Prop where
  admissible : IsAdmissibleWeight G w
  noCover : ¬ ∃ L, IsFaithfulCover G w L
  noRemovable : ¬ HasWeightedRemovableCircuit G w
  deletable : ∀ s, w s = 2 → ∃ L, IsFaithfulCover G (Function.update w s 0) L

/-- The standard weight of the Petersen graph: two on the spokes and one on the rims. -/
def petersenWeight : Fin 15 → ℕ := fun e ↦ if e ∈ petersenRim then 1 else 2

/-- The standard weighted Petersen pair, up to isomorphism of weighted graphs. -/
def IsStandardPetersenPair (G : LoopMultigraph V E) (w : E → ℕ) : Prop :=
  ∃ f : EndpointIso G petersen, ∀ e, w e = petersenWeight (f.edgeEquiv e)

end Defs

/-! ### The model display -/

/-- The model display with rims of length `n`: the vertex `(b, i)` is the position `i` of the rim
`b`; the rim edge `inl (b, i)` joins the positions `i` and `i + 1` of the rim `b`; the spoke
`inr i` joins the position `i` of the first rim to the position `π i` of the second. -/
def permGraph {n : ℕ} (π : Equiv.Perm (Fin n)) :
    LoopMultigraph (Bool × Fin n) ((Bool × Fin n) ⊕ Fin n) :=
  ⟨fun e ↦ match e with
    | .inl (b, i) => ![(b, i), (b, finRotate n i)]
    | .inr i => ![(false, i), (true, π i)]⟩

/-- The rim edges of the model display. -/
def permRim (n : ℕ) : Finset ((Bool × Fin n) ⊕ Fin n) :=
  Finset.univ.filter fun e ↦ e.isLeft = true

/-- The model display has a removable circuit. -/
def PermRemovable {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ C : (permGraph π).OrdinaryCircuit,
    IsTwoConnected (deleteEdges (permGraph π) (C.edges ∩ permRim n))

/-- No two spokes join consecutive positions on both rims. -/
def NoCommonAdjacency {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, π (finRotate n i) ≠ finRotate n (π i) ∧ finRotate n (π (finRotate n i)) ≠ π i

/-! ### Statements -/

/-- **Theorem (removable circuits).** Every display of a loopless cubic graph has a removable
circuit, except the standard Petersen display. -/
def DisplayStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), (∀ v, G.degree v = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → D.IsPetersen ∨ ∃ C : G.OrdinaryCircuit, D.Removable C

/-- The standard Petersen display has no removable circuit. -/
def PetersenDisplayStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), D.IsPetersen → ¬ ∃ C : G.OrdinaryCircuit, D.Removable C

/-- Every display of the Petersen graph is the standard one. -/
def PetersenUniqueDisplayStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), Nonempty (EndpointIso G petersen) → D.IsPetersen

/-- **Goddyn's prism conjecture.** In the prism of a display other than the standard Petersen
display some circuit of length at least three can have all its edges deleted leaving a
2-connected graph. -/
def PrismStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), (∀ v, G.degree v = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) →
    D.IsPetersen ∨ ∃ C : (prism G D).OrdinaryCircuit,
      3 ≤ C.edges.card ∧ IsTwoConnected (deleteEdges (prism G D) C.edges)

/-- The prism of the standard Petersen display has no such circuit. -/
def PetersenPrismStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), D.IsPetersen →
    ¬ ∃ C : (prism G D).OrdinaryCircuit,
      3 ≤ C.edges.card ∧ IsTwoConnected (deleteEdges (prism G D) C.edges)

/-- **Theorem (Fleischner–Jackson conjecture).** A minimal contra pair on a bridgeless cubic
graph with weights one and two is the standard weighted Petersen pair. -/
def WeightedStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (w : E → ℕ), (∀ v, G.degree v = 3) → G.IsBridgeless →
    (∀ e, w e = 1 ∨ w e = 2) → IsMinimalContraPair G w → IsStandardPetersenPair G w

/-- The standard weighted Petersen pair is a minimal contra pair on a bridgeless cubic graph. -/
def PetersenPairStatement : Prop :=
  (∀ v, petersen.degree v = 3) ∧ petersen.IsBridgeless ∧
    IsMinimalContraPair petersen petersenWeight

/-- The theorem on removable circuits for the model displays. -/
def ModelStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 2 ≤ n →
    PermRemovable π ∨ (n = 5 ∧ NoCommonAdjacency π)

/-- Lane `Bridge`: every display of a loopless cubic graph is a model display. -/
def BridgeStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G), (∀ v, G.degree v = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) →
    ∃ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : EndpointIso G (permGraph π)),
      2 ≤ n ∧ ∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ permRim n

end RemovableCircuits
end GraphPuzzles
