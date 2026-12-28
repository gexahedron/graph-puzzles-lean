module

public import GraphPuzzles.FrankPermutation.ModelStatements
public import GraphPuzzles.BergeFulkersonPermutation.Defs
public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.BridgeIso

@[expose] public section

/-!
# Frank number of cycle permutation graphs: cuts and signed edge assignments

The definitions and statements of Section 2 (`sec:pre`) of *Graph Puzzles IV.9*. The general
lemmas are stated for an arbitrary `LoopMultigraph V E`, the lemma on cuts for the model
`permGraph π`.

A signed edge assignment is `w : E → ℤ`, a positive value directing `e` from its end `0` to its
end `1`. The orientation of `w` is `orientationOf w`. The weight of `w` leaving `X` is
`outWeight G w X`, the weight entering `X` is `outWeight G w Xᶜ`, and `div_w(X)` is the sum of
`divergence G w v` over `v ∈ X`. The cut `δ(X)` is `SixFlow.Crosses G X`, its size
`SixFlow.cutCard G X`, and cyclic cuts are `FiveFlowOddness.IsCyclicCut G X`.
-/

namespace GraphPuzzles
namespace FrankPermutation

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- The graph has a Frank pair. -/
def HasPair (G : LoopMultigraph V E) : Prop := ∃ o₁ o₂ : Orientation E, IsFrankPair G o₁ o₂

/-- The arc of `e` is an exit of `X`. -/
def IsExit (G : LoopMultigraph V E) (o : Orientation E) (X : Finset V) (e : E) : Prop :=
  tail G o e ∈ X ∧ head G o e ∉ X

/-- The arc of `e` is the only exit of `X`. -/
def IsOnlyExit (G : LoopMultigraph V E) (o : Orientation E) (X : Finset V) (e : E) : Prop :=
  IsExit G o X e ∧ ∀ e', IsExit G o X e' → e' = e

/-- The arc of `e` passes the local test: another arc leaves its tail and another arc enters its
head. -/
def PassesLocal (G : LoopMultigraph V E) (o : Orientation E) (e : E) : Prop :=
  (∃ e', e' ≠ e ∧ tail G o e' = tail G o e) ∧ ∃ e', e' ≠ e ∧ head G o e' = head G o e

/-- The assignment `U` has the values `1` and `-1` on `S` and `0` elsewhere: a direction of each
edge of `S`. -/
def IsSigns (S : Finset E) (U : E → ℤ) : Prop :=
  (∀ e, e ∉ S → U e = 0) ∧ ∀ e, e ∈ S → U e = 1 ∨ U e = -1

/-- The edge `e` has an end at `v` and is directed away from `v` by `U`. -/
def Leaves (G : LoopMultigraph V E) (U : E → ℤ) (e : E) (v : V) : Prop :=
  (G.endAt e 0 = v ∧ 0 < U e) ∨ (G.endAt e 1 = v ∧ U e < 0)

/-- The edge `e` has an end at `v` and is directed towards `v` by `U`. -/
def Enters (G : LoopMultigraph V E) (U : E → ℤ) (e : E) (v : V) : Prop :=
  (G.endAt e 1 = v ∧ 0 < U e) ∨ (G.endAt e 0 = v ∧ U e < 0)

/-- The assignment `F + 2U` of (1) (`pre:fg`). -/
def fOf (F U : E → ℤ) (e : E) : ℤ := F e + 2 * U e

/-- The assignment `2F - U` of (1) (`pre:fg`). -/
def gOf (F U : E → ℤ) (e : E) : ℤ := 2 * F e - U e

variable [DecidableEq V]

/-- The components of the subgraph induced by `X`. -/
noncomputable def compsIn (G : LoopMultigraph V E) (X : Finset V) : Finset (Finset V) := by
  classical exact X.image fun v ↦ X.filter fun w ↦ InConn G Finset.univ X v w

end Defs

/-! ### Strong orientations -/

/-- The first remark of Section 2: an orientation is strong exactly when every nonempty proper
vertex set has an exit; and it is then strong after the deletion of `e` exactly when every such
set has an exit other than `e`. -/
def StrongExitStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (o : Orientation E),
    (IsStrong G o ↔ ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → ∃ e, IsExit G o X e) ∧
    ∀ e, IsDeletable G o e ↔
      ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → ∃ e', e' ≠ e ∧ IsExit G o X e'

/-- Lemma 2.1 (`pre:deletable`). -/
def DeletableStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (o : Orientation E), IsStrong G o → ∀ e,
    (IsDeletable G o e ↔ ¬ ∃ X : Finset V, IsOnlyExit G o X e) ∧
    (IsDeletable G o e ↔ Reaches G o {e} (tail G o e) (head G o e))

/-- Lemma 2.2 (`pre:local`): if an arc of a strong orientation passes the local test and is the
only exit of `X`, then the cut of `X` is cyclic. -/
def CyclicExitStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (o : Orientation E), IsStrong G o → ∀ (e : E) (X : Finset V),
    PassesLocal G o e → IsOnlyExit G o X e → IsCyclicCut G X

/-! ### Small cuts -/

/-- Lemma 2.4 (`pre:forest`). A vertex set inducing a forest is one without a cycle. -/
def ForestCutStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → ∀ X : Finset V, ¬ HasCycle G X →
    cutCard G X = X.card + 2 * (compsIn G X).card

section Model

open BergeFulkersonPermutation

variable {n : ℕ}

/-- A set of positions of a rim is an interval: nonempty, proper and consecutive. -/
def IsInterval (I : Finset (Fin n)) : Prop :=
  ∃ (s : Fin n) (l : ℕ), 0 < l ∧ l < n ∧ ∀ i, i ∈ I ↔ off s i < l

/-- A set of labels is a common interval: an interval of both cyclic orders. The labels are the
positions on the first rim, and the label `i` has the position `π i` on the second rim. -/
def CommonInterval (π : Equiv.Perm (Fin n)) (I : Finset (Fin n)) : Prop :=
  IsInterval I ∧ IsInterval (I.image π)

/-- The vertices with a label in `I`. -/
def over (π : Equiv.Perm (Fin n)) (I : Finset (Fin n)) : Finset (Bool × Fin n) :=
  Finset.univ.filter fun v ↦ lab π v ∈ I

/-- The number of edges of the rim `b` in the cut of `X`. -/
def rimCross (π : Equiv.Perm (Fin n)) (X : Finset (Bool × Fin n)) (b : Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Crosses (permGraph π) X (.inl (b, i))).card

/-- The number of spokes in the cut of `X`. -/
def spokeCross (π : Equiv.Perm (Fin n)) (X : Finset (Bool × Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Crosses (permGraph π) X (.inr i)).card

end Model

/-- Lemma 2.5 (`pre:cuts`). -/
def ModelCutsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n →
    (∀ X, IsCyclicCut (permGraph π) X →
      (2 ≤ rimCross π X false ∧ 2 ≤ rimCross π X true) ∨
        (rimCross π X false = 0 ∧ rimCross π X true = 0 ∧ spokeCross π X = n)) ∧
    IsThreeEdgeConnected (permGraph π) ∧
    (5 ≤ n → ∀ X, IsCyclicCut (permGraph π) X →
      4 ≤ cutCard (permGraph π) X ∧
      (cutCard (permGraph π) X = 4 →
        rimCross π X false = 2 ∧ rimCross π X true = 2 ∧ spokeCross π X = 0 ∧
          ∃ I, CommonInterval π I ∧ X = over π I))

/-! ### Signed edge assignments -/

/-- The identities for weights and divergences before Lemma 2.6: the weight leaving `X` minus the
weight entering `X` is the sum of the divergences; the number of edges of a cut is at most the sum
of the two weights if no value is zero; and if the arc of `e` is the only exit of `X`, the weight
leaving `X` is the weight of `e`. The third part is Lemma 2.6(ii) (`pre:flow`). -/
def OutWeightStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V),
    0 ≤ outWeight G w X ∧
    outWeight G w X - outWeight G w Xᶜ = ∑ v ∈ X, divergence G w v ∧
    ((∀ e, w e ≠ 0) → (cutCard G X : ℤ) ≤ outWeight G w X + outWeight G w Xᶜ) ∧
    ((∀ e, w e ≠ 0) → ∀ e, IsOnlyExit G (orientationOf w) X e →
      outWeight G w X = |w e| ∧ outWeight G w Xᶜ = |w e| - ∑ v ∈ X, divergence G w v)

/-- Lemma 2.6 (`pre:flow`), (i) and (iii). -/
def FlowStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (w : E → ℤ), IsThreeEdgeConnected G → (∀ e, w e ≠ 0) →
    ((∀ X : Finset V, |∑ v ∈ X, divergence G w v| ≤ 2) → IsStrong G (orientationOf w)) ∧
    ((∀ v, divergence G w v = 0) →
      IsStrong G (orientationOf w) ∧ ∀ e, |w e| = 1 → IsDeletable G (orientationOf w) e)

/-- Lemma 2.7 (`pre:weights`), the table and the directions. -/
def WeightsStatement : Prop :=
  ∀ F U : ℤ, (F = 0 ∨ F = 1 ∨ F = -1) → (U = 0 ∨ U = 1 ∨ U = -1) → (F ≠ 0 ∨ U ≠ 0) →
    (F + 2 * U ≠ 0 ∧ 2 * F - U ≠ 0) ∧
    (F ≠ 0 → U = 0 → |F + 2 * U| = 1 ∧ |2 * F - U| = 2) ∧
    (F = 0 → U ≠ 0 → |F + 2 * U| = 2 ∧ |2 * F - U| = 1) ∧
    (F ≠ 0 → F = U → |F + 2 * U| = 3 ∧ |2 * F - U| = 1) ∧
    (F ≠ 0 → F = -U → |F + 2 * U| = 1 ∧ |2 * F - U| = 3) ∧
    (U ≠ 0 → (0 < F + 2 * U ↔ 0 < U)) ∧ (F ≠ 0 → (0 < 2 * F - U ↔ 0 < F)) ∧
    (F = 0 → (0 < 2 * F - U ↔ U < 0)) ∧ (U = 0 → (0 < F + 2 * U ↔ 0 < F))

/-- The first part of "The local test" in the proof of Lemma 3.2: in a cubic graph, an arc of
weight one is not the only arc leaving its tail, if the divergence vanishes there, and not the
only arc entering its head, if the divergence vanishes there. -/
def UnitLocalStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (w : E → ℤ), (∀ v, G.degree v = 3) → (∀ e, w e ≠ 0) →
    ∀ e, |w e| = 1 →
      (divergence G w (tail G (orientationOf w) e) = 0 →
        ∃ e', e' ≠ e ∧ tail G (orientationOf w) e' = tail G (orientationOf w) e) ∧
      (divergence G w (head G (orientationOf w) e) = 0 →
        ∃ e', e' ≠ e ∧ head G (orientationOf w) e' = head G (orientationOf w) e)

/-- Every edge set has a direction with divergence at most one in absolute value at every vertex.
At a vertex of even degree the divergence is zero. This gives the cyclic directions of the
circuits of a 2-regular edge set, used throughout the paper. -/
def DirectionStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (S : Finset E), ∃ U : E → ℤ, IsSigns S U ∧
      (∀ v, |divergence G U v| ≤ 1) ∧ ∀ v, G.degreeIn S v % 2 = 0 → divergence G U v = 0

/-- Lemma 2.8 (`pre:colour`), with the existence of the cyclic directions. -/
def ColourStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → IsThreeEdgeConnected G →
    ∀ c : E → Fin 3, IsEdgeColouring G c →
    (∃ F U : E → ℤ, IsSigns (Finset.univ.filter fun e ↦ c e ≠ 2) F ∧
      IsSigns (Finset.univ.filter fun e ↦ c e ≠ 0) U ∧
      (∀ v, divergence G F v = 0) ∧ ∀ v, divergence G U v = 0) ∧
    ∀ F U : E → ℤ, IsSigns (Finset.univ.filter fun e ↦ c e ≠ 2) F →
      IsSigns (Finset.univ.filter fun e ↦ c e ≠ 0) U →
      (∀ v, divergence G F v = 0) → (∀ v, divergence G U v = 0) →
      IsFrankPair G (orientationOf (fOf F U)) (orientationOf (gOf F U)) ∧
        CutCondition G (fOf F U) ∧ CutCondition G (gOf F U)

end FrankPermutation
end GraphPuzzles
