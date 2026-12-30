module

public import GraphPuzzles.NineHalves.S5Statements

@[expose] public section

/-! # Substantial shores, regions and step parity -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

/-- The cut of `Z` splits the vertex set `X`. -/
def Splits {V : Type*} [DecidableEq V] (Z X : Finset V) : Prop :=
  (X ∩ Z).Nonempty ∧ (X \ Z).Nonempty

namespace Frame

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- The cut of `Z` is substantial (v1 Definition 6.1): it is a cyclic cut with five edges and both its shores
have more than five vertices. -/
def IsSubstantial (Z : Finset (Vertex n)) : Prop :=
  IsCyclicCut F.graph Z ∧ cutCard F.graph Z = 5 ∧ 5 < Z.card ∧ 5 < Zᶜ.card

/-- `F` is a counterexample, and `X` and the region `I` are as in v1 Definition 6.2. In the proper case `X` is a
shore with the smallest number of vertices among all shores of all substantial cuts; in the global
case there is no substantial cut and `X` is the set of all vertices. In both cases `I` is the set of
the labels that are full in `X`. -/
structure IsRegion (X : Finset (Vertex n)) (I : Finset (Fin n)) : Prop where
  counter : F.IsCounter
  full : I = fullLabels X
  cases : (F.IsSubstantial X ∧ ∀ Z, F.IsSubstantial Z → X.card ≤ Z.card) ∨
    ((∀ Z, ¬ F.IsSubstantial Z) ∧ X = Finset.univ)

/-- The rim edge `g` has at least one end in `K`. -/
def EdgeMeets (K : Finset (Fin n)) (g : Bool × Fin n) : Prop := g.2 ∈ K ∨ F.head g ∈ K

instance (K : Finset (Fin n)) (g : Bool × Fin n) : Decidable (F.EdgeMeets K g) := by
  unfold EdgeMeets; infer_instance

/-- The forward edge `g` is an odd step: the forward distance between its ends on the other rim is
odd. -/
def IsOddStep (g : Bool × Fin n) : Prop := Odd (F.dist (!g.1) g.2 (F.head g))

instance (g : Bool × Fin n) : Decidable (F.IsOddStep g) := by
  unfold IsOddStep; infer_instance

/-- Every edge of the rim `p` with an end in `K` is an odd step, and every edge of the other rim with an
end in `K` is an even step. -/
def OddSteps (p : Bool) (K : Finset (Fin n)) : Prop :=
  ∀ g : Bool × Fin n, F.EdgeMeets K g → (F.IsOddStep g ↔ g.1 = p)

instance (p : Bool) (K : Finset (Fin n)) : Decidable (F.OddSteps p K) := by
  unfold OddSteps; infer_instance

end Frame
end NineHalves
end GraphPuzzles
