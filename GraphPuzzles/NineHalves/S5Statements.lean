module

public import GraphPuzzles.NineHalves.S4Statements

@[expose] public section

/-! # A 2-bisection bound and the head of an oriented rim edge -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

/-- The head of the rim edge given by its row and tail. -/
def Frame.head {n : ℕ} [NeZero n] (F : Frame n) (g : Bool × Fin n) : Fin n :=
  F.succ g.1 g.2

/-- The sign sum on a forest shore, and the obstruction at order five. -/
def MkBisectionStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (F : Frame n), NoCyclicCutBelow F.graph 5 → 7 ≤ n →
    ∀ s : Frame.Vertex n → ℤ, IsBisection F.graph s →
    ∀ X : Finset (Frame.Vertex n), X.Nonempty → X ≠ Finset.univ →
    (¬ HasCycle F.graph X → 5 * |∑ v ∈ X, s v| ≤
      3 * (cutCard F.graph X : ℤ) - 2 * ((FrankPermutation.compsIn F.graph X).card : ℤ)) ∧
    (cutCard F.graph X = 5 → |∑ v ∈ X, s v| = 3 → X.card ≠ 5)

end NineHalves
end GraphPuzzles
