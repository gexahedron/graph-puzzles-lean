module

public import GraphPuzzles.NineHalves.Defs

@[expose] public section

/-! # The main statement and two additional consequences -/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

/-- No frame is a counterexample. -/
def NoCounterStatement : Prop := ∀ (n : ℕ) [NeZero n] (F : Frame n), ¬ F.IsCounter

/-- **The cyclically 5-edge-connected case.** Every cyclically 5-edge-connected cycle permutation graph other than the
Petersen graph has a `(9, 5)`-balanced signing. -/
def Cyc5Statement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_ : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    NoCyclicCutBelow G 5 → ¬ Nonempty (EndpointIso G petersen) → HasBalancedSigning G 9 5

/-- **Theorem 1.1.** Every cycle permutation graph other than the Petersen graph has a circular
nowhere-zero `9/2`-flow. -/
def MainStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_ : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ¬ Nonempty (EndpointIso G petersen) → HasCircularFlow G (9 / 2)

/-- **Additional bounds for permutation snarks.** A permutation snark other than the Petersen graph has a circular
nowhere-zero `9/2`-flow; no permutation snark has a circular nowhere-zero `r`-flow with `r`
below some bound greater than `4`; and a permutation snark has circular flow number `5` (a
circular nowhere-zero `5`-flow and no circular nowhere-zero `r`-flow with `r < 5`) if and only if
it is the Petersen graph. -/
def CorollaryStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_ : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ¬ IsColourable G →
    (¬ Nonempty (EndpointIso G petersen) → HasCircularFlow G (9 / 2)) ∧
    (∃ r₀ : ℝ, 4 < r₀ ∧ ∀ r : ℝ, r < r₀ → ¬ HasCircularFlow G r) ∧
    (Nonempty (EndpointIso G petersen) ↔
      HasCircularFlow G 5 ∧ ∀ r : ℝ, r < 5 → ¬ HasCircularFlow G r)

end NineHalves
end GraphPuzzles
