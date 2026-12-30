module

public import GraphPuzzles.NineHalves.S13ColMain
public import GraphPuzzles.NineHalves.SharpLower
public import GraphPuzzles.NineHalves.Blanusa

@[expose] public section

/-! # Sharpness in the unrestricted class -/

namespace GraphPuzzles.NineHalves

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

namespace Sharp

theorem data : G.IsSimple ∧ (∀ v, G.degree v = 3) ∧ Nonempty (Display G) :=
  S13Iso.fcModelStatement _ perm (by decide)

theorem distinct : ¬ Nonempty (EndpointIso G petersen) := by
  rintro ⟨f⟩
  have hh : Fintype.card V = Fintype.card (Fin 10) := Fintype.card_congr f.vertexEquiv
  simp [V] at hh

theorem uncolourable : ¬ IsColourable G := by
  intro hc
  obtain ⟨ψ,hf,hb⟩ := S13Col.fcColourFlowStatement _ _ G data.2.1 data.1.loopless hc
  have hh := S2Jae.hasCircularFlow_of_flow (a := 2) (c := 1) (by decide) hf hb
  norm_num at hh
  exact not_below 4 (by norm_num) hh

/-- The two rows and the spokes of twice a circular 9/2-flow.
Both rows run forward, and the spokes run from the first to the second. -/
def twiceFlow : E → ℤ
  | .inl (false,i) => ![4,2,4,-3,3,-2,3,-3,2] i
  | .inl (true,i)  => ![-5,2,4,-2,-4,2,7,2,-3] i
  | .inr i         => ![-2,2,-2,7,-6,5,-5,6,-5] i

/-- Verify a witness independently of the general upper bound. Scale
the integer vector by two to use the interval [9 − 5, 9 + 5]. -/
theorem upper : HasCircularFlow G (9/2) := by
  let f : E → ℤ := fun e ↦ 2 * twiceFlow e
  have hf : SixFlow.IsFlow G f := by unfold SixFlow.IsFlow f; decide +kernel
  have hb : ∀ e, (9 : ℤ) - 5 ≤ |f e| ∧ |f e| ≤ 9 + 5 := by unfold f; decide +kernel
  have h := S2Jae.hasCircularFlow_of_flow (by norm_num) hf hb
  norm_num at h
  exact h

end Sharp

/-- An 18-vertex Blanuša permutation snark attaining the bound of Theorem 1.1. -/
theorem sharpness :
    ∃ G : LoopMultigraph (Bool × Fin 9) ((Bool × Fin 9) ⊕ Fin 9),
      Nonempty (Display G) ∧ (∀ v, G.degree v = 3) ∧ G.IsSimple ∧
      ¬ Nonempty (EndpointIso G petersen) ∧ ¬ IsColourable G ∧ IsBlanusa G ∧
      HasCircularFlow G (9/2) ∧ ∀ r : ℝ, r < 9/2 → ¬ HasCircularFlow G r :=
  ⟨Sharp.G,Sharp.data.2.2,Sharp.data.2.1,Sharp.data.1,Sharp.distinct,
    Sharp.uncolourable,Sharp.blanusa,Sharp.upper,Sharp.not_below⟩

end GraphPuzzles.NineHalves
