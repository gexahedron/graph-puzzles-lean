module

public import GraphPuzzles.NineHalves.Defs
public import GraphPuzzles.ComplexFlow.Attain

@[expose] public section

/-! # Attainment of the circular flow number

The compactness argument for normed groups specializes to real flows.
Its conservation equation counts inflow with the opposite sign. -/

namespace GraphPuzzles.NineHalves

open LoopMultigraph RemovableCircuits SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (G : LoopMultigraph V E)

theorem flowEquiv (r : ℝ) :
    HasCircularFlow G r ↔ ∃ f : E → ℝ, ComplexFlow.IsRFlow G r f := by
  refine exists_congr fun f ↦ ?_
  unfold ComplexFlow.IsRFlow
  simp only [Real.norm_eq_abs]
  refine and_congr_left' (forall_congr' fun v ↦ ?_)
  rw [ComplexFlow.inflowV, Finset.sum_sub_distrib, div, sub_eq_zero, sub_eq_zero, eq_comm]

/-- On a graph with an edge, a feasible parameter gives a least feasible parameter. -/
theorem least_of_flow [Nonempty E] {b : ℝ} (hb : HasCircularFlow G b) :
    ∃ r : ℝ, IsLeast {x : ℝ | HasCircularFlow G x} r ∧ 2 ≤ r ∧ r ≤ b := by
  have heq : {x : ℝ | HasCircularFlow G x} =
      {x : ℝ | ∃ f : E → ℝ, ComplexFlow.IsRFlow G x f} :=
    Set.ext fun x ↦ flowEquiv G x
  have hl := ComplexFlow.flowNum_isLeast (M := ℝ) G ⟨b, (flowEquiv G b).mp hb⟩
  rw [← heq] at hl
  refine ⟨_, hl, ?_, hl.2 hb⟩
  obtain ⟨f, _, hf⟩ := hl.1
  obtain ⟨e⟩ := ‹Nonempty E›
  linarith [(hf e).1, (hf e).2]

end GraphPuzzles.NineHalves
