module

public import GraphPuzzles.NineHalves.Main
public import GraphPuzzles.NineHalves.Sharp
public import GraphPuzzles.NineHalves.Attainment

@[expose] public section

/-! # The least feasible parameter and the scope of sharpness

See also the flow witness in `theorem_1_1`, the theorem `sharpness`
and the exclusion `no_fourteen_thirds`. -/

namespace GraphPuzzles.NineHalves

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow

/-- The circular flow number exists. It equals five precisely on the Petersen
graph. Everywhere else it is at most 9/2, and it exceeds four on each
permutation snark. -/
theorem flow_number {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) :
    ∃ r : ℝ, IsLeast {x : ℝ | HasCircularFlow G x} r ∧ 2 ≤ r ∧
      (r = 5 ↔ Nonempty (EndpointIso G petersen)) ∧
      (¬ Nonempty (EndpointIso G petersen) → r ≤ 9/2) ∧ (¬ IsColourable G → 4 < r) := by
  by_cases hp : Nonempty (EndpointIso G petersen)
  · obtain ⟨f⟩ := hp
    obtain ⟨-, h5, hlt⟩ := S13Pet.fcPetersenFiveStatement
    have hu := (S13Iso.fcIsoStatement _ _ _ _ _ _ f.symm).2.1 5 h5
    refine ⟨5, ⟨hu, ?_⟩, by norm_num, ⟨fun _ ↦ ⟨f⟩, fun _ ↦ rfl⟩,
      fun h ↦ False.elim (h ⟨f⟩), fun _ ↦ by norm_num⟩
    intro x hx
    by_contra! h
    exact hlt _ h ((S13Iso.fcIsoStatement _ _ _ _ _ _ f).2.1 x hx)
  obtain ⟨e, _⟩ := D.A.nonempty
  have : Nonempty E := ⟨e⟩
  obtain ⟨r, hr, h2, hb⟩ := least_of_flow G (theorem_1_1 G D h3 hs hp)
  refine ⟨r, hr, h2, ⟨fun h ↦ by linarith, fun h ↦ False.elim (hp h)⟩, fun _ ↦ hb, ?_⟩
  intro hc
  obtain ⟨s, hs4, hlt⟩ := (snark_bounds G D h3 hs hc).2.1
  exact hs4.trans_le (le_of_not_gt fun h ↦ hlt _ h hr.1)

namespace Sharp

/-- The first five positions on both rims. No spoke crosses this cut. -/
def shore : Finset V := set [0,1,2,3,4,9,10,11,12,13]

/-- The witness for the unrestricted bound is outside the cyclically
5-edge-connected class in Conjecture 1.2. -/
theorem four_cut : IsCyclicCut G shore ∧ cutCard G shore = 4 := by
  have aux (X : Finset V) (h : cutCard G X < X.card) : HasCycle G X := by
    by_contra hc
    have := S2Gen.preForestStatement _ _ G data.2.1 X hc
    omega
  exact ⟨⟨aux _ (by decide +kernel), aux _ (by decide +kernel)⟩, by decide +kernel⟩

theorem not_cyc5 : ¬ NoCyclicCutBelow G 5 := by
  intro h
  have := h shore four_cut.1
  rw [four_cut.2] at this
  omega

end Sharp
end GraphPuzzles.NineHalves
