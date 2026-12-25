module

public import GraphPuzzles.SixPoles.Problem79

@[expose] public section

/-!
# Corollary critical

Every six-cycle in a snark of colouring defect at least `4` is removable.  A critical snark has
colouring defect `3` if and only if it contains a six-cycle, and every six-cycle in a critical
snark is a core hexagon.

The direction "defect `3` ⇒ six-cycle" is Theorem 3.3 of Karabáš–Máčajová–Nedela–Škoviera
(`IsOptimal.exists_hexagonalCore` in `GraphPuzzles.DefectThree`).  Critical means that the two
ends of every edge form a non-removable set (`IsCritical`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {H : LoopMultigraph V E}

/-- **Corollary critical**, first assertion: in a snark of colouring defect `d ≥ 4` every
six-cycle is removable. -/
theorem removable_of_defect (hs : H.IsSnark) {d : ℕ} (hd : H.HasColoringDefect d) (h4 : 4 ≤ d)
    (C : SixCycle H) : ¬ ∃ g, H.ProperOff C.vset g := by
  intro hext
  have h3 := (C.problem79 hs hext).1
  have := h3.unique hd
  omega

theorem fin2_rev_equiv (f : Fin 2 ≃ Fin 2) : Fin.rev (f 0) = f 1 := by
  have h : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  generalize f 0 = a, f 1 = b at h ⊢
  revert a b
  decide

/-- A hexagon of a renumbered graph is a six-cycle of the graph. -/
def sixCycleOfHexagon {ends : E → (Fin 2 ≃ Fin 2)} (X : (H.relabelEnds ends).Hexagon) :
    SixCycle H where
  v := X.v
  h := X.h
  o i := ends (X.h i) 0
  v_injective := X.v_injective
  h_start i := X.h_end0 i
  h_finish i := by
    rw [fin2_rev_equiv]
    exact X.h_end1 i

/-- A six-cycle of a critical cubic graph is non-removable. -/
theorem nonRemovable_of_critical (hcrit : H.IsCritical) (C : SixCycle H) :
    ∃ g, H.ProperOff C.vset g := by
  obtain ⟨g, hg⟩ := hcrit (C.h 0)
  refine ⟨g, hg.mono fun w hw ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact C.h_end_mem 0 0
  · exact C.h_end_mem 0 1

/-- **Corollary critical**, second assertion: a critical snark has colouring defect `3` if and
only if it contains a six-cycle. -/
theorem critical_defect_three_iff (hs : H.IsSnark) (hcrit : H.IsCritical) :
    H.HasColoringDefect 3 ↔ Nonempty (SixCycle H) := by
  constructor
  · rintro ⟨M, hu, ho⟩
    obtain ⟨ends, X, -⟩ := ho.exists_hexagonalCore hu hs.cubic hs.loopless hs.notColourable
    exact ⟨sixCycleOfHexagon X⟩
  · rintro ⟨C⟩
    exact (C.problem79 hs (nonRemovable_of_critical hcrit C)).1

/-- **Corollary critical**, third assertion: every six-cycle of a critical snark is induced and
is a core hexagon. -/
theorem critical_core (hs : H.IsSnark) (hcrit : H.IsCritical) (C : SixCycle H) :
    (∀ e, (∀ k, H.endAt e k ∈ C.vset) → ∃ m, C.h m = e) ∧
      ∃ M : H.MatchingTriple, M.IsOptimal ∧ M.uncovered.card = 3 ∧
        M.core = Finset.univ.image C.h :=
  (C.problem79 hs (nonRemovable_of_critical hcrit C)).2

end SixPoles
end GraphPuzzles
