module

public import GraphPuzzles.SixPoles.Critical

/-! Proofs of the five obstructions, the core hexagon theorem, and the defect criterion. -/

@[expose] public section

namespace GraphPuzzles.SixPoles.Palomar

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem five_obstructions {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive) {i : ℕ}
    (hi : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 28)
    (h : ∀ g, P.IsColouring g → ∃ t ∈ Eset i, InOrbit t (P.bd g)) (g : E → Color) :
    ¬ P.IsColouring g := by
  refine P.five_obstructions hl hi ?_ g
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Pole.mem_Col.mp hy
  obtain ⟨t, ht, ho⟩ := h x hx
  rw [typ_eq_of_inOrbit ho]
  exact ht

theorem problem79 {H : LoopMultigraph V E} (hs : H.IsSnark) (C : SixCycle H)
    (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    H.HasColoringDefect 3 ∧ (∀ e, (∀ k, H.endAt e k ∈ C.vset) → ∃ m, C.h m = e) ∧
      ∃ M : H.MatchingTriple, M.IsOptimal ∧ M.uncovered.card = 3 ∧
        M.core = Finset.univ.image C.h :=
  C.problem79 hs hext

theorem critical_defect_three_iff {H : LoopMultigraph V E} (hs : H.IsSnark)
    (hcrit : H.IsCritical) : H.HasColoringDefect 3 ↔ Nonempty (SixCycle H) :=
  SixPoles.critical_defect_three_iff hs hcrit

end GraphPuzzles.SixPoles.Palomar
