module

public import GraphPuzzles.CompatibleDecompositions.SpecDual

@[expose] public section

/-!
# `ℰ(a)` is dual to `(U_F, ∂(a))`, in every degree and in both directions (Section 6.3)

`exactAt_of_bound` gives one direction for all degrees below a bound at once.  Here we prove,
degree by degree, `H_j(U_F, ∂(a)) = 0 ⇔ H^j(ℰ(a)) = 0` (`exactRel_iff_exactAt`), the precise
content of "`H^j(ℰ(a))` is the dual space of `H_j`": in the basis `v_j b` the differential
`∂(a)` has the transposed matrices of `ℰ(a)`, and a complex of finite-dimensional spaces is exact
at a place exactly when its transpose is.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule MvPolynomial Matrix

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)
variable {F : Type*} [Field F] [Algebra F₂ F]

namespace TransitionSystem

variable {T}

/-- `H_0(U_F, ∂(a)) = 0` iff `(Na a 0)ᵀ` is surjective. -/
theorem exactRel_zero_iff (a : Fin (rk G T) → F) :
    ExactRel (chiA G T a) (T.faceSp F univ) ⊥ 0 ↔ ∀ z, ∃ w, (T.Na a 0)ᵀ *ᵥ w = z := by
  constructor
  · intro hB z
    obtain ⟨y, hy, hzy⟩ := hB (T.comb 0 z) (comb_mem 0 z).1 (comb_mem 0 z).2
      (by rw [(comb_mem 0 z).2.bd_zero]; exact zero_mem _)
    rw [mem_bot, sub_eq_zero] at hzy
    have hy1 : hp (0 + 1) y ∈ T.faceSp F univ := faceSp_graded univ (0 + 1) y hy
    obtain ⟨w, hw⟩ := exists_comb (0 + 1) hy1 (isHom_hp (0 + 1) y)
    refine ⟨w, comb_inj ?_⟩
    rw [← bd_comb a 0 w, hw, bd_hp, ← hzy, (comb_mem 0 z).2.hp_eq]
  · intro h x hx hx0 _
    obtain ⟨c, rfl⟩ := exists_comb 0 hx hx0
    obtain ⟨w, hw⟩ := h c
    refine ⟨T.comb 1 w, (comb_mem 1 w).1, ?_⟩
    rw [bd_comb, hw, sub_self]
    exact zero_mem _

/-- `H_{j+1}(U_F, ∂(a)) = 0` iff `ker (Na a j)ᵀ ⊆ range (Na a (j+1))ᵀ`. -/
theorem exactRel_succ_iff (a : Fin (rk G T) → F) (j : ℕ) :
    ExactRel (chiA G T a) (T.faceSp F univ) ⊥ (j + 1) ↔
      ∀ z, (T.Na a j)ᵀ *ᵥ z = 0 → ∃ w, (T.Na a (j + 1))ᵀ *ᵥ w = z := by
  constructor
  · intro hB z hz
    have hbz : bd (chiA G T a) (T.comb (j + 1) z) = 0 := by
      rw [bd_comb, hz]; simp [comb]
    obtain ⟨y, hy, hzy⟩ := hB (T.comb (j + 1) z) (comb_mem _ z).1
      (comb_mem _ z).2 (by rw [hbz]; exact zero_mem _)
    rw [mem_bot, sub_eq_zero] at hzy
    have hy2 : hp (j + 1 + 1) y ∈ T.faceSp F univ := faceSp_graded univ (j + 1 + 1) y hy
    obtain ⟨w, hw⟩ := exists_comb (j + 1 + 1) hy2 (isHom_hp (j + 1 + 1) y)
    refine ⟨w, comb_inj ?_⟩
    rw [← bd_comb a (j + 1) w, hw, bd_hp, ← hzy, (comb_mem _ z).2.hp_eq]
  · intro h x hx hxj hbx
    obtain ⟨c, rfl⟩ := exists_comb (j + 1) hx hxj
    have hc : (T.Na a j)ᵀ *ᵥ c = 0 := by
      apply comb_injective j
      rw [← bd_comb, ← mem_bot F]
      exact hbx
    obtain ⟨w, hw⟩ := h c hc
    refine ⟨T.comb (j + 1 + 1) w, (comb_mem _ w).1, ?_⟩
    rw [bd_comb, hw, sub_self]
    exact zero_mem _

/-- **`ℰ(a)` is the dual of `(U_F, ∂(a))`**: for every `j`,
`H_j(U_F, ∂(a)) = 0 ⇔ H^j(ℰ(a)) = 0`. -/
theorem exactRel_iff_exactAt (a : Fin (rk G T) → F) (j : ℕ) :
    ExactRel (chiA G T a) (T.faceSp F univ) ⊥ j ↔ (T.Ecx.map (aeval a).toRingHom).ExactAt j := by
  cases j with
  | zero =>
    rw [exactRel_zero_iff]
    constructor
    · intro hsurj z hz
      exact exact_zero_of_transpose (T.Na a 0) hsurj z ((T.Ecx_map_δ_apply a 0 z).symm.trans hz)
    · intro hinj z
      have := exact_succ_of_transpose (T.Na a 0)ᵀ (0 : Matrix (Fin 0) (Fin (T.dU 0)) F)
        (fun z hz ↦ ⟨0, by
          rw [transpose_transpose] at hz
          have := hinj z ((T.Ecx_map_δ_apply a 0 z).trans hz)
          rw [this]; exact mulVec_zero _⟩) z (by ext i; exact i.elim0)
      exact this
  | succ j =>
    rw [exactRel_succ_iff]
    constructor
    · intro hex z hz
      obtain ⟨y, hy⟩ := exact_succ_of_transpose (T.Na a j) (T.Na a (j + 1)) hex z
        ((T.Ecx_map_δ_apply a (j + 1) z).symm.trans hz)
      exact ⟨y, (T.Ecx_map_δ_apply a j y).trans hy⟩
    · intro hE z hz
      refine exact_succ_of_transpose (T.Na a (j + 1))ᵀ (T.Na a j)ᵀ (fun z hz ↦ ?_) z hz
      rw [transpose_transpose] at hz
      obtain ⟨y, hy⟩ := hE z ((T.Ecx_map_δ_apply a (j + 1) z).trans hz)
      exact ⟨y, by rw [transpose_transpose, ← T.Ecx_map_δ_apply a j y]; exact hy⟩

/-- In particular `6μ(U_F, ∂(a)) ≥ 6n` if and only if `H^j(ℰ(a)) = 0` for all `j < n`. -/
theorem bound_iff_exactAt (a : Fin (rk G T) → F) (n : ℕ) :
    Bound (chiA G T a) (T.faceSp F univ) ⊥ (6 * n) ↔
      ∀ j < n, (T.Ecx.map (aeval a).toRingHom).ExactAt j := by
  constructor
  · intro h j hj
    exact (exactRel_iff_exactAt a j).mp (h j (by omega))
  · intro h j hj
    exact (exactRel_iff_exactAt a j).mpr (h j (by omega))

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
