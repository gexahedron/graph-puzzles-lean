module

public import GraphPuzzles.CompatibleDecompositions.LocalCharge

@[expose] public section

/-!
# Every component of `Γ` has a charge

This is the case analysis in the proof of Lemma 6.2.  Triangle components, paths and even
cycles satisfy `6μ(𝒞_C) ≥ W_C` by Lemma 3.2, Proposition 3.3 and Proposition 3.4 (for paths and
even cycles with the enlarged weights `w̃ ≥ w`), which gives Case 1.  For an odd cycle of
length `2m + 1 ≥ 5` the input is `OddLocal`: either `6μ(𝒞_C) ≥ W_C` (Case 1), or the cycle is
aligned, `6μ(𝒞_C) ≥ 6m`, and `m ≥ 4` (Case 2) or `m = 3` and `χ(u) = 0` (Case 3).  `OddLocal`
is what Proposition 4.1 together with Propositions 5.2 and 5.3 provides (`OddFinal.lean`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Classical

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The conclusion of Sections 4 and 5 for an odd cycle `C` of length `2m + 1 ≥ 5` with local
complex `Y`, in the form used in the proof of Lemma 6.2. -/
def OddLocal (χ : Fnl F α) (C : Finset α) (m : ℕ) (Y : Submodule F (Ch F α)) : Prop :=
  Bound χ Y ⊥ (∑ i ∈ C, (gpot (χ i)).card) ∨
    ∃ c : Fin 3 → F, c 0 ≠ 0 ∧ (∀ i ∈ C, ∃ t : F, χ i = t • c) ∧ Bound χ Y ⊥ (6 * m) ∧
      (4 ≤ m ∨ (m = 3 ∧ ∑ a, c a = 0))

theorem charge_of_oddLocal [CharP F 2] {χ : Fnl F α} {C : Finset α} {m : ℕ}
    {Y : Submodule F (Ch F α)} (hC : C.card = 2 * m + 1) (h : OddLocal χ C m Y) :
    ∃ n, Charge χ Y C n := by
  rcases h with hB | ⟨c, hc, hal, hB, hm⟩
  · exact ⟨_, charge_of_weights (fun i ↦ (gpot (χ i)).card) hB (fun i ↦ gpot (χ i))
      (fun i _ ↦ genBy_gpot χ i) (fun i _ ↦ le_rfl)⟩
  · rcases hm with hm | ⟨rfl, hu⟩
    · refine ⟨_, charge_aligned hB c hc hal {c 1 / c 0, c 2 / c 0} (aligned_gen_two c hc) ?_⟩
      have := card_le_two (a := c 1 / c 0) (b := c 2 / c 0)
      omega
    · refine ⟨_, charge_aligned hB c hc hal {c 1 / c 0} (aligned_gen_one c hc hu) ?_⟩
      rw [card_singleton]; omega

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {T : TransitionSystem G}

namespace TransitionSystem

/-- **Claim (6.3).**  Every component of `Γ` has a charge, given `χ_i(u) = 0` at the triangular
positions and the odd-cycle input. -/
theorem exists_charge [CharP F 2] (χ : Fnl F E)
    (htri : ∀ e, T.IsTriangleComponent (T.comp e) → ∀ i ∈ T.comp e, ∑ a, χ i a = 0)
    (hodd : ∀ e, T.IsCycleComp e → Odd (T.comp e).card → 5 ≤ (T.comp e).card →
      OddLocal χ (T.comp e) ((T.comp e).card / 2) (T.faceSp F (T.comp e)))
    (e : E) : ∃ n, Charge χ (T.faceSp F (T.comp e)) (T.comp e) n := by
  by_cases ht : T.IsTriangleComponent (T.comp e)
  · -- triangle components (Lemma 3.2)
    rw [faceSp_eq_triSp F ht]
    exact ⟨_, charge_of_weights (fun i ↦ wtri (χ i)) (lemma_tri_local χ ht.1.le)
      (fun i ↦ gtri (χ i)) (fun i hi ↦ genBy_gtri χ i (htri e ht i hi))
      (fun i hi ↦ card_gtri_le_wtri _ (htri e ht i hi))⟩
  by_cases hcyc : T.IsCycleComp e
  · by_cases hev : Even (T.comp e).card
    · -- even cycles (Proposition 3.4)
      have h4 : 4 ≤ (T.comp e).card := by
        have := three_le_card_comp_of_cycle T hcyc
        obtain ⟨k, hk⟩ := hev
        omega
      rw [faceSp_eq_evenSp F hcyc hev]
      exact ⟨_, charge_of_weights (fun i ↦ wt (χ i))
        (prop_cycles_ii χ (isCyc_comp e hcyc h4) hev) (fun i ↦ gpot (χ i))
        (fun i _ ↦ genBy_gpot χ i) (fun i _ ↦ card_gpot_le_wt _)⟩
    · -- odd cycles
      have hodd' : Odd (T.comp e).card := Nat.not_even_iff_odd.mp hev
      have h5 : 5 ≤ (T.comp e).card := by
        have h3 := three_le_card_comp_of_cycle T hcyc
        have hne3 : (T.comp e).card ≠ 3 := fun h3' ↦ ht (isTriangleComponent_of_cycle T hcyc h3')
        obtain ⟨k, hk⟩ := hodd'
        omega
      refine charge_of_oddLocal ?_ (hodd e hcyc hodd' h5)
      obtain ⟨k, hk⟩ := hodd'
      omega
  · -- paths (Proposition 3.3)
    obtain ⟨L, hL, hLC, hadj⟩ := exists_path_listing (T := T) e hcyc
    rw [faceSp_eq_pathCx F hcyc hL hLC hadj]
    have hB := (prop_paths χ L hL).1
    rw [wsum_eq_sum χ L hL, hLC] at hB
    exact ⟨_, charge_of_weights (fun i ↦ wt (χ i)) hB (fun i ↦ gpot (χ i))
      (fun i _ ↦ genBy_gpot χ i) (fun i _ ↦ card_gpot_le_wt _)⟩

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
