module

public import GraphPuzzles.CompatibleDecompositions.Wedges

@[expose] public section

/-!
# Lemma 3.1: triangle components

On a triangle component at most one position is selected (Definition 2.2 (ii)), so its local
complex is `F ⊕ D_x ⊕ D_y ⊕ D_z`.  At a triangular position `χ_i(u) = 0`, and the weight
`w_i = 2 - rk{p + ⟨u⟩ : χ_i(p) = 0}` takes the values `0` (`χ_i = 0`), `1` (`χ_i ≠ 0` vanishes
on some palette) and `2` (otherwise); `wtri` is this case form.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The local complex of a triangle component `V`: faces with at most one selected position. -/
def triSp (V : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ I p, I ⊆ V ∧ I.card ≤ 1 ∧ T = wedge I p}

open Classical in
/-- The weight at a triangular position. -/
noncomputable def wtri (c : Fin 3 → F) : ℕ :=
  if c = 0 then 0 else if ∃ p : Palette, ev c (pc p) = 0 then 1 else 2

theorem wtri_le (c : Fin 3 → F) : wtri c ≤ 2 := by
  unfold wtri; split_ifs <;> omega

theorem wtri_zero : wtri (0 : Fin 3 → F) = 0 := by simp [wtri]

theorem vecAt_mem_triSp {V : Finset α} {x : α} (hx : x ∈ V) (v : Fin 3 → F) :
    vecAt x v ∈ (triSp V : Submodule F (Ch F α)) := by
  have : (dsp {x} : Submodule F (Ch F α)) ≤ triSp V := by
    rw [dsp_eq_span_palAt, span_le]
    rintro _ ⟨q, rfl⟩
    refine subset_span ⟨{x}, fun _ ↦ q, singleton_subset_iff.mpr hx, by simp, ?_⟩
    rw [wedge_singleton]
  exact this (vecAt_isDsp x v)

/-- **Lemma 3.1** (`lem:tri-local`): for a triangle component `Δ`, `6μ(𝒞_Δ) ≥ W_Δ`. -/
theorem lemma_tri_local (χ : Fnl F α) {V : Finset α} (hV : V.card ≤ 3) :
    Bound χ (triSp V) ⊥ (∑ i ∈ V, wtri (χ i)) := by
  by_cases hall : ∀ i ∈ V, χ i = 0
  · rw [sum_eq_zero fun i hi ↦ by rw [hall i hi, wtri_zero]]; exact bound_zero χ _ _
  push Not at hall
  obtain ⟨x, hx, hχ⟩ := hall
  have hW : ∑ i ∈ V, wtri (χ i) ≤ 6 := by
    calc ∑ i ∈ V, wtri (χ i) ≤ ∑ _i ∈ V, 2 := sum_le_sum fun i _ ↦ wtri_le _
      _ = 2 * V.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 6 := by omega
  intro j hj
  obtain rfl : j = 0 := by omega
  intro z _ hz _
  obtain ⟨v, hv⟩ := exists_ev_eq_one hχ
  refine ⟨z (fun _ ↦ none) • vecAt x v, smul_mem _ _ (vecAt_mem_triSp hx v), ?_⟩
  rw [map_smul, bd_vecAt, hv, one_smul, ← eq_smul_one_of_isHom_zero hz, sub_self]
  exact zero_mem _

end CompatibleDecompositions
end GraphPuzzles
