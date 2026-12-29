module

public import GraphPuzzles.SignedPermutationSnarks.ColStrip

@[expose] public section

/-!
# Proper `3`-edge-colourings of the model display and of its strip; Lemma 2.3 (b)
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Col

open LoopMultigraph SignedFlowSix RemovableCircuits

/-- **Lemma 2.3 (b).** -/
theorem structBStatement : StructBStatement := by
  intro ι _ T hn hT
  have hodd : Odd T.len := Nat.not_even_iff_odd.mp fun h ↦ hT (colourable_of_even T h)
  have h3 : T.len ≠ 3 := fun h ↦ hT (colourable_of_three T h)
  refine ⟨hodd, ?_, fun i j h ↦ hT (colourable_of_commonAdj T hodd hn h.1 h.2)⟩
  obtain ⟨m, hm⟩ := hodd
  omega

/-- The cyclic predecessor of a position. -/
def prev {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩

theorem rotate_eq_iff {n : ℕ} (i j : Fin n) : finRotate n i = j ↔ i = prev j := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hi := i.isLt
    have hj := j.isLt
    have e : (finRotate (m + 1) i).val = (i.val + 1) % (m + 1) := by
      rw [finRotate_apply, Fin.val_add]
      simp
    rw [Fin.ext_iff, Fin.ext_iff, e]
    simp only [prev]
    rw [succ_mod hi, pred_mod hj]
    split_ifs <;> omega

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool)

theorem len_model : (modelStrip π neg).len = n := List.length_finRange

theorem rkA_model (i : Fin n) : (modelStrip π neg).rkA i = i := by
  simp [Strip.rkA, modelStrip]

theorem rkB_model (i : Fin n) : (modelStrip π neg).rkB i = π i := by
  have h := ((List.nodup_finRange n).map π.symm.injective).idxOf_getElem (π i).val (by simp)
  simpa [Strip.rkB, modelStrip] using h

/-- The three colours at a vertex are different. -/
def Tri (a b c : Fin 3) : Prop := a ≠ b ∧ c ≠ a ∧ c ≠ b

/-- The edge ends at the vertex `(false, i)`. -/
theorem ends_false (h : ((Bool × Fin n) ⊕ Fin n) × Fin 2) (i : Fin n) :
    (permGraph π).endAt h.1 h.2 = (false, i) ↔
      h = (.inl (false, i), 0) ∨ h = (.inl (false, prev i), 1) ∨ h = (.inr i, 0) := by
  obtain ⟨⟨b, k⟩ | k, s⟩ := h <;> fin_cases s <;>
    simp [-finRotate_apply, permGraph, rotate_eq_iff]

/-- The edge ends at the vertex `(true, π i)`. -/
theorem ends_true (h : ((Bool × Fin n) ⊕ Fin n) × Fin 2) (i : Fin n) :
    (permGraph π).endAt h.1 h.2 = (true, π i) ↔
      h = (.inl (true, π i), 0) ∨ h = (.inl (true, prev (π i)), 1) ∨ h = (.inr i, 1) := by
  obtain ⟨⟨b, k⟩ | k, s⟩ := h <;> fin_cases s <;>
    simp [-finRotate_apply, permGraph, rotate_eq_iff]

/-- A colouring of the model is proper if and only if the three colours at every vertex are
different. -/
theorem proper_iff (col : (Bool × Fin n) ⊕ Fin n → Fin 3) :
    (model π neg).IsProperEdgeColouring col ↔
      ∀ i, Tri (col (.inl (false, i))) (col (.inl (false, prev i))) (col (.inr i)) ∧
        Tri (col (.inl (true, π i))) (col (.inl (true, prev (π i)))) (col (.inr i)) := by
  constructor
  · intro H i
    have K : ∀ (h h' : ((Bool × Fin n) ⊕ Fin n) × Fin 2) (v : Bool × Fin n), h ≠ h' →
        (permGraph π).endAt h.1 h.2 = v → (permGraph π).endAt h'.1 h'.2 = v →
        col h.1 ≠ col h'.1 := fun h h' v hne e e' ↦ H h h' hne (e.trans e'.symm)
    have F := fun h h' hne e e' ↦
      K h h' (false, i) hne ((ends_false π h i).mpr e) ((ends_false π h' i).mpr e')
    have G := fun h h' hne e e' ↦
      K h h' (true, π i) hne ((ends_true π h i).mpr e) ((ends_true π h' i).mpr e')
    exact ⟨⟨F (.inl (false, i), 0) (.inl (false, prev i), 1) (by simp) (by simp) (by simp),
        F (.inr i, 0) (.inl (false, i), 0) (by simp) (by simp) (by simp),
        F (.inr i, 0) (.inl (false, prev i), 1) (by simp) (by simp) (by simp)⟩,
      ⟨G (.inl (true, π i), 0) (.inl (true, prev (π i)), 1) (by simp) (by simp) (by simp),
        G (.inr i, 1) (.inl (true, π i), 0) (by simp) (by simp) (by simp),
        G (.inr i, 1) (.inl (true, prev (π i)), 1) (by simp) (by simp) (by simp)⟩⟩
  · intro H (h : ((Bool × Fin n) ⊕ Fin n) × Fin 2) (h' : ((Bool × Fin n) ⊕ Fin n) × Fin 2) hne e
    change col h.1 ≠ col h'.1
    change (permGraph π).endAt h.1 h.2 = (permGraph π).endAt h'.1 h'.2 at e
    obtain ⟨⟨b, k⟩, hv⟩ : ∃ v, (permGraph π).endAt h'.1 h'.2 = v := ⟨_, rfl⟩
    rw [hv] at e
    cases b with
    | false =>
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := H k
      replace e := (ends_false π h k).mp e
      replace hv := (ends_false π h' k).mp hv
      rcases e with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | assumption
        | exact Ne.symm ‹_›
    | true =>
      obtain ⟨i, rfl⟩ := π.surjective k
      obtain ⟨-, h1, h2, h3⟩ := H i
      replace e := (ends_true π h i).mp e
      replace hv := (ends_true π h' i).mp hv
      rcases e with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hne
        | assumption
        | exact Ne.symm ‹_›

/-- Proper `3`-edge-colourings of the model and of its strip. -/
theorem modelColourStatement : ModelColourStatement := by
  intro n π neg _
  constructor
  · rintro ⟨col, H⟩
    replace H := (proper_iff π neg col).mp H
    refine ⟨fun k ↦ if h : k < n then col (.inl (false, ⟨k, h⟩)) else 0,
      fun k ↦ if h : k < n then col (.inl (true, ⟨k, h⟩)) else 0, fun i ↦ col (.inr i),
      fun i _ ↦ ?_⟩
    have hm : ∀ j : Fin n, (j.val + n - 1) % n < n := fun j ↦ Nat.mod_lt _ j.pos
    simp only [rkA_model, rkB_model, len_model, hm, Fin.is_lt, ↓reduceDIte]
    exact H i
  · rintro ⟨cA, cB, cS, H⟩
    refine ⟨fun e ↦ match e with
      | .inl (false, i) => cA i
      | .inl (true, i) => cB i
      | .inr i => cS i, (proper_iff π neg _).mpr fun i ↦ ?_⟩
    have h := H i (List.mem_finRange i)
    simp only [rkA_model, rkB_model, len_model] at h
    exact h

end Col
end SignedPermutationSnarks
end GraphPuzzles
