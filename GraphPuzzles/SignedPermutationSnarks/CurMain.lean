module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Lemma 2.10: nowhere-zero flows of the model and closed current systems

`cur φ b j` is the current through the gap `j` of the rim `b`: for `j > 0` it is the contribution
of the rim edge `inl (b, j - 1)` at its end `0`, and `cur φ b 0` is the negative of the
contribution of the closing edge at the position `0`. Conversely `flow` is the flow of a closed
current system.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Cur

open LoopMultigraph SignedFlowSix RemovableCircuits

variable {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (neg : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Bool)

/-- The sign of an edge of the model in `𝔽₅`. -/
def sgE (neg : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Bool)
    (e : (Bool × Fin (m + 1)) ⊕ Fin (m + 1)) : ZMod 5 := if neg e then -1 else 1

/-- (F1) in the model. -/
theorem ends_eq {φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5}
    (hφ : IsFlowIn (model π neg) φ) (e : (Bool × Fin (m + 1)) ⊕ Fin (m + 1)) :
    φ e 1 = -(sgE neg e) * φ e 0 := hφ.ends e

theorem mul_ne : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide

/-- The sum at a vertex of the first rim. -/
theorem sum_false (φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5) (i : Fin (m + 1)) :
    sumAtIn (model π neg) φ (false, i) =
      φ (.inl (false, i)) 0 + φ (.inl (false, (finRotate (m + 1)).symm i)) 1 + φ (.inr i) 0 := by
  have h : ∀ j, (finRotate (m + 1) j = i) = (j = (finRotate (m + 1)).symm i) := fun j ↦
    propext (Equiv.eq_symm_apply _).symm
  change (∑ h ∈ (Finset.univ : Finset (((Bool × Fin (m + 1)) ⊕ Fin (m + 1)) × Fin 2)).filter
    (fun h ↦ (permGraph π).endAt h.1 h.2 = (false, i)), φ h.1 h.2) = _
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [-finRotate_apply, -finRotate_symm_apply, permGraph, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, h]
  ring

/-- The sum at a vertex of the second rim. -/
theorem sum_true (φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5) (i : Fin (m + 1)) :
    sumAtIn (model π neg) φ (true, i) =
      φ (.inl (true, i)) 0 + φ (.inl (true, (finRotate (m + 1)).symm i)) 1 +
        φ (.inr (π.symm i)) 1 := by
  have h : ∀ j, (finRotate (m + 1) j = i) = (j = (finRotate (m + 1)).symm i) := fun j ↦
    propext (Equiv.eq_symm_apply _).symm
  have h' : ∀ j, (π j = i) = (j = π.symm i) := fun j ↦ propext (Equiv.eq_symm_apply _).symm
  change (∑ h ∈ (Finset.univ : Finset (((Bool × Fin (m + 1)) ⊕ Fin (m + 1)) × Fin 2)).filter
    (fun h ↦ (permGraph π).endAt h.1 h.2 = (true, i)), φ h.1 h.2) = _
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp [-finRotate_apply, -finRotate_symm_apply, permGraph, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib, h, h']
  ring

theorem closing_eq (b : Bool) :
    sg (closingSign neg b) = if neg (.inl (b, Fin.last m)) then -1 else 1 := by
  have : (∃ i : Fin (m + 1), i.val + 1 = m + 1 ∧ neg (.inl (b, i)) = true) ↔
      neg (.inl (b, Fin.last m)) = true := by
    constructor
    · rintro ⟨i, hi, h⟩
      have : i = Fin.last m := Fin.ext (by simpa using hi)
      rwa [← this]
    · exact fun h ↦ ⟨Fin.last m, by simp, h⟩
  unfold closingSign
  simp only [this]
  split_ifs <;> simp [sg]

variable {neg}

/-- A closed sequence of currents along a rim in cut form. -/
theorem rim_step (hc : InCutForm neg) (b : Bool) (X : ℕ → ZMod 5)
    (h0 : X 0 = sg (closingSign neg b) * X (m + 1)) (j : Fin (m + 1)) :
    sgE neg (.inl (b, j)) * X (j.val + 1) =
      X (finRotate (m + 1) j).val := by
  change (if neg (.inl (b, j)) then -1 else 1) * _ = _
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · rw [hc b k.castSucc (by simp)]
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last k).ne]
    simp
  · rw [closing_eq] at h0
    simp [h0]

/-- The currents of a flow. -/
def cur (φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5) (b : Bool) : ℕ → ZMod 5
  | 0 => -φ (.inl (b, Fin.last m)) 1
  | j + 1 => if h : j < m + 1 then φ (.inl (b, ⟨j, h⟩)) 0 else 0

theorem cur_succ (φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5) (b : Bool)
    (i : Fin (m + 1)) : cur φ b (i.val + 1) = φ (.inl (b, i)) 0 := by
  simp only [cur, i.isLt, ↓reduceDIte, Fin.eta]

/-- The contributions at the ends `0` given by two sequences of currents. -/
def flow₀ (x y : ℕ → ZMod 5) : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → ZMod 5
  | .inl (false, i) => x (i.val + 1)
  | .inl (true, i) => y (i.val + 1)
  | .inr i => x i.val - x (i.val + 1)

/-- The flow of two sequences of currents. -/
def flow (neg : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Bool) (x y : ℕ → ZMod 5)
    (e : (Bool × Fin (m + 1)) ⊕ Fin (m + 1)) : Fin 2 → ZMod 5 :=
  ![flow₀ x y e, -(sgE neg e) * flow₀ x y e]

theorem rkA_eq (i : Fin (m + 1)) : (modelStrip π neg).rkA i = i.val := by
  simp [Strip.rkA, modelStrip]

theorem rkB_eq (i : Fin (m + 1)) : (modelStrip π neg).rkB i = (π i).val := by
  have h := (modelStrip π neg).perm.nodup_iff.mp (modelStrip π neg).nodup
  have := h.idxOf_getElem (π i).val (by simpa [modelStrip] using Nat.le_of_lt_succ (π i).isLt)
  simpa [Strip.rkB, modelStrip] using this

theorem len_eq : (modelStrip π neg).len = m + 1 := by
  simp [Strip.len, modelStrip]

theorem rho_eq (i : Fin (m + 1)) :
    sg ((modelStrip π neg).ρ i) = -sgE neg (.inr i) := by
  change sg (if neg (.inr i) = true then 1 else -1) = -(if neg (.inr i) = true then -1 else 1)
  split_ifs <;> simp [sg]

/-- `cur` along a rim. -/
theorem cur_closed {φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5}
    (hφ : IsFlowIn (model π neg) φ) (b : Bool) :
    cur φ b 0 = sg (closingSign neg b) * cur φ b (m + 1) := by
  have h := ends_eq π neg hφ (.inl (b, Fin.last m))
  have h1 := cur_succ φ b (Fin.last m)
  rw [Fin.val_last] at h1
  rw [h1, closing_eq]
  change -φ (.inl (b, Fin.last m)) 1 = _
  rw [h]
  change -(-(if neg (.inl (b, Fin.last m)) = true then -1 else 1) * _) = _
  ring

theorem cur_back (hc : InCutForm neg)
    {φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5}
    (hφ : IsFlowIn (model π neg) φ) (b : Bool) (i : Fin (m + 1)) :
    φ (.inl (b, (finRotate (m + 1)).symm i)) 1 = -cur φ b i.val := by
  have h := rim_step hc b (cur φ b) (cur_closed π hφ b) ((finRotate (m + 1)).symm i)
  rw [cur_succ, Equiv.apply_symm_apply] at h
  rw [← h, ends_eq π neg hφ]
  ring

theorem sgn_ne (e : (Bool × Fin (m + 1)) ⊕ Fin (m + 1)) :
    sgE neg e ≠ 0 := by
  unfold sgE
  split_ifs <;> decide

theorem forward (hc : InCutForm neg) (h : HasF5Flow (model π neg)) :
    (modelStrip π neg).Closed (closingSign neg false) (closingSign neg true) := by
  obtain ⟨(φ : (Bool × Fin (m + 1)) ⊕ Fin (m + 1) → Fin 2 → ZMod 5), hφ, hnz'⟩ := h
  have hnz : ∀ e : (Bool × Fin (m + 1)) ⊕ Fin (m + 1), φ e 0 ≠ 0 := hnz'
  have hne : ∀ b j, j ≤ m + 1 → cur φ b j ≠ 0 := by
    intro b j hj
    rcases j with _ | j
    · have h := ends_eq π neg hφ (.inl (b, Fin.last m))
      change -φ (.inl (b, Fin.last m)) 1 ≠ 0
      rw [h]
      exact neg_ne_zero.mpr (mul_ne _ _ (neg_ne_zero.mpr (sgn_ne _)) (hnz _))
    · rw [cur_succ φ b ⟨j, hj⟩]
      exact hnz _
  have hA : ∀ i : Fin (m + 1), cur φ false (i.val + 1) - cur φ false i.val = -φ (.inr i) 0 := by
    intro i
    have h := (sum_false π neg φ i).symm.trans (hφ.vertex (false, i))
    rw [cur_back π hc hφ, ← cur_succ φ false i] at h
    linear_combination h
  have hB : ∀ i : Fin (m + 1),
      cur φ true ((π i).val + 1) - cur φ true (π i).val = -φ (.inr i) 1 := by
    intro i
    have h := (sum_true π neg φ (π i)).symm.trans (hφ.vertex (true, π i))
    rw [cur_back π hc hφ, ← cur_succ φ true (π i), Equiv.symm_apply_apply] at h
    linear_combination h
  refine ⟨cur φ false, cur φ true, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [len_eq]; exact hne false
  · rw [len_eq]; exact hne true
  · intro i _
    rw [rkA_eq, rkB_eq, hA, hB, rho_eq, ends_eq π neg hφ]
    ring
  · intro i _
    rw [rkA_eq, ← sub_ne_zero, hA]
    exact neg_ne_zero.mpr (hnz _)
  · rw [len_eq]; exact cur_closed π hφ false
  · rw [len_eq]; exact cur_closed π hφ true

theorem backward (hc : InCutForm neg)
    (h : (modelStrip π neg).Closed (closingSign neg false) (closingSign neg true)) :
    HasF5Flow (model π neg) := by
  obtain ⟨x, y, hcs, hx, hy⟩ := h
  rw [len_eq] at hx hy
  have hmem : ∀ i : Fin (m + 1), i ∈ (modelStrip π neg).α := fun i ↦ by simp [modelStrip]
  refine ⟨flow neg x y, ⟨?_, ?_⟩, ?_⟩
  · intro e
    rfl
  · rintro ⟨b, i⟩
    cases b
    · have h := rim_step hc false x hx ((finRotate (m + 1)).symm i)
      rw [Equiv.apply_symm_apply] at h
      refine (sum_false π neg _ i).trans ?_
      simp only [flow, flow₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -h
    · have h := rim_step hc true y hy ((finRotate (m + 1)).symm i)
      rw [Equiv.apply_symm_apply] at h
      have h2 := hcs.ratio (π.symm i) (hmem _)
      rw [rkA_eq, rkB_eq, rho_eq, Equiv.apply_symm_apply] at h2
      refine (sum_true π neg _ i).trans ?_
      simp only [flow, flow₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -h + h2
  · rintro (⟨b, i⟩ | i)
    · have hi : i.val + 1 ≤ (modelStrip π neg).len := by rw [len_eq]; exact i.isLt
      cases b
      · exact hcs.x_ne _ hi
      · exact hcs.y_ne _ hi
    · have h := hcs.step i (hmem i)
      rw [rkA_eq] at h
      exact sub_ne_zero.mpr h.symm

/-- **Lemma 2.10.** -/
theorem currentsStatement : CurrentsStatement := by
  intro n π neg hn hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨forward π hc, backward π hc⟩

end Cur
end SignedPermutationSnarks
end GraphPuzzles
