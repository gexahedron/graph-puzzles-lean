module

public import GraphPuzzles.FrankPermutation.MatchingStatementsGrid
public import Mathlib.Algebra.BigOperators.Intervals
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Windows (Section 9.2 of *Graph Puzzles IV.9*)

A staircase is given by the sequence `h` of the lengths of its horizontal steps and the sequence
`v` of the lengths of its vertical steps. The staircase of the partner slot in the half-turned frame
is the same staircase traversed backwards.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Window

/-- The width of a staircase after its horizontal steps `0, …, j`. -/
def width (h : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range (j + 1), h i

/-- The step that contains the slot with number `t`. -/
def idx (h : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter fun j ↦ width h j ≤ t).card

variable {h h' v v' : ℕ → ℕ}

theorem width_mono (h : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) : width h i ≤ width h j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem lt_width (hp : ∀ i, 1 ≤ h i) (j : ℕ) : j < width h j := by
  induction j with
  | zero =>
    have := hp 0
    simp only [width, zero_add, Finset.sum_range_one]
    omega
  | succ j ih =>
    have e : width h (j + 1) = width h j + h (j + 1) := Finset.sum_range_succ _ _
    have := hp (j + 1)
    omega

theorem idx_eq (hp : ∀ i, 1 ≤ h i) {t j : ℕ} (h1 : ∀ i < j, width h i ≤ t)
    (h2 : t < width h j) : idx h t = j := by
  have e : ((Finset.range (t + 1)).filter fun j ↦ width h j ≤ t) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hi⟩
      by_contra hc
      have := width_mono h (Nat.le_of_not_lt hc)
      omega
    · intro hi
      have := h1 i hi
      have := lt_width hp i
      omega
  rw [idx, e, Finset.card_range]

theorem idx_spec (hp : ∀ i, 1 ≤ h i) (t : ℕ) :
    (∀ i < idx h t, width h i ≤ t) ∧ t < width h (idx h t) := by
  classical
  have ex : ∃ j, t < width h j := ⟨t, lt_width hp t⟩
  have e : idx h t = Nat.find ex :=
    idx_eq hp (fun i hi ↦ Nat.le_of_not_lt (Nat.find_min ex hi)) (Nat.find_spec ex)
  rw [e]
  exact ⟨fun i hi ↦ Nat.le_of_not_lt (Nat.find_min ex hi), Nat.find_spec ex⟩

/-- Widths of the staircase traversed backwards. -/
theorem width_reverse {j : ℕ} (hh : ∀ k ≤ j, h' k = h (j - k)) :
    ∀ k ≤ j, width h' k + ∑ i ∈ Finset.range (j - k), h i = width h j := by
  intro k
  induction k with
  | zero =>
    intro _
    have e : width h j = ∑ i ∈ Finset.range j, h i + h j := Finset.sum_range_succ _ _
    have := hh 0 (Nat.zero_le _)
    simp only [width, Nat.sub_zero, zero_add, Finset.sum_range_one] at *
    omega
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have e : width h' (k + 1) = width h' k + h' (k + 1) := Finset.sum_range_succ _ _
    have e2 : j - k = (j - (k + 1)) + 1 := by omega
    rw [e2, Finset.sum_range_succ] at h1
    have := hh (k + 1) hk
    omega

/-- The window traversed backwards. -/
theorem reverse (hp : ∀ i, 1 ≤ h i) (hp' : ∀ i, 1 ≤ h' i) {q i j : ℕ} (hi : i < h 0)
    (hj : idx h (q + i) = j) (hh : ∀ k ≤ j, h' k = h (j - k))
    (hv : ∀ k < j, v' k = v (j - 1 - k)) :
    width h j - 1 - (q + i) < h' 0 ∧
      idx h' (q + (width h j - 1 - (q + i))) = j ∧
      width h' j - 1 - (q + (width h j - 1 - (q + i))) = i ∧
      ∑ k ∈ Finset.range j, v' k = ∑ k ∈ Finset.range j, v k := by
  obtain ⟨s1, s2⟩ := idx_spec hp (q + i)
  rw [hj] at s1 s2
  have wj : width h' j = width h j := by
    have := width_reverse hh j le_rfl
    simpa using this
  refine ⟨?_, idx_eq hp' ?_ ?_, ?_, ?_⟩
  · have e : width h j = ∑ i ∈ Finset.range j, h i + h j := Finset.sum_range_succ _ _
    have h0 := hh 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h0
    have : ∑ i ∈ Finset.range j, h i ≤ q + i := by
      rcases j with _ | j
      · simp
      · exact s1 j (Nat.lt_succ_self j)
    omega
  · intro k hk
    have h1 := width_reverse hh k hk.le
    have h2 : h 0 ≤ ∑ i ∈ Finset.range (j - k), h i :=
      Finset.single_le_sum (f := h) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega
  · omega
  · omega
  · rw [← Finset.sum_range_reflect v j]
    exact Finset.sum_congr rfl fun k hk ↦ hv k (Finset.mem_range.1 hk)

variable {n : ℕ}

/-- The common part of the two halves of the statement: `σ` is one step of the staircase, `e` names
an edge by its other end, and `σ'`, `H'`, `V'` belong to the half-turned frame. -/
theorem core (σ σ' e : Equiv.Perm (Fin n)) (H V H' V' : Fin n → ℕ) (hH : ∀ y, 1 ≤ H y)
    (hσ : ∀ y, σ' (e (σ y)) = e y) (hH' : ∀ y, H' (e y) = H y)
    (hV' : ∀ y, V' (e (σ y)) = V y) (x : Fin n) {q i j : ℕ} (hi : i < H x)
    (hj : idx (fun k ↦ H ((σ ^ k) x)) (q + i) = j) :
    let i' := width (fun k ↦ H ((σ ^ k) x)) j - 1 - (q + i)
    let h' := fun k ↦ H' ((σ' ^ k) (e ((σ ^ j) x)))
    i' < H' (e ((σ ^ j) x)) ∧ idx h' (q + i') = j ∧ width h' j - 1 - (q + i') = i ∧
      ∑ k ∈ Finset.range j, V' ((σ' ^ k) (e ((σ ^ j) x))) =
        ∑ k ∈ Finset.range j, V ((σ ^ k) x) ∧
      (σ' ^ j) (e ((σ ^ j) x)) = e x := by
  intro i' h'
  have hpow : ∀ k ≤ j, (σ' ^ k) (e ((σ ^ j) x)) = e ((σ ^ (j - k)) x) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have e2 : j - k = (j - (k + 1)) + 1 := by omega
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), e2, pow_succ', Equiv.Perm.mul_apply, hσ]
  have hp' : ∀ k, 1 ≤ h' k := by
    intro k
    have := hH' (e.symm ((σ' ^ k) (e ((σ ^ j) x))))
    rw [Equiv.apply_symm_apply] at this
    change 1 ≤ H' _
    rw [this]
    exact hH _
  have key := reverse (h := fun k ↦ H ((σ ^ k) x)) (h' := h') (v := fun k ↦ V ((σ ^ k) x))
    (v' := fun k ↦ V' ((σ' ^ k) (e ((σ ^ j) x)))) (fun _ ↦ hH _) hp' (q := q) (i := i)
    (by simpa using hi) hj
    (fun k hk ↦ by
      change H' _ = H _
      rw [hpow k hk, hH'])
    (fun k hk ↦ by
      have e2 : j - k = (j - 1 - k) + 1 := by omega
      rw [hpow k hk.le, e2, pow_succ', Equiv.Perm.mul_apply, hV'])
  refine ⟨by simpa [h'] using key.1, key.2.1, key.2.2.1, key.2.2.2, ?_⟩
  rw [hpow j le_rfl]
  simp

variable (D : StepData n)

theorem leftW_eq (x : Fin n) (j : ℕ) :
    D.leftW x j = width (fun k ↦ D.hl (((D.α⁻¹ * D.β) ^ k) x)) j := by
  rw [width, Finset.sum_range_succ', StepData.leftW, StepData.dd, add_comm]
  rfl

theorem idxW_eq (x : Fin n) (t : ℕ) :
    D.idxW x t = idx (fun k ↦ D.hl (((D.α⁻¹ * D.β) ^ k) x)) t := by
  simp only [StepData.idxW, idx, leftW_eq]

theorem idxE_eq (x : Fin n) (t : ℕ) :
    D.idxE x t = idx (fun k ↦ D.hl (((D.β * D.α) ^ k) x)) t := rfl

theorem half_hl (x : Fin n) : D.half.hl (D.α x) = D.hl x := by
  exact congrArg D.hl (D.α.symm_apply_apply x)

/-- The statement for west windows. -/
theorem west (hD : D.Valid) (x : Fin n) (i : ℕ) (hi : i < D.hl x) :
    (D.westPartner x i).2 < D.half.hl (D.westPartner x i).1 ∧
      D.half.westRise (D.westPartner x i).1 (D.westPartner x i).2 = D.westRise x i ∧
      D.half.westPartner (D.westPartner x i).1 (D.westPartner x i).2 = (x, i) := by
  obtain ⟨j, hj⟩ : ∃ j, D.idxW x (D.q + i) = j := ⟨_, rfl⟩
  have hj' := hj
  rw [idxW_eq] at hj'
  obtain ⟨k1, k2, k3, k4, k5⟩ := core (D.α⁻¹ * D.β) (D.half.α⁻¹ * D.half.β) D.α D.hl D.vl
    D.half.hl D.half.vl hD.hl_pos
    (fun y ↦ by
      change (D.α⁻¹⁻¹ * D.β⁻¹) (D.α ((D.α⁻¹ * D.β) y)) = D.α y
      simp)
    (half_hl D)
    (fun y ↦ by
      change D.vl (D.β⁻¹ (D.α ((D.α⁻¹ * D.β) y))) = D.vl y
      simp) x hi hj'
  have hP : D.westPartner x i = (D.α (D.lU x j), D.leftW x j - 1 - (D.q + i)) := by
    simp only [StepData.westPartner, hj]
  rw [← leftW_eq D x j] at k1 k2 k3
  have hq : D.half.q = D.q := rfl
  have hI : D.half.idxW (D.α (D.lU x j)) (D.half.q + (D.leftW x j - 1 - (D.q + i))) = j := by
    rw [idxW_eq, hq]
    exact k2
  rw [hP]
  refine ⟨k1, ?_, ?_⟩
  · simp only [StepData.westRise, hI, hj]
    exact k4
  · simp only [StepData.westPartner, hI]
    refine Prod.ext ?_ ?_
    · change D.α⁻¹ (((D.half.α⁻¹ * D.half.β) ^ j) (D.α (((D.α⁻¹ * D.β) ^ j) x))) = x
      rw [k5]
      exact D.α.symm_apply_apply x
    · rw [leftW_eq D.half, hq]
      exact k3

/-- The statement for east windows. -/
theorem east (hD : D.Valid) (x : Fin n) (i : ℕ) (hi : i < D.hl x) :
    (D.eastPartner x i).2 < D.half.hl (D.eastPartner x i).1 ∧
      D.half.eastRise (D.eastPartner x i).1 (D.eastPartner x i).2 = D.eastRise x i ∧
      D.half.eastPartner (D.eastPartner x i).1 (D.eastPartner x i).2 = (x, i) := by
  obtain ⟨j, hj⟩ : ∃ j, D.idxE x (D.q + i) = j := ⟨_, rfl⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := core (D.β * D.α) (D.half.β * D.half.α) D.α D.hl
    (fun y ↦ D.vl (D.α y)) D.half.hl (fun y ↦ D.half.vl (D.half.α y)) hD.hl_pos
    (fun y ↦ by
      change (D.β⁻¹ * D.α⁻¹) (D.α ((D.β * D.α) y)) = D.α y
      simp)
    (half_hl D)
    (fun y ↦ by
      change D.vl (D.β⁻¹ (D.α⁻¹ (D.α ((D.β * D.α) y)))) = D.vl (D.α y)
      simp) x hi hj
  have hP : D.eastPartner x i = (D.α (D.lW x j), D.X x (j + 1) - 1 - (D.q + i)) := by
    simp only [StepData.eastPartner, hj]
  have hI : D.half.idxE (D.α (D.lW x j)) (D.half.q + (D.X x (j + 1) - 1 - (D.q + i))) = j := k2
  rw [hP]
  refine ⟨k1, ?_, ?_⟩
  · simp only [StepData.eastRise, hI, hj]
    exact k4
  · simp only [StepData.eastPartner, hI]
    refine Prod.ext ?_ k3
    change D.α⁻¹ (((D.half.β * D.half.α) ^ j) (D.α (((D.β * D.α) ^ j) x))) = x
    rw [k5]
    exact D.α.symm_apply_apply x

/-- Section 9.2: the partners of slots. -/
theorem windowStatement : WindowStatement :=
  fun _ D hD x i hi ↦ ⟨west D hD x i hi, east D hD x i hi⟩

end Window
end FrankPermutation
end GraphPuzzles
