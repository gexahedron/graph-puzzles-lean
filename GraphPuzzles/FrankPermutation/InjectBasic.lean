module

public import GraphPuzzles.FrankPermutation.MatchingStatementsGrid
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 9.2 of *Graph Puzzles IV.9*, part 1: staircases and good slots

Elementary properties of the staircases of a frame, the good slots, and the comparison of the west
and the east window of a good slot.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Inject

open StepData

/-! ### Counting the steps before a slot -/

/-- The number of values of a strictly increasing sequence that are at most `t`. -/
theorem card_eq_of {f : ℕ → ℕ} (hf : StrictMono f) {t j : ℕ} (h1 : ∀ i < j, f i ≤ t)
    (h2 : t < f j) : ((Finset.range (t + 1)).filter fun i ↦ f i ≤ t).card = j := by
  have : ((Finset.range (t + 1)).filter fun i ↦ f i ≤ t) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hc
      have := hf.monotone (not_lt.mp hc)
      omega
    · intro h
      have h3 := h1 i h
      have h4 : i ≤ f i := hf.le_apply
      exact ⟨by omega, h3⟩
  rw [this, Finset.card_range]

/-- The step that contains the slot with number `t`. -/
theorem exists_step {f : ℕ → ℕ} (hf : StrictMono f) (t : ℕ) :
    ∃ j, (∀ i < j, f i ≤ t) ∧ t < f j := by
  classical
  have hex : ∃ j, t < f j := ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) hf.le_apply⟩
  exact ⟨Nat.find hex, fun i hi ↦ not_lt.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

variable {n : ℕ} {D : StepData n}

theorem leftW_zero (x : Fin n) : D.leftW x 0 = D.hl x := by simp [leftW, dd]

theorem leftW_succ (x : Fin n) (j : ℕ) :
    D.leftW x (j + 1) = D.leftW x j + D.hl (D.lU x (j + 1)) := by
  simp only [leftW, dd, Finset.sum_range_succ]
  omega

theorem X_succ (x : Fin n) (j : ℕ) : D.X x (j + 1) = D.X x j + D.hl (D.lW x j) := by
  simp only [X, Finset.sum_range_succ]

theorem leftW_strictMono (h : D.Valid) (x : Fin n) : StrictMono (D.leftW x) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have := h.hl_pos (D.lU x (j + 1))
  rw [leftW_succ]
  omega

theorem X_strictMono (h : D.Valid) (x : Fin n) : StrictMono (D.X x) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  have := h.hl_pos (D.lW x j)
  rw [X_succ]
  omega

theorem Z_mono (x : Fin n) : Monotone (D.Z x) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  simp only [Z, Finset.sum_range_succ]
  omega

theorem idxW_spec (h : D.Valid) (x : Fin n) (t : ℕ) :
    (∀ i < D.idxW x t, D.leftW x i ≤ t) ∧ t < D.leftW x (D.idxW x t) := by
  obtain ⟨j, h1, h2⟩ := exists_step (leftW_strictMono h x) t
  have : D.idxW x t = j := card_eq_of (leftW_strictMono h x) h1 h2
  rw [this]
  exact ⟨h1, h2⟩

theorem idxW_eq (h : D.Valid) {x : Fin n} {t j : ℕ} (h1 : ∀ i < j, D.leftW x i ≤ t)
    (h2 : t < D.leftW x j) : D.idxW x t = j :=
  card_eq_of (leftW_strictMono h x) h1 h2

theorem idxE_eq (h : D.Valid) {x : Fin n} {t j : ℕ} (h1 : ∀ i < j, D.X x (i + 1) ≤ t)
    (h2 : t < D.X x (j + 1)) : D.idxE x t = j :=
  card_eq_of (f := fun i ↦ D.X x (i + 1))
    (fun _ _ hab ↦ X_strictMono h x (Nat.succ_lt_succ hab)) h1 h2

/-- The left staircase stops at or before the end of the west window. -/
theorem stop_le (h : D.Valid) {x : Fin n} {a t : ℕ} (h1 : ∀ i < a, D.leftW x i ≤ D.q) :
    a ≤ D.idxW x (D.q + t) := by
  by_contra hc
  have h2 := h1 _ (not_le.mp hc)
  have h3 := (idxW_spec h x (D.q + t)).2
  omega

/-- The edge of the partner of a slot. -/
theorem half_hl_west (x : Fin n) (i : ℕ) :
    D.half.hl (D.westPartner x i).1 = D.hl (D.lU x (D.idxW x (D.q + i))) := by
  change D.hl (D.α⁻¹ (D.α _)) = _
  exact congrArg D.hl (D.α.symm_apply_apply _)

theorem half_hl_east (x : Fin n) (i : ℕ) :
    D.half.hl (D.eastPartner x i).1 = D.hl (D.lW x (D.idxE x (D.q + i))) := by
  change D.hl (D.α⁻¹ (D.α _)) = _
  exact congrArg D.hl (D.α.symm_apply_apply _)

/-! ### Good slots -/

/-- The slot `(x, i)` is good: its west window has rise less than `p`, and the left staircase of its
edge is short. -/
def Good (D : StepData n) (s : Fin n × ℕ) : Prop :=
  D.westRise s.1 s.2 < D.p ∧ ∃ a, D.LeftShort s.1 a

/-- A slot of positive weight is good if its partner lies on an edge that is not longer, or if its
west window ends at the end of a step. -/
theorem good_of (h : D.Valid) {x : Fin n} {i : ℕ} (hi : i < D.hl x) (hr : D.westRise x i < D.p)
    (hc : D.half.hl (D.westPartner x i).1 ≤ D.hl x ∨ (D.westPartner x i).2 = 0) :
    Good D (x, i) := by
  obtain ⟨h1, h2⟩ := idxW_spec h x D.q
  obtain ⟨h3, h4⟩ := idxW_spec h x (D.q + i)
  have hle := stop_le h (t := i) h1
  have hr' : D.Z x (D.idxW x (D.q + i)) < D.p := hr
  refine ⟨hr, D.idxW x D.q, h1, h2, ?_, lt_of_le_of_lt (Z_mono x hle) hr'⟩
  change D.leftW x (D.idxW x D.q) ≤ D.q + D.hl x
  rcases hle.lt_or_eq with hlt | heq
  · have := h3 _ hlt
    omega
  · rcases hc with hc | hc
    · rw [half_hl_west, ← heq] at hc
      rcases Nat.eq_zero_or_pos (D.idxW x D.q) with h0 | h0
      · rw [h0, leftW_zero] at h2
        have := h.hl_le x
        omega
      · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hb] at hc ⊢
        have h5 := h1 b (by omega)
        have h6 := leftW_succ (D := D) x b
        simp only [Nat.succ_eq_add_one] at hc ⊢
        omega
    · have hc' : D.leftW x (D.idxW x (D.q + i)) - 1 - (D.q + i) = 0 := hc
      rw [← heq] at hc' h4
      omega

/-- The right staircase stops. -/
theorem exists_stop (h : D.Valid) (x : Fin n) : ∃ k, D.StopH x k ∨ D.StopV x k := by
  classical
  have hex : ∃ k, D.q < D.X x k ∨ D.p < D.Y x k :=
    ⟨D.q + 1, Or.inl (lt_of_lt_of_le (Nat.lt_succ_self _) (X_strictMono h x).le_apply)⟩
  have hs := Nat.find_spec hex
  have hm := fun i ↦ Nat.find_min hex (m := i)
  generalize Nat.find hex = k at hs hm
  have hk : 1 ≤ k := by
    by_contra hc
    obtain rfl : k = 0 := by omega
    simp [X, Y] at hs
  have hp := hm (k - 1) (by omega)
  push Not at hp
  refine ⟨k, ?_⟩
  by_cases hX : D.q < D.X x k
  · exact Or.inl ⟨hk, hp.1, hp.2, hX⟩
  · exact Or.inr ⟨hk, not_lt.mp hX, hp.2, hs.resolve_left hX⟩

/-- For a good slot on an edge that is not usable, every east window that starts on this edge has a
rise that is at most the rise of the west window, and ends on a strictly longer edge. -/
theorem good_east (h : D.Valid) {x : Fin n} {i i' : ℕ} (hu : ¬ D.Usable x) (hi' : i' < D.hl x)
    (hg : Good D (x, i)) :
    D.eastRise x i' ≤ D.westRise x i ∧ D.hl x < D.half.hl (D.eastPartner x i').1 := by
  obtain ⟨-, a, ha⟩ := hg
  have ha : D.LeftShort x a := ha
  obtain ⟨k, hk⟩ := exists_stop h x
  have hYZ : D.Y x (k - 1) ≤ D.Z x a := by
    by_contra hc
    exact hu ⟨a, k, Or.inl ⟨ha, hk, not_le.mp hc⟩⟩
  have hH : D.StopH x k := hk.resolve_right fun hV ↦ hu ⟨a, k, Or.inr (Or.inr ⟨ha, hV, hYZ⟩)⟩
  have hX : D.q + D.hl x < D.X x k := by
    by_contra hc
    exact hu ⟨a, k, Or.inr (Or.inl ⟨ha, hH, hYZ, not_lt.mp hc⟩)⟩
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by have := hH.one_le; omega⟩
  have hb : D.X x b ≤ D.q := hH.width_before
  have hYZ : D.Y x b ≤ D.Z x a := hYZ
  have hidx : D.idxE x (D.q + i') = b := by
    refine idxE_eq h (fun j hj ↦ ?_) (by omega)
    have := (X_strictMono h x).monotone (show j + 1 ≤ b by omega)
    omega
  constructor
  · change D.Y x (D.idxE x (D.q + i')) ≤ D.Z x (D.idxW x (D.q + i))
    rw [hidx]
    exact hYZ.trans (Z_mono x (stop_le h ha.before))
  · rw [half_hl_east, hidx]
    have := X_succ (D := D) x b
    omega

/-! ### A shortest staircase -/

theorem lU_shift (x : Fin n) (i : ℕ) : D.lU (D.lU x 1) i = D.lU x (i + 1) := by
  simp only [lU, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]

theorem dd_shift (x : Fin n) (j : ℕ) : D.dd x (j + 1) = D.leftW (D.lU x 1) j := by
  simp only [dd, leftW, Finset.sum_range_succ', lU_shift, zero_add]
  omega

theorem Z_shift (x : Fin n) (j : ℕ) : D.Z x (j + 1) = D.Z (D.lU x 1) j + D.vl x := by
  simp only [Z, Finset.sum_range_succ', lU_shift]
  rfl

/-- If there is a west window with rise less than `p`, then there is one whose first slot is good and
has the number `0`, and which ends on the last step of the left staircase. -/
theorem exists_good_zero (h : D.Valid) {y : Fin n} {t : ℕ} (hy : D.westRise y t < D.p) :
    ∃ x, Good D (x, 0) := by
  classical
  have hex : ∃ j x, D.q < D.leftW x j ∧ D.Z x j < D.p :=
    ⟨D.idxW y (D.q + t), y, by have := (idxW_spec h y (D.q + t)).2; omega, hy⟩
  obtain ⟨x, h1, h2⟩ := Nat.find_spec hex
  have hm := fun i ↦ Nat.find_min hex (m := i)
  generalize Nat.find hex = j at h1 h2 hm
  have hbefore : ∀ i < j, D.leftW x i ≤ D.q := by
    intro i hi
    by_contra hc
    exact hm i hi ⟨x, not_le.mp hc, lt_of_le_of_lt (Z_mono x hi.le) h2⟩
  have hidx : D.idxW x (D.q + 0) = j := idxW_eq h hbefore h1
  refine ⟨x, ?_, j, hbefore, h1, ?_, h2⟩
  · change D.Z x (D.idxW x (D.q + 0)) < D.p
    rwa [hidx]
  · change D.leftW x j ≤ D.q + D.hl x
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, leftW_zero]
      omega
    · obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
      have h3 : D.leftW (D.lU x 1) b ≤ D.q := by
        by_contra hc
        refine hm b (by omega) ⟨D.lU x 1, not_le.mp hc, ?_⟩
        rw [Z_shift] at h2
        omega
      have h4 : D.leftW x (b + 1) = D.hl x + D.dd x (b + 1) := rfl
      rw [h4, dd_shift]
      omega

end Inject
end FrankPermutation
end GraphPuzzles
