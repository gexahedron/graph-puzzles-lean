module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Quarter-turns of a grid and the marks of the path

Section 8.1 of *Graph Puzzles IV.9*: a quarter-turn of a grid is a grid. Section 10.1: the marks of
the path of a step are marks of the grid, with the stated labels and signs.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Turn

open PM

variable {n : ℕ}

/-! ### Quarter-turns -/

theorem isCyc_inv {γ : Equiv.Perm (Fin n)} (h : IsCyc γ) : IsCyc γ⁻¹ := by
  intro o i j
  rw [inv_zpow', inv_zpow', h, ← dvd_neg]
  have e : -(-i - -j) = i - j := by ring
  rw [e]

theorem turn_m (D : StepData n) : D.turn.m = D.m := by
  simp only [StepData.m, StepData.turn]
  ring

theorem turn_four (D : StepData n) : D.turn.turn.turn.turn = D := by
  ext <;> simp [StepData.turn]

theorem turn_valid {D : StepData n} (h : D.Valid) : D.turn.Valid where
  one_le_p := h.one_le_q
  one_le_q := h.one_le_p
  cycA := h.cycB
  cycB := isCyc_inv h.cycA
  hl_pos := h.vl_pos
  hl_le := h.vl_le
  vl_pos _ := h.hl_pos _
  vl_le _ := h.hl_le _
  sum_hl := h.sum_vl.trans (turn_m D).symm
  sum_vl := ((Equiv.sum_comp D.α⁻¹ D.hl).trans h.sum_hl).trans (turn_m D).symm

theorem turnValidStatement : TurnValidStatement :=
  fun _ D ↦ ⟨turn_four D, turn_valid⟩

/-- The point `(x, y)` of the turned grid is the point `(-y, x)` of the given one. -/
theorem turn_gridAt {D : StepData n} {o : Fin n} {R S : ℤ → ℤ} (h : D.GridAt o R S) :
    D.turn.GridAt o S (fun j ↦ -R (-j)) where
  R_zero := h.S_zero
  S_zero := by simp [h.R_zero]
  R_succ := h.S_succ
  S_succ j := by
    have h1 := h.R_succ (-(j + 1))
    have e : -(j + 1) + 1 = -j := by ring
    have e2 : D.α⁻¹ ((D.α⁻¹ ^ j) o) = (D.α ^ (-(j + 1))) o := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, inv_zpow', add_comm]
    change -R (-(j + 1)) = -R (-j) + (D.hl (D.α⁻¹ ((D.α⁻¹ ^ j) o)) : ℤ)
    rw [e2]
    rw [e] at h1
    linarith
  R_period j := by rw [turn_m]; exact h.S_period j
  S_period j := by
    have h1 := h.R_period (-(j + n))
    have e : -(j + (n : ℤ)) + n = -j := by ring
    rw [e] at h1
    rw [turn_m]
    linarith
  mark x y := by
    have h1 := h.mark (-y) x
    change (∃ i, S i = x - D.DD * y) ↔ ∃ j, -R (-j) = D.HH * x + y
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := h1.2 ⟨i, by linarith⟩
      exact ⟨-j, by rw [neg_neg]; linarith⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := h1.1 ⟨-j, by linarith⟩
      exact ⟨i, by linarith⟩
  same x y i j hi hj := by
    change S i = x - D.DD * y at hi
    change -R (-j) = D.HH * x + y at hj
    obtain ⟨h1, h2⟩ := h.same (-y) x (-j) i (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · change (D.β ^ i) o = (D.α⁻¹ ^ j) o
      rw [inv_zpow', h1]
    · rw [Int.even_sub] at h2 ⊢
      rw [← h2, even_neg]

theorem turnGridStatement : TurnGridStatement := by
  intro n D h
  refine ⟨h.odd, turn_valid h.valid, fun o ↦ ?_⟩
  obtain ⟨R, S, hRS⟩ := h.exists_at o
  exact ⟨_, _, turn_gridAt hRS⟩

/-! ### Marks -/

/-- The point `(X, Y)` is a mark with label `y`; its sign is `+1` if and only if `b` is true. -/
def IsMark (D : StepData n) (x : Fin n) (R S : ℤ → ℤ) (X Y : ℤ) (y : Fin n) (b : Bool) : Prop :=
  ∃ i j : ℤ, R i = X - D.HH * Y ∧ S j = D.DD * X + Y ∧ (D.α ^ i) x = y ∧ (D.β ^ j) x = y ∧
    (Even i ↔ b = true) ∧ (Even j ↔ b = true)

section

variable {D : StepData n} {x : Fin n} {R S : ℤ → ℤ}

theorem isMark_of_R (h : D.GridAt x R S) {X Y : ℤ} {y : Fin n} {b : Bool} {i : ℤ}
    (hi : R i = X - D.HH * Y) (hl : (D.α ^ i) x = y) (hb : Even i ↔ b = true) :
    IsMark D x R S X Y y b := by
  obtain ⟨j, hj⟩ := (h.mark X Y).1 ⟨i, hi⟩
  obtain ⟨h1, h2⟩ := h.same X Y i j hi hj
  exact ⟨i, j, hi, hj, hl, h1.symm.trans hl, hb, (Int.even_sub.1 h2).symm.trans hb⟩

theorem isMark_of_S (h : D.GridAt x R S) {X Y : ℤ} {y : Fin n} {b : Bool} {j : ℤ}
    (hj : S j = D.DD * X + Y) (hl : (D.β ^ j) x = y) (hb : Even j ↔ b = true) :
    IsMark D x R S X Y y b := by
  obtain ⟨i, hi⟩ := (h.mark X Y).2 ⟨j, hj⟩
  obtain ⟨h1, h2⟩ := h.same X Y i j hi hj
  exact ⟨i, j, hi, hj, h1.trans hl, hl, (Int.even_sub.1 h2).trans hb, hb⟩

theorem isMark_origin (h : D.GridAt x R S) : IsMark D x R S 0 0 x true :=
  isMark_of_R h (i := 0) (by simp [h.R_zero]) (by simp) (by simp)

theorem east (h : D.GridAt x R S) {X Y : ℤ} {y : Fin n} {b : Bool} (hm : IsMark D x R S X Y y b) :
    IsMark D x R S (X + D.hl y) Y (D.α y) (!b) := by
  obtain ⟨i, _, hi, _, hl, _, hb, _⟩ := hm
  refine isMark_of_R h (i := i + 1) ?_ ?_ ?_
  · rw [h.R_succ, hi, hl]; ring
  · rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hl]
  · rw [Int.even_add_one, hb]; simp

theorem west (h : D.GridAt x R S) {X Y : ℤ} {y : Fin n} {b : Bool}
    (hm : IsMark D x R S X Y (D.α y) b) : IsMark D x R S (X - D.hl y) Y y (!b) := by
  obtain ⟨i, _, hi, _, hl, _, hb, _⟩ := hm
  have hy : (D.α ^ (i - 1)) x = y := by
    apply D.α.injective
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, hl]
  refine isMark_of_R h (i := i - 1) ?_ hy ?_
  · have h1 := h.R_succ (i - 1)
    rw [sub_add_cancel, hy] at h1
    linarith
  · rw [Int.even_sub_one, hb]; simp

theorem north (h : D.GridAt x R S) {X Y : ℤ} {y : Fin n} {b : Bool}
    (hm : IsMark D x R S X Y y b) : IsMark D x R S X (Y + D.vl y) (D.β y) (!b) := by
  obtain ⟨_, j, _, hj, _, hl, _, hb⟩ := hm
  refine isMark_of_S h (j := j + 1) ?_ ?_ ?_
  · rw [h.S_succ, hj, hl]; ring
  · rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hl]
  · rw [Int.even_add_one, hb]; simp

end

/-! ### Labels and coordinates along the staircases -/

theorem lU_succ (D : StepData n) (x : Fin n) (j : ℕ) :
    D.α (D.lU x (j + 1)) = D.β (D.lU x j) := by
  simp [StepData.lU, pow_succ']

theorem lW_succ (D : StepData n) (x : Fin n) (i : ℕ) :
    D.lW x (i + 1) = D.β (D.α (D.lW x i)) := by
  simp [StepData.lW, pow_succ']

theorem dd_succ (D : StepData n) (x : Fin n) (j : ℕ) :
    D.dd x (j + 1) = D.dd x j + D.hl (D.lU x (j + 1)) := Finset.sum_range_succ _ _

theorem Z_succ (D : StepData n) (x : Fin n) (j : ℕ) :
    D.Z x (j + 1) = D.Z x j + D.vl (D.lU x j) := Finset.sum_range_succ _ _

theorem X_succ (D : StepData n) (x : Fin n) (i : ℕ) :
    D.X x (i + 1) = D.X x i + D.hl (D.lW x i) := Finset.sum_range_succ _ _

theorem Y_succ (D : StepData n) (x : Fin n) (i : ℕ) :
    D.Y x (i + 1) = D.Y x i + D.vl (D.α (D.lW x i)) := Finset.sum_range_succ _ _

section

variable {D : StepData n} {x : Fin n} {R S : ℤ → ℤ}

theorem mark_U (h : D.GridAt x R S) (j : ℕ) :
    IsMark D x R S (-(D.dd x j : ℤ)) (D.Z x j) (D.lU x j) true := by
  induction j with
  | zero => simpa [StepData.dd, StepData.Z, StepData.lU] using isMark_origin h
  | succ j ih =>
    have h1 := north h ih
    rw [← lU_succ] at h1
    have h2 := west h h1
    rw [dd_succ, Z_succ]
    push_cast
    rw [neg_add']
    exact h2

theorem mark_P (h : D.GridAt x R S) (j : ℕ) :
    IsMark D x R S (-(D.dd x j : ℤ)) (D.Z x (j + 1)) (D.β (D.lU x j)) false := by
  have h1 := north h (mark_U h j)
  rw [Z_succ]
  push_cast
  exact h1

theorem mark_W (h : D.GridAt x R S) (i : ℕ) :
    IsMark D x R S (D.X x i) (D.Y x i) (D.lW x i) true := by
  induction i with
  | zero => simpa [StepData.X, StepData.Y, StepData.lW] using isMark_origin h
  | succ i ih =>
    have h2 := north h (east h ih)
    rw [lW_succ, X_succ, Y_succ]
    push_cast
    exact h2

theorem mark_V (h : D.GridAt x R S) (i : ℕ) :
    IsMark D x R S (D.X x (i + 1)) (D.Y x i) (D.α (D.lW x i)) false := by
  have h1 := east h (mark_W h i)
  rw [X_succ]
  push_cast
  exact h1

theorem mark_all (h : D.GridAt x R S) (z : PM) (hz : z.Ok) :
    IsMark D x R S (D.px x z) (D.py x z) (D.lb x z) z.isEven := by
  match z, hz with
  | U j, _ => exact mark_U h j
  | P (j + 1), _ => exact mark_P h j
  | V (i + 1), _ => exact mark_V h i
  | W i, _ => exact mark_W h i

end

theorem repA_noShift (D : StepData n) (x : Fin n) (z : PM) :
    D.repA x noShift z = D.px x z - D.HH * D.py x z := by
  simp [StepData.repA, noShift]

theorem repB_noShift (D : StepData n) (x : Fin n) (z : PM) :
    D.repB x noShift z = D.DD * D.px x z + D.py x z := by
  simp [StepData.repB, noShift]

/-- The second member of a horizontal pair is reached by a step east. -/
theorem hpair_step (D : StepData n) (x : Fin n) (z z' : PM) (h : HPair z z' = true) :
    D.lb x z' = D.α (D.lb x z) ∧ D.px x z' = D.px x z + D.hl (D.lb x z) ∧
      D.py x z' = D.py x z := by
  cases z <;> cases z' <;> simp only [HPair, decide_eq_true_eq, Bool.false_eq_true] at h
  case U.P j l =>
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    refine ⟨(lU_succ D x j).symm, ?_, rfl⟩
    simp only [StepData.px, StepData.lb, dd_succ, Nat.add_sub_cancel]
    push_cast
    ring
  case U.V j i =>
    obtain ⟨rfl, rfl⟩ := h
    simp [StepData.px, StepData.py, StepData.lb, StepData.dd, StepData.Z, StepData.X, StepData.Y,
      StepData.lU, StepData.lW]
  case W.V i l =>
    obtain ⟨_, rfl⟩ := h
    refine ⟨rfl, ?_, rfl⟩
    simp only [StepData.px, StepData.lb, X_succ]
    push_cast
    ring

/-- The second member of a vertical pair is reached by a step north. -/
theorem vpair_step (D : StepData n) (x : Fin n) (z z' : PM) (h : VPair z z' = true) :
    D.lb x z' = D.β (D.lb x z) ∧ D.px x z' = D.px x z ∧
      D.py x z' = D.py x z + D.vl (D.lb x z) := by
  cases z <;> cases z' <;> simp only [VPair, decide_eq_true_eq, Bool.false_eq_true] at h
  case U.P j l =>
    subst h
    refine ⟨rfl, rfl, ?_⟩
    simp only [StepData.py, StepData.lb, Z_succ]
    push_cast
    ring
  case V.W i l =>
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    refine ⟨lW_succ D x i, rfl, ?_⟩
    simp only [StepData.py, StepData.lb, Y_succ, Nat.add_sub_cancel]
    push_cast
    ring

theorem marksStatement : MarksStatement := by
  intro n D _ x R S h
  refine ⟨fun z hz ↦ ?_, fun z z' hz ↦ ?_, fun z z' hz ↦ ?_⟩
  · rw [repA_noShift, repB_noShift]
    exact mark_all h z hz
  · obtain ⟨h1, h2, h3⟩ := hpair_step D x z z' hz
    refine ⟨h1, ?_⟩
    rw [repA_noShift, repA_noShift, h2, h3]
    ring
  · obtain ⟨h1, h2, h3⟩ := vpair_step D x z z' hz
    refine ⟨h1, ?_⟩
    rw [repB_noShift, repB_noShift, h2, h3]
    ring

end Turn
end FrankPermutation
end GraphPuzzles
