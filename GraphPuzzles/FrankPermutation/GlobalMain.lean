module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Proposition 9.1 of *Graph Puzzles IV.9*: a grid that is not uniform has a usable step

The case of equality (Section 9.5). If no frame has a usable step, then the injection and balance
lemmas give `p = q` and all west windows have rise exactly `p`. The west windows of the first and
of the last slot of an edge then end in the same step of the left staircase, whose end lies `q`
units west of the origin; its translate by a period is at distance one from the origin.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace Global

open StepData

variable {n : ℕ} {D : StepData n}

/-! ### Staircases -/

theorem leftW_succ (x : Fin n) (j : ℕ) :
    D.leftW x (j + 1) = D.leftW x j + D.hl (D.lU x (j + 1)) := by
  simp only [leftW, dd, Finset.sum_range_succ, add_assoc]

theorem Z_succ (x : Fin n) (j : ℕ) : D.Z x (j + 1) = D.Z x j + D.vl (D.lU x j) := by
  simp only [Z, Finset.sum_range_succ]

theorem leftW_strictMono (hD : D.Valid) (x : Fin n) : StrictMono (D.leftW x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.hl_pos (D.lU x (j + 1))
    rw [leftW_succ]; omega

theorem Z_strictMono (hD : D.Valid) (x : Fin n) : StrictMono (D.Z x) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have := hD.vl_pos (D.lU x j)
    rw [Z_succ]; omega

theorem lt_leftW (hD : D.Valid) (x : Fin n) (j : ℕ) : j < D.leftW x j := by
  induction j with
  | zero => have := hD.hl_pos x; simp only [leftW]; omega
  | succ j ih => have := leftW_strictMono hD x (Nat.lt_add_one j); omega

/-- The index of the step that contains the slot `t`. -/
theorem lt_idxW_iff (hD : D.Valid) (x : Fin n) (t j : ℕ) :
    j < D.idxW x t ↔ D.leftW x j ≤ t := by
  have hex : ∃ j, t < D.leftW x j := ⟨t, lt_leftW hD x t⟩
  have key : ∀ j, j < Nat.find hex ↔ D.leftW x j ≤ t := fun j ↦ by
    constructor
    · intro h; exact not_lt.mp (Nat.find_min hex h)
    · intro h
      by_contra hc
      have h1 := (leftW_strictMono hD x).monotone (not_lt.mp hc)
      have h2 := Nat.find_spec hex
      omega
  have hS : ((Finset.range (t + 1)).filter fun j ↦ D.leftW x j ≤ t)
      = Finset.range (Nat.find hex) := by
    ext j
    have := lt_leftW hD x j
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [idxW, hS, Finset.card_range, key]

theorem lU_shift (x : Fin n) (j : ℕ) : D.lU (D.lU x 1) j = D.lU x (j + 1) := by
  simp only [lU, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]

/-- The staircase of the next edge west: its width. -/
theorem leftW_shift (x : Fin n) (j : ℕ) : D.leftW (D.lU x 1) j = D.dd x (j + 1) := by
  simp only [leftW, dd, lU_shift]
  rw [Finset.sum_range_succ', add_comm]

/-- The staircase of the next edge west: its rise. -/
theorem Z_shift (x : Fin n) (j : ℕ) : D.Z x (j + 1) = D.Z (D.lU x 1) j + D.vl x := by
  simp only [Z, lU_shift]
  rw [Finset.sum_range_succ']
  simp [lU]

/-! ### The case of equality -/

/-- If all west windows have rise `p`, then the mark `(-q, p)` is a corner of the left staircase
of every edge. -/
theorem exists_corner (hD : D.Valid)
    (hr : ∀ x, ∀ i < D.hl x, D.westRise x i = D.p) (x : Fin n) :
    ∃ j, D.dd x j = D.q ∧ D.Z x j = D.p := by
  have hpos := hD.hl_pos x
  have hle := hD.hl_le x
  have e0 : D.Z x (D.idxW x (D.q + 0)) = D.p := hr x 0 (by omega)
  have e1 : D.Z x (D.idxW x (D.q + (D.hl x - 1))) = D.p := hr x _ (by omega)
  have hj := (Z_strictMono hD x).injective (e0.trans e1.symm)
  generalize hJ : D.idxW x (D.q + (D.hl x - 1)) = j at *
  have h1 : ¬ D.leftW x j ≤ D.q + (D.hl x - 1) := by
    rw [← lt_idxW_iff hD, hJ]; exact lt_irrefl _
  refine ⟨j, ?_, e1⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    apply h1
    simp only [leftW, dd, Finset.range_zero, Finset.sum_empty]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hge : D.q ≤ D.dd x (k + 1) := by simp only [leftW, Nat.succ_eq_add_one] at h1; omega
  refine le_antisymm ?_ hge
  by_contra hc
  -- the staircase of the next edge west has a smaller rise
  have h2 : D.idxW (D.lU x 1) (D.q + 0) ≤ k := by
    by_contra h
    have := (lt_idxW_iff hD _ _ _).mp (not_le.mp h)
    rw [leftW_shift] at this
    exact hc (by simpa using this)
  have h3 : D.Z (D.lU x 1) (D.idxW (D.lU x 1) (D.q + 0)) = D.p :=
    hr (D.lU x 1) 0 (hD.hl_pos _)
  have h4 := (Z_strictMono hD (D.lU x 1)).monotone h2
  have h5 := Z_shift (D := D) x k
  have h6 := hD.vl_pos x
  simp only [Nat.succ_eq_add_one] at e1
  omega

/-- If all west windows have rise `p`, then the horizontal steps have length one. -/
theorem hl_eq_one (hMarks : MarksStatement) (hG : D.IsGrid)
    (hr : ∀ x, ∀ i < D.hl x, D.westRise x i = D.p) (x : Fin n) : D.hl x = 1 := by
  have hD := hG.valid
  obtain ⟨j, hd, hZ⟩ := exists_corner hD hr x
  obtain ⟨R, S, hRS⟩ := hG.exists_at x
  obtain ⟨i, -, hi, -⟩ := (hMarks n D hG x R S hRS).1 (.U j) trivial
  have hmono : StrictMono R := strictMono_int_of_lt_succ fun i ↦ by
    have := hD.hl_pos ((D.α ^ i) x)
    rw [hRS.R_succ]; omega
  have h1 : R (i + n) = 1 := by
    rw [hRS.R_period, hi]
    simp only [repA, px, py, noShift, hd, hZ, HH, m]
    push_cast; ring
  have h2 : R 1 = D.hl x := by
    have := hRS.R_succ 0
    simpa [hRS.R_zero] using this
  have h3 : (0 : ℤ) < i + n := hmono.lt_iff_lt.mp (by rw [hRS.R_zero, h1]; exact one_pos)
  have h4 : R 1 ≤ R (i + n) := hmono.monotone h3
  have := hD.hl_pos x
  omega

/-- If all west windows have rise `p = q`, then the grid is uniform. -/
theorem uniform_of_rise (hMarks : MarksStatement) (hG : D.IsGrid) (hpq : D.p = D.q)
    (hr : ∀ x, ∀ i < D.hl x, D.westRise x i = D.p) : D.Uniform := by
  have hh := hl_eq_one hMarks hG hr
  have hD := hG.valid
  have hs : ∑ x : Fin n, 1 = ∑ x, D.vl x := by
    rw [hD.sum_vl, ← hD.sum_hl]
    exact Finset.sum_congr rfl fun x _ ↦ (hh x).symm
  have hv := (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hD.vl_pos x).mp hs
  exact ⟨hpq, fun x ↦ ⟨hh x, (hv x (Finset.mem_univ x)).symm⟩⟩

/-- If the weights of all west windows vanish and `p = q`, all west windows have rise `p`. -/
theorem rise_eq (hD : D.Valid) (hpq : D.p = D.q) (h0 : D.deltaW = 0)
    (hsum : ∑ x, ∑ i ∈ Finset.range (D.hl x), D.westRise x i = D.q * D.m) :
    ∀ x, ∀ i < D.hl x, D.westRise x i = D.p := by
  have hle : ∀ x, ∀ i ∈ Finset.range (D.hl x), D.p ≤ D.westRise x i := fun x i hi ↦ by
    have h1 := (Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ x)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) i hi
    omega
  have hs : ∑ x, ∑ i ∈ Finset.range (D.hl x), D.p
      = ∑ x, ∑ i ∈ Finset.range (D.hl x), D.westRise x i := by
    rw [hsum, ← hD.sum_hl, ← hpq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]
  have h1 := (Finset.sum_eq_sum_iff_of_le fun x _ ↦ Finset.sum_le_sum (hle x)).mp hs
  intro x i hi
  exact ((Finset.sum_eq_sum_iff_of_le (hle x)).mp (h1 x (Finset.mem_univ x)) i
    (Finset.mem_range.mpr hi)).symm

/-- **Proposition 9.1** (`bm:prop:global`). -/
theorem globalStatement (hInj : InjectionStatement) (hBal : BalanceStatement)
    (hTurn : TurnValidStatement) (hMarks : MarksStatement) : GlobalStatement := by
  intro n D hG hU
  by_contra hc
  simp only [not_or, not_exists] at hc
  obtain ⟨c0, c1, c2, c3⟩ := hc
  have hD := hG.valid
  obtain ⟨a1, a2⟩ := hInj n D hD c0 c2
  obtain ⟨b1, b2⟩ := hInj n D.turn ((hTurn n D).2 hD) c1 c3
  obtain ⟨e0, e1, e2⟩ := hBal n D hD
  have h0 : D.deltaW = 0 := by
    by_contra h
    have := a2 (Nat.pos_of_ne_zero h)
    omega
  have h0' : D.turn.deltaW = 0 := by
    by_contra h
    have := b2 (Nat.pos_of_ne_zero h)
    omega
  have h3 : ((D.p : ℤ) - D.q) * D.m = 0 := by omega
  have hm : (D.m : ℤ) ≠ 0 := by simp only [m]; omega
  have hpq : D.p = D.q := by
    have := (mul_eq_zero.mp h3).resolve_right hm
    omega
  exact hU (uniform_of_rise hMarks hG hpq (rise_eq hD hpq h0 e0))

end Global
end FrankPermutation
end GraphPuzzles
