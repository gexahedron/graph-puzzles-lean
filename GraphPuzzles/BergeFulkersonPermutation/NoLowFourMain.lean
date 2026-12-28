module

public import GraphPuzzles.BergeFulkersonPermutation.NoLowFourBase

@[expose] public section

/-!
# A low does not precede a run of four

`NoLowFourStatement` (Lemma 8.4). The step before the low and its first neighbour `z` is either
positive, so that `z` ends another run of four (`two_runs`, a cyclic chain of comparisons), or
negative, so that `z` is a high singleton (`before_high`, and the seven-step trial `high`).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoLowFour

variable {n : ℕ}

/-- Two runs of four: the steps `v, w, z, -p, a, b` with a low `p`. -/
theorem two_runs (hF : FrameStatement) (hA : AdjStatement) (hO : OuterStatement)
    {F : Frame n} (h : Hyp F) (hn : 9 ≤ n) (P : ∀ s, Facts F s) (N : ∀ s, Facts F.flip s)
    (x0 : 0 < F.x 0) (x1 : 0 < F.x 1) (x2 : 0 < F.x 2) (x3 : F.x 3 < 0) (x4 : 0 < F.x 4)
    (x5 : 0 < F.x 5) (low : F.x 2 + F.x 3 + F.x 4 = n + 1) : False := by
  have A := hF n F h.1 h.2.1
  have b2 := step hF hA F h 2
  have b3 := step hF hA F h 3
  have b4 := step hF hA F h 4
  have s12 := (P 1).ppm x1 x2 x3
  have s01 := (P 0).ppp x0 x1 x2
  have s45 := (P 3).mpp x3 x4 x5
  simp only [Nat.reduceAdd, Nat.zero_add] at s12 s01 s45
  have o1 := (hO n F h).1 x0 x1 x2 (by omega) s12
  have o2 := (hO n (F.shift 3) h).2
  have a2 := (hA n (F.shift 2) h).2.2.1
  have a3 := (hA n (F.shift 3) h).2.2.2
  simp only [A.shift_x, A.shift_p, A.shift_m, Nat.add_zero, Nat.reduceAdd,
    Nat.mod_eq_of_lt (show 2 < n by omega), Nat.mod_eq_of_lt (show 3 < n by omega)] at o2 a2 a3
  have o2 := o2 x3 x4 x5 (by omega) s45
  have a2 := a2 x2
  have a3 := a3 x3
  have l2 := A.p_lt 2
  have l3 := A.p_lt 3
  have l4 := A.p_lt 4
  have k3 := A.m_lt 3
  -- contacts of the four labels inside the block
  have e23 : F.x 2 = F.D 2 3 := rfl
  have e34 : F.x 3 = F.D 3 4 := rfl
  have q24 : F.p 2 ≠ 4 := fun e ↦ by
    have := (p_eq A (by omega)).1 e
    have := (N 2).c2
    rw [A.flip_D] at this
    simp only [Nat.reduceAdd] at this
    omega
  have q25 : F.p 2 ≠ 5 := fun e ↦ by
    have := (p_eq A (by omega)).1 e
    have := (N 2).c3
    rw [A.flip_D, A.flip_x] at this
    simp only [Nat.reduceAdd] at this
    omega
  have q26 : F.p 2 ≠ 6 := fun e ↦ by
    have := (p_eq A (by omega)).1 e
    have := (N 2).c4
    rw [A.flip_D, A.flip_x] at this
    simp only [Nat.reduceAdd] at this
    omega
  have r42 : F.p 4 ≠ 2 := fun e ↦ by
    have := (p_eq A (by omega)).1 e
    have := A.D_anti 2 4
    have := (P 2).c2
    simp only [Nat.reduceAdd] at this
    omega
  have r41 : F.p 4 ≠ 1 := fun e ↦ by
    have := (p_eq A (by omega)).1 e
    have := A.D_anti 1 4
    have := (P 1).c3
    simp only [Nat.reduceAdd] at this
    omega
  have r40 : F.p 4 ≠ 0 := fun e ↦ by
    have := (p_eq A (by omega)).1 e
    have := A.D_anti 0 4
    have := (P 0).c4
    simp only [Nat.zero_add] at this
    omega
  have t30 : F.m 3 ≠ 0 := fun e ↦ by
    have := (m_eq A (by omega)).1 e
    have := A.D_anti 0 3
    have := (N 0).c3
    rw [A.flip_D, A.flip_x] at this
    simp only [Nat.zero_add] at this
    omega
  have t31 : F.m 3 ≠ 1 := fun e ↦ by
    have := (m_eq A (by omega)).1 e
    have := A.D_anti 1 3
    have := (N 1).c2
    rw [A.flip_D] at this
    simp only [Nat.reduceAdd] at this
    omega
  simp only [rel] at o2 a2 a3
  split_ifs at o2 a2 a3 <;> omega

/-- The two steps before a low and a high singleton: from the steps `-w, z, -p, a, b` with a low
`p` it follows that `w = b + 2`. -/
theorem before_high (hF : FrameStatement) (hA : AdjStatement) (h5 : FiveStatement)
    {F : Frame n} (h : Hyp F) (hn : 9 ≤ n)
    (x0 : F.x 0 < 0) (x1 : 0 < F.x 1) (x2 : F.x 2 < 0) (x3 : 0 < F.x 3) (x4 : 0 < F.x 4)
    (low : F.x 1 + F.x 2 + F.x 3 = n + 1) : -F.x 0 = F.x 4 + 2 := by
  have A := hF n F h.1 h.2.1
  have b0 := step hF hA F h 0
  have b1 := step hF hA F h 1
  have b2 := step hF hA F h 2
  have b3 := step hF hA F h 3
  have e1 : F.D 1 2 = F.x 1 := rfl
  have c3 := chain A 1 2
  have c4 := chain A 1 3
  have l3 := A.D_lt 1 3
  have l4 := A.D_lt 1 4
  simp only [Nat.reduceAdd] at c3 c4
  have d : F.D 1 4 = 1 - n := by omega
  obtain ⟨r, c⟩ := h5 n F h
  have c' := (h5 n F.flip h).2
  simp only [A.flip_x, A.flip_m, A.flip_D] at c'
  by_cases hp : F.p 0 = 5
  · have := c' hp
    omega
  · by_cases hm : F.m 0 = 5
    · have := c hm
      omega
    · have := (r hp hm).2.2.2.2.2.1 x0 (by omega) x4
      omega

/-- Telescoping by one step, with the reduced value `r`. -/
theorem red {F : Frame n} (A : FrameApi F) {j k : ℕ} {t r : ℤ} (e : F.D j k = t)
    (h : (r = t + F.x k ∨ r = t + F.x k - 2 * n) ∧ -(n : ℤ) < r ∧ r < n) :
    F.D j (k + 1) = r := by
  have c := chain A j k
  have := A.D_lt j (k + 1)
  omega

/-- The inequalities for the steps `-u, -w, z, -p, a, b, c` with a low `p` and `w = b + 2`. -/
structure HighIneq (F : Frame n) : Prop where
  b0 : F.x 0 ≤ -2 ∧ 3 - (n : ℤ) ≤ F.x 0
  b2 : 2 ≤ F.x 2 ∧ F.x 2 ≤ n - 3
  b3 : F.x 3 < 0
  b4 : 2 ≤ F.x 4 ∧ F.x 4 ≤ n - 3
  b5 : 2 ≤ F.x 5 ∧ F.x 5 ≤ n - 3
  b6 : 2 ≤ F.x 6 ∧ F.x 6 ≤ n - 3
  low : F.x 2 + F.x 3 + F.x 4 = n + 1
  hw : -F.x 1 = F.x 5 + 2
  s01 : -F.x 0 - F.x 1 < n
  s123 : -F.x 1 - F.x 3 < F.x 2
  s45 : F.x 4 + F.x 5 < n
  s56 : n < F.x 5 + F.x 6

theorem high_ineq (hF : FrameStatement) (hA : AdjStatement)
    {F : Frame n} (h : Hyp F) (P : ∀ s, Facts F s) (N : ∀ s, Facts F.flip s)
    (x0 : F.x 0 < 0) (x2 : 0 < F.x 2) (x3 : F.x 3 < 0) (x4 : 0 < F.x 4)
    (x5 : 0 < F.x 5) (x6 : 0 < F.x 6) (low : F.x 2 + F.x 3 + F.x 4 = n + 1)
    (hw : -F.x 1 = F.x 5 + 2) : HighIneq F := by
  have A := hF n F h.1 h.2.1
  have b0 := step hF hA F h 0
  have b2 := step hF hA F h 2
  have b4 := step hF hA F h 4
  have b5 := step hF hA F h 5
  have b6 := step hF hA F h 6
  have b0 : F.x 0 ≤ -2 ∧ 3 - (n : ℤ) ≤ F.x 0 := by omega
  have b2 : 2 ≤ F.x 2 ∧ F.x 2 ≤ n - 3 := by omega
  have b4 : 2 ≤ F.x 4 ∧ F.x 4 ≤ n - 3 := by omega
  have b5 : 2 ≤ F.x 5 ∧ F.x 5 ≤ n - 3 := by omega
  have b6 : 2 ≤ F.x 6 ∧ F.x 6 ≤ n - 3 := by omega
  have s01 := (N 0).ppm
  have s123 := (N 1).pmp
  simp only [A.flip_x, Nat.reduceAdd, Nat.zero_add] at s01 s123
  have s01 := s01 (by omega) (by omega) (by omega)
  have s123 := s123 (by omega) (by omega) (by omega)
  have s45 := (P 3).mpp x3 x4 x5
  have s56 := (P 4).ppp x4 x5 x6
  simp only [Nat.reduceAdd] at s45 s56
  exact ⟨b0, b2, x3, b4, b5, b6, low, hw, by omega, by omega, s45, by omega⟩

/-- The displacements for these steps. -/
structure HighData (F : Frame n) : Prop where
  b0 : F.x 0 ≤ -2 ∧ 3 - (n : ℤ) ≤ F.x 0
  b5 : 2 ≤ F.x 5 ∧ F.x 5 ≤ n - 3
  b6 : 2 ≤ F.x 6 ∧ F.x 6 ≤ n - 3
  s01 : -F.x 0 - F.x 1 < n
  s56 : n < F.x 5 + F.x 6
  s345 : 0 < F.x 3 + F.x 4
  far : 2 - F.x 0 < F.x 6
  d46 : F.D 4 6 = F.x 4 + F.x 5
  d36 : F.D 3 6 = F.x 3 + F.x 4 + F.x 5
  d26 : F.D 2 6 = F.x 5 + 1 - n
  d02 : F.D 0 2 = F.x 0 + F.x 1
  d03 : F.D 0 3 = F.x 0 + F.x 1 + F.x 2
  d05 : F.D 0 5 = n + 1 + F.x 0 + F.x 1
  d16 : F.D 1 6 = n - 1
  d06 : F.D 0 6 = n - 1 + F.x 0
  d07 : F.D 0 7 = F.x 0 + F.x 6 - 1 - n
  d17 : F.D 1 7 = F.x 6 - 1 - n
  d27 : F.D 2 7 = F.x 5 + F.x 6 + 1 - n

/-- Displacements from the labels `3` and `4`. -/
theorem high_disp_three {F : Frame n} (A : FrameApi F) (H : HighIneq F) :
    F.D 4 6 = F.x 4 + F.x 5 ∧
      F.D 3 6 = F.x 3 + F.x 4 + F.x 5 := by
  obtain ⟨b0, b2, b3, b4, b5, b6, low, hw, s01, s123, s45, s56⟩ := H
  have d45 : F.D 4 5 = F.x 4 := rfl
  have d46 : F.D 4 6 = F.x 4 + F.x 5 := red A d45 (by omega)
  have d34 : F.D 3 4 = F.x 3 := rfl
  have d35 : F.D 3 5 = F.x 3 + F.x 4 := red A d34 (by omega)
  have d36 : F.D 3 6 = F.x 3 + F.x 4 + F.x 5 := red A d35 (by omega)
  exact ⟨d46, d36⟩

/-- Displacements from the label `2`. -/
theorem high_disp_two {F : Frame n} (A : FrameApi F) (H : HighIneq F) :
    F.D 2 6 = F.x 5 + 1 - n ∧
      F.D 2 7 = F.x 5 + F.x 6 + 1 - n := by
  obtain ⟨b0, b2, b3, b4, b5, b6, low, hw, s01, s123, s45, s56⟩ := H
  have d23 : F.D 2 3 = F.x 2 := rfl
  have d24 : F.D 2 4 = F.x 2 + F.x 3 := red A d23 (by omega)
  have d25 : F.D 2 5 = 1 - n := red A d24 (by omega)
  have d26 : F.D 2 6 = F.x 5 + 1 - n := red A d25 (by omega)
  have d27 : F.D 2 7 = F.x 5 + F.x 6 + 1 - n := red A d26 (by omega)
  exact ⟨d26, d27⟩

/-- Displacements from the label `1`. -/
theorem high_disp_one {F : Frame n} (A : FrameApi F) (H : HighIneq F) :
    F.D 1 6 = n - 1 ∧
      F.D 1 7 = F.x 6 - 1 - n := by
  obtain ⟨b0, b2, b3, b4, b5, b6, low, hw, s01, s123, s45, s56⟩ := H
  have d12 : F.D 1 2 = F.x 1 := rfl
  have d13 : F.D 1 3 = F.x 1 + F.x 2 := red A d12 (by omega)
  have d14 : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := red A d13 (by omega)
  have d15 : F.D 1 5 = n + 1 + F.x 1 := red A d14 (by omega)
  have d16 : F.D 1 6 = n - 1 := red A d15 (by omega)
  have d17 : F.D 1 7 = F.x 6 - 1 - n := red A d16 (by omega)
  exact ⟨d16, d17⟩

/-- Displacements from the label `0`. -/
theorem high_disp_zero {F : Frame n} (A : FrameApi F) (H : HighIneq F) :
    F.D 0 2 = F.x 0 + F.x 1 ∧
      F.D 0 3 = F.x 0 + F.x 1 + F.x 2 ∧
      F.D 0 5 = n + 1 + F.x 0 + F.x 1 ∧
      F.D 0 6 = n - 1 + F.x 0 ∧
      F.D 0 7 = F.x 0 + F.x 6 - 1 - n := by
  obtain ⟨b0, b2, b3, b4, b5, b6, low, hw, s01, s123, s45, s56⟩ := H
  have d01 : F.D 0 1 = F.x 0 := rfl
  have d02 : F.D 0 2 = F.x 0 + F.x 1 := red A d01 (by omega)
  have d03 : F.D 0 3 = F.x 0 + F.x 1 + F.x 2 := red A d02 (by omega)
  have d04 : F.D 0 4 = F.x 0 + F.x 1 + F.x 2 + F.x 3 := red A d03 (by omega)
  have d05 : F.D 0 5 = n + 1 + F.x 0 + F.x 1 := red A d04 (by omega)
  have d06 : F.D 0 6 = n - 1 + F.x 0 := red A d05 (by omega)
  have d07 : F.D 0 7 = F.x 0 + F.x 6 - 1 - n := red A d06 (by omega)
  exact ⟨d02, d03, d05, d06, d07⟩

/-- The data hold: telescoping by single steps. -/
theorem high_data {F : Frame n} (A : FrameApi F) (H : HighIneq F) : HighData F := by
  obtain ⟨d46, d36⟩ := high_disp_three A H
  obtain ⟨d26, d27⟩ := high_disp_two A H
  obtain ⟨d16, d17⟩ := high_disp_one A H
  obtain ⟨d02, d03, d05, d06, d07⟩ := high_disp_zero A H
  obtain ⟨b0, b2, b3, b4, b5, b6, low, hw, s01, s123, s45, s56⟩ := H
  exact ⟨b0, b5, b6, s01, s56, by omega, by omega, d46, d36, d26, d02, d03, d05, d16, d06, d07,
    d17, d27⟩

theorem cases_eight {j : ℕ} (hc : ¬ 7 < j) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega

/-- `0⁻` is exterior. -/
theorem high_m_zero {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) (P : ∀ s, Facts F s)
    (x2 : 0 < F.x 2) (H : HighData F) : 7 < F.m 0 := by
  have c04 := (P 0).c4
  have c02 := (P 0).c2
  simp only [Nat.zero_add] at c04 c02
  obtain ⟨b0, b5, b6, s01, s56, s345, far, -, -, -, d02, d03, d05, -, d06, d07, -, -⟩ := H
  have e01 : F.D 0 1 = F.x 0 := rfl
  have z0 := (A.D_eq_zero 0 0).2 rfl
  by_contra hc
  have t := (m_eq A (A.m_lt 0)).1 rfl
  generalize F.m 0 = j at hc t
  rcases cases_eight hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · have := c04 t
    omega
  · omega
  · omega
  · omega

/-- `7⁺` is exterior. -/
theorem high_p_seven {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) (P : ∀ s, Facts F s)
    (x4 : 0 < F.x 4) (H : HighData F) : 7 < F.p 7 := by
  have c57 := (P 5).c2
  have c47 := (P 4).c3
  have c37 := (P 3).c4
  simp only [Nat.reduceAdd] at c57 c47 c37
  obtain ⟨b0, b5, b6, -, s56, -, far, -, -, -, -, -, -, -, -, d07, d17, d27⟩ := H
  have e67 : F.D 6 7 = F.x 6 := rfl
  have z7 := (A.D_eq_zero 7 7).2 rfl
  by_contra hc
  have t := (p_eq A (A.p_lt 7)).1 rfl
  generalize F.p 7 = j at hc t
  rw [A.D_anti j 7] at t
  rcases cases_eight hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · have := c37 (by omega)
    omega
  · have := c47 (by omega)
    omega
  · omega
  · omega
  · omega

/-- `6⁺` is exterior; the contact `1⁺ = 6` has the other direction at `6`. -/
theorem high_p_six {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n)
    (x4 : 0 < F.x 4) (H : HighData F) : 7 < F.p 6 := by
  obtain ⟨b0, b5, b6, -, -, s345, -, d46, d36, d26, -, -, -, d16, d06, -, -, -⟩ := H
  have e56 : F.D 5 6 = F.x 5 := rfl
  have e67 : F.D 6 7 = F.x 6 := rfl
  have a67 := A.D_anti 6 7
  have z6 := (A.D_eq_zero 6 6).2 rfl
  by_contra hc
  have t := (p_eq A (A.p_lt 6)).1 rfl
  generalize F.p 6 = j at hc t
  rw [A.D_anti j 6] at t
  rcases cases_eight hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- A high singleton `z`: the steps `-u, -w, z, -p, a, b, c` with a low `p` and `w = b + 2`. -/
theorem high (hF : FrameStatement) (hA : AdjStatement) (hL : RulesStatement)
    {F : Frame n} (h : Hyp F) (hn : 9 ≤ n) (P : ∀ s, Facts F s) (N : ∀ s, Facts F.flip s)
    (x0 : F.x 0 < 0) (x2 : 0 < F.x 2) (x3 : F.x 3 < 0) (x4 : 0 < F.x 4)
    (x5 : 0 < F.x 5) (x6 : 0 < F.x 6) (low : F.x 2 + F.x 3 + F.x 4 = n + 1)
    (hw : -F.x 1 = F.x 5 + 2) : False := by
  have A := hF n F h.1 h.2.1
  have H := high_data A (high_ineq hF hA h P N x0 x2 x3 x4 x5 x6 low hw)
  have mA := high_m_zero A hn P x2 H
  have mB := high_p_seven A hn P x4 H
  have mY := high_p_six A hn x4 H
  have b0 := H.b0
  have b6 := H.b6
  have d07 := H.d07
  have d16 := H.d16
  have hτ : ¬ 0 < F.D 0 7 := by omega
  have hX : ¬ F.Xext 7 := by unfold Frame.Xext; omega
  have hN : F.NoDbl 7 := by
    refine ⟨?_, ?_, fun e ↦ (hX e).elim, fun _ ↦ ?_⟩
    · simp only [Frame.mA, hτ, ↓reduceIte]; exact mA
    · simp only [Frame.mB, hτ, ↓reduceIte]; exact mB
    · simp only [Frame.mY, Nat.reduceSub, x6, ↓reduceIte]; exact mY
  have := (hL n F 7 h (by omega) (by omega) hN).2.2.1
  simp only [Nat.reduceSub] at this
  have := this x0 (by omega) x6
  omega

/-- **Lemma 8.4.** A low does not precede a run of four. -/
theorem noLowFourStatement (hF : FrameStatement) (hA : AdjStatement) (hL : RulesStatement)
    (hT : ThreeStatement) (hN : SmallStatement) (hC : FourContactStatement)
    (hR : RunsStatement) (h5 : FiveStatement) (hW : LowStatement) (hK : FlankStatement)
    (hO : OuterStatement) : NoLowFourStatement := by
  rintro n F h ⟨x0, x1, x2, x3, x4, -, low⟩
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have hG : Hyp (F.shift (n - 2)) := h
  have B := hF n (F.shift (n - 2)) h.1 h.2.1
  have y0 := back A 2 0 (by omega)
  have y1 := back A 2 1 (by omega)
  have y2 := back A 2 2 (by omega)
  have y3 := back A 2 3 (by omega)
  have y4 := back A 2 4 (by omega)
  generalize F.shift (n - 2) = G at hG B y0 y1 y2 y3 y4
  simp only [Nat.reduceAdd] at y0 y1 y2 y3 y4
  rw [← y0] at x0 low
  rw [← y1] at x1 low
  rw [← y2] at x2 low
  rw [← y3] at x3
  rw [← y4] at x4
  have P := facts hF hT hN hC hR hK G hG
  have N := facts hF hT hN hC hR hK G.flip hG
  have b0 := step hF hA G hG 0
  have b1 := step hF hA G hG 1
  have b4 := step hF hA G hG 4
  by_cases z1 : 0 < G.x 1
  · by_cases z0 : 0 < G.x 0
    · exact two_runs hF hA hO hG hn P N z0 z1 x0 x1 x2 x3 low
    · -- a low bordering a doublet, reversed
      have R (k : ℕ) (hk : k < 5) := B.rev_x 5 k hk
      have := (hW n (G.rev 5) hG).1
      rw [R 0 (by omega), R 1 (by omega), R 2 (by omega), R 3 (by omega), R 4 (by omega)] at this
      simp only [Nat.reduceSub] at this
      exact this ⟨x2, x1, x0, z1, by omega, by omega⟩
  · have hw := before_high hF hA h5 (F := G.shift 1) hG hn
    simp only [B.shift_x, Nat.reduceAdd] at hw
    have hw := hw (by omega) x0 x1 x2 x3 low
    by_cases z0 : 0 < G.x 0
    · -- the singletons `-w, z, -p` are low, high, low
      have s := (N 1).pmp
      have t := (P 0).pmp
      simp only [B.flip_x, Nat.reduceAdd, Nat.zero_add] at s t
      have s := s (by omega) (by omega) (by omega)
      have t := t z0 (by omega) x0
      exact (hW n G hG).2 ⟨z0, by omega, x0, x1, x2, by omega, low⟩
    · exact high hF hA hL hG hn P N (by omega) x0 x1 x2 x3 x4 low hw

end NoLowFour
end BergeFulkersonPermutation
end GraphPuzzles
