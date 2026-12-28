module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Runs of five: bounds, contacts, and the flanking steps

Steps `-p, a, b, c, d, e, -q` with positive magnitudes and `S = a + b + c + d + e`. This file
contains the consequences of the five-step lemma, the displacements between the labels
`0, …, 7`, the inequality `p < S - n` (the trial on `0, 5`), and the contacts at the labels
`0` and `7`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace RunFive

variable {n : ℕ}

/-- The signs of the seven steps around a run of five. -/
def Signs (F : Frame n) : Prop :=
  F.x 0 < 0 ∧ 0 < F.x 1 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ 0 < F.x 4 ∧ 0 < F.x 5 ∧ F.x 6 < 0

/-- The inequalities for the seven steps around a run of five. -/
structure Bounds (F : Frame n) : Prop where
  hn : 9 ≤ n
  sum : F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 < 2 * n
  p1 : F.x 1 + F.x 2 < n
  p2 : n < F.x 2 + F.x 3
  p3 : n < F.x 3 + F.x 4
  p4 : F.x 4 + F.x 5 < n
  b0 : 3 - (n : ℤ) ≤ F.x 0 ∧ F.x 0 ≤ -2
  b1 : 2 ≤ F.x 1
  b4 : F.x 4 ≤ n - 3
  b5 : 2 ≤ F.x 5
  b6 : 3 - (n : ℤ) ≤ F.x 6 ∧ F.x 6 ≤ -2

theorem step_bound (hF : FrameStatement) (hA : AdjStatement) {F : Frame n} (h : Hyp F) (s : ℕ) :
    2 ≤ |F.x s| ∧ |F.x s| ≤ (n : ℤ) - 3 := by
  have := hA n (F.shift s) h
  rw [(hF n F h.1 h.2.1).shift_x, Nat.add_zero] at this
  exact ⟨this.1, this.2.1⟩

theorem bounds (hF : FrameStatement) (hA : AdjStatement) (hS : SmallStatement)
    (hP : FivePlusStatement) {F : Frame n} (h : Hyp F) (hs : Signs F) : Bounds F := by
  have A := hF n F h.1 h.2.1
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  have b0 := step_bound hF hA h 0
  have b1 := step_bound hF hA h 1
  have b4 := step_bound hF hA h 4
  have b5 := step_bound hF hA h 5
  have b6 := step_bound hF hA h 6
  rw [abs_of_neg s0] at b0
  rw [abs_of_neg s6] at b6
  rw [abs_of_pos s1] at b1
  rw [abs_of_pos s4] at b4
  rw [abs_of_pos s5] at b5
  have key := hP n (F.shift 1) h
  simp only [A.shift_x, Nat.reduceAdd] at key
  obtain ⟨k1, k2, k3, k4, k5⟩ := key s1 s2 s3 s4 s5
  exact ⟨hS n F h, k1, k2, k3, k4, k5, by omega, b1.1, b4.2, b5.1, by omega⟩

/-- Displacements between the labels of the block which do not depend on the flanks. -/
theorem disp {F : Frame n} (A : FrameApi F) (hs : Signs F) (B : Bounds F) :
    F.D 0 2 = F.x 0 + F.x 1 ∧ F.D 0 3 = F.x 0 + F.x 1 + F.x 2 ∧
      F.D 1 3 = F.x 1 + F.x 2 ∧ F.D 1 4 = F.x 1 + F.x 2 + F.x 3 - 2 * n ∧
      F.D 1 5 = F.x 1 + F.x 2 + F.x 3 + F.x 4 - 2 * n ∧
      F.D 1 6 = F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - 2 * n ∧
      F.D 2 5 = F.x 2 + F.x 3 + F.x 4 - 2 * n ∧ F.D 3 5 = F.x 3 + F.x 4 - 2 * n ∧
      F.D 4 6 = F.x 4 + F.x 5 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨hn, c1, c2, c3, c4, c5, b0, b1, b4, b5, b6⟩ := B
  have e0 : F.D 0 1 = F.x 0 := rfl
  have e1 : F.D 1 2 = F.x 1 := rfl
  have e2 : F.D 2 3 = F.x 2 := rfl
  have e3 : F.D 3 4 = F.x 3 := rfl
  have e4 : F.D 4 5 = F.x 4 := rfl
  have e5 : F.D 5 6 = F.x 5 := rfl
  have red (i j k : ℕ) : (-(n : ℤ) < F.D i j + F.D j k → F.D i j + F.D j k < n →
      F.D i k = F.D i j + F.D j k) ∧
      ((n : ℤ) < F.D i j + F.D j k → F.D i k = F.D i j + F.D j k - 2 * n) := by
    obtain ⟨q, hq, e⟩ := A.D_chain i j k
    have := A.D_lt i k
    have := A.D_lt i j
    have := A.D_lt j k
    rcases hq with rfl | rfl | rfl <;> constructor <;> intros <;> omega
  have l1 := A.D_lt 1 2
  have d02 := (red 0 1 2).1 (by omega) (by omega)
  have d03 := (red 0 2 3).1 (by omega) (by omega)
  have d13 := (red 1 2 3).1 (by omega) (by omega)
  have d14 := (red 1 3 4).2 (by omega)
  have d15 := (red 1 4 5).1 (by omega) (by omega)
  have d16 := (red 1 5 6).1 (by omega) (by omega)
  have d35 := (red 3 4 5).2 (by omega)
  have d25 := (red 2 3 5).1 (by omega) (by omega)
  have d46 := (red 4 5 6).1 (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The reversed frame has the reversed steps. -/
theorem rev_steps {F : Frame n} (A : FrameApi F) (k : ℕ) (hk : k < 7) :
    (F.rev 7).x k = F.x (6 - k) := A.rev_x 7 k hk

theorem rev_signs {F : Frame n} (A : FrameApi F) (hs : Signs F) : Signs (F.rev 7) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [rev_steps A _ (by omega)] <;> assumption

/-! ### Contacts at distances two, three and four -/

theorem two_neg (hF : FrameStatement) (hT : ThreeStatement) {F : Frame n} (h : Hyp F)
    (hn : 9 ≤ n) (s : ℕ) (hc : F.D s (s + 2) = 1 - n) : 0 < F.x s ∧ 0 < F.x (s + 1) := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  have := (hT n (F.shift s) h).2.2.2.1
    (((B.m_iff 0 2).2 (by rw [A.shift_D]; exact hc)).trans (Nat.mod_eq_of_lt (by omega)))
  rw [A.shift_x, A.shift_x] at this
  exact ⟨this.1, this.2.1⟩

theorem two_pos (hF : FrameStatement) (hT : ThreeStatement) {F : Frame n} (h : Hyp F)
    (hn : 9 ≤ n) (s : ℕ) (hc : F.D s (s + 2) = n - 1) : F.x s < 0 ∧ F.x (s + 1) < 0 := by
  have A := hF n F h.1 h.2.1
  have := two_neg hF hT (F := F.flip) h hn s (by rw [A.flip_D]; omega)
  rw [A.flip_x, A.flip_x] at this
  omega

theorem three_neg (hF : FrameStatement) (hT : ThreeStatement) {F : Frame n} (h : Hyp F)
    (hn : 9 ≤ n) (s : ℕ) (hc : F.D s (s + 3) = 1 - n) : F.x (s + 1) < 0 := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  have := (hT n (F.shift s) h).2.2.2.2
    (((B.m_iff 0 3).2 (by rw [A.shift_D]; exact hc)).trans (Nat.mod_eq_of_lt (by omega)))
  rw [A.shift_x, A.shift_x] at this
  exact this.2.1

theorem four_pos (hF : FrameStatement) (h4 : FourContactStatement) {F : Frame n} (h : Hyp F)
    (hn : 9 ≤ n) (hc : F.D 0 4 = n - 1) : F.x 3 < 0 := by
  have A := hF n F h.1 h.2.1
  have B := hF n F.flip h.1 h.2.1
  have := h4 n F.flip h
    (((B.m_iff 0 4).2 (by rw [A.flip_D]; omega)).trans (Nat.mod_eq_of_lt (by omega)))
  rw [A.flip_x, A.flip_x, A.flip_x, A.flip_x] at this
  omega

/-! ### The flanks -/

/-- The first flank: `p < S - n`. Otherwise both `X, Y` have fixed second marks in the trial on
the labels `0, 5` and the second marks of `A, B` are exterior. -/
theorem flank (hF : FrameStatement) (hA : AdjStatement) (hTa : TableStatement)
    (hS : SmallStatement) (hP : FivePlusStatement) {F : Frame n} (h : Hyp F) (hs : Signs F) :
    -F.x 0 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n := by
  have A := hF n F h.1 h.2.1
  have B := bounds hF hA hS hP h hs
  obtain ⟨d02, d03, d13, d14, d15, d16, d25, d35, d46⟩ := disp A hs B
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨hn, c1, c2, c3, c4, c5, b0, b1, b4, b5, b6⟩ := B
  have hodd := h.1
  have e0 : F.D 0 1 = F.x 0 := rfl
  have e3 : F.D 3 4 = F.x 3 := rfl
  have e4 : F.D 4 5 = F.x 4 := rfl
  have v0 := A.D_even 0 1
  have v16 := A.D_even 1 6
  by_contra hcon
  have d04 : F.D 0 4 = F.x 0 + F.x 1 + F.x 2 + F.x 3 := by
    obtain ⟨q, hq, e⟩ := A.D_chain 0 3 4
    have := A.D_lt 0 4
    rcases hq with rfl | rfl | rfl <;> omega
  have d05 : F.D 0 5 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 := by
    obtain ⟨q, hq, e⟩ := A.D_chain 0 4 5
    have := A.D_lt 0 5
    rcases hq with rfl | rfl | rfl <;> omega
  have hτ : 0 < F.D 0 5 := by omega
  have hX : ¬ F.Xext 5 := by unfold Frame.Xext; omega
  have hY : ¬ F.Yext 5 := by
    unfold Frame.Yext
    simp only [Nat.reduceSub]
    omega
  have z0 := (A.D_eq_zero 0 0).2 rfl
  have z5 := (A.D_eq_zero 5 5).2 rfl
  have hp (j : ℕ) (hj : j ≤ 5) (e : F.p 0 = j) : F.D 0 j = n - 1 :=
    (A.p_iff 0 j).1 (by rw [Nat.mod_eq_of_lt (by omega), e])
  have hm (j : ℕ) (hj : j ≤ 5) (e : F.m 5 = j) : F.D j 5 = n - 1 := by
    have := (A.m_iff 5 j).1 (by rw [Nat.mod_eq_of_lt (by omega), e])
    have := A.D_anti 5 j
    omega
  have q0 : 5 < F.p 0 := by
    by_contra hc
    have hc' : F.p 0 = 0 ∨ F.p 0 = 1 ∨ F.p 0 = 2 ∨ F.p 0 = 3 ∨ F.p 0 = 4 ∨ F.p 0 = 5 := by omega
    rcases hc' with e | e | e | e | e | e <;> have := hp _ (by omega) e <;> omega
  have q5 : 5 < F.m 5 := by
    by_contra hc
    have hc' : F.m 5 = 0 ∨ F.m 5 = 1 ∨ F.m 5 = 2 ∨ F.m 5 = 3 ∨ F.m 5 = 4 ∨ F.m 5 = 5 := by omega
    rcases hc' with e | e | e | e | e | e <;> have := hm _ (by omega) e <;> omega
  have hN : F.NoDbl 5 := by
    refine ⟨?_, ?_, fun e ↦ (hX e).elim, fun e ↦ (hY e).elim⟩
    · simp only [Frame.mA, hτ, ↓reduceIte]; exact q0
    · simp only [Frame.mB, hτ, ↓reduceIte]; exact q5
  exact (hTa n F 5 h (by omega) (by omega) hN).1.elim hX hY

/-! ### Contacts at the labels `0` and `7` -/

/-- The label before `0` on the second rim is exterior to `0, …, 7`: the adjacent test would
put `1⁺` among `2, …, 6`. -/
theorem m_zero (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    {F : Frame n} (h : Hyp F) (hs : Signs F) (B : Bounds F) : 7 < F.m 0 := by
  have A := hF n F h.1 h.2.1
  obtain ⟨d02, d03, d13, d14, d15, d16, d25, d35, d46⟩ := disp A hs B
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨hn, c1, c2, c3, c4, c5, b0, b1, b4, b5, b6⟩ := B
  have key := (hA n F h).2.2.2 s0
  have e1 : F.D 1 2 = F.x 1 := rfl
  have hp (j : ℕ) (hj : j ≤ 6) (e : F.p 1 = j) : F.D 1 j = n - 1 :=
    (A.p_iff 1 j).1 (by rw [Nat.mod_eq_of_lt (by omega), e])
  by_contra hc
  have hc' : F.p 1 = 2 ∨ F.p 1 = 3 ∨ F.p 1 = 4 ∨ F.p 1 = 5 ∨ F.p 1 = 6 := by omega
  rcases hc' with e | e | e | e | e <;> have t := hp _ (by omega) e
  · omega
  · have := (two_pos hF hT h hn 1 t).1
    omega
  · omega
  · omega
  · omega

/-- The displacements to the labels `6`, `7`, once both flanks are known. -/
theorem disp_far {F : Frame n} (A : FrameApi F) (hs : Signs F) (B : Bounds F)
    (h0 : -F.x 0 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n) :
    F.D 0 6 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - 2 * n ∧
      (F.D 0 7 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 + F.x 6 ∨
        F.D 0 7 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 + F.x 6 - 2 * n) := by
  obtain ⟨d02, d03, d13, d14, d15, d16, d25, d35, d46⟩ := disp A hs B
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨hn, c1, c2, c3, c4, c5, b0, b1, b4, b5, b6⟩ := B
  have e0 : F.D 0 1 = F.x 0 := rfl
  have e6 : F.D 6 7 = F.x 6 := rfl
  have d06 : F.D 0 6 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - 2 * n := by
    obtain ⟨q, hq, e⟩ := A.D_chain 0 1 6
    have := A.D_lt 0 6
    rcases hq with rfl | rfl | rfl <;> omega
  refine ⟨d06, ?_⟩
  obtain ⟨q, hq, e⟩ := A.D_chain 0 6 7
  have := A.D_lt 0 7
  rcases hq with rfl | rfl | rfl <;> omega

/-- The label after `0` on the second rim is exterior to `0, …, 7`, or it is `5`. -/
theorem p_zero (hF : FrameStatement) (hDi : DirectStatement)
    (hT : ThreeStatement) (h4 : FourContactStatement)
    {F : Frame n} (h : Hyp F) (hs : Signs F) (B : Bounds F)
    (h0 : -F.x 0 < F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 - n) :
    F.p 0 = 5 ∨ 7 < F.p 0 := by
  have A := hF n F h.1 h.2.1
  obtain ⟨d02, d03, d13, d14, d15, d16, d25, d35, d46⟩ := disp A hs B
  obtain ⟨d06, -⟩ := disp_far A hs B h0
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  obtain ⟨hn, c1, c2, c3, c4, c5, b0, b1, b4, b5, b6⟩ := B
  have e0 : F.D 0 1 = F.x 0 := rfl
  have z0 := (A.D_eq_zero 0 0).2 rfl
  have hp (j : ℕ) (hj : j ≤ 7) (e : F.p 0 = j) : F.D 0 j = n - 1 :=
    (A.p_iff 0 j).1 (by rw [Nat.mod_eq_of_lt (by omega), e])
  by_contra hc
  have hc' : F.p 0 = 0 ∨ F.p 0 = 1 ∨ F.p 0 = 2 ∨ F.p 0 = 3 ∨ F.p 0 = 4 ∨ F.p 0 = 6 ∨
    F.p 0 = 7 := by omega
  rcases hc' with e | e | e | e | e | e | e <;> have t := hp _ (by omega) e
  · omega
  · omega
  · have := (two_pos hF hT h hn 0 t).2
    simp only [Nat.reduceAdd] at this
    omega
  · omega
  · have := four_pos hF h4 h hn t
    omega
  · omega
  · have k := (hDi n F 7 h (by omega) (by omega)).1 e
    have f1 := A.fdn_eq 1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have f6 := A.fdn_eq 6 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at f1 f6
    simp only [Nat.reduceSub] at k
    omega

/-- The contact `0⁺ = 5` forces the contact `2⁻ = 4`. -/
theorem contact_five (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    {F : Frame n} (h : Hyp F) (hs : Signs F) (hn : 9 ≤ n) (hc : F.p 0 = 5) : F.m 2 = 4 := by
  have A := hF n F h.1 h.2.1
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := hs
  have key := (hA n (F.shift 4) h).2.2.1 (by rw [A.shift_x]; exact s4)
  have m0 : 0 % n = 0 := Nat.zero_mod n
  have m4 : 4 % n = 4 := Nat.mod_eq_of_lt (by omega)
  have m5 : 5 % n = 5 := Nat.mod_eq_of_lt (by omega)
  rw [A.shift_m, A.shift_p, m4] at key
  have h5 : F.m 5 = 0 := by have := (A.p_m 0 5).1 (by omega); omega
  simp only [Nat.reduceAdd, Nat.add_zero, h5] at key
  have hpl := A.p_lt 4
  have hr : 1 ≤ F.p 4 ∧ F.p 4 ≤ 3 := by
    unfold rel at key
    split_ifs at key <;> omega
  have hp (j : ℕ) (hj : j ≤ 3) (e : F.p 4 = j) : F.D j 4 = 1 - n := by
    have := (A.p_iff 4 j).1 (by rw [Nat.mod_eq_of_lt (by omega), e])
    have := A.D_anti 4 j
    omega
  have hc' : F.p 4 = 1 ∨ F.p 4 = 2 ∨ F.p 4 = 3 := by omega
  rcases hc' with e | e | e
  · have := three_neg hF hT h hn 1 (hp 1 (by omega) e)
    simp only [Nat.reduceAdd] at this
    omega
  · have := (A.p_m 4 2).1 (by rw [e, Nat.mod_eq_of_lt (by omega)])
    omega
  · have := hp 3 (by omega) e
    have e3 : F.D 3 4 = F.x 3 := rfl
    omega

end RunFive
end BergeFulkersonPermutation
end GraphPuzzles
