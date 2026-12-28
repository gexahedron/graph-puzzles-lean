module

public import GraphPuzzles.BergeFulkersonPermutation.FlankTrial

@[expose] public section

/-!
# The neighbours of a low singleton and of a run of four

`LowStatement` (Lemma 8.1), `FlankStatement` (Lemma 8.2) and the comparisons `OuterStatement`
(Lemma 8.3) from the three-step trials.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Flank

variable {n : ℕ}

/-! ### The neighbours of a low -/

/-- A low does not border a doublet. -/
theorem low_doublet (h5 : FiveStatement) {F : Frame n} (S : Std F) :
    ¬ (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ F.x 4 < 0 ∧
      F.x 0 + F.x 1 + F.x 2 = n + 1) := by
  rintro ⟨s0, s1, s2, s3, s4, e⟩
  have A := S.api
  have b0 := S.step 0
  have c := S.ppm 2 s2 s3 s4
  simp only [Nat.reduceAdd] at c
  have k3 := chain A 1 2
  have k4 := chain A 1 3
  have x1 : F.D 1 2 = F.x 1 := rfl
  simp only [Nat.reduceAdd] at k3 k4
  have l3 := A.D_lt 1 3
  have l4 := A.D_lt 1 4
  have d : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by omega
  have R := (rules_five h5 S (by omega) (by omega) (by omega) (by omega)).2.1 s0 (by omega) s4
  omega

/-- Three consecutive singletons are not low, high, low. -/
theorem low_high_low (h5 : FiveStatement) {F : Frame n} (S : Std F) (S' : Std F.flip) :
    ¬ (0 < F.x 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ 0 < F.x 4 ∧
      F.x 0 + F.x 1 + F.x 2 = n + 1 ∧ F.x 2 + F.x 3 + F.x 4 = n + 1) := by
  rintro ⟨s0, s1, s2, s3, s4, e, e'⟩
  have A := S.api
  have b0 := S.step 0
  have b2 := S.step 2
  have b4 := S.step 4
  have c := S'.pmp 1
  simp only [A.flip_x, Nat.reduceAdd] at c
  have c' := c (by omega) (by omega) (by omega)
  have k3 := chain A 1 2
  have k4 := chain A 1 3
  have x1 : F.D 1 2 = F.x 1 := rfl
  simp only [Nat.reduceAdd] at k3 k4
  have l3 := A.D_lt 1 3
  have l4 := A.D_lt 1 4
  have d : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by omega
  have R := (rules_five h5 S (by omega) (by omega) (by omega) (by omega)).1 s0 (by omega) s4
  omega

/-- **Lemma 8.1 (neighbours of a low).** -/
theorem lowStatement (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hN : SmallStatement) (h5 : FiveStatement) : LowStatement := fun _ F h ↦
  ⟨low_doublet h5 (std hF hA hT hN F h),
    low_high_low h5 (std hF hA hT hN F h) (std hF hA hT hN F.flip h)⟩

/-! ### The flanks of a run of four -/

/-- The pairs of a run of four and the bound for the step before it. -/
theorem first_flank (hR : RunsStatement) (h5 : FiveStatement) {F : Frame n} (S : Std F)
    (s0 : F.x 0 < 0) (s1 : 0 < F.x 1) (s2 : 0 < F.x 2) (s3 : 0 < F.x 3) (s4 : 0 < F.x 4)
    (s5 : F.x 5 < 0) :
    F.x 1 + F.x 2 < n ∧ n < F.x 2 + F.x 3 ∧ F.x 3 + F.x 4 < n ∧
      -F.x 0 < F.x 1 + (F.x 2 + F.x 3 - n) := by
  have A := S.api
  have b1 := S.step 1
  have b3 := S.step 3
  have c1 := (hR n F S.hyp).2.1 s0 s1 s2
  have c3 := S.ppm 3 s3 s4 s5
  have c2 := S.ppp 1 s1 s2 s3
  simp only [Nat.reduceAdd] at c2 c3
  have k3 := chain A 1 2
  have k4 := chain A 1 3
  have x1 : F.D 1 2 = F.x 1 := rfl
  simp only [Nat.reduceAdd] at k3 k4
  have l3 := A.D_lt 1 3
  have l4 := A.D_lt 1 4
  have d : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 - 2 * n := by omega
  have R := (rules_five h5 S (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.1 s0
    (by omega) s4
  omega

/-- The middle pair of a run of four does not have the sum `n + 1`. -/
theorem excess_ne_one (hD : DAdjStatement) (g4 : GenFourStatement) (hR : RunsStatement)
    (h5 : FiveStatement) {F : Frame n} (S : Std F)
    (s0 : F.x 0 < 0) (s1 : 0 < F.x 1) (s2 : 0 < F.x 2) (s3 : 0 < F.x 3) (s4 : 0 < F.x 4)
    (s5 : F.x 5 < 0) : F.x 2 + F.x 3 ≠ n + 1 := by
  intro e
  obtain ⟨c1, -, c3, c0⟩ := first_flank hR h5 S s0 s1 s2 s3 s4 s5
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have b4 := S.step 4
  have lt (j k : ℕ) := A.D_lt j k
  have ch (j k l : ℕ) (e : k + 1 = l) : F.D j l = F.D j k + F.x k ∨
      F.D j l = F.D j k + F.x k + 2 * n ∨ F.D j l = F.D j k + F.x k - 2 * n := e ▸ chain A j k
  have x0 : F.D 0 1 = F.x 0 := rfl
  have x1 : F.D 1 2 = F.x 1 := rfl
  have x2 : F.D 2 3 = F.x 2 := rfl
  have x3 : F.D 3 4 = F.x 3 := rfl
  have x4 : F.D 4 5 = F.x 4 := rfl
  have d02 : F.D 0 2 = F.x 0 + F.x 1 := by have := ch 0 1 2 rfl; have := lt 0 2; omega
  -- the flank and the first step of the run differ, for otherwise `0 = 2`
  have z02 : F.D 0 2 ≠ 0 := fun z ↦ by
    have := (A.D_eq_zero 0 2).1 z
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have d03 : F.D 0 3 = F.x 0 + F.x 1 + F.x 2 := by have := ch 0 2 3 rfl; have := lt 0 3; omega
  have d04 : F.D 0 4 = F.x 0 + F.x 1 + 1 - n := by have := ch 0 3 4 rfl; have := lt 0 4; omega
  have d05 : F.D 0 5 = F.x 0 + F.x 1 + F.x 4 + 1 - n := by
    have := ch 0 4 5 rfl; have := lt 0 5; omega
  have d24 : F.D 2 4 = 1 - n := by have := ch 2 3 4 rfl; have := lt 2 4; omega
  have d25 : F.D 2 5 = F.x 4 + 1 - n := by have := ch 2 4 5 rfl; have := lt 2 5; omega
  have d13 : F.D 1 3 = F.x 1 + F.x 2 := by have := ch 1 2 3 rfl; have := lt 1 3; omega
  have d14 : F.D 1 4 = F.x 1 + 1 - n := by have := ch 1 3 4 rfl; have := lt 1 4; omega
  have d15 : F.D 1 5 = F.x 1 + F.x 4 + 1 - n := by have := ch 1 4 5 rfl; have := lt 1 5; omega
  have d35 : F.D 3 5 = F.x 3 + F.x 4 := by have := ch 3 4 5 rfl; have := lt 3 5; omega
  have z0 := (A.D_eq_zero 0 0).2 rfl
  have z5 := (A.D_eq_zero 5 5).2 rfl
  have hm : 5 < F.m 0 := by
    by_contra hc
    have hc' : F.m 0 = 0 ∨ F.m 0 = 1 ∨ F.m 0 = 2 ∨ F.m 0 = 3 ∨ F.m 0 = 4 ∨ F.m 0 = 5 := by omega
    rcases hc' with e | e | e | e | e | e <;> have := (m_eq A (by omega)).1 e <;> omega
  have hp : 5 < F.p 5 := by
    by_contra hc
    have hc' : F.p 5 = 0 ∨ F.p 5 = 1 ∨ F.p 5 = 2 ∨ F.p 5 = 3 ∨ F.p 5 = 4 ∨ F.p 5 = 5 := by omega
    rcases hc' with e | e | e | e | e | e <;> have t := (p_eq A (by omega)).1 e <;>
      rw [A.D_anti] at t <;> omega
  have f1 := fd_neg A (j := 1) (by omega) (by omega) (by omega)
  have f2 := fd_pos A (j := 2) (by omega) (by omega) (by omega)
  have f3 := fd_pos A (j := 3) (by omega) (by omega) (by omega)
  have hodd := S.hyp.1
  exact trial hD g4 A S.hyp hn (by omega) hm hp ((m_eq A (by omega)).2 d24) (by omega) (by omega)
    (by omega)

/-- **Lemma 8.2**, the inequalities. -/
theorem flanks (hF : FrameStatement) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hA : AdjStatement) (hT : ThreeStatement) (hN : SmallStatement) (hR : RunsStatement)
    (h5 : FiveStatement) {F : Frame n} (h : Hyp F)
    (s0 : F.x 0 < 0) (s1 : 0 < F.x 1) (s2 : 0 < F.x 2) (s3 : 0 < F.x 3) (s4 : 0 < F.x 4)
    (s5 : F.x 5 < 0) :
    3 ≤ F.x 2 + F.x 3 - n ∧ -F.x 0 < F.x 1 + (F.x 2 + F.x 3 - n) ∧
      -F.x 5 < F.x 4 + (F.x 2 + F.x 3 - n) := by
  have S := std hF hA hT hN F h
  have A := S.api
  have b2 := S.step 2
  have b3 := S.step 3
  have hodd := h.1
  obtain ⟨-, c2, -, c0⟩ := first_flank hR h5 S s0 s1 s2 s3 s4 s5
  have ne := excess_ne_one hD g4 hR h5 S s0 s1 s2 s3 s4 s5
  have r (k : ℕ) (hk : k < 6) := A.rev_x 6 k hk
  have r0 := r 0 (by omega)
  have r1 := r 1 (by omega)
  have r2 := r 2 (by omega)
  have r3 := r 3 (by omega)
  have r4 := r 4 (by omega)
  have r5 := r 5 (by omega)
  simp only [Nat.reduceSub, Nat.sub_self, Nat.sub_zero] at r0 r1 r2 r3 r4 r5
  have q := (first_flank hR h5 (std hF hA hT hN (F.rev 6) h) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).2.2.2
  omega

/-- The step before a run of four is a singleton. -/
theorem flank_single (hF : FrameStatement) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hA : AdjStatement) (hT : ThreeStatement) (hN : SmallStatement) (hR : RunsStatement)
    (h5 : FiveStatement) {F : Frame n} (h : Hyp F) :
    ¬ (F.x 0 < 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ 0 < F.x 3 ∧ 0 < F.x 4 ∧ 0 < F.x 5 ∧ F.x 6 < 0) := by
  rintro ⟨s0, s1, s2, s3, s4, s5, s6⟩
  have S := std hF hA hT hN F h
  have A := S.api
  have b4 := S.step 4
  have q := flanks hF hD g4 hA hT hN hR h5 (F := F.shift 1) h
  have c := (hR n (F.shift 1) h).2.1
  simp only [A.shift_x, Nat.reduceAdd] at q c
  have q' := q s1 s2 s3 s4 s5 s6
  have c' := c s1 s2 s3
  have k3 := chain A 1 2
  have k4 := chain A 1 3
  have x1 : F.D 1 2 = F.x 1 := rfl
  simp only [Nat.reduceAdd] at k3 k4
  have l2 := A.D_lt 1 2
  have l3 := A.D_lt 1 3
  have l4 := A.D_lt 1 4
  have d : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by omega
  have R := (rules_five h5 S (by omega) (by omega) (by omega) (by omega)).2.2.1 s0 (by omega) s4
  omega

/-- There is no contact `0⁻ = 2`. -/
theorem no_two (hF : FrameStatement) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hA : AdjStatement) (hT : ThreeStatement) (hN : SmallStatement) (hR : RunsStatement)
    (hV : RunFiveStatement) (h5 : FiveStatement) (F : Frame n) (h : Hyp F) : F.m 0 ≠ 2 := by
  intro e
  have S := std hF hA hT hN F h
  have A := S.api
  obtain ⟨a, b, c⟩ := (hT n F h).2.2.2.1 e
  obtain ⟨t, t0, t1, t2, t3, t4, t5⟩ := run_four hR hV S a b (by omega)
  have q := flanks hF hD g4 hA hT hN hR h5 (F := F.shift t) h
  simp only [A.shift_x, Nat.add_zero] at q
  have := q t0 t1 (by omega) (by omega) t4 t5
  omega

/-- **Lemma 8.2 (flanks of a run of four).** -/
theorem flankStatement (hF : FrameStatement) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hA : AdjStatement) (hT : ThreeStatement) (hN : SmallStatement) (hR : RunsStatement)
    (hV : RunFiveStatement) (h5 : FiveStatement) : FlankStatement := fun n F h ↦
  ⟨flanks hF hD g4 hA hT hN hR h5 h, flank_single hF hD g4 hA hT hN hR h5 h,
    no_two hF hD g4 hA hT hN hR hV h5 F h, fun e ↦
      no_two hF hD g4 hA hT hN hR hV h5 F.flip h (by
        rw [(hF n F h.1 h.2.1).flip_m]; exact e)⟩

/-! ### The comparisons from the three-step trials -/

/-- **Lemma 8.3**, first and third lines of (17): two comparisons from the three-step trials. -/
theorem outerStatement (hF : FrameStatement) (hD : DAdjStatement) (g4 : GenFourStatement)
    (hA : AdjStatement) (hTe : TestTwoStatement) (hT : ThreeStatement) (hN : SmallStatement)
    (hR : RunsStatement) (hV : RunFiveStatement) (h5 : FiveStatement) : OuterStatement := by
  intro n F h
  have S := std hF hA hT hN F h
  have A := S.api
  have hn := S.nine
  have hFl := flankStatement hF hD g4 hA hT hN hR hV h5
  have b0 := S.step 0
  have b1 := S.step 1
  have b2 := S.step 2
  -- no contacts at distance two
  have n0 := (hFl n F h).2.2
  have n1 := (hFl n (F.shift 1) h).2.2
  rw [ne_eq, ne_eq, m_eq A (by omega), p_eq A (by omega)] at n0
  have B := hF n (F.shift 1) h.1 h.2.1
  rw [ne_eq, ne_eq, m_eq B (by omega), p_eq B (by omega), A.shift_D] at n1
  simp only [Nat.reduceAdd] at n1
  have x0 : F.D 0 1 = F.x 0 := rfl
  have x1 : F.D 1 2 = F.x 1 := rfl
  have x2 : F.D 2 3 = F.x 2 := rfl
  have k2 := chain A 0 1
  have k3 := chain A 0 2
  simp only [Nat.reduceAdd] at k2 k3
  have l2 := A.D_lt 0 2
  have l3 := A.D_lt 0 3
  have z (j : ℕ) := (A.D_eq_zero j j).2 rfl
  have z0 := z 0
  have z1 := z 1
  have z2 := z 2
  have z3 := z 3
  have a01 := A.D_anti 0 1
  have a02 := A.D_anti 0 2
  have a03 := A.D_anti 0 3
  have a12 := A.D_anti 1 2
  have a13 := A.D_anti 1 3
  have a23 := A.D_anti 2 3
  have pe (i : ℕ) (hc : ∀ j, j ≤ 3 → F.D i j ≠ n - 1) : 3 < F.p i := by
    by_contra hcon
    exact hc _ (by omega) ((p_eq A (A.p_lt i)).1 rfl)
  have me (i : ℕ) (hc : ∀ j, j ≤ 3 → F.D i j ≠ 1 - n) : 3 < F.m i := by
    by_contra hcon
    exact hc _ (by omega) ((m_eq A (A.m_lt i)).1 rfl)
  have four {j : ℕ} (hj : j ≤ 3) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  constructor
  · intro s0 s1 s2 c1 c2
    have d03 : F.D 0 3 = F.x 0 + F.x 1 + F.x 2 - 2 * n := by omega
    have hτ : ¬ 0 < F.D 0 3 := by omega
    have e0 : 3 < F.m 0 := me 0 fun j hj ↦ by rcases four hj with rfl | rfl | rfl | rfl <;> omega
    have e2 : 3 < F.p 2 := pe 2 fun j hj ↦ by rcases four hj with rfl | rfl | rfl | rfl <;> omega
    have e3 : 3 < F.p 3 := pe 3 fun j hj ↦ by rcases four hj with rfl | rfl | rfl | rfl <;> omega
    have hX : ¬ F.Xext 3 := by unfold Frame.Xext; omega
    have hY : F.mY 3 = F.p 2 := by simp [Frame.mY, s2]
    have hB : F.mB 3 = F.p 3 := by simp only [Frame.mB, hτ, ↓reduceIte]
    have hN : F.NoDbl 3 := by
      refine ⟨?_, by rw [hB]; exact e3, fun e ↦ (hX e).elim, fun _ ↦ by rw [hY]; exact e2⟩
      simp only [Frame.mA, hτ, ↓reduceIte]
      exact e0
    have t := (hTe n F 3 h (by omega) (by omega) hN).1 hX
    rw [hY, hB] at t
    exact ⟨e2, t⟩
  · intro s0 s1 s2 c1 c2
    have d03 : F.D 0 3 = F.x 0 + F.x 1 + F.x 2 := by omega
    have hτ : 0 < F.D 0 3 := by omega
    have e0 : 3 < F.p 0 := pe 0 fun j hj ↦ by rcases four hj with rfl | rfl | rfl | rfl <;> omega
    have e1 : 3 < F.p 1 := pe 1 fun j hj ↦ by rcases four hj with rfl | rfl | rfl | rfl <;> omega
    have e3 : 3 < F.m 3 := me 3 fun j hj ↦ by rcases four hj with rfl | rfl | rfl | rfl <;> omega
    have hY : ¬ F.Yext 3 := by
      unfold Frame.Yext
      simp only [Nat.reduceSub]
      omega
    have hX : F.mX = F.p 1 := by
      have : ¬ 0 < F.x 0 := by omega
      simp only [Frame.mX, this, ↓reduceIte]
    have hAm : F.mA 3 = F.p 0 := by simp only [Frame.mA, hτ, ↓reduceIte]
    have hN : F.NoDbl 3 := by
      refine ⟨by rw [hAm]; exact e0, ?_, fun _ ↦ by rw [hX]; exact e1, fun e ↦ (hY e).elim⟩
      simp only [Frame.mB, hτ, ↓reduceIte]
      exact e3
    have t := (hTe n F 3 h (by omega) (by omega) hN).2 hY
    rw [hX, hAm] at t
    exact ⟨e0, t⟩

end Flank
end BergeFulkersonPermutation
end GraphPuzzles
