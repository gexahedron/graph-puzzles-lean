module

public import GraphPuzzles.BergeFulkersonPermutation.DoubleBase

@[expose] public section

/-!
# The comparison for three steps, and two adjacent doublets

`short_first` (Lemma 9.1), from the trial on `0, 3`, and `doublets` (Lemma 9.2), from the
five-step rules on the first five and on the last five of six steps.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Double

variable {n : ℕ}

/-- The comparison for three steps `s, -u, -v` with `s > u + v`. -/
theorem short_first (hA : AdjStatement) (hFi : FirstStatement) {F : Frame n} (A : FrameApi F)
    (hn : 5 ≤ n)
    (step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
      F.x s % 2 = 0) (h : Hyp F) (s0 : 0 < F.x 0) (s1 : F.x 1 < 0) (s2 : F.x 2 < 0)
    (hs : -F.x 1 - F.x 2 < F.x 0) :
    3 < F.m 3 ∧ ((3 < F.m 1 ∧ F.m 1 < F.m 3) ∨ (3 < F.m 2 ∧ F.m 2 < F.m 3)) := by
  have b0 := step 0
  have b1 := step 1
  have b2 := step 2
  have x0 : F.x 0 = F.D 0 1 := rfl
  have x1 : F.x 1 = F.D 1 2 := rfl
  have x2 : F.x 2 = F.D 2 3 := rfl
  have d02 := step_red A 0 1 (by omega) (by omega)
  have d03 := step_red A 0 2 (by simp only [Nat.reduceAdd] at d02; omega)
    (by simp only [Nat.reduceAdd] at d02; omega)
  have d13 := step_red A 1 2 (by omega) (by omega)
  simp only [Nat.reduceAdd] at d02 d03 d13
  have z (k : ℕ) := (A.D_eq_zero k k).2 rfl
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
  have ep := (p_eq A (A.p_lt 0)).1 rfl
  have em (k : ℕ) := (m_eq A (i := k) (A.m_lt k)).1 rfl
  have e1 := em 1
  have e2 := em 2
  have e3 := em 3
  have le3 (a : ℕ) (ha : ¬ 3 < a) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have p0 : 3 < F.p 0 := by
    by_contra hc
    rcases le3 _ hc with r | r | r | r <;> rw [r] at ep <;> omega
  have m1 : 3 < F.m 1 := by
    by_contra hc
    rcases le3 _ hc with r | r | r | r <;> rw [r] at e1 <;> omega
  have m2 : 3 < F.m 2 := by
    by_contra hc
    rcases le3 _ hc with r | r | r | r <;> rw [r] at e2 <;> omega
  have m3 : 3 < F.m 3 := by
    by_contra hc
    rcases le3 _ hc with r | r | r | r <;> rw [r] at e3 <;> omega
  have hτ : 0 < F.D 0 3 := by omega
  have hX : F.mX = F.m 1 := by simp only [Frame.mX, s0, ↓reduceIte]
  have hAA : F.mA 3 = F.p 0 := by simp only [Frame.mA, hτ, ↓reduceIte]
  have hB : F.mB 3 = F.m 3 := by simp only [Frame.mB, hτ, ↓reduceIte]
  have hY : F.mY 3 = F.m 2 := by
    simp only [Frame.mY, Nat.reduceSub, not_lt.2 s2.le, ↓reduceIte]
  have key := hFi n F 3 h (Or.inl rfl) (by omega)
    ⟨by rwa [hAA], by rwa [hB], fun _ ↦ by rwa [hX], fun _ ↦ by rwa [hY]⟩
    ⟨fun _ ↦ s0, fun _ ↦ hτ⟩
  rw [hX, hAA, hB, hY] at key
  have ad := ((hA n F h).2.2.1 s0).2
  have i1 : F.m 3 ≠ F.m 1 := fun e ↦ by
    have := A.m_inj 3 1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have i2 : F.m 3 ≠ F.m 2 := fun e ↦ by
    have := A.m_inj 3 2 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine ⟨m3, ?_⟩
  by_contra hc
  exact key ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩

/-- **Two adjacent doublets.** -/
theorem doublets {F : Frame n} (S : Std F) (s0 : F.x 0 < 0) (s1 : 0 < F.x 1) (s2 : 0 < F.x 2)
    (s3 : F.x 3 < 0) (s4 : F.x 4 < 0) (s5 : 0 < F.x 5) :
    F.x 1 + F.x 2 ≠ -F.x 3 - F.x 4 ∧
    (-F.x 3 - F.x 4 < F.x 1 + F.x 2 →
      -F.x 0 - F.x 3 < F.x 1 + F.x 2 ∧
      ((-F.x 3 - F.x 4 < F.x 2 ∧ n - F.x 3 - F.x 4 < F.x 2 + F.x 5) ∨
        (F.x 2 < -F.x 3 - F.x 4 ∧ F.x 1 + F.x 2 + F.x 5 = n + 1 - F.x 3 - F.x 4 ∧
          F.m 1 = 6))) := by
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have b4 := S.step 4
  have b5 := S.step 5
  have hP := (S.pos 1).dbl s1 s2
  have hQ := (S.neg 3).dbl
  simp only [A.flip_x, Nat.reduceAdd] at hP hQ
  have hQ := hQ (by omega) (by omega)
  have x1 : F.x 1 = F.D 1 2 := rfl
  have x2 : F.x 2 = F.D 2 3 := rfl
  have d13 : F.D 1 3 = F.x 1 + F.x 2 := step_red A 1 2 (by omega) (by omega)
  have d14 : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by
    rw [← d13]; exact step_red A 1 3 (by omega) (by omega)
  have d15 : F.D 1 5 = F.x 1 + F.x 2 + F.x 3 + F.x 4 := by
    rw [← d14]; exact step_red A 1 4 (by omega) (by omega)
  have d24 : F.D 2 4 = F.x 2 + F.x 3 := step_red A 2 3 (by omega) (by omega)
  have d25 : F.D 2 5 = F.x 2 + F.x 3 + F.x 4 := by
    rw [← d24]; exact step_red A 2 4 (by omega) (by omega)
  have z15 := ne_zero A (j := 1) (k := 5) (by omega) (by omega) (by omega)
  have z25 := ne_zero A (j := 2) (k := 5) (by omega) (by omega) (by omega)
  refine ⟨by omega, fun hPQ ↦ ?_⟩
  -- the first five steps
  have r := S.rules 0 (fun e ↦ by
      have := (S.neg 0).c5
      simp only [A.flip_x, A.flip_D, Nat.zero_add] at this
      have := this (by simp only [Nat.zero_add] at e; omega)
      omega)
    (fun e ↦ by have := ((S.pos 0).c5 e).1; omega)
  simp only [Nat.zero_add] at r
  have r4 := r.2.2.2.1 s0 (by omega) s4
  refine ⟨by omega, ?_⟩
  -- the last five steps
  by_cases c : F.D 1 6 = 1 - n
  · have t := (S.pos 1).c5 c
    simp only [Nat.reduceAdd] at t
    exact Or.inr ⟨by omega, by omega, (m_eq A (by omega)).2 c⟩
  · have r := S.rules 1 (fun e ↦ by
      have := (S.neg 1).c5
      simp only [A.flip_x, A.flip_D, Nat.reduceAdd] at this
      have := this (by simp only [Nat.reduceAdd] at e; omega)
      omega) c
    simp only [Nat.reduceAdd] at r
    rcases lt_or_gt_of_ne z25 with g | g
    · have := r.2.2.2.2.2.2.2 s1 g s5
      omega
    · have := r.1 s1 g s5
      omega

/-- In either case of `doublets` the last step exceeds the smaller doublet. -/
theorem doublets_last {F : Frame n} (S : Std F) (s0 : F.x 0 < 0) (s1 : 0 < F.x 1)
    (s2 : 0 < F.x 2) (s3 : F.x 3 < 0) (s4 : F.x 4 < 0) (s5 : 0 < F.x 5)
    (h : -F.x 3 - F.x 4 < F.x 1 + F.x 2) : -F.x 3 - F.x 4 < F.x 5 := by
  have := ((doublets S s0 s1 s2 s3 s4 s5).2 h).2
  have hP := (S.pos 1).dbl s1 s2
  simp only [Nat.reduceAdd] at hP
  omega

end Double
end BergeFulkersonPermutation
end GraphPuzzles
