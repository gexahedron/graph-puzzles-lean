module

public import GraphPuzzles.BergeFulkersonPermutation.DoublePair

@[expose] public section

/-!
# No contact at distance five

A contact `0⁻ = 5` whose first two steps are a doublet (`Tail` collects the arithmetic of the five
steps `a, b, -c, ±d, z`). If the preceding step is a singleton, the trial on seven steps
contradicts the rule table (`single`); if the preceding two steps are a doublet, the comparison
for three steps gives a contact which does not exist (`double`). `contact` is the general case.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Double

variable {n : ℕ}

/-- The arithmetic of a contact between `s` and `s + 5` whose first two steps are a doublet: the
fourth step has either sign, the sums are not reduced, and the third step is smaller than the
doublet. -/
theorem tail {F : Frame n} (S : Std F) (s : ℕ) (hc : F.D s (s + 5) = 1 - n)
    (h1 : 0 < F.x (s + 1)) :
    0 < F.x s ∧ F.x (s + 2) < 0 ∧ 0 < F.x (s + 4) ∧
      F.x (s + 1) + F.x (s + 2) + F.x (s + 3) < 0 ∧
      F.x s + F.x (s + 1) + F.x (s + 2) + F.x (s + 3) + F.x (s + 4) = n + 1 ∧
      0 < F.x s + F.x (s + 1) + F.x (s + 2) ∧
      (0 < F.x (s + 3) → F.x (s + 1) + F.x (s + 3) < -F.x (s + 2)) := by
  have A := S.api
  obtain ⟨c1, c2, c3, c4⟩ := (S.pos s).c5 hc
  have b0 := S.step s
  have b1 := S.step (s + 1)
  have b2 := S.step (s + 2)
  have b3 := S.step (s + 3)
  have b4 := S.step (s + 4)
  have s2 : F.x (s + 2) < 0 := by
    by_contra
    exact (S.pos s).no3 ⟨c1, h1, by omega⟩
  have hP := (S.pos s).dbl c1 h1
  have hr := (S.pos s).highr c1 h1 s2
  have hQ := (S.neg (s + 2)).dbl
  have hZ := (S.pos (s + 3)).dbl
  simp only [A.flip_x, Nat.add_assoc, Nat.reduceAdd] at hQ hZ
  have x1 : F.x (s + 1) = F.D (s + 1) (s + 2) := rfl
  have d3 : F.D (s + 1) (s + 3) = F.x (s + 1) + F.x (s + 2) :=
    step_red A (s + 1) (s + 2) (by omega) (by omega)
  have d4 : F.D (s + 1) (s + 4) = F.x (s + 1) + F.x (s + 2) + F.x (s + 3) := by
    rw [← d3]
    apply step_red A (s + 1) (s + 3) <;> rcases b3.1 with g | g <;> omega
  refine ⟨c1, s2, c2, by omega, by omega, ?_, hr⟩
  rcases b3.1 with g | g
  · have := hZ (by omega) c2
    omega
  · omega

/-- The step before the doublet is a singleton. -/
theorem single (hR : RulesStatement) {F : Frame n} (S : Std F) (s0 : 0 < F.x 0) (s1 : F.x 1 < 0)
    (s3 : 0 < F.x 3) (hc : F.D 2 7 = 1 - n) : False := by
  have A := S.api
  have hn := S.nine
  obtain ⟨s2, s4, s6, t1, t2, t3, t4⟩ := tail S 2 hc s3
  simp only [Nat.reduceAdd] at s2 s4 s6 t1 t2 t3 t4
  have hi := (S.pos 0).highl s0 s1 s2 s3
  have hP := (S.pos 2).dbl s2 s3
  simp only [Nat.zero_add, Nat.reduceAdd] at hi hP
  have b0 := S.step 0
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have b4 := S.step 4
  have b5 := S.step 5
  have b6 := S.step 6
  -- contacts at distances two, three and four
  have n13 : F.D 1 3 ≠ 1 - n := (S.pos 1).c2
  have n14 : F.D 1 4 ≠ 1 - n := fun e ↦ by have := ((S.pos 1).c3 e).1; omega
  have n15 : F.D 1 5 ≠ 1 - n := fun e ↦ by have := ((S.pos 1).c4 e).1; omega
  have n26 : F.D 2 6 ≠ 1 - n := fun e ↦ by
    have := ((S.pos 2).c4 e).2.1
    simp only [Nat.reduceAdd] at this
    omega
  have n36 : F.D 3 6 ≠ 1 - n := fun e ↦ by
    have := (S.pos 3).c3 e
    simp only [Nat.reduceAdd] at this
    omega
  have n46 : F.D 4 6 ≠ 1 - n := (S.pos 4).c2
  have n37 : F.D 3 7 ≠ n - 1 := fun e ↦ by
    have := (S.neg 3).c4
    simp only [A.flip_x, A.flip_D, Nat.reduceAdd] at this
    have := (this (by omega)).1
    omega
  have n47 : F.D 4 7 ≠ n - 1 := fun e ↦ by
    have := (S.neg 4).c3
    simp only [A.flip_x, A.flip_D, Nat.reduceAdd] at this
    have := (this (by omega)).2.2.1
    omega
  have n57 : F.D 5 7 ≠ n - 1 := fun e ↦ by
    have := (S.neg 5).c2
    simp only [A.flip_D, Nat.reduceAdd] at this
    omega
  -- displacements from `0` and `1`
  have x0 : F.x 0 = F.D 0 1 := rfl
  have x1 : F.x 1 = F.D 1 2 := rfl
  have x5 : F.x 5 = F.D 5 6 := rfl
  have x6 : F.x 6 = F.D 6 7 := rfl
  have d02 : F.D 0 2 = F.x 0 + F.x 1 := step_red A 0 1 (by omega) (by omega)
  have d03 : F.D 0 3 = F.x 0 + F.x 1 + F.x 2 := by
    rw [← d02]; exact step_red A 0 2 (by omega) (by omega)
  have d04 : F.D 0 4 = F.x 0 + F.x 1 + F.x 2 + F.x 3 := by
    rw [← d03]; exact step_red A 0 3 (by omega) (by omega)
  have d05 : F.D 0 5 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 := by
    rw [← d04]; exact step_red A 0 4 (by omega) (by omega)
  have d06 : F.D 0 6 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 := by
    rw [← d05]; exact step_red A 0 5 (by omega) (by omega)
  have d07 : F.D 0 7 = n + 1 + F.x 0 + F.x 1 := by
    have : F.D 0 7 = F.D 0 6 + F.x 6 := step_red A 0 6 (by omega) (by omega)
    omega
  have d13 : F.D 1 3 = F.x 1 + F.x 2 := step_red A 1 2 (by omega) (by omega)
  have d14 : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by
    rw [← d13]; exact step_red A 1 3 (by omega) (by omega)
  have d15 : F.D 1 5 = F.x 1 + F.x 2 + F.x 3 + F.x 4 := by
    rw [← d14]; exact step_red A 1 4 (by omega) (by omega)
  have d16 : F.D 1 6 = F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 := by
    rw [← d15]; exact step_red A 1 5 (by omega) (by omega)
  have d17 : F.D 1 7 = n + 1 + F.x 1 := by
    have : F.D 1 7 = F.D 1 6 + F.x 6 := step_red A 1 6 (by omega) (by omega)
    omega
  -- the four doubled neighbours are exterior
  have z (k : ℕ) := (A.D_eq_zero k k).2 rfl
  have z0 := z 0
  have z1 := z 1
  have z6 := z 6
  have z7 := z 7
  have le7 (a : ℕ) (ha : ¬ 7 < a) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
    a = 7 := by omega
  have p0 : 7 < F.p 0 := by
    by_contra hc'
    have e := (p_eq A (A.p_lt 0)).1 rfl
    rcases le7 _ hc' with r | r | r | r | r | r | r | r <;> rw [r] at e <;> omega
  have m1 : 7 < F.m 1 := by
    by_contra hc'
    have e := (m_eq A (A.m_lt 1)).1 rfl
    have := A.D_anti 0 1
    rcases le7 _ hc' with r | r | r | r | r | r | r | r <;> rw [r] at e <;> omega
  have m7 : 7 < F.m 7 := by
    by_contra hc'
    have e := (m_eq A (A.m_lt 7)).1 rfl
    rw [A.D_anti _ 7] at e
    rcases le7 _ hc' with r | r | r | r | r | r | r | r <;> rw [r] at e <;> omega
  have p6 : 7 < F.p 6 := by
    by_contra hc'
    have e := (p_eq A (A.p_lt 6)).1 rfl
    rw [A.D_anti _ 6] at e
    have := A.D_anti 6 7
    rcases le7 _ hc' with r | r | r | r | r | r | r | r <;> rw [r] at e <;> omega
  have hτ : 0 < F.D 0 7 := by omega
  have r := hR n F 7 S.hyp (by omega) (by omega)
    ⟨by simpa only [Frame.mA, hτ, ↓reduceIte] using p0,
      by simpa only [Frame.mB, hτ, ↓reduceIte] using m7,
      fun _ ↦ by simpa only [Frame.mX, s0, ↓reduceIte] using m1,
      fun _ ↦ by simpa only [Frame.mY, Nat.reduceSub, s6, ↓reduceIte] using p6⟩
  simp only [Nat.reduceSub] at r
  have := r.2.2.2.2.2.2.2 s0 (by omega) s6
  omega

/-- The two steps before the doublet are a doublet. -/
theorem double (hA : AdjStatement) (hFi : FirstStatement)
    (hStd : ∀ F : Frame n, Hyp F → Std F) {F : Frame n} (h : Hyp F) (s0 : 0 < F.x 0)
    (s1 : F.x 1 < 0) (s2 : F.x 2 < 0) (s4 : 0 < F.x 4) (hc : F.D 3 8 = 1 - n) : False := by
  have S := hStd F h
  have A := S.api
  have hn := S.nine
  obtain ⟨s3, s5, s7, t1, t2, t3, t4⟩ := tail S 3 hc s4
  simp only [Nat.reduceAdd] at s3 s5 s7 t1 t2 t3 t4
  -- the preceding doublet is the smaller one
  have dl := doublets (hStd F.flip h)
  have dll := doublets_last (hStd F.flip h)
  simp only [A.flip_x] at dl dll
  have ne := (dl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1
  have lt : -F.x 1 - F.x 2 < F.x 3 + F.x 4 := by
    by_contra
    have := dll (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have rl := doublets_last (hStd (F.rev 6) h)
  rw [A.rev_x 6 0 (by omega), A.rev_x 6 1 (by omega), A.rev_x 6 2 (by omega),
    A.rev_x 6 3 (by omega), A.rev_x 6 4 (by omega), A.rev_x 6 5 (by omega)] at rl
  simp only [Nat.reduceSub] at rl
  have big := rl s5 s4 s3 s2 s1 s0 (by omega)
  clear dl dll rl
  have key := (short_first hA hFi A (by omega) S.step h s0 s1 s2 (by omega)).2
  rw [(m_eq A (by omega)).2 hc] at key
  have hP := (S.pos 3).dbl s3 s4
  simp only [Nat.reduceAdd] at hP
  have b7 := S.step 7
  have b5 := S.step 5
  have b6 := S.step 6
  have x1 : F.x 1 = F.D 1 2 := rfl
  have b1 := S.step 1
  have b2 := S.step 2
  have d13 : F.D 1 3 = F.x 1 + F.x 2 := step_red A 1 2 (by omega) (by omega)
  have d14 : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by
    rw [← d13]; exact step_red A 1 3 (by omega) (by omega)
  have d15 : F.D 1 5 = F.x 1 + F.x 2 + F.x 3 + F.x 4 := by
    rw [← d14]; exact step_red A 1 4 (by omega) (by omega)
  have d16 : F.D 1 6 = F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 := by
    rw [← d15]; exact step_red A 1 5 (by omega) (by omega)
  have d17 : F.D 1 7 = F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 + F.x 6 := by
    rw [← d16]; exact step_red A 1 6 (by omega) (by omega)
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have e := (m_eq A (A.m_lt 1)).1 rfl
    have : F.m 1 = 4 ∨ F.m 1 = 5 ∨ F.m 1 = 6 ∨ F.m 1 = 7 := by omega
    rcases this with r | r | r | r <;> rw [r] at e <;> omega
  · have e := (m_eq A (A.m_lt 2)).1 rfl
    have : F.m 2 = 4 ∨ F.m 2 = 5 ∨ F.m 2 = 6 ∨ F.m 2 = 7 := by omega
    rcases this with r | r | r | r <;> rw [r] at e
    · exact (S.pos 2).c2 e
    · have := ((S.pos 2).c3 e).1
      omega
    · have := ((S.pos 2).c4 e).1
      omega
    · have := ((S.pos 2).c5 e).1
      omega

/-- No contact `0⁻ = 5` whose first two steps are a doublet. -/
theorem contact_doublet (hA : AdjStatement) (hR : RulesStatement)
    (hFi : FirstStatement) (hStd : ∀ F : Frame n, Hyp F → Std F) {F : Frame n} (h : Hyp F)
    (hc : F.D 0 5 = 1 - n) (h1 : 0 < F.x 1) : False := by
  have S := hStd F h
  have A := S.api
  have hn := S.nine
  have s0 := ((S.pos 0).c5 hc).1
  have per (k : ℕ) : F.x (n + k) = F.x k := by
    apply A.D_mod
    · rw [Nat.add_mod_left]
    · rw [Nat.add_assoc, Nat.add_mod_left]
  have pc : F.D n (n + 5) = 1 - n := by
    rw [← hc]
    exact A.D_mod _ _ _ _ (by simp) (by simp)
  have p0 := per 0
  have p1 := per 1
  rw [Nat.add_zero] at p0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.add_assoc, Nat.reduceAdd] at p0 p1 pc
  have b0 := S.step m
  have b1 := S.step (m + 1)
  have b2 := S.step (m + 2)
  have a2 : F.x (m + 2) < 0 := by
    by_contra
    refine (S.pos (m + 2)).no3 ⟨by omega, ?_, ?_⟩ <;>
      simp only [Nat.add_assoc, Nat.reduceAdd] <;> omega
  by_cases a1 : 0 < F.x (m + 1)
  · refine single hR (F := F.shift (m + 1)) (hStd _ h) ?_ ?_ ?_ ?_ <;>
      simp only [A.shift_x, A.shift_D, Nat.add_assoc, Nat.reduceAdd]
    · exact a1
    · exact a2
    · omega
    · exact pc
  · have a0 : 0 < F.x m := by
      by_contra
      have := (S.neg m).no3
      simp only [A.flip_x] at this
      exact this ⟨by omega, by omega, by omega⟩
    refine double hA hFi hStd (F := F.shift m) h ?_ ?_ ?_ ?_ ?_ <;>
      simp only [A.shift_x, A.shift_D]
    · exact a0
    · omega
    · exact a2
    · omega
    · exact pc

/-- **No contact at distance five.** -/
theorem contact (hA : AdjStatement) (hR : RulesStatement)
    (hFi : FirstStatement) (hStd : ∀ F : Frame n, Hyp F → Std F) {F : Frame n} (h : Hyp F) :
    F.D 0 5 ≠ 1 - n := by
  intro hc
  have S := hStd F h
  have A := S.api
  have hn := S.nine
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  obtain ⟨c1, c2, c3, c4⟩ := (S.pos 0).c5 hc
  simp only [Nat.zero_add] at c2 c3 c4
  by_cases s1 : 0 < F.x 1
  · exact contact_doublet hA hR hFi hStd h hc s1
  by_cases s3 : 0 < F.x 3
  · refine contact_doublet hA hR hFi hStd (F := F.rev 5) h ?_ ?_
    · rw [A.rev_D 5 0 5 (by omega) (by omega)]
      exact hc
    · rw [A.rev_x 5 1 (by omega)]
      exact s3
  -- the signs alternate
  have q1 := (S.neg 1).no3
  have q2 := (S.neg 1).pmp
  simp only [A.flip_x, Nat.reduceAdd] at q1 q2
  have s2 : 0 < F.x 2 := by
    by_contra
    exact q1 ⟨by omega, by omega, by omega⟩
  have q2 := q2 (by omega) (by omega) (by omega)
  have x1 : F.x 1 = F.D 1 2 := rfl
  have d3 : F.D 1 3 = F.x 1 + F.x 2 := step_red A 1 2 (by omega) (by omega)
  have d4 := chain A 1 3
  have := A.D_lt 1 4
  simp only [Nat.reduceAdd] at d4
  omega

end Double
end BergeFulkersonPermutation
end GraphPuzzles
