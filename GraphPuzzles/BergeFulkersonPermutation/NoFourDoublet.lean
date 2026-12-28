module

public import GraphPuzzles.BergeFulkersonPermutation.NoFourPrep

@[expose] public section

/-!
# No run of four: a doublet

Steps `-v, w, z, -p, a, b, c` with (18) (proof of Lemma 8.5).

* `v_ne_two`: `v = 2` is impossible (the contact `6⁻ = 0` in the proof of Lemma 8.5).
* `zero_noC`: the label `0` has no contact with `1, …, 6`.
* `contact_seven`: the trial on `0, 7` forces the contact `0⁺ = 7`, so `v = c + 2`.
* `doublet_false`: the trial on the block which starts one step earlier gives a contradiction.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoFour

variable {n : ℕ}

theorem d06 {F : Frame n} (S : Facts F) (B : Blk F) (h0 : F.x 0 < 0) :
    F.D 0 6 = n + 1 + F.x 0 := by
  have := chain S.api 0 1 6
  have := S.api.D_lt 0 6
  have := x_eq F 0
  have := S.step 0
  have := B.d16
  simp only [Nat.zero_add] at *
  omega

theorem d05 {F : Frame n} (S : Facts F) (B : Blk F) (h0 : F.x 0 < 0) :
    F.D 0 5 = n + 1 + F.x 0 - F.x 5 := by
  have := chain S.api 0 5 6
  have := S.api.D_lt 0 5
  have e := x_eq F 5
  have := S.step 0
  have := S.step 5
  have := B.s5
  have := d06 S B h0
  simp only [Nat.reduceAdd] at e
  omega

/-- If `v = 2` then `6⁻ = 0`, and the adjacent test at `5, 6` puts `5⁺` among `1, …, 4`. -/
theorem v_ne_two {F : Frame n} (S : Facts F) (B : Blk F) (h0 : F.x 0 < 0) : F.x 0 ≠ -2 := by
  intro hv
  have A := S.api
  have hn := S.nine
  have d := d06 S B h0
  have m6 : F.m 6 = 0 := by
    rw [m_eq A (by omega), A.D_anti 0 6]
    omega
  have k := S.adjp 5 (by omega) B.s5
  simp only [Nat.reduceAdd, m6] at k
  have l := A.p_lt 5
  have hr : 1 ≤ F.p 5 ∧ F.p 5 < 5 := by
    unfold rel at k
    split_ifs at k <;> omega
  have e := (p_eq A l).1 rfl
  rw [A.D_anti (F.p 5) 5] at e
  exact (B.inner S hr.1 hr.2 (by omega) (by omega)).2 (by omega)

theorem zero_noC {F : Frame n} (S : Facts F) (B : Blk F) (h0 : F.x 0 < 0) {j : ℕ}
    (hj : 1 ≤ j) (h6 : j ≤ 6) : NoC F 0 j := by
  have hd : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  obtain ⟨s1, s2, s3, s4, s5, s6, high, d16, sum, wz, wc, ab, bc⟩ := id B
  have b0 := S.step 0
  have b5 := S.step 5
  have hn := S.nine
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact S.n1 0
  · exact S.n2 0
  · exact S.n3 0 (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
  · exact S.n4 0 (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
  · have := d05 S B h0
    unfold NoC
    omega
  · have := d06 S B h0
    have := v_ne_two S B h0
    unfold NoC
    omega

/-- The trial on `0, 7` forces `v = c + 2`. -/
theorem contact_seven (hRu : RulesStatement) {F : Frame n} (S : Facts F) (B : Blk F)
    (h0 : F.x 0 < 0) : F.x 0 = -F.x 6 - 2 := by
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b6 := S.step 6
  have s6 := B.s6
  have d := d06 S B h0
  have e6 := x_eq F 6
  have c := chain A 0 6 7
  have l := A.D_lt 0 7
  simp only [Nat.reduceAdd] at e6
  have z1 := zero_noC S B h0 (j := 1) (by omega) (by omega)
  have p1 := B.p_ext S (i := 1) (by omega) (by omega) (by omega) z1.2
  by_cases u : F.D 0 7 = n - 1
  · omega
  by_cases v : F.D 0 7 = 1 - n
  · have k := S.adjn 0 (by omega) h0
    rw [(m_eq A (i := 0) (j := 7) (by omega)).2 v] at k
    simp only [rel, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.zero_add] at k
    omega
  exfalso
  have p0 : 7 < F.p 0 := p_far A hn fun j hj hj0 ↦ by
    by_cases h7 : j = 7
    · rw [h7]; exact u
    · exact (zero_noC S B h0 (by omega) (by omega)).1
  have m0 : 7 < F.m 0 := m_far A hn fun j hj hj0 ↦ by
    by_cases h7 : j = 7
    · rw [h7]; exact v
    · exact (zero_noC S B h0 (by omega) (by omega)).2
  have p7 := B.p_ext S (i := 7) (by omega) (by omega) (by omega) v
  have m7 := B.m_ext S (i := 7) (by omega) (by omega) (by omega) u
  have hY : ¬ F.Yext 7 := by
    simp only [Frame.Yext, Nat.reduceSub]
    omega
  have hN : F.NoDbl 7 := by
    refine ⟨?_, ?_, fun _ ↦ ?_, fun e ↦ (hY e).elim⟩
    · unfold Frame.mA; split_ifs <;> assumption
    · unfold Frame.mB; split_ifs <;> assumption
    · have : ¬ 0 < F.x 0 := by omega
      simp only [Frame.mX, this, ↓reduceIte]
      exact p1
  have r := (hRu n F 7 S.hyp (by omega) (by omega) hN).2.2.2.2.2.1
  have := B.d16
  simp only [Nat.reduceSub] at r
  have := r h0 (by omega) s6
  omega

/-- Steps `x_0, -v, w, z, -p, a, b, c` with (18) do not occur. -/
theorem doublet_false (hRu : RulesStatement) {F : Frame n} (S : Facts F)
    (S' : Facts (F.shift 1)) (B : Blk (F.shift 1)) (h1 : F.x 1 < 0) : False := by
  have A := S.api
  have hn := S.nine
  have h1' : (F.shift 1).x 0 < 0 := by rw [A.shift_x]; exact h1
  have v := contact_seven hRu S' B h1'
  have dA := d06 S' B h1'
  have dB := d05 S' B h1'
  have zero {j : ℕ} := zero_noC S' B h1' (j := j)
  have inner {i j : ℕ} := B.inner S' (i := i) (j := j)
  have d27 := B.d16
  obtain ⟨s2, s3, s4, s5, s6, s7, high, -, sum, wz, wc, ab, bc⟩ := id B
  simp only [NoC, A.shift_x, A.shift_D, Nat.reduceAdd] at *
  have b0 := S.step 0
  have b1 := S.step 1
  have b6 := S.step 6
  have b7 := S.step 7
  have e0 := x_eq F 0
  have e6 := x_eq F 6
  simp only [Nat.reduceAdd, Nat.zero_add] at e0 e6
  -- the preceding step is positive
  have p0 : 0 < F.x 0 := by
    by_contra q
    have q' : F.x 0 < 0 := by omega
    have c1 := chain A 1 2 3
    have c2 := chain A 1 3 4
    have e1 := x_eq F 1
    have e2 := x_eq F 2
    have e3 := x_eq F 3
    simp only [Nat.reduceAdd] at e1 e2 e3
    have l1 := A.D_lt 1 3
    have l2 := A.D_lt 1 4
    have d : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by omega
    have k := (S.pos 0).c5
    have k' := (S.neg 0).c5
    have r := S.r5 0
    have mm := S.mmp 0 q' h1 s2
    simp only [Nat.zero_add, A.flip_D, A.flip_x] at k k' r mm
    have r := (r (fun e ↦ by have := k' (by omega); omega)
      (fun e ↦ by have := k e; omega)).2.2.2.2.1 q' (by omega) s4
    omega
  -- the step `-v` is high
  have hv : F.x 0 + F.x 2 < -F.x 1 := by
    have k := S.pmp 0 p0 h1 s2
    simp only [Nat.zero_add] at k
    omega
  -- the displacements from `0`
  have c7 := chain A 0 1 7
  have c6 := chain A 0 6 7
  have l7 := A.D_lt 0 7
  have l6 := A.D_lt 0 6
  have t : F.D 0 7 = F.x 0 + n + 1 + F.x 1 := by clear c6; omega
  have t6 : F.D 0 6 = F.D 0 7 - F.x 6 := by clear c7; omega
  clear c6 c7
  have τ : 0 < F.D 0 7 := by omega
  -- the only contact in the block is `2⁻ = 7`
  have G : ∀ i j, i < j → j ≤ 7 → ¬ (i = 2 ∧ j = 7) → NoC F i j := by
    intro i j hij hj hne
    unfold NoC
    by_cases hi : i = 0
    · subst hi
      have hd : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact S.n1 0
      · exact S.n2 0
      · exact S.n3 0 (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
      · exact S.n4 0 (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)
      · have k := (S.pos 0).c5
        have k' := (S.neg 0).c5
        simp only [Nat.zero_add, A.flip_D, A.flip_x] at k k'
        exact ⟨fun e ↦ by have := k' (by omega); omega, fun e ↦ by have := k e; omega⟩
      · omega
      · omega
    · by_cases hi1 : i = 1
      · subst hi1
        have k := zero (j := j - 1) (by omega) (by omega)
        rwa [show 1 + (j - 1) = j by omega] at k
      · have k := inner (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega) (by omega)
        rwa [show 1 + (i - 1) = i by omega, show 1 + (j - 1) = j by omega] at k
  have P0 : 7 < F.p 0 := p_far A hn fun j hj hj0 ↦ (G 0 j (by omega) hj (by omega)).1
  have M1 : 7 < F.m 1 := m_far A hn fun j hj hj0 e ↦ by
    rcases Nat.lt_or_gt_of_ne hj0 with l | l
    · rw [A.D_anti j 1] at e
      exact (G j 1 l (by omega) (by omega)).1 (by omega)
    · exact (G 1 j l hj (by omega)).2 e
  have P6 : 7 < F.p 6 := p_far A hn fun j hj hj0 e ↦ by
    rcases Nat.lt_or_gt_of_ne hj0 with l | l
    · rw [A.D_anti j 6] at e
      exact (G j 6 l (by omega) (by omega)).2 (by omega)
    · exact (G 6 j l hj (by omega)).1 e
  have M7 : 7 < F.m 7 := m_far A hn fun j hj hj0 e ↦ by
    rw [A.D_anti j 7] at e
    by_cases j2 : j = 2
    · subst j2; omega
    · exact (G j 7 (by omega) (by omega) (by omega)).1 (by omega)
  have hN : F.NoDbl 7 := by
    simp only [Frame.NoDbl, Frame.mA, Frame.mB, Frame.mX, Frame.mY, Nat.reduceSub, τ, p0, s6,
      ↓reduceIte]
    exact ⟨P0, M7, fun _ ↦ M1, fun _ ↦ P6⟩
  have r := (hRu n F 7 S.hyp (by omega) (by omega) hN).2.2.2.2.2.2.2
  simp only [Nat.reduceSub] at r
  have := r p0 (by omega) s6
  omega

end NoFour
end BergeFulkersonPermutation
end GraphPuzzles
