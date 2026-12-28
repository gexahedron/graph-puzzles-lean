module

public import GraphPuzzles.BergeFulkersonPermutation.NoFourBase

@[expose] public section

/-!
# No run of four: the reduction and the block of seven steps

* `no_single`: the step before the high `-p` which precedes a run of four is not a singleton.
* `joint`: (18) for the steps `w, z, -p, a, b, c, d`, with the contact `0⁻ = 5`.
* `Blk F`: the steps `x_0, w, z, -p, a, b, c` with (18); the only contact among the labels
  `1, …, 7` is `1⁻ = 6` (`Blk.inner`), and the neighbours of these labels are exterior
  (`Blk.p_ext`, `Blk.m_ext`).
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoFour

variable {n : ℕ}

/-- The local labels `i`, `j` are not adjacent on the second rim. -/
def NoC (F : Frame n) (i j : ℕ) : Prop := F.D i j ≠ n - 1 ∧ F.D i j ≠ 1 - n

theorem chain {F : Frame n} (A : FrameApi F) (i j k : ℕ) :
    F.D i k = F.D i j + F.D j k ∨ F.D i k = F.D i j + F.D j k + 2 * n ∨
      F.D i k = F.D i j + F.D j k - 2 * n := by
  obtain ⟨q, hq, e⟩ := A.D_chain i j k
  rcases hq with rfl | rfl | rfl <;> omega

theorem x_eq (F : Frame n) (k : ℕ) : F.D k (k + 1) = F.x k := rfl

theorem Facts.n1 {F : Frame n} (S : Facts F) (s : ℕ) : NoC F s (s + 1) := by
  have := S.step s
  have e := x_eq F s
  unfold NoC
  omega

theorem Facts.n2 {F : Frame n} (S : Facts F) (s : ℕ) : NoC F s (s + 2) := by
  have h1 := (S.pos s).c2
  have h2 := (S.neg s).c2
  rw [S.api.flip_D] at h2
  exact ⟨by omega, h1⟩

theorem Facts.n3 {F : Frame n} (S : Facts F) (s : ℕ)
    (h : ¬ (0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧
      F.x s + F.x (s + 1) + F.x (s + 2) = n + 1))
    (h' : ¬ (F.x s < 0 ∧ 0 < F.x (s + 1) ∧ F.x (s + 2) < 0 ∧
      F.x s + F.x (s + 1) + F.x (s + 2) = -(n + 1))) : NoC F s (s + 3) := by
  have h1 := (S.pos s).c3
  have h2 := (S.neg s).c3
  simp only [S.api.flip_D, S.api.flip_x] at h2
  refine ⟨fun e ↦ ?_, fun e ↦ h (h1 e)⟩
  have := h2 (by omega)
  omega

theorem Facts.n4 {F : Frame n} (S : Facts F) (s : ℕ)
    (h : ¬ (0 < F.x s ∧ F.x (s + 1) < 0 ∧ F.x (s + 2) < 0 ∧ 0 < F.x (s + 3) ∧
      F.x s + F.x (s + 1) + F.x (s + 2) + F.x (s + 3) = n + 1))
    (h' : ¬ (F.x s < 0 ∧ 0 < F.x (s + 1) ∧ 0 < F.x (s + 2) ∧ F.x (s + 3) < 0 ∧
      F.x s + F.x (s + 1) + F.x (s + 2) + F.x (s + 3) = -(n + 1))) : NoC F s (s + 4) := by
  have h1 := (S.pos s).c4
  have h2 := (S.neg s).c4
  simp only [S.api.flip_D, S.api.flip_x] at h2
  refine ⟨fun e ↦ ?_, fun e ↦ h (h1 e)⟩
  have := h2 (by omega)
  omega

/-- A neighbour on the second rim is exterior to `0, …, 7` if there is no contact. -/
theorem p_far {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) {i : ℕ}
    (h : ∀ j, j ≤ 7 → j ≠ i → F.D i j ≠ n - 1) : 7 < F.p i := by
  by_contra hc
  have e := (p_eq A (A.p_lt i)).1 rfl
  by_cases hi : F.p i = i
  · rw [hi, (A.D_eq_zero i i).2 rfl] at e
    omega
  · exact h _ (by omega) hi e

theorem m_far {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) {i : ℕ}
    (h : ∀ j, j ≤ 7 → j ≠ i → F.D i j ≠ 1 - n) : 7 < F.m i := by
  by_contra hc
  have e := (m_eq A (A.m_lt i)).1 rfl
  by_cases hi : F.m i = i
  · rw [hi, (A.D_eq_zero i i).2 rfl] at e
    omega
  · exact h _ (by omega) hi e

/-- Steps `-w, z, -p, a, b, c` with `a, b` small and `b, c` large do not occur when `-p` is
high. -/
theorem no_single {F : Frame n} (S : Facts F) (h0 : F.x 0 < 0) (h1 : 0 < F.x 1)
    (h2 : F.x 2 < 0) (h3 : 0 < F.x 3) (h4 : 0 < F.x 4) (h5 : 0 < F.x 5)
    (hh : F.x 1 + F.x 3 < -F.x 2) (h34 : F.x 3 + F.x 4 < n) (h45 : n < F.x 4 + F.x 5) :
    False := by
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b2 := S.step 2
  have k := S.mpm 0
  simp only [Nat.zero_add] at k
  rcases k h0 h1 h2 with k | ⟨-, k⟩
  · omega
  have m3 : F.m 3 = 0 := by
    rw [m_eq A (by omega), A.D_anti 0 3]
    omega
  have o := S.outr 3 (by omega) h3 h4 h5 h34 h45
  simp only [Nat.reduceAdd, m3] at o
  have l := A.m_lt 4
  have hr : F.m 4 = 1 ∨ F.m 4 = 2 := by
    unfold rel at o
    split_ifs at o <;> omega
  rcases hr with e | e
  · have c := S.n3 1 (by simp only [Nat.reduceAdd]; omega) (by omega)
    have e' := (m_eq A (by omega)).1 e
    rw [A.D_anti 1 4] at e'
    exact c.1 (by simp only [Nat.reduceAdd]; omega)
  · have c := S.n2 2
    have e' := (m_eq A (by omega)).1 e
    rw [A.D_anti 2 4] at e'
    exact c.1 (by simp only [Nat.reduceAdd]; omega)

/-- (18) for the steps `w, z, -p, a, b`; `e = b + c - n` is the excess of the large pair. -/
theorem joint {F : Frame n} (S : Facts F) (h0 : 0 < F.x 0) (h1 : 0 < F.x 1)
    (h3 : 0 < F.x 3) (h4 : 0 < F.x 4) (hh : F.x 1 + F.x 3 < -F.x 2)
    (hp : -F.x 2 < F.x 3 + F.x 4 + F.x 5 - n) :
    F.D 0 5 = 1 - n ∧ F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 = n + 1 := by
  have A := S.api
  have hn := S.nine
  have b1 := S.step 1
  have b2 := S.step 2
  have b3 := S.step 3
  have b5 := S.step 5
  have e1 := x_eq F 1
  have e2 := x_eq F 2
  have e3 := x_eq F 3
  have c1 := chain A 1 2 3
  have c2 := chain A 1 3 4
  have l1 := A.D_lt 1 3
  have l2 := A.D_lt 1 4
  simp only [Nat.reduceAdd] at e1 e2 e3
  have d : F.D 1 4 = F.x 1 + F.x 2 + F.x 3 := by omega
  have r := S.r5 0
  have k := (S.pos 0).c5
  have k' := (S.neg 0).c5
  simp only [Nat.zero_add, A.flip_D, A.flip_x] at r k k'
  by_cases u : F.D 0 5 = 1 - n
  · refine ⟨u, ?_⟩
    have := k u
    omega
  by_cases v : F.D 0 5 = n - 1
  · have := k' (by omega)
    omega
  have := (r v u).2.2.2.2.2.2.2 h0 (by omega) h4
  omega

/-- The steps `x_0, w, z, -p, a, b, c` with (18). -/
structure Blk (F : Frame n) : Prop where
  s1 : 0 < F.x 1
  s2 : 0 < F.x 2
  s3 : F.x 3 < 0
  s4 : 0 < F.x 4
  s5 : 0 < F.x 5
  s6 : 0 < F.x 6
  high : F.x 2 + F.x 4 < -F.x 3
  d16 : F.D 1 6 = 1 - n
  sum : F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 = n + 1
  wz : F.x 1 + F.x 2 < n
  wc : F.x 1 + F.x 2 ≤ F.x 6
  ab : F.x 4 + F.x 5 < n
  bc : n < F.x 5 + F.x 6

theorem Blk.d17 {F : Frame n} (S : Facts F) (B : Blk F) : F.D 1 7 = F.x 6 + 1 - n := by
  have c := chain S.api 1 6 7
  have e := x_eq F 6
  have l := S.api.D_lt 1 7
  have b := S.step 6
  have := B.d16
  have := B.s6
  simp only [Nat.reduceAdd] at e
  omega

theorem Blk.d27 {F : Frame n} (S : Facts F) (B : Blk F) : F.D 2 7 = F.x 6 + 1 - n - F.x 1 := by
  have c := chain S.api 1 2 7
  have e := x_eq F 1
  have l := S.api.D_lt 2 7
  have b := S.step 6
  have := B.d17 S
  have := B.s1
  have := B.s2
  have := B.wc
  have := S.nine
  simp only [Nat.reduceAdd] at e
  omega

/-- The only contact among the labels `1, …, 7` is `1⁻ = 6`. -/
theorem Blk.inner {F : Frame n} (S : Facts F) (B : Blk F) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ 7) (h : ¬ (i = 1 ∧ j = 6)) : NoC F i j := by
  obtain ⟨s1, s2, s3, s4, s5, s6, high, d16, sum, wz, wc, ab, bc⟩ := id B
  have b1 := S.step 1
  have b2 := S.step 2
  have b6 := S.step 6
  have hn := S.nine
  have hd : j = i + 1 ∨ j = i + 2 ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 6) ∨
    (i = 4 ∧ j = 7) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨
    (i = 2 ∧ j = 7) ∨ (i = 1 ∧ j = 7) := by omega
  rcases hd with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.n1 i
  · exact S.n2 i
  · exact S.n3 1 (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
  · exact S.n3 2 (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
  · exact S.n3 3 (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
  · exact S.n3 4 (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
  · exact S.n4 1 (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
  · exact S.n4 2 (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
  · exact S.n4 3 (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
  · have := B.d27 S
    unfold NoC
    omega
  · have := B.d17 S
    unfold NoC
    omega

/-- The label after `i` is exterior. -/
theorem Blk.p_ext {F : Frame n} (S : Facts F) (B : Blk F) {i : ℕ} (hi : 1 ≤ i) (h7 : i ≤ 7)
    (h6 : i ≠ 6) (h0 : F.D 0 i ≠ 1 - n) : 7 < F.p i := by
  refine p_far S.api S.nine fun j hj hji e ↦ ?_
  rcases Nat.lt_or_gt_of_ne hji with l | l
  · rw [S.api.D_anti j i] at e
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · exact (B.inner S hj0 l h7 (by omega)).2 (by omega)
  · by_cases k : i = 1 ∧ j = 6
    · obtain ⟨rfl, rfl⟩ := k
      have := B.d16
      have := S.nine
      omega
    · exact (B.inner S hi l hj k).1 e

/-- The label before `i` is exterior. -/
theorem Blk.m_ext {F : Frame n} (S : Facts F) (B : Blk F) {i : ℕ} (hi : 1 ≤ i) (h7 : i ≤ 7)
    (h1 : i ≠ 1) (h0 : F.D 0 i ≠ n - 1) : 7 < F.m i := by
  refine m_far S.api S.nine fun j hj hji e ↦ ?_
  rcases Nat.lt_or_gt_of_ne hji with l | l
  · rw [S.api.D_anti j i] at e
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · omega
    · by_cases k : j = 1 ∧ i = 6
      · obtain ⟨rfl, rfl⟩ := k
        have := B.d16
        have := S.nine
        omega
      · exact (B.inner S hj0 l h7 k).1 (by omega)
  · exact (B.inner S hi l hj (by omega)).2 e

end NoFour
end BergeFulkersonPermutation
end GraphPuzzles
