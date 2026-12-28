module

public import GraphPuzzles.BergeFulkersonPermutation.NoFourPrep

@[expose] public section

/-!
# No run of four: a second run of four

Steps `v, w, z, -p, a, b, c` with (18), where `v, w, z` end a run of four
(proof of Lemma 8.5). The comparisons (19), the orders forced by the three-step
trials on `1, 4` and on `3, 6`, and the trial on `2, 5`, whose word `X A B Y A Y X B` succeeds.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoFour

variable {n : ℕ}

/-- For labels beyond the base the shifted comparison is the comparison. -/
theorem rel_lt {n s a b : ℕ} (hs : s ≤ 7) (ha : 7 < a) (hb : 7 < b)
    (h : rel n s a < rel n s b) : a < b := by
  unfold rel at h
  split_ifs at h <;> omega

theorem rel_of_far {n s a : ℕ} (hs : s ≤ 7) (ha : 7 < a) : rel n s a = a - s := by
  unfold rel
  split_ifs <;> omega

/-- The forced order for three steps `+, *, -` at the labels `s, …, s + 3` with a positive
displacement and all second marks exterior. -/
theorem forced_pm (hFo : ForcedStatement) {F : Frame n} (S : Facts F) {s : ℕ} (hs : s ≤ 4)
    (h0 : 0 < F.x s) (h2 : F.x (s + 2) < 0) (τ : 0 < F.D s (s + 3)) (tX : F.D s (s + 3) < F.x s)
    (tY : F.D s (s + 3) < n + F.x (s + 2)) (mX : 7 < F.m (s + 1)) (mA : 7 < F.p s)
    (mB : 7 < F.m (s + 3)) (mY : 7 < F.m (s + 2)) (c1 : F.m (s + 1) < F.p s)
    (c2 : F.m (s + 3) < F.m (s + 2)) : F.p s < F.m (s + 3) := by
  have A := S.api
  have hn := S.nine
  have hX : (F.shift s).Xext 3 := by
    simp only [Frame.Xext, A.shift_D, A.shift_x, Nat.add_zero]
    omega
  have hY : (F.shift s).Yext 3 := by
    simp only [Frame.Yext, A.shift_D, A.shift_x, Nat.add_zero, Nat.reduceSub]
    omega
  have k := hFo n (F.shift s) 3 S.hyp (by omega) (by omega)
  have h2' : ¬ 0 < F.x (s + 2) := by omega
  simp only [Frame.NoDbl, Frame.mA, Frame.mB, Frame.mX, Frame.mY,
    A.shift_D, A.shift_x, A.shift_p, A.shift_m, Nat.mod_eq_of_lt (show s < n by omega),
    Nat.add_zero, Nat.reduceSub, τ, h0, h2', ↓reduceIte,
    rel_of_far (show s ≤ 7 by omega) mX, rel_of_far (show s ≤ 7 by omega) mA,
    rel_of_far (show s ≤ 7 by omega) mB, rel_of_far (show s ≤ 7 by omega) mY] at k
  have := k ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩ hX hY (by omega) (by omega)
  omega

/-- The forced order for three steps `-, *, +`. -/
theorem forced_mp (hFo : ForcedStatement) {F : Frame n} (S : Facts F) {s : ℕ} (hs : s ≤ 4)
    (h0 : F.x s < 0) (h2 : 0 < F.x (s + 2)) (τ : 0 < F.D s (s + 3))
    (tX : F.D s (s + 3) < n + F.x s) (tY : F.D s (s + 3) < F.x (s + 2)) (mX : 7 < F.p (s + 1))
    (mA : 7 < F.p s) (mB : 7 < F.m (s + 3)) (mY : 7 < F.p (s + 2)) (c1 : F.p (s + 1) < F.p s)
    (c2 : F.m (s + 3) < F.p (s + 2)) : F.p s < F.m (s + 3) := by
  have A := S.api
  have hn := S.nine
  have hX : (F.shift s).Xext 3 := by
    simp only [Frame.Xext, A.shift_D, A.shift_x, Nat.add_zero]
    omega
  have hY : (F.shift s).Yext 3 := by
    simp only [Frame.Yext, A.shift_D, A.shift_x, Nat.add_zero, Nat.reduceSub]
    omega
  have k := hFo n (F.shift s) 3 S.hyp (by omega) (by omega)
  have h0' : ¬ 0 < F.x s := by omega
  simp only [Frame.NoDbl, Frame.mA, Frame.mB, Frame.mX, Frame.mY,
    A.shift_D, A.shift_x, A.shift_p, A.shift_m, Nat.mod_eq_of_lt (show s < n by omega),
    Nat.add_zero, Nat.reduceSub, τ, h2, h0', ↓reduceIte,
    rel_of_far (show s ≤ 7 by omega) mX, rel_of_far (show s ≤ 7 by omega) mA,
    rel_of_far (show s ≤ 7 by omega) mB, rel_of_far (show s ≤ 7 by omega) mY] at k
  have := k ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩ hX hY (by omega) (by omega)
  omega

/-- For three steps `+, *, +` with a negative displacement and all second marks exterior, the
exterior order `A, Y, X, B` gives the word `X A B Y A Y X B`, which succeeds. -/
theorem word_pp (hTa : TableStatement) {F : Frame n} (S : Facts F) {s : ℕ} (hs : s ≤ 4)
    (h0 : 0 < F.x s) (h2 : 0 < F.x (s + 2)) (τ : F.D s (s + 3) < 0)
    (tX : -F.D s (s + 3) < n - F.x s) (tY : -F.D s (s + 3) < n - F.x (s + 2))
    (mA : 7 < F.m s) (c1 : F.m s < F.p (s + 2)) (c2 : F.p (s + 2) < F.m (s + 1))
    (c3 : F.m (s + 1) < F.p (s + 3)) : False := by
  have A := S.api
  have hn := S.nine
  have hX : (F.shift s).Xext 3 := by
    simp only [Frame.Xext, A.shift_D, A.shift_x, Nat.add_zero]
    omega
  have hY : (F.shift s).Yext 3 := by
    simp only [Frame.Yext, A.shift_D, A.shift_x, Nat.add_zero, Nat.reduceSub]
    omega
  have k := hTa n (F.shift s) 3 S.hyp (by omega) (by omega)
  have τ' : ¬ 0 < F.D s (s + 3) := by omega
  simp only [Frame.NoDbl, Frame.mA, Frame.mB, Frame.mX, Frame.mY,
    A.shift_D, A.shift_x, A.shift_p, A.shift_m, Nat.mod_eq_of_lt (show s < n by omega),
    Nat.add_zero, Nat.reduceSub, τ', h0, h2, ↓reduceIte,
    rel_of_far (show s ≤ 7 by omega) mA,
    rel_of_far (show s ≤ 7 by omega) (show 7 < F.p (s + 2) by omega),
    rel_of_far (show s ≤ 7 by omega) (show 7 < F.m (s + 1) by omega),
    rel_of_far (show s ≤ 7 by omega) (show 7 < F.p (s + 3) by omega)] at k
  have w := (k ⟨by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩).2.2.2 hX hY
    ![1, 3, 0, 2] (fun k ↦ by
      match k with
      | 0 => change F.m s - s < F.p (s + 2) - s; omega
      | 1 => change F.p (s + 2) - s < F.m (s + 1) - s; omega
      | 2 => change F.m (s + 1) - s < F.p (s + 3) - s; omega)
  exact absurd w (by decide)

/-- The displacement of three steps with a sum in `(-n, n)` and first pair likewise. -/
theorem disp3 {F : Frame n} (A : FrameApi F) (s : ℕ) (h1 : -(n : ℤ) < F.x s + F.x (s + 1))
    (h2 : F.x s + F.x (s + 1) < n) (h3 : -(n : ℤ) < F.x s + F.x (s + 1) + F.x (s + 2))
    (h4 : F.x s + F.x (s + 1) + F.x (s + 2) < n) :
    F.D s (s + 3) = F.x s + F.x (s + 1) + F.x (s + 2) := by
  have c1 := chain A s (s + 1) (s + 2)
  have c2 := chain A s (s + 2) (s + 3)
  have e0 := x_eq F s
  have e1 : F.D (s + 1) (s + 2) = F.x (s + 1) := rfl
  have e2 : F.D (s + 2) (s + 3) = F.x (s + 2) := rfl
  have l1 := A.D_lt s (s + 2)
  have l2 := A.D_lt s (s + 3)
  omega

/-- Steps `v, w, z, -p, a, b, c` with `v + w > n` and `v` larger than `b`. -/
theorem two_runs (hTa : TableStatement) (hFo : ForcedStatement)
    {F : Frame n} (S : Facts F) (B : Blk F) (h0 : 0 < F.x 0) (h01 : n < F.x 0 + F.x 1)
    (hv : F.x 5 < F.x 0) : False := by
  have A := S.api
  have hn := S.nine
  have b0 := S.step 0
  have b2 := S.step 2
  have b3 := S.step 3
  have b5 := S.step 5
  obtain ⟨s1, s2, s3, s4, s5, s6, high, d16, sum, wz, wc, ab, bc⟩ := id B
  -- the label `0` has no contact with `1, …, 6`
  have e0 := x_eq F 0
  have e5 := x_eq F 5
  simp only [Nat.reduceAdd, Nat.zero_add] at e0 e5
  have d06 : F.D 0 6 = F.x 0 + 1 - n := by
    have := chain A 0 1 6
    have := A.D_lt 0 6
    omega
  have d05 : F.D 0 5 = F.x 0 + 1 - n - F.x 5 := by
    have := chain A 0 5 6
    have := A.D_lt 0 5
    omega
  have z1 := S.n1 0
  have z2 := S.n2 0
  have z3 := S.n3 0 (by simp only [Nat.zero_add]; omega) (by omega)
  have z4 := S.n4 0 (by simp only [Nat.zero_add]; omega) (by omega)
  simp only [Nat.zero_add] at z1 z2 z3 z4
  -- exterior labels
  have p1 := B.p_ext S (i := 1) (by omega) (by omega) (by omega) z1.2
  have p2 := B.p_ext S (i := 2) (by omega) (by omega) (by omega) z2.2
  have p3 := B.p_ext S (i := 3) (by omega) (by omega) (by omega) z3.2
  have p4 := B.p_ext S (i := 4) (by omega) (by omega) (by omega) z4.2
  have p5 := B.p_ext S (i := 5) (by omega) (by omega) (by omega) (by omega)
  have m2 := B.m_ext S (i := 2) (by omega) (by omega) (by omega) z2.1
  have m3 := B.m_ext S (i := 3) (by omega) (by omega) (by omega) z3.1
  have m4 := B.m_ext S (i := 4) (by omega) (by omega) (by omega) z4.1
  have m5 := B.m_ext S (i := 5) (by omega) (by omega) (by omega) (by omega)
  have m6 := B.m_ext S (i := 6) (by omega) (by omega) (by omega) (by omega)
  -- the comparisons
  have q45 := rel_lt (by omega) m4 m5 (S.outr 4 (by omega) s4 s5 s6 ab bc)
  have q54 := rel_lt (by omega) m5 p4 (S.adjp 4 (by omega) s4)
  have q43 := rel_lt (by omega) p4 m3 (S.adjn 3 (by omega) s3)
  have q32 := rel_lt (by omega) m3 p2 (S.adjp 2 (by omega) s2)
  have q23 := rel_lt (by omega) p2 p3 (S.outl 0 (by omega) h0 s1 s2 h01 wz)
  have q21 := rel_lt (by omega) m2 p1 (S.adjp 1 (by omega) s1)
  have q65 := rel_lt (by omega) m6 p5 (S.adjp 5 (by omega) s5)
  -- the trials on `1, 4`, on `3, 6` and on `2, 5`
  have t14 := disp3 A 1
  have t25 := disp3 A 2
  have t36 := disp3 A 3
  simp only [Nat.reduceAdd] at t14 t25 t36
  have t14 := t14 (by omega) (by omega) (by omega) (by omega)
  have t25 := t25 (by omega) (by omega) (by omega) (by omega)
  have t36 := t36 (by omega) (by omega) (by omega) (by omega)
  have f1 : F.p 1 < F.m 4 := forced_pm hFo S (s := 1) (by omega) s1 s3
    (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
    (by simp only [Nat.reduceAdd]; omega) m2 p1 m4 m3 q21
    (by simp only [Nat.reduceAdd]; omega)
  have f2 : F.p 3 < F.m 6 := forced_mp hFo S (s := 3) (by omega) s3 s5
    (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
    (by simp only [Nat.reduceAdd]; omega) p4 p3 m6 p5 (by simp only [Nat.reduceAdd]; omega) q65
  exact word_pp hTa S (s := 2) (by omega) s2 s4 (by simp only [Nat.reduceAdd]; omega)
    (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega) m2
    (by simp only [Nat.reduceAdd]; omega) (by simp only [Nat.reduceAdd]; omega)
    (by simp only [Nat.reduceAdd]; omega)

end NoFour
end BergeFulkersonPermutation
end GraphPuzzles
