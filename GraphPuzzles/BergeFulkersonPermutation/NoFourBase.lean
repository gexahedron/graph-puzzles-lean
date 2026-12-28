module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# No run of four: standing facts

`Facts F`: the consequences of Sections 4–8 of the paper at every place of the first rim which
are used in the proof of Lemma 8.5: bounds for the steps, the contacts at distances two to five,
the five-step rules, the adjacent tests, the comparisons (17) and the flanks of a run of
four. All displacements and labels are those of the one frame `F`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoFour

variable {n : ℕ}

theorem p_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.p i = j ↔ F.D i j = n - 1 := by
  have := A.p_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

theorem m_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.m i = j ↔ F.D i j = 1 - n := by
  have := A.m_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

/-- The contacts `s⁻ = s + d` for `d = 2, 3, 4, 5`. -/
structure Contacts (F : Frame n) (s : ℕ) : Prop where
  c2 : F.D s (s + 2) ≠ 1 - n
  c3 : F.D s (s + 3) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧
    F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  c4 : F.D s (s + 4) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ F.x (s + 2) < 0 ∧
    0 < F.x (s + 3) ∧ F.x s + F.x (s + 1) + F.x (s + 2) + F.x (s + 3) = n + 1
  c5 : F.D s (s + 5) = 1 - n →
    (0 < F.x s ∧ 0 < F.x (s + 4) ∧ F.D (s + 1) (s + 4) < 0 ∧
      F.x s + F.D (s + 1) (s + 4) + F.x (s + 4) = n + 1) ∨
    (F.x s < 0 ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧ F.x (s + 3) < 0 ∧ 0 < F.x (s + 4)) ∨
    (0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧ F.x (s + 3) < 0 ∧ F.x (s + 4) < 0)

theorem contacts (hF : FrameStatement) (hT : ThreeStatement) (hC : FourContactStatement)
    (hV : FiveStatement) (hK : FlankStatement) (F : Frame n) (h : Hyp F) (hn : 9 ≤ n) (s : ℕ) :
    Contacts F s := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  have u2 := (hK n (F.shift s) h).2.2.1
  have u3 := (hT n (F.shift s) h).2.2.2.2
  have u4 := hC n (F.shift s) h
  have u5 := (hV n (F.shift s) h).2
  rw [Ne, m_eq B (by omega), A.shift_D] at u2
  rw [m_eq B (by omega), A.shift_D] at u3 u4 u5
  simp only [A.shift_x, A.shift_D, Nat.add_zero] at u2 u3 u4 u5
  refine ⟨u2, u3, u4, fun e ↦ ?_⟩
  rcases u5 e with a | a | a
  · exact Or.inl a
  · exact Or.inr (Or.inl ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩)

/-- The standing facts of a frame. -/
structure Facts (F : Frame n) : Prop where
  hyp : Hyp F
  nine : 9 ≤ n
  api : FrameApi F
  step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
    F.x s % 2 = 0
  pos : ∀ s, Contacts F s
  neg : ∀ s, Contacts F.flip s
  /-- the five-step rules -/
  r5 : ∀ s, F.D s (s + 5) ≠ n - 1 → F.D s (s + 5) ≠ 1 - n →
    Rules n (F.x s) (F.D (s + 1) (s + 4)) (F.x (s + 4))
  ppp : ∀ s, 0 < F.x s → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
    n < F.x s + F.x (s + 1) ∨ n < F.x (s + 1) + F.x (s + 2)
  ppm : ∀ s, 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 → F.x s + F.x (s + 1) < n
  mmp : ∀ s, F.x s < 0 → F.x (s + 1) < 0 → 0 < F.x (s + 2) → -F.x s - F.x (s + 1) < n
  mpp : ∀ s, F.x s < 0 → 0 < F.x (s + 1) → 0 < F.x (s + 2) → F.x (s + 1) + F.x (s + 2) < n
  pmp : ∀ s, 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
    F.x s + F.x (s + 2) < -F.x (s + 1) ∨ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  mpm : ∀ s, F.x s < 0 → 0 < F.x (s + 1) → F.x (s + 2) < 0 →
    -F.x s - F.x (s + 2) < F.x (s + 1) ∨ (F.x s + F.x (s + 1) + F.x (s + 2) = -(n + 1) ∧
      F.D s (s + 3) = n - 1)
  adjp : ∀ s, s < n → 0 < F.x s → rel n s (F.m (s + 1)) < rel n s (F.p s)
  adjn : ∀ s, s < n → F.x s < 0 → rel n s (F.p (s + 1)) < rel n s (F.m s)
  /-- steps `a, b, c` with `a + b > n`, `b + c < n` -/
  outl : ∀ s, s < n → 0 < F.x s → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
    n < F.x s + F.x (s + 1) → F.x (s + 1) + F.x (s + 2) < n →
    rel n s (F.p (s + 2)) < rel n s (F.p (s + 3))
  /-- steps `a, b, c` with `a + b < n`, `b + c > n` -/
  outr : ∀ s, s < n → 0 < F.x s → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
    F.x s + F.x (s + 1) < n → n < F.x (s + 1) + F.x (s + 2) →
    rel n s (F.m s) < rel n s (F.m (s + 1))
  /-- a large pair lies in the middle of a run of four -/
  large : ∀ s, 0 < F.x (s + 3) → 0 < F.x (s + 4) → n < F.x (s + 3) + F.x (s + 4) →
    F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧ 0 < F.x (s + 5) ∧ F.x (s + 6) < 0
  flank : ∀ s, F.x s < 0 → 0 < F.x (s + 1) → 0 < F.x (s + 2) → 0 < F.x (s + 3) →
    0 < F.x (s + 4) → F.x (s + 5) < 0 →
    -F.x s < F.x (s + 1) + (F.x (s + 2) + F.x (s + 3) - n) ∧
      -F.x (s + 5) < F.x (s + 4) + (F.x (s + 2) + F.x (s + 3) - n)
  single : ∀ s, ¬ (F.x s < 0 ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧ 0 < F.x (s + 3) ∧
    0 < F.x (s + 4) ∧ 0 < F.x (s + 5) ∧ F.x (s + 6) < 0)
  nolow : ∀ s, ¬ (0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧ 0 < F.x (s + 3) ∧
    0 < F.x (s + 4) ∧ 0 < F.x (s + 5) ∧ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1)

/-- The second comparison of (17) for three steps, by reversal of the first. -/
theorem outer_rev (hF : FrameStatement) (hO : OuterStatement) (F : Frame n) (h : Hyp F)
    (hn : 9 ≤ n) (h0 : 0 < F.x 0) (h1 : 0 < F.x 1) (h2 : 0 < F.x 2) (h01 : F.x 0 + F.x 1 < n)
    (h12 : n < F.x 1 + F.x 2) : F.m 0 < F.m 1 := by
  have A := hF n F h.1 h.2.1
  have r0 := A.rev_x 3 0 (by omega)
  have r1 := A.rev_x 3 1 (by omega)
  have r2 := A.rev_x 3 2 (by omega)
  have p2 := A.rev_p 3 2 (by omega) (by omega)
  have p3 := A.rev_p 3 3 (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.sub_self] at r0 r1 r2 p2 p3
  have k := (hO n (F.rev 3) h).1 (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [p2, p3] at k
  have l0 := A.m_lt 0
  have l1 := A.m_lt 1
  unfold revnum at k
  split_ifs at k <;> omega

theorem facts (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hN : SmallStatement) (hC : FourContactStatement) (hR : RunsStatement)
    (hW : RunFiveStatement) (hV : FiveStatement) (hK : FlankStatement) (hO : OuterStatement)
    (hL : NoLowFourStatement) (F : Frame n) (h : Hyp F) : Facts F := by
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have hG (s : ℕ) : Hyp (F.shift s) := h
  have hf (s : ℕ) : Hyp (F.shift s).flip := h
  have B (s : ℕ) := hF n (F.shift s) h.1 h.2.1
  have step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
      F.x s % 2 = 0 := fun s ↦ by
    obtain ⟨h1, h2, -⟩ := hA n (F.shift s) h
    rw [A.shift_x, Nat.add_zero] at h1 h2
    have h3 := abs_le.1 h2
    have e : F.x s % 2 = 0 := A.D_even s (s + 1)
    exact ⟨(le_abs.1 h1).imp id fun h ↦ by omega, h3.2, by omega, e⟩
  have ppm : ∀ s, 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 →
      F.x s + F.x (s + 1) < n := fun s ↦ by
    have := (hT n (F.shift s) h).2.1
    simpa only [A.shift_x, Nat.add_zero] using this
  have mpp : ∀ s, F.x s < 0 → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
      F.x (s + 1) + F.x (s + 2) < n := fun s ↦ by
    have := (hR n (F.shift s) h).2.1
    simpa only [A.shift_x, Nat.add_zero] using this
  refine ⟨h, hn, A, step, contacts hF hT hC hV hK F h hn, contacts hF hT hC hV hK F.flip h hn,
    fun s h1 h2 ↦ ?_, fun s a b c ↦ ?_, ppm, fun s a b c ↦ ?_, mpp, fun s a b c ↦ ?_,
    fun s a b c ↦ ?_, fun s hs a ↦ ?_, fun s hs a ↦ ?_, fun s hs a b c d e ↦ ?_,
    fun s hs a b c d e ↦ ?_, fun s a b c ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have := (hV n (F.shift s) h).1
    rw [Ne, Ne, p_eq (B s) (by omega), m_eq (B s) (by omega)] at this
    simp only [A.shift_x, A.shift_D, Nat.add_zero] at this
    exact this h1 h2
  · have := (hT n (F.shift s) h).1
    simp only [A.shift_x, Nat.add_zero] at this
    exact (this a b c).1
  · have := (hT n (F.shift s).flip h).2.1
    simp only [(B s).flip_x, A.shift_x, Nat.add_zero] at this
    have := this (by omega) (by omega) (by omega)
    omega
  · have := (hT n (F.shift s) h).2.2.1
    simp only [A.shift_x, Nat.add_zero] at this
    exact (this a b c).imp id And.left
  · have := (hT n (F.shift s).flip h).2.2.1
    simp only [(B s).flip_x, (B s).flip_m, A.shift_x, Nat.add_zero] at this
    rw [p_eq (B s) (by omega), A.shift_D, Nat.add_zero] at this
    rcases this (by omega) (by omega) (by omega) with k | k
    · left; omega
    · right; exact ⟨by omega, k.2⟩
  · have := (hA n (F.shift s) h).2.2.1
    rw [A.shift_x, A.shift_m, A.shift_p, Nat.mod_eq_of_lt hs, Nat.add_zero] at this
    exact (this a).2
  · have := (hA n (F.shift s) h).2.2.2
    rw [A.shift_x, A.shift_m, A.shift_p, Nat.mod_eq_of_lt hs, Nat.add_zero] at this
    exact (this a).2
  · have := (hO n (F.shift s) h).1
    simp only [A.shift_x, A.shift_p, Nat.mod_eq_of_lt hs, Nat.add_zero] at this
    exact (this a b c d e).2
  · have := outer_rev hF hO (F.shift s) h hn
    simp only [A.shift_x, A.shift_m, Nat.mod_eq_of_lt hs, Nat.add_zero] at this
    exact this a b c d e
  · have six0 := (hR n (F.shift (s + 1)) h).1
    have six1 := (hR n (F.shift (s + 2)) h).1
    have six2 := (hR n (F.shift s) h).1
    have f0 := hW n (F.shift s) h
    have f1 := hW n (F.shift (s + 1)) h
    simp only [A.shift_x, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at six0 six1 six2 f0 f1
    have q1 := mpp (s + 2)
    have q2 := ppm (s + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at q1 q2
    have b0 := (step s).1
    have b1 := (step (s + 1)).1
    have b2 := (step (s + 2)).1
    have b5 := (step (s + 5)).1
    have b6 := (step (s + 6)).1
    have b7 := (step (s + 7)).1
    have s2 : 0 < F.x (s + 2) := by
      by_contra k
      have := q1 (by omega) a b
      omega
    have s5 : 0 < F.x (s + 5) := by
      by_contra k
      have := q2 a b (by omega)
      omega
    have s1 : F.x (s + 1) < 0 := by
      by_contra k
      have k' : 0 < F.x (s + 1) := by omega
      have s0 : F.x s < 0 := by
        by_contra l
        exact six2 ⟨by omega, k', s2, a, b, s5⟩
      have s6 : F.x (s + 6) < 0 := by
        by_contra l
        exact six0 ⟨k', s2, a, b, s5, by omega⟩
      exact f0 ⟨s0, k', s2, a, b, s5, s6⟩
    refine ⟨s1, s2, s5, ?_⟩
    by_contra k
    have k' : 0 < F.x (s + 6) := by omega
    have s7 : F.x (s + 7) < 0 := by
      by_contra l
      exact six1 ⟨s2, a, b, s5, k', by omega⟩
    exact f1 ⟨s1, s2, a, b, s5, k', s7⟩
  · have := (hK n (F.shift s) h).1
    simp only [A.shift_x, Nat.add_zero] at this
    exact fun a b c d e f ↦ (this a b c d e f).2
  · have := (hK n (F.shift s) h).2.1
    simpa only [A.shift_x, Nat.add_zero] using this
  · have := hL n (F.shift s) h
    simpa only [A.shift_x, Nat.add_zero] using this

/-- The standing facts at a later base. -/
theorem Facts.shift (H : ∀ F : Frame n, Hyp F → Facts F) {F : Frame n} (S : Facts F) (s : ℕ) :
    Facts (F.shift s) := H _ S.hyp

end NoFour
end BergeFulkersonPermutation
end GraphPuzzles
