module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# No low singleton: standing facts

`Std F`: the consequences of Sections 4–9 of the paper at every place of the first rim, in the
form used in the proof of Lemma 10.1, and `noDbl7`: the list of contacts to be excluded for the
trial on the labels `0, 7`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoLow

variable {n : ℕ}

theorem p_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.p i = j ↔ F.D i j = n - 1 := by
  have := A.p_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

theorem m_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.m i = j ↔ F.D i j = 1 - n := by
  have := A.m_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

/-- The facts at the label `s` for one orientation of the second rim. -/
structure Half (F : Frame n) (s : ℕ) : Prop where
  c2 : F.D s (s + 2) ≠ 1 - n
  c3 : F.D s (s + 3) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧
    F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  c4 : F.D s (s + 4) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ F.x (s + 2) < 0 ∧
    0 < F.x (s + 3) ∧ F.x s + F.x (s + 1) + F.x (s + 2) + F.x (s + 3) = n + 1
  c5 : F.D s (s + 5) ≠ 1 - n
  /-- no three consecutive steps of one sign -/
  ppp : 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0
  pair : 0 < F.x s → 0 < F.x (s + 1) → F.x s + F.x (s + 1) < n
  pmp : 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
    F.x s + F.x (s + 2) < -F.x (s + 1) ∨ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  /-- a low does not border a doublet -/
  low : 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
    F.x s + F.x (s + 1) + F.x (s + 2) = n + 1 → F.x (s + 3) < 0
  low' : 0 < F.x (s + 2) → F.x (s + 3) < 0 → 0 < F.x (s + 4) →
    F.x (s + 2) + F.x (s + 3) + F.x (s + 4) = n + 1 → F.x (s + 1) < 0
  /-- no string low, high, low -/
  lhl : 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) → F.x (s + 3) < 0 → 0 < F.x (s + 4) →
    F.x s + F.x (s + 1) + F.x (s + 2) = n + 1 →
    F.x (s + 2) + F.x (s + 3) + F.x (s + 4) ≠ n + 1

/-- The standing facts of a frame. -/
structure Std (F : Frame n) : Prop where
  hyp : Hyp F
  nine : 9 ≤ n
  api : FrameApi F
  step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
    F.x s % 2 = 0
  pos : ∀ s, Half F s
  neg : ∀ s, Half F.flip s

theorem half (hF : FrameStatement) (hT : ThreeStatement) (hC : FourContactStatement)
    (hL : LowStatement) (hK : FlankStatement) (h4 : NoFourStatement) (h5 : NoFiveStatement)
    (F : Frame n) (h : Hyp F) (hn : 9 ≤ n) (hs : ∀ s, 2 ≤ F.x s ∨ F.x s ≤ -2) (s : ℕ) :
    Half F s := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  have C := B.rev_x 5
  obtain ⟨-, t2, t3, -, u3⟩ := hT n (F.shift s) h
  have u4 := hC n (F.shift s) h
  have u2 := (hK n (F.shift s) h).2.2.1
  have u5 := (h5 n (F.shift s) h).1
  have np := h4 n (F.shift s) h
  have np' := h4 n (F.shift (s + 1)) h
  obtain ⟨l1, l2⟩ := hL n (F.shift s) h
  have l1' := (hL n ((F.shift s).rev 5) h).1
  rw [C 0 (by omega), C 1 (by omega), C 2 (by omega), C 3 (by omega), C 4 (by omega)] at l1'
  rw [ne_eq, m_eq B (by omega), A.shift_D] at u2 u5
  rw [m_eq B (by omega), A.shift_D] at u3 u4
  simp only [A.shift_x, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, Nat.reduceSub]
    at t2 t3 u2 u3 u4 u5 np np' l1 l2 l1'
  have s0 := hs s
  have s2 := hs (s + 2)
  have s3 := hs (s + 3)
  have s1 := hs (s + 1)
  have s4 := hs (s + 4)
  have ppp : 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 := fun a b ↦ by
    by_contra c
    exact np ⟨a, b, by omega⟩
  refine ⟨u2, u3, u4, u5, ppp, fun a b ↦ t2 a b (ppp a b),
    fun a b c ↦ (t3 a b c).imp id And.left, fun a b c d ↦ ?_, fun a b c d ↦ ?_,
    fun a b c d e f g ↦ l2 ⟨a, b, c, d, e, f, g⟩⟩
  · by_contra e
    have e4 : F.x (s + 4) < 0 := by
      by_contra e4
      have np2 := h4 n (F.shift (s + 2)) h
      simp only [A.shift_x, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at np2
      exact np2 ⟨c, by omega, by omega⟩
    exact l1 ⟨a, b, c, by omega, e4, d⟩
  · by_contra e
    have e0 : F.x s < 0 := by
      by_contra e0
      exact np ⟨by omega, by omega, a⟩
    exact l1' ⟨c, b, a, by omega, e0, by omega⟩

/-- The standing facts hold. -/
theorem std (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hN : SmallStatement) (hC : FourContactStatement)
    (hL : LowStatement) (hK : FlankStatement) (h4 : NoFourStatement) (h5 : NoFiveStatement)
    (F : Frame n) (h : Hyp F) : Std F := by
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
      F.x s % 2 = 0 := fun s ↦ by
    obtain ⟨h1, h2, -⟩ := hA n (F.shift s) h
    rw [A.shift_x, Nat.add_zero] at h1 h2
    have h3 := abs_le.1 h2
    have e : F.x s % 2 = 0 := A.D_even s (s + 1)
    exact ⟨(le_abs.1 h1).imp id fun h ↦ by omega, h3.2, by omega, e⟩
  refine ⟨h, hn, A, step, half hF hT hC hL hK h4 h5 F h hn fun s ↦ (step s).1,
    half hF hT hC hL hK h4 h5 F.flip h hn fun s ↦ ?_⟩
  have := (step s).1
  rw [A.flip_x]
  omega

/-- A displacement across two parts, reduced. -/
theorem red {F : Frame n} (A : FrameApi F) (i j k : ℕ) :
    (-(n : ℤ) < F.D i j + F.D j k → F.D i j + F.D j k < n →
      F.D i k = F.D i j + F.D j k) ∧
    ((n : ℤ) < F.D i j + F.D j k → F.D i k = F.D i j + F.D j k - 2 * n) ∧
    (F.D i j + F.D j k < -(n : ℤ) → F.D i k = F.D i j + F.D j k + 2 * n) := by
  obtain ⟨q, hq, e⟩ := A.D_chain i j k
  have := A.D_lt i k
  have := A.D_lt i j
  have := A.D_lt j k
  rcases hq with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

/-- The contacts at distances two to five in the direction `+`. -/
theorem Std.plus {F : Frame n} (S : Std F) (s : ℕ) :
    F.D s (s + 2) ≠ n - 1 ∧
    (F.D s (s + 3) = n - 1 → F.x s < 0 ∧ 0 < F.x (s + 1) ∧ F.x (s + 2) < 0 ∧
      -F.x s - F.x (s + 1) - F.x (s + 2) = n + 1) ∧
    (F.D s (s + 4) = n - 1 → F.x s < 0 ∧ 0 < F.x (s + 1) ∧ 0 < F.x (s + 2) ∧
      F.x (s + 3) < 0 ∧ -F.x s - F.x (s + 1) - F.x (s + 2) - F.x (s + 3) = n + 1) ∧
    F.D s (s + 5) ≠ n - 1 := by
  have A := S.api
  have N := S.neg s
  have c2 := N.c2
  have c3 := N.c3
  have c4 := N.c4
  have c5 := N.c5
  simp only [A.flip_x, A.flip_D] at c2 c3 c4 c5
  refine ⟨by omega, fun e ↦ ?_, fun e ↦ ?_, by omega⟩
  · have := c3 (by omega); omega
  · have := c4 (by omega); omega

/-- The label after `i` is exterior to `0, …, ℓ` if it is not one of these labels. -/
theorem p_ext {F : Frame n} (A : FrameApi F) {ℓ : ℕ} (h3 : 3 ≤ n) {i : ℕ}
    (h : ∀ j, j ≤ ℓ → j ≠ i → F.D i j ≠ n - 1) : ℓ < F.p i := by
  by_contra hc
  have e := (p_eq A (A.p_lt i)).1 rfl
  by_cases hi : F.p i = i
  · rw [hi, (A.D_eq_zero i i).2 rfl] at e
    omega
  · exact h _ (by omega) hi e

theorem m_ext {F : Frame n} (A : FrameApi F) {ℓ : ℕ} (h3 : 3 ≤ n) {i : ℕ}
    (h : ∀ j, j ≤ ℓ → j ≠ i → F.D i j ≠ 1 - n) : ℓ < F.m i := by
  by_contra hc
  have e := (m_eq A (A.m_lt i)).1 rfl
  by_cases hi : F.m i = i
  · rw [hi, (A.D_eq_zero i i).2 rfl] at e
    omega
  · exact h _ (by omega) hi e

/-- The contacts at distances one, two and five do not occur. -/
theorem Std.near {F : Frame n} (S : Std F) (s : ℕ) :
    (F.D s (s + 1) ≠ n - 1 ∧ F.D s (s + 1) ≠ 1 - n) ∧
    (F.D s (s + 2) ≠ n - 1 ∧ F.D s (s + 2) ≠ 1 - n) ∧
    F.D s (s + 5) ≠ n - 1 ∧ F.D s (s + 5) ≠ 1 - n := by
  have b : F.x s = F.D s (s + 1) := rfl
  have := S.step s
  have p := S.plus s
  exact ⟨⟨by omega, by omega⟩, ⟨p.1, (S.pos s).c2⟩, p.2.2.2, (S.pos s).c5⟩

theorem anti_p {F : Frame n} (A : FrameApi F) {i j : ℕ} (h : F.D j i ≠ 1 - n) :
    F.D i j ≠ n - 1 := by
  have := A.D_anti i j
  omega

theorem anti_m {F : Frame n} (A : FrameApi F) {i j : ℕ} (h : F.D j i ≠ n - 1) :
    F.D i j ≠ 1 - n := by
  have := A.D_anti i j
  omega

/-- The contacts to be excluded for the trial on the labels `0, 7`; those at distances one, two
and five never occur. -/
theorem noDbl7 {F : Frame n} (S : Std F)
    (h0p : 0 < F.D 0 7 → F.D 0 3 ≠ n - 1 ∧ F.D 0 4 ≠ n - 1 ∧ F.D 0 6 ≠ n - 1 ∧
      F.D 0 7 ≠ n - 1)
    (h0m : F.D 0 7 < 0 → F.D 0 3 ≠ 1 - n ∧ F.D 0 4 ≠ 1 - n ∧ F.D 0 6 ≠ 1 - n ∧
      F.D 0 7 ≠ 1 - n)
    (h7p : 0 < F.D 0 7 → F.D 1 7 ≠ n - 1 ∧ F.D 3 7 ≠ n - 1 ∧ F.D 4 7 ≠ n - 1)
    (h7m : F.D 0 7 < 0 → F.D 1 7 ≠ 1 - n ∧ F.D 3 7 ≠ 1 - n ∧ F.D 4 7 ≠ 1 - n)
    (h1p : 0 < F.x 0 → F.D 1 4 ≠ 1 - n ∧ F.D 1 5 ≠ 1 - n ∧ F.D 1 7 ≠ 1 - n)
    (h1m : F.x 0 < 0 → F.D 1 4 ≠ n - 1 ∧ F.D 1 5 ≠ n - 1 ∧ F.D 1 7 ≠ n - 1)
    (h6p : 0 < F.x 6 → F.D 0 6 ≠ 1 - n ∧ F.D 2 6 ≠ 1 - n ∧ F.D 3 6 ≠ 1 - n)
    (h6m : F.x 6 < 0 → F.D 0 6 ≠ n - 1 ∧ F.D 2 6 ≠ n - 1 ∧ F.D 3 6 ≠ n - 1) :
    F.NoDbl 7 := by
  have A := S.api
  have hn := S.nine
  obtain ⟨⟨a01, b01⟩, ⟨a02, b02⟩, a05, b05⟩ := S.near 0
  obtain ⟨⟨a12, b12⟩, ⟨a13, b13⟩, a16, b16⟩ := S.near 1
  obtain ⟨-, -, a27, b27⟩ := S.near 2
  obtain ⟨-, ⟨a46, b46⟩, -⟩ := S.near 4
  obtain ⟨⟨a56, b56⟩, ⟨a57, b57⟩, -⟩ := S.near 5
  obtain ⟨⟨a67, b67⟩, -⟩ := S.near 6
  have z7 : F.D 0 7 ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero 0 7).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · unfold Frame.mA
    split_ifs with hτ
    · obtain ⟨h3, h4, h6, h7⟩ := h0p hτ
      refine p_ext A (by omega) fun j hj hne ↦ ?_
      interval_cases j
      exacts [absurd rfl hne, a01, a02, h3, h4, a05, h6, h7]
    · obtain ⟨h3, h4, h6, h7⟩ := h0m (by omega)
      refine m_ext A (by omega) fun j hj hne ↦ ?_
      interval_cases j
      exacts [absurd rfl hne, b01, b02, h3, h4, b05, h6, h7]
  · unfold Frame.mB
    split_ifs with hτ
    · obtain ⟨-, -, -, h7⟩ := h0p hτ
      obtain ⟨h1, h3, h4⟩ := h7p hτ
      refine m_ext A (by omega) fun j hj hne ↦ anti_m A ?_
      interval_cases j
      exacts [h7, h1, a27, h3, h4, a57, a67, absurd rfl hne]
    · obtain ⟨-, -, -, h7⟩ := h0m (by omega)
      obtain ⟨h1, h3, h4⟩ := h7m (by omega)
      refine p_ext A (by omega) fun j hj hne ↦ anti_p A ?_
      interval_cases j
      exacts [h7, h1, b27, h3, h4, b57, b67, absurd rfl hne]
  · unfold Frame.mX
    split_ifs with hτ
    · obtain ⟨h4, h5, h7⟩ := h1p hτ
      refine m_ext A (by omega) fun j hj hne ↦ ?_
      interval_cases j
      exacts [anti_m A a01, absurd rfl hne, b12, b13, h4, h5, b16, h7]
    · obtain ⟨h4, h5, h7⟩ := h1m (by have := S.step 0; omega)
      refine p_ext A (by omega) fun j hj hne ↦ ?_
      interval_cases j
      exacts [anti_p A b01, absurd rfl hne, a12, a13, h4, h5, a16, h7]
  · unfold Frame.mY
    simp only [Nat.reduceSub]
    split_ifs with hτ
    · obtain ⟨h0, h2, h3⟩ := h6p hτ
      refine p_ext A (by omega) fun j hj hne ↦ ?_
      interval_cases j
      exacts [anti_p A h0, anti_p A b16, anti_p A h2, anti_p A h3, anti_p A b46, anti_p A b56,
        absurd rfl hne, a67]
    · obtain ⟨h0, h2, h3⟩ := h6m (by have := S.step 6; omega)
      refine m_ext A (by omega) fun j hj hne ↦ ?_
      interval_cases j
      exacts [anti_m A h0, anti_m A a16, anti_m A h2, anti_m A h3, anti_m A a46, anti_m A a56,
        absurd rfl hne, b67]

end NoLow
end BergeFulkersonPermutation
end GraphPuzzles
