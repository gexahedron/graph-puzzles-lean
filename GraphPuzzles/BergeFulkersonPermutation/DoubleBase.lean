module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Doublets and singletons: standing facts

`Std F`: the consequences of Sections 4–8 of the paper at every place of the first rim, for the
steps of the frame `F` and of `F.flip`. No three consecutive steps have one sign, a doublet has
sum less than `n`, a low does not border a doublet, and the contacts at distances two to five are
restricted.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Double

variable {n : ℕ}

theorem p_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.p i = j ↔ F.D i j = n - 1 := by
  have := A.p_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

theorem m_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.m i = j ↔ F.D i j = 1 - n := by
  have := A.m_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

/-- The displacements in terms of the steps. -/
theorem chain {F : Frame n} (A : FrameApi F) (j k : ℕ) :
    F.D j (k + 1) = F.D j k + F.x k ∨ F.D j (k + 1) = F.D j k + F.x k + 2 * n ∨
      F.D j (k + 1) = F.D j k + F.x k - 2 * n := by
  obtain ⟨q, hq, e⟩ := A.D_chain j k (k + 1)
  change _ = _ + F.x k + _ at e
  rcases hq with rfl | rfl | rfl <;> omega

/-- One more step without reduction. -/
theorem step_red {F : Frame n} (A : FrameApi F) (j k : ℕ) (h1 : -(n : ℤ) < F.D j k + F.x k)
    (h2 : F.D j k + F.x k < n) : F.D j (k + 1) = F.D j k + F.x k := by
  have := A.D_lt j (k + 1)
  rcases chain A j k with e | e | e <;> omega

theorem ne_zero {F : Frame n} (A : FrameApi F) {j k : ℕ} (hj : j < n) (hk : k < n) (h : j ≠ k) :
    F.D j k ≠ 0 := fun e ↦ by
  have := (A.D_eq_zero j k).1 e
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
  exact h this

/-- The facts at the label `s` for one orientation of the second rim. -/
structure Half (F : Frame n) (s : ℕ) : Prop where
  no3 : ¬ (0 < F.x s ∧ 0 < F.x (s + 1) ∧ 0 < F.x (s + 2))
  dbl : 0 < F.x s → 0 < F.x (s + 1) → F.x s + F.x (s + 1) < n
  pmp : 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
    F.x s + F.x (s + 2) < -F.x (s + 1) ∨ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  /-- a singleton before a doublet is high -/
  highl : 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) → 0 < F.x (s + 3) →
    F.x s + F.x (s + 2) < -F.x (s + 1)
  /-- a singleton after a doublet is high -/
  highr : 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 → 0 < F.x (s + 3) →
    F.x (s + 1) + F.x (s + 3) < -F.x (s + 2)
  c2 : F.D s (s + 2) ≠ 1 - n
  c3 : F.D s (s + 3) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧
    F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  c4 : F.D s (s + 4) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ F.x (s + 2) < 0 ∧
    0 < F.x (s + 3) ∧ F.x s + F.x (s + 1) + F.x (s + 2) + F.x (s + 3) = n + 1
  c5 : F.D s (s + 5) = 1 - n → 0 < F.x s ∧ 0 < F.x (s + 4) ∧ F.D (s + 1) (s + 4) < 0 ∧
    F.x s + F.D (s + 1) (s + 4) + F.x (s + 4) = n + 1

/-- The standing facts of a frame. -/
structure Std (F : Frame n) : Prop where
  hyp : Hyp F
  nine : 9 ≤ n
  api : FrameApi F
  step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
    F.x s % 2 = 0
  pos : ∀ s, Half F s
  neg : ∀ s, Half F.flip s
  rules : ∀ s, F.D s (s + 5) ≠ n - 1 → F.D s (s + 5) ≠ 1 - n →
    Rules n (F.x s) (F.D (s + 1) (s + 4)) (F.x (s + 4))

/-- A singleton before a doublet is high, at the base of a frame. -/
theorem highl_base (hT : ThreeStatement) (hL : LowStatement) (h4 : NoFourStatement)
    (hF : FrameStatement) {F : Frame n} (h : Hyp F) (hs : F.x 4 ≠ 0) (a : 0 < F.x 0)
    (b : F.x 1 < 0) (c : 0 < F.x 2) (d : 0 < F.x 3) : F.x 0 + F.x 2 < -F.x 1 := by
  have A := hF n F h.1 h.2.1
  refine ((hT n F h).2.2.1 a b c).resolve_right fun e ↦ (hL n F h).1 ⟨a, b, c, d, ?_, e.1⟩
  by_contra hc
  have := h4 n (F.shift 2) h
  simp only [A.shift_x, Nat.reduceAdd, Nat.add_zero] at this
  exact this ⟨c, d, by omega⟩

/-- A singleton next to a doublet is high. -/
theorem high_at (hT : ThreeStatement) (hL : LowStatement) (h4 : NoFourStatement)
    (hF : FrameStatement) (hx : ∀ (F : Frame n), Hyp F → ∀ s, F.x s ≠ 0) (F : Frame n)
    (h : Hyp F) (s : ℕ) :
    (0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) → 0 < F.x (s + 3) →
      F.x s + F.x (s + 2) < -F.x (s + 1)) ∧
    (0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 → 0 < F.x (s + 3) →
      F.x (s + 1) + F.x (s + 3) < -F.x (s + 2)) := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  constructor
  · have hl := highl_base hT hL h4 hF (F := F.shift s) h (hx (F.shift s) h 4)
    simpa only [A.shift_x, Nat.add_zero] using hl
  · intro a b c d
    have hr := highl_base hT hL h4 hF (F := (F.shift s).rev 4) h
      (hx ((F.shift s).rev 4) h 4)
    rw [B.rev_x 4 0 (by omega), B.rev_x 4 1 (by omega), B.rev_x 4 2 (by omega),
      B.rev_x 4 3 (by omega)] at hr
    simp only [A.shift_x, Nat.reduceSub, Nat.sub_self, Nat.add_zero] at hr
    have := hr d c b a
    omega

theorem half (hF : FrameStatement) (hT : ThreeStatement) (hC : FourContactStatement)
    (hV : FiveStatement) (hL : LowStatement) (hK : FlankStatement) (h4 : NoFourStatement)
    (hx : ∀ (F : Frame n), Hyp F → ∀ s, F.x s ≠ 0) (F : Frame n) (h : Hyp F) (hn : 9 ≤ n)
    (s : ℕ) : Half F s := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  obtain ⟨-, t2, t3, -, u3⟩ := hT n (F.shift s) h
  have u4 := hC n (F.shift s) h
  have u5 := (hV n (F.shift s) h).2
  have u2 := (hK n (F.shift s) h).2.2.1
  have n3 := h4 n (F.shift s) h
  rw [ne_eq, m_eq B (by omega), A.shift_D] at u2
  rw [m_eq B (by omega), A.shift_D] at u3 u4 u5
  simp only [A.shift_x, A.shift_D, Nat.add_zero] at t2 t3 u2 u3 u4 u5 n3
  have x2 := hx F h (s + 2)
  obtain ⟨hl, hr⟩ := high_at hT hL h4 hF hx F h s
  refine ⟨n3, fun a b ↦ t2 a b (by by_contra; exact n3 ⟨a, b, by omega⟩),
    fun a b c ↦ (t3 a b c).imp id And.left, hl, hr, u2, u3, u4, fun e ↦ ?_⟩
  have fr := (high_at hT hL h4 hF hx F.flip h s).2
  have fl := (high_at hT hL h4 hF hx F.flip h (s + 1)).1
  simp only [A.flip_x, Nat.add_assoc, Nat.reduceAdd] at fr fl
  clear t2 t3 u2 u3 u4 n3 hl hr
  rcases u5 e with r | ⟨a, b, c, d, -, f, -⟩ | ⟨-, a, b, c, d, f, -⟩
  · exact r
  · have := fr (by omega) (by omega) (by omega) (by omega)
    omega
  · have := fl (by omega) (by omega) (by omega) (by omega)
    omega

/-- The standing facts hold. -/
theorem std (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hN : SmallStatement) (hC : FourContactStatement) (hV : FiveStatement) (hL : LowStatement)
    (hK : FlankStatement) (h4 : NoFourStatement) (F : Frame n) (h : Hyp F) : Std F := by
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have step : ∀ (F : Frame n), Hyp F → ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧
      3 - (n : ℤ) ≤ F.x s ∧ F.x s % 2 = 0 := fun F h s ↦ by
    have A := hF n F h.1 h.2.1
    obtain ⟨h1, h2, -⟩ := hA n (F.shift s) h
    rw [A.shift_x, Nat.add_zero] at h1 h2
    have h3 := abs_le.1 h2
    have e : F.x s % 2 = 0 := A.D_even s (s + 1)
    exact ⟨(le_abs.1 h1).imp id fun h ↦ by omega, h3.2, by omega, e⟩
  have hx : ∀ (F : Frame n), Hyp F → ∀ s, F.x s ≠ 0 := fun F h s ↦ by
    have := step F h s
    omega
  refine ⟨h, hn, A, step F h, half hF hT hC hV hL hK h4 hx F h hn,
    half hF hT hC hV hL hK h4 hx F.flip h hn, fun s e1 e2 ↦ ?_⟩
  have B := hF n (F.shift s) h.1 h.2.1
  have := (hV n (F.shift s) h).1 (by rw [ne_eq, p_eq B (by omega), A.shift_D]; exact e1)
    (by rw [ne_eq, m_eq B (by omega), A.shift_D]; exact e2)
  simpa only [A.shift_x, A.shift_D, Nat.add_zero] using this

end Double
end BergeFulkersonPermutation
end GraphPuzzles
