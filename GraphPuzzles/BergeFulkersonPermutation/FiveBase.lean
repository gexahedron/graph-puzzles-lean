module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The five-step test: standing facts

`Std F`: the consequences of Sections 4–6 of the paper at every place of the first rim, for the
steps of the frame `F` and for the displacements across two, three and four steps. The structure
is stable under the change of orientation of the second rim.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Five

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
  c2 : F.D s (s + 2) = 1 - n → 0 < F.x s ∧ 0 < F.x (s + 1) ∧ F.x s + F.x (s + 1) = n + 1
  c3 : F.D s (s + 3) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧
    F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  c4 : F.D s (s + 4) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ F.x (s + 2) < 0 ∧
    0 < F.x (s + 3) ∧ F.x s + F.x (s + 1) + F.x (s + 2) + F.x (s + 3) = n + 1
  ppp : 0 < F.x s → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
    n < F.x s + F.x (s + 1) ∨ n < F.x (s + 1) + F.x (s + 2)
  ppm : 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 → F.x s + F.x (s + 1) < n
  pmp : 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
    F.x s + F.x (s + 2) < -F.x (s + 1) ∨ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  mpp : F.x s < 0 → 0 < F.x (s + 1) → 0 < F.x (s + 2) → F.x (s + 1) + F.x (s + 2) < n
  /-- a large pair lies in the middle of a run of four -/
  large : 0 < F.x s → 0 < F.x (s + 1) → n < F.x s + F.x (s + 1) →
    0 < F.x (s + 2) ∧ F.x (s + 3) < 0 ∧ F.x (s + 1) + F.x (s + 2) < n

/-- The standing facts of a frame. -/
structure Std (F : Frame n) : Prop where
  hyp : Hyp F
  nine : 9 ≤ n
  api : FrameApi F
  step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
    F.x s % 2 = 0
  pos : ∀ s, Half F s
  neg : ∀ s, Half F.flip s

theorem Std.flip (hF : FrameStatement) {F : Frame n} (S : Std F) : Std F.flip := by
  have ff : F.flip.flip = F := by simp [Frame.flip]
  refine ⟨S.hyp, S.nine, hF n _ S.hyp.1 S.hyp.2.1, fun s ↦ ?_, S.neg, by rw [ff]; exact S.pos⟩
  have := S.step s
  rw [S.api.flip_x]
  omega

theorem half (hF : FrameStatement) (hT : ThreeStatement) (hC : FourContactStatement)
    (hR : RunsStatement) (hV : RunFiveStatement) (F : Frame n) (h : Hyp F) (hn : 9 ≤ n)
    (hs : ∀ s, 2 ≤ F.x s ∨ F.x s ≤ -2) (s : ℕ) : Half F s := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  have ppm : ∀ s, 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 →
      F.x s + F.x (s + 1) < n := fun s ↦ by
    have := (hT n (F.shift s) h).2.1
    simpa only [A.shift_x, Nat.add_zero] using this
  have mpp : ∀ s, F.x s < 0 → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
      F.x (s + 1) + F.x (s + 2) < n := fun s ↦ by
    have := (hR n (F.shift s) h).2.1
    simpa only [A.shift_x, Nat.add_zero] using this
  obtain ⟨t1, -, t3, u2, u3⟩ := hT n (F.shift s) h
  have u4 := hC n (F.shift s) h
  rw [m_eq B (by omega), A.shift_D] at u2 u3 u4
  simp only [A.shift_x, Nat.add_zero] at t1 t3 u2 u3 u4
  refine ⟨u2, u3, u4, fun a b c ↦ (t1 a b c).1, ppm s, fun a b c ↦ (t3 a b c).imp id And.left,
    mpp s, fun a b c ↦ ?_⟩
  have d : 0 < F.x (s + 2) := by
    by_contra d
    have := ppm s a b (by have := hs (s + 2); omega)
    omega
  have per : ∀ k, F.x (s + (2 * n - 2) + (k + 2)) = F.x (s + k) := fun k ↦ by
    apply A.D_mod
    · rw [show s + (2 * n - 2) + (k + 2) = s + k + n * 2 by omega, Nat.add_mul_mod_self_left]
    · rw [show s + (2 * n - 2) + (k + 2) + 1 = s + k + 1 + n * 2 by omega,
        Nat.add_mul_mod_self_left]
  have p2 := per 0
  have p3 := per 1
  have p4 := per 2
  have p5 := per 3
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.add_zero] at p2 p3 p4 p5
  generalize s + (2 * n - 2) = t at *
  have e : F.x (s + 3) < 0 := by
    by_contra e
    have e' : 0 < F.x (s + 3) := by have := hs (s + 3); omega
    have y1 : 0 < F.x (t + 1) := by
      by_contra y
      have := mpp (t + 1) (by have := hs (t + 1); omega)
      simp only [Nat.add_assoc, Nat.reduceAdd] at this
      omega
    have r0 := (hR n (F.shift t) h).1
    have r1 := (hR n (F.shift (t + 1)) h).1
    have r5 := hV n (F.shift t) h
    simp only [A.shift_x, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at r0 r1 r5
    rw [p2, p3, p4, p5] at r0 r1 r5
    have z0 := hs t
    have z6 := hs (t + 6)
    have y0 : F.x t < 0 := by
      by_contra y
      exact r0 ⟨by omega, y1, a, b, d, e'⟩
    have y6 : F.x (t + 6) < 0 := by
      by_contra y
      exact r1 ⟨y1, a, b, d, e', by omega⟩
    exact r5 ⟨y0, y1, a, b, d, e', y6⟩
  exact ⟨d, e, ppm (s + 1) b d e⟩

/-- The standing facts hold. -/
theorem std (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hN : SmallStatement) (hC : FourContactStatement) (hR : RunsStatement)
    (hV : RunFiveStatement) (F : Frame n) (h : Hyp F) : Std F := by
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
      F.x s % 2 = 0 := fun s ↦ by
    obtain ⟨h1, h2, -⟩ := hA n (F.shift s) h
    rw [A.shift_x, Nat.add_zero] at h1 h2
    have h3 := abs_le.1 h2
    have e : F.x s % 2 = 0 := A.D_even s (s + 1)
    exact ⟨(le_abs.1 h1).imp id fun h ↦ by omega, h3.2, by omega, e⟩
  refine ⟨h, hn, A, step, half hF hT hC hR hV F h hn fun s ↦ (step s).1,
    half hF hT hC hR hV F.flip h hn fun s ↦ ?_⟩
  have := (step s).1
  rw [A.flip_x]
  omega

/-- The label after `i` is exterior if it is not one of the six labels. -/
theorem p_ext {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) {i : ℕ}
    (h : ∀ j, j ≤ 5 → j ≠ i → F.D i j ≠ n - 1) : 5 < F.p i := by
  by_contra hc
  have e := (p_eq A (A.p_lt i)).1 rfl
  by_cases hi : F.p i = i
  · rw [hi, (A.D_eq_zero i i).2 rfl] at e
    omega
  · exact h _ (by omega) hi e

/-- The rule table is invariant under the change of all signs and under reversal. -/
theorem rules_neg {α ρ β : ℤ} (h : Rules n (-α) (-ρ) (-β)) : Rules n α ρ β := by
  simp only [Rules, neg_neg] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_,
    fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · have := h5 (by omega) (by omega) (by omega); omega
  · have := h6 (by omega) (by omega) (by omega); omega
  · have := h7 (by omega) (by omega) (by omega); omega
  · have := h8 (by omega) (by omega) (by omega); omega
  · have := h1 (by omega) (by omega) (by omega); omega
  · have := h2 (by omega) (by omega) (by omega); omega
  · have := h3 (by omega) (by omega) (by omega); omega
  · have := h4 (by omega) (by omega) (by omega); omega

theorem rules_rev {α ρ β : ℤ} (h : Rules n β ρ α) : Rules n α ρ β := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_,
    fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · have := h1 c b a; omega
  · have := h3 c b a; omega
  · have := h2 c b a; omega
  · have := h4 c b a; omega
  · have := h5 c b a; omega
  · have := h7 c b a; omega
  · have := h6 c b a; omega
  · have := h8 c b a; omega

end Five
end BergeFulkersonPermutation
end GraphPuzzles
