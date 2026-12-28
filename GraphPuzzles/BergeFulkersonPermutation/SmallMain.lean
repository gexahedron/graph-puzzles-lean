module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Small rim lengths and contacts at distance four

`SmallStatement`: four consecutive labels leave four gaps on the second rim whose sum is at least
nine. `FourContactStatement`: the signs and the sum of four steps across a contact. Contacts are
expressed through the even displacements, so that they can be read in shifted frames.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Small

variable {n : ℕ}

/-- The bounds of the adjacent test at the step `k`. -/
theorem step_bounds (hF : FrameStatement) (hA : AdjStatement) (F : Frame n) (h : Hyp F) (k : ℕ) :
    (2 ≤ F.x k ∨ F.x k ≤ -2) ∧ F.x k ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x k := by
  have A := hF n F h.1 h.2.1
  obtain ⟨h1, h2, -⟩ := hA n (F.shift k) h
  rw [A.shift_x, Nat.add_zero] at h1 h2
  have h3 := abs_le.1 h2
  rcases le_abs.1 h1 with h4 | h4
  · exact ⟨Or.inl h4, h3.2, by omega⟩
  · exact ⟨Or.inr (by omega), h3.2, by omega⟩

/-- The adjacent test excludes `n = 3`. -/
theorem five_le (hF : FrameStatement) (hA : AdjStatement) (F : Frame n) (h : Hyp F) : 5 ≤ n := by
  have := step_bounds hF hA F h 0
  have := h.1
  have := h.2.1
  omega

/-- Contacts at distance two and three, in terms of displacements, for `0⁻`. -/
theorem contact_neg (hF : FrameStatement) (hT : ThreeStatement) (F : Frame n) (h : Hyp F)
    (hn : 5 ≤ n) (s : ℕ) :
    (F.D s (s + 2) = 1 - n → 0 < F.x s ∧ 0 < F.x (s + 1) ∧ F.x s + F.x (s + 1) = n + 1) ∧
    (F.D s (s + 3) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2) ∧
      F.x s + F.x (s + 1) + F.x (s + 2) = n + 1) := by
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  obtain ⟨-, -, -, t2, t3⟩ := hT n (F.shift s) h
  have c2 := B.m_iff 0 2
  have c3 := B.m_iff 0 3
  rw [Nat.mod_eq_of_lt (by omega), A.shift_D, Nat.add_zero] at c2 c3
  simp only [A.shift_x, Nat.add_zero] at t2 t3
  exact ⟨fun e ↦ t2 (c2.2 e), fun e ↦ t3 (c3.2 e)⟩

/-- Contacts at distance two and three, in terms of displacements, for `0⁺`. -/
theorem contact_pos (hF : FrameStatement) (hT : ThreeStatement) (F : Frame n) (h : Hyp F)
    (hn : 5 ≤ n) (s : ℕ) :
    (F.D s (s + 2) = n - 1 → F.x s < 0 ∧ F.x (s + 1) < 0 ∧ F.x s + F.x (s + 1) = -n - 1) ∧
    (F.D s (s + 3) = n - 1 → F.x s < 0 ∧ 0 < F.x (s + 1) ∧ F.x (s + 2) < 0 ∧
      F.x s + F.x (s + 1) + F.x (s + 2) = -n - 1) := by
  have A := hF n F h.1 h.2.1
  have t := contact_neg hF hT F.flip h hn s
  simp only [A.flip_D, A.flip_x] at t
  exact ⟨fun e ↦ by have := t.1 (by omega); omega, fun e ↦ by have := t.2 (by omega); omega⟩

/-- The sign rules for three steps starting at `s`, in both orientations. -/
theorem signs (hF : FrameStatement) (hT : ThreeStatement) (F : Frame n) (h : Hyp F) (s : ℕ) :
    ((0 < F.x s → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
        n < F.x s + F.x (s + 1) + F.x (s + 2) ∧ F.x s + F.x (s + 1) + F.x (s + 2) < 2 * n) ∧
      (0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 → F.x s + F.x (s + 1) < n) ∧
      (0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
        F.x s + F.x (s + 2) < -F.x (s + 1) ∨ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1)) ∧
    ((F.x s < 0 → F.x (s + 1) < 0 → F.x (s + 2) < 0 →
        F.x s + F.x (s + 1) + F.x (s + 2) < -n ∧
          -(2 * n : ℤ) < F.x s + F.x (s + 1) + F.x (s + 2)) ∧
      (F.x s < 0 → F.x (s + 1) < 0 → 0 < F.x (s + 2) → -(n : ℤ) < F.x s + F.x (s + 1))) := by
  have A := hF n F h.1 h.2.1
  have A' := hF n F.flip h.1 h.2.1
  obtain ⟨a1, a2, a3, -⟩ := hT n (F.shift s) h
  obtain ⟨b1, b2, -⟩ := hT n (F.flip.shift s) h
  simp only [A.shift_x, Nat.add_zero] at a1 a2 a3
  simp only [A'.shift_x, A.flip_x, Nat.add_zero] at b1 b2
  refine ⟨⟨fun p q r ↦ (a1 p q r).2, a2, fun p q r ↦ ?_⟩, fun p q r ↦ ?_, fun p q r ↦ ?_⟩
  · exact (a3 p q r).imp id And.left
  · have := b1 (by omega) (by omega) (by omega); omega
  · have := b2 (by omega) (by omega) (by omega); omega

/-- The contacts `0⁻ = 2` and `1⁻ = 3` do not both occur. -/
theorem not_both (hF : FrameStatement) (hT : ThreeStatement) (hS : SsStatement) (F : Frame n)
    (h : Hyp F) (hn : 5 ≤ n) : ¬ (F.D 0 2 = 1 - n ∧ F.D 1 3 = 1 - n) := by
  rintro ⟨e, e'⟩
  have A := hF n F h.1 h.2.1
  have u := (contact_neg hF hT F h hn 0).1 e
  have v := (contact_neg hF hT F h hn 1).1 e'
  simp only [Nat.zero_add, Nat.reduceAdd] at u v
  have c2 := A.m_iff 0 2
  have c3 := A.m_iff 1 3
  rw [Nat.mod_eq_of_lt (by omega)] at c2 c3
  exact ((hS n F h u.1 u.2.1 v.2.1).1 (by omega) (by omega)).1 ⟨c2.2 e, c3.2 e'⟩

/-- The integer computation behind the small rim lengths: `a, b, c` are the steps, `u, v, w` the
displacements `[0, 2]`, `[1, 3]`, `[0, 3]`. -/
theorem no_steps (N a b c u v w q r t : ℤ) (hN : N = 5 ∨ N = 7) (ha : a = 2 ∨ a = 4)
    (hb : b = 2 ∨ b = 4 ∨ b = -2 ∨ b = -4) (hc : c = 2 ∨ c = 4 ∨ c = -2 ∨ c = -4)
    (bd : a ≤ N - 3 ∧ b ≤ N - 3 ∧ 3 - N ≤ b ∧ c ≤ N - 3 ∧ 3 - N ≤ c)
    (hu : u = a + b + 2 * N * q) (hv : v = b + c + 2 * N * r) (hw : w = u + c + 2 * N * t)
    (lu : -N < u ∧ u < N) (lv : -N < v ∧ v < N) (lw : -N < w ∧ w < N)
    (zu : u ≠ 0) (zv : v ≠ 0) (zw : w ≠ 0)
    (mu : u = 1 - N → a + b = N + 1) (pu : u ≠ N - 1)
    (mv : v = 1 - N → b + c = N + 1) (pv : v = N - 1 → b + c = -N - 1)
    (mw : w = 1 - N → b < 0 ∧ a + b + c = N + 1) (pw : w ≠ N - 1)
    (s1 : 0 < b → 0 < c → N < a + b + c ∧ a + b + c < 2 * N)
    (s2 : 0 < b → c < 0 → a + b < N)
    (s3 : b < 0 → 0 < c → a + c < -b ∨ a + b + c = N + 1)
    (nb : ¬ (u = 1 - N ∧ v = 1 - N)) : False := by
  rcases hN with rfl | rfl <;> rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;> omega

/-- Rims of length five and seven are excluded, for a positive first step. -/
theorem small_pos (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hS : SsStatement) (F : Frame n) (h : Hyp F) (hx : 0 < F.x 0) : 9 ≤ n := by
  have hn := five_le hF hA F h
  have hodd := h.1
  have A := hF n F h.1 h.2.1
  have b0 := step_bounds hF hA F h 0
  have b1 := step_bounds hF hA F h 1
  have b2 := step_bounds hF hA F h 2
  have e0 : F.x 0 % 2 = 0 := A.D_even 0 1
  have e1 : F.x 1 % 2 = 0 := A.D_even 1 2
  have e2 : F.x 2 % 2 = 0 := A.D_even 2 3
  by_contra hcon
  have h57 : (n : ℤ) = 5 ∨ (n : ℤ) = 7 := by omega
  have v0 : F.x 0 = 2 ∨ F.x 0 = 4 := by omega
  have v1 : F.x 1 = 2 ∨ F.x 1 = 4 ∨ F.x 1 = -2 ∨ F.x 1 = -4 := by omega
  have v2 : F.x 2 = 2 ∨ F.x 2 = 4 ∨ F.x 2 = -2 ∨ F.x 2 = -4 := by omega
  obtain ⟨q, -, c02⟩ := A.D_chain 0 1 2
  obtain ⟨r, -, c13⟩ := A.D_chain 1 2 3
  obtain ⟨t, -, c03⟩ := A.D_chain 0 2 3
  change F.D 0 2 = F.x 0 + F.x 1 + _ at c02
  change F.D 1 3 = F.x 1 + F.x 2 + _ at c13
  change F.D 0 3 = F.D 0 2 + F.x 2 + _ at c03
  have l02 := A.D_lt 0 2
  have l13 := A.D_lt 1 3
  have l03 := A.D_lt 0 3
  have z (a b : ℕ) (ha : a < b) (hb : b < 5) : F.D a b ≠ 0 := fun e ↦ by
    have := (A.D_eq_zero a b).1 e
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have z02 := z 0 2 (by omega) (by omega)
  have z13 := z 1 3 (by omega) (by omega)
  have z03 := z 0 3 (by omega) (by omega)
  have m0 := contact_neg hF hT F h hn 0
  have m1 := (contact_neg hF hT F h hn 1).1
  have p0 := contact_pos hF hT F h hn 0
  have p1 := (contact_pos hF hT F h hn 1).1
  have s0 := signs hF hT F h 0
  have nb := not_both hF hT hS F h hn
  simp only [Nat.zero_add, Nat.reduceAdd] at m0 m1 p0 p1 s0
  exact no_steps n (F.x 0) (F.x 1) (F.x 2) (F.D 0 2) (F.D 1 3) (F.D 0 3) q r t h57
    v0 v1 v2 ⟨b0.2.1, b1.2.1, b1.2.2, b2.2.1, b2.2.2⟩ c02 c13 c03 l02 l13 l03 z02 z13 z03
    (fun e ↦ (m0.1 e).2.2) (fun e ↦ absurd (p0.1 e).1 hx.not_gt)
    (fun e ↦ (m1 e).2.2) (fun e ↦ (p1 e).2.2)
    (fun e ↦ ⟨(m0.2 e).2.1, (m0.2 e).2.2.2⟩) (fun e ↦ absurd (p0.2 e).1 hx.not_gt)
    (s0.1.1 hx) (s0.1.2.1 hx) (s0.1.2.2 hx) nb

/-- **Small rim lengths.** -/
theorem smallStatement (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hS : SsStatement) : SmallStatement := by
  intro n F h
  have A := hF n F h.1 h.2.1
  by_cases hx : 0 < F.x 0
  · exact small_pos hF hA hT hS F h hx
  · have := step_bounds hF hA F h 0
    exact small_pos hF hA hT hS F.flip h (by rw [A.flip_x]; omega)

/-- The displacement `[0, 4]` is the sum of the four steps up to a multiple of `2n`. -/
theorem four_sum (hF : FrameStatement) (F : Frame n) (h : Hyp F) :
    ∃ q : ℤ, F.D 0 4 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + 2 * (n * q) ∧ -3 ≤ q ∧ q ≤ 3 := by
  have A := hF n F h.1 h.2.1
  obtain ⟨q, hq, c02⟩ := A.D_chain 0 1 2
  obtain ⟨r, hr, c03⟩ := A.D_chain 0 2 3
  obtain ⟨t, ht, c04⟩ := A.D_chain 0 3 4
  refine ⟨q + r + t, ?_, by omega, by omega⟩
  simp only [Frame.x, Nat.reduceAdd, Nat.zero_add]
  rw [c04, c03, c02]
  ring

/-- For a contact `0⁻ = 4` the first step is positive. -/
theorem first_pos (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement) (F : Frame n)
    (h : Hyp F) (hm : F.m 0 = 4) : 0 < F.x 0 := by
  by_contra hx
  have hn := five_le hF hA F h
  have A := hF n F h.1 h.2.1
  have b0 := step_bounds hF hA F h 0
  have b1 := step_bounds hF hA F h 1
  have b3 := step_bounds hF hA F h 3
  have hp := (hA n F h).2.2.2 (by omega)
  have hD : F.D 0 4 = 1 - n := (A.m_iff 0 4).1 (by rw [hm, Nat.mod_eq_of_lt (by omega)])
  have c2 := A.p_iff 1 2
  have c3 := A.p_iff 1 3
  rw [Nat.mod_eq_of_lt (by omega)] at c2 c3
  change _ ↔ F.x 1 = _ at c2
  have h3 : F.p 1 = 3 := by
    have : F.p 1 ≠ 2 := fun e ↦ by have := c2.1 e; omega
    omega
  have k := (contact_pos hF hT F h hn 1).1 (c3.1 h3)
  have s0 := (signs hF hT F h 0).2.1
  have s1 := (signs hF hT F h 1).2.2
  simp only [Nat.zero_add, Nat.reduceAdd] at k s0 s1
  obtain ⟨q, c, hq, hq'⟩ := four_sum hF F h
  have hq3 : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Contacts at distance four.** -/
theorem fourContactStatement (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement) :
    FourContactStatement := by
  intro n F h hm
  have hn := five_le hF hA F h
  have A := hF n F h.1 h.2.1
  have x0 := first_pos hF hA hT F h hm
  have x3 : 0 < F.x 3 := by
    have hp : F.p 4 = 0 := by
      have := (A.p_m 4 0).2 (by rw [hm, Nat.mod_eq_of_lt (by omega)])
      rwa [Nat.zero_mod] at this
    have := first_pos hF hA hT (F.rev 4) h (by
      rw [A.rev_m 4 0 (by omega) (by omega), Nat.sub_zero, hp]
      simp [revnum])
    rwa [A.rev_x 4 0 (by omega)] at this
  have hD : F.D 0 4 = 1 - n := (A.m_iff 0 4).1 (by rw [hm, Nat.mod_eq_of_lt (by omega)])
  have b0 := step_bounds hF hA F h 0
  have b1 := step_bounds hF hA F h 1
  have b2 := step_bounds hF hA F h 2
  have b3 := step_bounds hF hA F h 3
  have s0 := (signs hF hT F h 0).1
  have s1 := signs hF hT F h 1
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1
  obtain ⟨q, c, hq, hq'⟩ := four_sum hF F h
  have hq3 : q = -3 ∨ q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases b1.1 with y1 | y1 <;> rcases b2.1 with y2 | y2 <;>
    rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Small
end BergeFulkersonPermutation
end GraphPuzzles
