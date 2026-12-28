module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# A low before a run of four: standing facts

`Facts F`: the step bounds, the three-step restrictions and the contacts at distances two, three
and four at every place of the first rim, for one orientation of the second rim.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace NoLowFour

variable {n : ℕ}

theorem p_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.p i = j ↔ F.D i j = n - 1 := by
  have := A.p_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

theorem m_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.m i = j ↔ F.D i j = 1 - n := by
  have := A.m_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

/-- Telescoping by one step. -/
theorem chain {F : Frame n} (A : FrameApi F) (j k : ℕ) :
    F.D j (k + 1) = F.D j k + F.x k ∨ F.D j (k + 1) = F.D j k + F.x k + 2 * n ∨
      F.D j (k + 1) = F.D j k + F.x k - 2 * n := by
  obtain ⟨q, hq, e⟩ := A.D_chain j k (k + 1)
  change _ = _ + F.x k + _ at e
  rcases hq with rfl | rfl | rfl <;> omega

/-- The facts at the label `s`; contacts are oriented backwards from their first label. -/
structure Facts (F : Frame n) (s : ℕ) : Prop where
  c2 : F.D s (s + 2) ≠ 1 - n
  c3 : F.D s (s + 3) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ 0 < F.x (s + 2)
  c4 : F.D s (s + 4) = 1 - n → 0 < F.x s ∧ F.x (s + 1) < 0 ∧ F.x (s + 2) < 0 ∧ 0 < F.x (s + 3)
  ppp : 0 < F.x s → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
    n < F.x s + F.x (s + 1) ∨ n < F.x (s + 1) + F.x (s + 2)
  ppm : 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 → F.x s + F.x (s + 1) < n
  pmp : 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
    F.x s + F.x (s + 2) < -F.x (s + 1) ∨ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1
  mpp : F.x s < 0 → 0 < F.x (s + 1) → 0 < F.x (s + 2) → F.x (s + 1) + F.x (s + 2) < n

theorem facts (hF : FrameStatement) (hT : ThreeStatement) (hN : SmallStatement)
    (hC : FourContactStatement) (hR : RunsStatement) (hK : FlankStatement)
    (F : Frame n) (h : Hyp F) (s : ℕ) : Facts F s := by
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have B := hF n (F.shift s) h.1 h.2.1
  obtain ⟨t1, t2, t3, -, u3⟩ := hT n (F.shift s) h
  have u4 := hC n (F.shift s) h
  have u2 := (hK n (F.shift s) h).2.2.1
  have r := (hR n (F.shift s) h).2.1
  rw [Ne, m_eq B (by omega), A.shift_D] at u2
  rw [m_eq B (by omega), A.shift_D] at u3 u4
  simp only [A.shift_x, Nat.add_zero] at t1 t2 t3 u2 u3 u4 r
  exact ⟨u2, fun e ↦ ⟨(u3 e).1, (u3 e).2.1, (u3 e).2.2.1⟩,
    fun e ↦ ⟨(u4 e).1, (u4 e).2.1, (u4 e).2.2.1, (u4 e).2.2.2.1⟩,
    fun a b c ↦ (t1 a b c).1, t2, fun a b c ↦ (t3 a b c).imp id And.left, r⟩

/-- The bounds for a step. -/
theorem step (hF : FrameStatement) (hA : AdjStatement) (F : Frame n) (h : Hyp F) (s : ℕ) :
    (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s := by
  have A := hF n F h.1 h.2.1
  obtain ⟨h1, h2, -⟩ := hA n (F.shift s) h
  rw [A.shift_x, Nat.add_zero] at h1 h2
  have h3 := abs_le.1 h2
  exact ⟨(le_abs.1 h1).imp id fun h ↦ by omega, h3.2, by omega⟩

/-- The steps read from an earlier base. -/
theorem back {F : Frame n} (A : FrameApi F) (s k : ℕ) (hs : s ≤ n) :
    (F.shift (n - s)).x (s + k) = F.x k := by
  rw [A.shift_x]
  apply A.D_mod
  · rw [show n - s + (s + k) = k + n by omega, Nat.add_mod_right]
  · rw [show n - s + (s + k) + 1 = k + 1 + n by omega, Nat.add_mod_right]

end NoLowFour
end BergeFulkersonPermutation
end GraphPuzzles
