module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The neighbours of a run of four: standing facts

`Std F`: the consequences of Sections 4–6 of the paper at every place of the first rim, for the
steps of the frame `F`. `rules_five` is the rule table for five steps whose signs exclude a
contact of the labels `0` and `5`. `run_four`: a large pair lies in the middle of a run of four.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Flank

variable {n : ℕ}

theorem p_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.p i = j ↔ F.D i j = n - 1 := by
  have := A.p_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

theorem m_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.m i = j ↔ F.D i j = 1 - n := by
  have := A.m_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

/-- The displacements inside the block in terms of the steps. -/
theorem chain {F : Frame n} (A : FrameApi F) (j k : ℕ) :
    F.D j (k + 1) = F.D j k + F.x k ∨ F.D j (k + 1) = F.D j k + F.x k + 2 * n ∨
      F.D j (k + 1) = F.D j k + F.x k - 2 * n := by
  obtain ⟨q, hq, e⟩ := A.D_chain j k (k + 1)
  change _ = _ + F.x k + _ at e
  rcases hq with rfl | rfl | rfl <;> omega

/-- The standing facts of a frame. -/
structure Std (F : Frame n) : Prop where
  hyp : Hyp F
  nine : 9 ≤ n
  api : FrameApi F
  step : ∀ s, (2 ≤ F.x s ∨ F.x s ≤ -2) ∧ F.x s ≤ (n : ℤ) - 3 ∧ 3 - (n : ℤ) ≤ F.x s ∧
    F.x s % 2 = 0
  ppp : ∀ s, 0 < F.x s → 0 < F.x (s + 1) → 0 < F.x (s + 2) →
    n < F.x s + F.x (s + 1) ∨ n < F.x (s + 1) + F.x (s + 2)
  ppm : ∀ s, 0 < F.x s → 0 < F.x (s + 1) → F.x (s + 2) < 0 → F.x s + F.x (s + 1) < n
  pmp : ∀ s, 0 < F.x s → F.x (s + 1) < 0 → 0 < F.x (s + 2) →
    F.x s + F.x (s + 2) < -F.x (s + 1) ∨ F.x s + F.x (s + 1) + F.x (s + 2) = n + 1

theorem std (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement)
    (hN : SmallStatement) (F : Frame n) (h : Hyp F) : Std F := by
  have A := hF n F h.1 h.2.1
  refine ⟨h, hN n F h, A, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := hA n (F.shift s) h
    rw [A.shift_x, Nat.add_zero] at h1 h2
    have h3 := abs_le.1 h2
    have e : F.x s % 2 = 0 := A.D_even s (s + 1)
    exact ⟨(le_abs.1 h1).imp id fun h ↦ by omega, h3.2, by omega, e⟩
  · have := (hT n (F.shift s) h).1
    simp only [A.shift_x, Nat.add_zero] at this
    exact fun a b c ↦ (this a b c).1
  · have := (hT n (F.shift s) h).2.1
    simpa only [A.shift_x, Nat.add_zero] using this
  · have := (hT n (F.shift s) h).2.2.1
    simp only [A.shift_x, Nat.add_zero] at this
    exact fun a b c ↦ (this a b c).imp id And.left

/-- The rule table for five steps whose signs exclude every form of a contact `05`. -/
theorem rules_five (h5 : FiveStatement) {F : Frame n} (S : Std F)
    (c1 : ¬ (0 < F.x 0 ∧ 0 < F.x 4 ∧ F.D 1 4 < 0)) (c2 : ¬ (F.x 0 < 0 ∧ F.x 4 < 0 ∧ 0 < F.D 1 4))
    (c3 : ¬ (F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0 ∧ (F.x 0 < 0 ↔ 0 < F.x 4)))
    (c4 : ¬ (0 < F.x 1 ∧ F.x 2 < 0 ∧ 0 < F.x 3 ∧ (F.x 0 < 0 ↔ 0 < F.x 4))) :
    Rules n (F.x 0) (F.D 1 4) (F.x 4) := by
  have A := S.api
  refine (h5 n F S.hyp).1 (fun e ↦ ?_) fun e ↦ ?_
  · have := (h5 n F.flip S.hyp).2 (by rw [A.flip_m]; exact e)
    simp only [A.flip_x, A.flip_D] at this
    omega
  · have := (h5 n F S.hyp).2 e
    omega

/-- A large pair lies in the middle of a run of four. -/
theorem run_four (hR : RunsStatement) (hV : RunFiveStatement) {F : Frame n} (S : Std F)
    (h0 : 0 < F.x 0) (h1 : 0 < F.x 1) (h : n < F.x 0 + F.x 1) :
    ∃ t, F.x t < 0 ∧ 0 < F.x (t + 1) ∧ F.x (t + 2) = F.x 0 ∧ F.x (t + 3) = F.x 1 ∧
      0 < F.x (t + 4) ∧ F.x (t + 5) < 0 := by
  have A := S.api
  have hn := S.nine
  have nz (s : ℕ) := (S.step s).1
  have run (s : ℕ) := hR n (F.shift s) S.hyp
  have fiv (s : ℕ) := hV n (F.shift s) S.hyp
  simp only [A.shift_x, Nat.add_zero] at run fiv
  have per (k : ℕ) : F.x (n - 3 + (k + 3)) = F.x k := by
    apply A.D_mod
    · rw [show n - 3 + (k + 3) = k + n by omega, Nat.add_mod_right]
    · rw [show n - 3 + (k + 3) + 1 = k + 1 + n by omega, Nat.add_mod_right]
  have p0 := per 0
  have p1 := per 1
  have p2 := per 2
  have p3 := per 3
  simp only [Nat.zero_add, Nat.reduceAdd] at p0 p1 p2 p3
  generalize n - 3 = t at *
  have x2 : 0 < F.x 2 := by
    by_contra d
    have := S.ppm 0 h0 h1 (by have := nz 2; simp only [Nat.zero_add]; omega)
    simp only [Nat.zero_add] at this
    omega
  have y2 : 0 < F.x (t + 2) := by
    by_contra d
    have := (run (t + 2)).2.1 (by have := nz (t + 2); omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at this
    omega
  have r0 := (run t).1
  have r1 := (run (t + 1)).1
  have f0 := fiv t
  have z0 := nz t
  have z1 := nz (t + 1)
  have z3 := nz 3
  have z7 := nz (t + 7)
  have e3 := fiv (t + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at r0 r1 f0 e3
  rw [p0, p1, p2] at r0
  rw [p0, p1, p2, p3] at r1 f0 e3
  have y1 : F.x (t + 1) < 0 := by
    by_contra y
    have x3 : F.x 3 < 0 := by
      by_contra x3
      exact r1 ⟨by omega, y2, h0, h1, x2, by omega⟩
    have y0 : F.x t < 0 := by
      by_contra y0
      exact r0 ⟨by omega, by omega, y2, h0, h1, x2⟩
    exact f0 ⟨y0, by omega, y2, h0, h1, x2, x3⟩
  have x3 : F.x 3 < 0 := by
    by_contra x3
    have r2 := (run (t + 2)).1
    simp only [Nat.add_assoc, Nat.reduceAdd] at r2
    rw [p0, p1, p2, p3] at r2
    refine e3 ⟨y1, y2, h0, h1, x2, by omega, ?_⟩
    by_contra x4
    exact r2 ⟨y2, h0, h1, x2, by omega, by omega⟩
  exact ⟨t + 1, y1, y2, p0, p1, by rw [show t + 1 + 4 = t + 5 by omega, p2]; exact x2,
    by rw [show t + 1 + 5 = t + 6 by omega, p3]; exact x3⟩

end Flank
end BergeFulkersonPermutation
end GraphPuzzles
