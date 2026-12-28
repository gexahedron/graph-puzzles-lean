module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Five consecutive positive steps: the standing facts

`Good F`: the consequences of Sections 4 and 5 of the paper for five positive steps at the base of
the frame `F`: the bounds on the steps and on the sums of three steps, and the list of possible
contacts among the six labels `0, …, 5` other than a contact of `0` and `5`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace FivePlus

variable {n : ℕ}

theorem p_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.p i = j ↔ F.D i j = n - 1 := by
  have := A.p_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

theorem m_eq {F : Frame n} (A : FrameApi F) {i j : ℕ} (hj : j < n) :
    F.m i = j ↔ F.D i j = 1 - n := by
  have := A.m_iff i j
  rwa [Nat.mod_eq_of_lt hj] at this

theorem lab_ne {F : Frame n} (A : FrameApi F) {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    F.lab a ≠ F.lab b := fun e ↦ by
  have := (A.lab_inj a b).1 e
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

/-- The standing facts for five positive steps. -/
structure Good (F : Frame n) : Prop where
  hyp : Hyp F
  nine : 9 ≤ n
  step : ∀ k, k < 5 → 2 ≤ F.x k ∧ F.x k ≤ (n : ℤ) - 3 ∧ F.x k % 2 = 0
  three : ∀ k, k + 3 ≤ 5 → (n < F.x k + F.x (k + 1) ∨ n < F.x (k + 1) + F.x (k + 2)) ∧
    n < F.x k + F.x (k + 1) + F.x (k + 2) ∧ F.x k + F.x (k + 1) + F.x (k + 2) < 2 * n
  cp : ∀ i j, i < j → j ≤ 5 → j ≠ i + 5 → F.D i j ≠ n - 1
  cm : ∀ i j, i < j → j ≤ 5 → j ≠ i + 5 → j ≠ i + 2 → F.D i j ≠ 1 - n
  two : ∀ i, i + 2 ≤ 5 → F.D i (i + 2) = 1 - n → F.x i + F.x (i + 1) = n + 1
  both : ∀ i, i + 3 ≤ 5 → ¬ (F.D i (i + 2) = 1 - n ∧ F.D (i + 1) (i + 3) = 1 - n)

/-- Contacts at distance two, three and four starting at the label `s`. -/
theorem contacts (hF : FrameStatement) (hT : ThreeStatement) (hC : FourContactStatement)
    (F : Frame n) (h : Hyp F) (hn : 9 ≤ n) (s : ℕ) :
    (F.D s (s + 2) = 1 - n → F.x s + F.x (s + 1) = n + 1) ∧
    (F.D s (s + 3) = 1 - n → F.x (s + 1) < 0) ∧
    (F.D s (s + 4) = 1 - n → F.x (s + 1) < 0) ∧
    (F.D s (s + 2) = n - 1 → F.x s < 0) ∧
    (F.D s (s + 3) = n - 1 → F.x s < 0) ∧
    (F.D s (s + 4) = n - 1 → F.x s < 0) := by
  have key (K : Frame n) (hK : Hyp K) :
      (K.D s (s + 2) = 1 - n → 0 < K.x s ∧ K.x s + K.x (s + 1) = n + 1) ∧
      (K.D s (s + 3) = 1 - n → 0 < K.x s ∧ K.x (s + 1) < 0) ∧
      (K.D s (s + 4) = 1 - n → 0 < K.x s ∧ K.x (s + 1) < 0) := by
    have A := hF n K hK.1 hK.2.1
    have B := hF n (K.shift s) hK.1 hK.2.1
    obtain ⟨-, -, -, t2, t3⟩ := hT n (K.shift s) hK
    have t4 := hC n (K.shift s) hK
    rw [m_eq B (by omega), A.shift_D] at t2 t3 t4
    simp only [A.shift_x, Nat.add_zero] at t2 t3 t4
    exact ⟨fun e ↦ ⟨(t2 e).1, (t2 e).2.2⟩, fun e ↦ ⟨(t3 e).1, (t3 e).2.1⟩,
      fun e ↦ ⟨(t4 e).1, (t4 e).2.1⟩⟩
  have A := hF n F h.1 h.2.1
  obtain ⟨a2, a3, a4⟩ := key F h
  obtain ⟨b2, b3, b4⟩ := key F.flip h
  simp only [A.flip_D, A.flip_x] at b2 b3 b4
  exact ⟨fun e ↦ (a2 e).2, fun e ↦ (a3 e).2, fun e ↦ (a4 e).2,
    fun e ↦ by have := b2 (by omega); omega, fun e ↦ by have := b3 (by omega); omega,
    fun e ↦ by have := b4 (by omega); omega⟩

/-- The standing facts hold for five positive steps. -/
theorem good (hF : FrameStatement) (hA : AdjStatement) (hT : ThreeStatement) (hS : SsStatement)
    (hN : SmallStatement) (hC : FourContactStatement) (F : Frame n) (h : Hyp F)
    (hx : ∀ k, k < 5 → 0 < F.x k) : Good F := by
  have hn := hN n F h
  have A := hF n F h.1 h.2.1
  have step : ∀ k, k < 5 → 2 ≤ F.x k ∧ F.x k ≤ (n : ℤ) - 3 ∧ F.x k % 2 = 0 := fun k hk ↦ by
    have h2 := (hA n (F.shift k) h).2.1
    rw [A.shift_x, Nat.add_zero] at h2
    have := (abs_le.1 h2).2
    have e : F.x k % 2 = 0 := A.D_even k (k + 1)
    have := hx k hk
    exact ⟨by omega, by omega, e⟩
  have c := contacts hF hT hC F h hn
  refine ⟨h, hn, step, fun k hk ↦ ?_, fun i j hij hj h5 e ↦ ?_, fun i j hij hj h5 h2 e ↦ ?_,
    fun i _ e ↦ (c i).1 e, fun i hi e ↦ ?_⟩
  · have := (hT n (F.shift k) h).1
    simp only [A.shift_x, Nat.add_zero] at this
    exact this (hx _ (by omega)) (hx _ (by omega)) (hx _ (by omega))
  · have p := hx i (by omega)
    have s := step i (by omega)
    obtain ⟨-, -, -, c2, c3, c4⟩ := c i
    have : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change F.x i = _ at e
      omega
    · have := c2 e; omega
    · have := c3 e; omega
    · have := c4 e; omega
  · have s := step i (by omega)
    obtain ⟨-, c3, c4, -⟩ := c i
    have : j = i + 1 ∨ j = i + 3 ∨ j = i + 4 := by omega
    rcases this with rfl | rfl | rfl
    · change F.x i = _ at e
      omega
    · have := c3 e; have := hx (i + 1) (by omega); omega
    · have := c4 e; have := hx (i + 1) (by omega); omega
  · have B := hF n (F.shift i) h.1 h.2.1
    have u := (c i).1 e.1
    have v : F.x (i + 1) + F.x (i + 2) = n + 1 := (c (i + 1)).1 e.2
    have s := hS n (F.shift i) h
    simp only [A.shift_x, Nat.add_zero] at s
    refine ((s (hx _ (by omega)) (hx _ (by omega)) (hx _ (by omega))).1 (by omega) (by omega)).1
      ⟨(m_eq B (by omega)).2 ?_, (m_eq B (by omega)).2 ?_⟩
    · rw [A.shift_D]; exact e.1
    · rw [A.shift_D]; exact e.2

/-- The label after `i` is exterior if it is not one of the six labels. -/
theorem p_ext {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) {i : ℕ}
    (h : ∀ j, j ≤ 5 → j ≠ i → F.D i j ≠ n - 1) : 5 < F.p i := by
  by_contra hc
  have e := (p_eq A (A.p_lt i)).1 rfl
  by_cases hi : F.p i = i
  · rw [hi, (A.D_eq_zero i i).2 rfl] at e
    omega
  · exact h _ (by omega) hi e

/-- The label before `i` is exterior if it is not one of the six labels. -/
theorem m_ext {F : Frame n} (A : FrameApi F) (hn : 9 ≤ n) {i : ℕ}
    (h : ∀ j, j ≤ 5 → j ≠ i → F.D i j ≠ 1 - n) : 5 < F.m i := by
  by_contra hc
  have e := (m_eq A (A.m_lt i)).1 rfl
  by_cases hi : F.m i = i
  · rw [hi, (A.D_eq_zero i i).2 rfl] at e
    omega
  · exact h _ (by omega) hi e

/-- The label after `i` in terms of the possible contacts. -/
theorem Good.p_ext {F : Frame n} (A : FrameApi F) (G : Good F) {i : ℕ} (hi : i ≤ 5)
    (h2 : 2 ≤ i → F.D (i - 2) i ≠ 1 - n) (h5 : i = 0 → F.D 0 5 ≠ n - 1)
    (h5' : i = 5 → F.D 0 5 ≠ 1 - n) : 5 < F.p i := by
  refine FivePlus.p_ext A G.nine fun j hj hji e ↦ ?_
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · rw [A.D_anti j i] at e
    by_cases a : i = j + 2
    · exact h2 (by omega) (by rw [show i - 2 = j by omega]; omega)
    · by_cases b : i = j + 5
      · obtain rfl : j = 0 := by omega
        obtain rfl : i = 5 := by omega
        exact h5' rfl (by omega)
      · exact G.cm j i hlt hi b a (by omega)
  · by_cases b : j = i + 5
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 5 := by omega
      exact h5 rfl e
    · exact G.cp i j hlt hj b e

/-- The label before `i` in terms of the possible contacts. -/
theorem Good.m_ext {F : Frame n} (A : FrameApi F) (G : Good F) {i : ℕ} (hi : i ≤ 5)
    (h2 : i + 2 ≤ 5 → F.D i (i + 2) ≠ 1 - n) (h5 : i = 0 → F.D 0 5 ≠ 1 - n)
    (h5' : i = 5 → F.D 0 5 ≠ n - 1) : 5 < F.m i := by
  refine FivePlus.m_ext A G.nine fun j hj hji e ↦ ?_
  rcases lt_or_gt_of_ne hji with hlt | hlt
  · rw [A.D_anti j i] at e
    by_cases b : i = j + 5
    · obtain rfl : j = 0 := by omega
      obtain rfl : i = 5 := by omega
      exact h5' rfl (by omega)
    · exact G.cp j i hlt hi b (by omega)
  · by_cases b : j = i + 5
    · obtain rfl : i = 0 := by omega
      obtain rfl : j = 5 := by omega
      exact h5 rfl e
    · by_cases a : j = i + 2
      · subst a
        exact h2 hj e
      · exact G.cm i j hlt hj b a e

/-- The displacements from the label `0`. -/
theorem Good.disp {F : Frame n} (A : FrameApi F) (G : Good F) :
    (F.D 0 2 = F.x 0 + F.x 1 ∨ F.D 0 2 = F.x 0 + F.x 1 - 2 * n) ∧
    ∃ q : ℤ, (q = -1 ∨ q = -2 ∨ q = 0) ∧
      F.D 0 5 = F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 + 2 * (n * q) := by
  have s0 := G.step 0 (by omega)
  have s1 := G.step 1 (by omega)
  have s2 := G.step 2 (by omega)
  have s3 := G.step 3 (by omega)
  have s4 := G.step 4 (by omega)
  have t0 := (G.three 0 (by omega)).2
  simp only [Nat.zero_add] at t0
  obtain ⟨q, hq, c02⟩ := A.D_chain 0 1 2
  obtain ⟨r, hr, c03⟩ := A.D_chain 0 2 3
  obtain ⟨t, ht, c35⟩ := A.D_chain 3 4 5
  obtain ⟨w, hw, c05⟩ := A.D_chain 0 3 5
  change F.D 0 2 = F.x 0 + F.x 1 + _ at c02
  change F.D 0 3 = F.D 0 2 + F.x 2 + _ at c03
  change F.D 3 5 = F.x 3 + F.x 4 + _ at c35
  have l02 := A.D_lt 0 2
  have l03 := A.D_lt 0 3
  have l35 := A.D_lt 3 5
  have l05 := A.D_lt 0 5
  have e02 : F.D 0 2 = F.x 0 + F.x 1 ∨ F.D 0 2 = F.x 0 + F.x 1 - 2 * n := by
    rcases hq with rfl | rfl | rfl <;> omega
  have e35 : F.D 3 5 = F.x 3 + F.x 4 ∨ F.D 3 5 = F.x 3 + F.x 4 - 2 * n := by
    rcases ht with rfl | rfl | rfl <;> omega
  have e03 : F.D 0 3 = F.x 0 + F.x 1 + F.x 2 - 2 * n := by
    clear c02 c35 c05
    rcases hr with rfl | rfl | rfl <;> omega
  refine ⟨e02, ?_⟩
  clear c02 c35 c03
  rcases hw with rfl | rfl | rfl <;> rcases e35 with e | e
  · exact ⟨-1, by omega, by omega⟩
  · exact ⟨-2, by omega, by omega⟩
  · exact ⟨0, by omega, by omega⟩
  · exact ⟨-1, by omega, by omega⟩
  · exact ⟨-2, by omega, by omega⟩
  · exfalso; omega

end FivePlus
end BergeFulkersonPermutation
end GraphPuzzles
