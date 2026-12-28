module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The final contradiction: doublets alternate with highs

The first part of the final proof of *Graph Puzzles I.2*. Under the standing hypothesis there is a
frame whose steps begin with two negative steps, one positive step and a negative step
(`exists_pat`), and this pattern repeats with period three (`Pat.next`): doublets alternate with
isolated highs all around the rim.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace End

variable {n : ℕ}

theorem hyp_shift {F : Frame n} (h : Hyp F) (s : ℕ) : Hyp (F.shift s) := h

theorem hyp_flip {F : Frame n} (h : Hyp F) : Hyp F.flip := h

theorem hyp_rev {F : Frame n} (h : Hyp F) (ℓ : ℕ) : Hyp (F.rev ℓ) := h

theorem api (hFr : FrameStatement) {F : Frame n} (h : Hyp F) : FrameApi F := hFr n F h.1 h.2.1

theorem shift_x (hFr : FrameStatement) {F : Frame n} (h : Hyp F) (s k : ℕ) :
    (F.shift s).x k = F.x (s + k) := (api hFr h).shift_x s k

theorem flip_x (hFr : FrameStatement) {F : Frame n} (h : Hyp F) (k : ℕ) :
    F.flip.x k = -F.x k := (api hFr h).flip_x k

/-- The steps have period `n`. -/
theorem x_add_n (hFr : FrameStatement) {F : Frame n} (h : Hyp F) (k : ℕ) :
    F.x (k + n) = F.x k := by
  refine (api hFr h).D_mod _ _ _ _ (Nat.add_mod_right k n) ?_
  rw [show k + n + 1 = k + 1 + n by omega]
  exact Nat.add_mod_right (k + 1) n

theorem x_bounds (hFr : FrameStatement) (hAdj : AdjStatement) {F : Frame n} (h : Hyp F) (k : ℕ) :
    2 ≤ |F.x k| ∧ |F.x k| ≤ (n : ℤ) - 3 := by
  have := hAdj n (F.shift k) (hyp_shift h k)
  rw [shift_x hFr h] at this
  exact ⟨this.1, this.2.1⟩

theorem x_neg_or_pos (hFr : FrameStatement) (hAdj : AdjStatement) {F : Frame n} (h : Hyp F)
    (k : ℕ) : F.x k < 0 ∨ 0 < F.x k := by
  have := (x_bounds hFr hAdj h k).1
  rcases lt_trichotomy (F.x k) 0 with h0 | h0 | h0
  · exact Or.inl h0
  · rw [h0] at this; norm_num at this
  · exact Or.inr h0

/-- No three consecutive steps have the same sign. -/
theorem no_three (hFr : FrameStatement) (hNF : NoFourStatement) {F : Frame n} (h : Hyp F) (k : ℕ) :
    ¬ (0 < F.x k ∧ 0 < F.x (k + 1) ∧ 0 < F.x (k + 2)) ∧
      ¬ (F.x k < 0 ∧ F.x (k + 1) < 0 ∧ F.x (k + 2) < 0) := by
  have h1 := hNF n (F.shift k) (hyp_shift h k)
  have h2 := hNF n (F.shift k).flip (hyp_flip (hyp_shift h k))
  simp only [flip_x hFr (hyp_shift h k), shift_x hFr h, Nat.add_zero] at h1 h2
  exact ⟨h1, fun hh ↦ h2 (by omega)⟩

/-- Some two consecutive steps have the same sign: the rim is odd. -/
theorem exists_doublet (hFr : FrameStatement) {F : Frame n} (h : Hyp F) :
    ∃ k, (0 < F.x k ↔ 0 < F.x (k + 1)) := by
  by_contra hc
  simp only [not_exists] at hc
  have key : ∀ j, (0 < F.x (2 * j) ↔ 0 < F.x 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hc (2 * j)
      have h2 := hc (2 * j + 1)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      tauto
  have hn := h.1
  have h1 := hc (2 * (n / 2))
  rw [show 2 * (n / 2) + 1 = 0 + n by omega, x_add_n hFr h] at h1
  exact h1 (key _)

theorem logic_step {P Q R S : Prop} (h1 : P ↔ Q) (h2 : R ↔ ¬ P)
    (h3 : ¬ ((P ↔ Q) ∧ (R ↔ ¬ P) ∧ (S ↔ P))) : R ↔ S := by
  by_cases P <;> by_cases S <;> simp_all

theorem logic_not {P Q : Prop} : (¬ (P ↔ Q)) ↔ (P ↔ ¬ Q) := by
  by_cases P <;> by_cases Q <;> simp_all

theorem logic_end {P Q : Prop} (h1 : ¬ Q) (h2 : P ↔ (P ↔ Q)) : False := by
  by_cases P <;> simp_all

/-- Some doublet is followed by a singleton: the rim is odd. -/
theorem exists_doublet_singleton (hFr : FrameStatement) (hAdj : AdjStatement)
    (hNF : NoFourStatement) {F : Frame n} (h : Hyp F) :
    ∃ k, (0 < F.x k ↔ 0 < F.x (k + 1)) ∧ (0 < F.x (k + 2) ↔ ¬ 0 < F.x k) ∧
      (0 < F.x (k + 3) ↔ 0 < F.x k) := by
  obtain ⟨k, hk⟩ := exists_doublet hFr h
  by_contra hc
  simp only [not_exists] at hc
  have step : ∀ j, (0 < F.x j ↔ 0 < F.x (j + 1)) →
      (0 < F.x (j + 2) ↔ ¬ 0 < F.x j) ∧ (0 < F.x (j + 2) ↔ 0 < F.x (j + 2 + 1)) := by
    intro j hj
    have h1 := no_three hFr hNF h j
    have e0 := x_neg_or_pos hFr hAdj h j
    have e1 := x_neg_or_pos hFr hAdj h (j + 1)
    have e2 := x_neg_or_pos hFr hAdj h (j + 2)
    have h2 : 0 < F.x (j + 2) ↔ ¬ 0 < F.x j := by
      constructor
      · intro a b; exact h1.1 ⟨b, hj.1 b, a⟩
      · intro a
        have b : ¬ 0 < F.x (j + 1) := fun hh ↦ a (hj.2 hh)
        rcases e2 with e2 | e2
        · exact absurd ⟨e0.resolve_right a, e1.resolve_right b, e2⟩ h1.2
        · exact e2
    refine ⟨h2, ?_⟩
    have h3 := hc j
    rw [show j + 2 + 1 = j + 3 by omega]
    exact logic_step hj h2 h3
  have key : ∀ i, (0 < F.x (k + 2 * i) ↔ 0 < F.x (k + 2 * i + 1)) ∧
      (0 < F.x (k + 2 * i) ↔ (0 < F.x k ↔ i % 2 = 0)) := by
    intro i
    induction i with
    | zero => simpa using hk
    | succ i ih =>
      have h1 := step _ ih.1
      rw [show k + 2 * (i + 1) = k + 2 * i + 2 by omega]
      refine ⟨h1.2, ?_⟩
      have h2 : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      rw [h1.1, ih.2, h2]
      exact logic_not
  have h1 := (key n).2
  rw [show k + 2 * n = k + n + n by omega, x_add_n hFr h, x_add_n hFr h] at h1
  have h2 : ¬ n % 2 = 0 := by have := h.1; omega
  exact logic_end h2 h1

/-- The pattern of steps `-, -, +, -`: a doublet followed by a singleton. -/
def Pat (F : Frame n) : Prop := F.x 0 < 0 ∧ F.x 1 < 0 ∧ 0 < F.x 2 ∧ F.x 3 < 0

theorem exists_pat (hFr : FrameStatement) (hAdj : AdjStatement)
    (hNF : NoFourStatement) {F : Frame n} (h : Hyp F) : ∃ G : Frame n, Hyp G ∧ Pat G := by
  obtain ⟨k, h1, h2, h3⟩ := exists_doublet_singleton hFr hAdj hNF h
  have e0 := x_neg_or_pos hFr hAdj h k
  have e1 := x_neg_or_pos hFr hAdj h (k + 1)
  have e2 := x_neg_or_pos hFr hAdj h (k + 2)
  have e3 := x_neg_or_pos hFr hAdj h (k + 3)
  by_cases hs : 0 < F.x k
  · refine ⟨(F.shift k).flip, h, ?_⟩
    simp only [Pat, flip_x hFr (hyp_shift h k), shift_x hFr h, Nat.add_zero]
    have a1 := h1.1 hs
    have a2 : ¬ 0 < F.x (k + 2) := fun hh ↦ h2.1 hh hs
    have a3 := h3.2 hs
    omega
  · refine ⟨F.shift k, h, ?_⟩
    simp only [Pat, shift_x hFr h, Nat.add_zero]
    have a1 : ¬ 0 < F.x (k + 1) := fun hh ↦ hs (h1.2 hh)
    have a2 := h2.2 hs
    have a3 : ¬ 0 < F.x (k + 3) := fun hh ↦ hs (h3.1 hh)
    omega

/-- A singleton is high. -/
theorem high (hFr : FrameStatement) (hTh : ThreeStatement) (hNL : NoLowStatement) {F : Frame n}
    (h : Hyp F) (k : ℕ) (h0 : 0 < F.x k) (h1 : F.x (k + 1) < 0) (h2 : 0 < F.x (k + 2)) :
    F.x k + F.x (k + 2) < -F.x (k + 1) := by
  have a := (hTh n (F.shift k) h).2.2.1
  have b := hNL n (F.shift k) h
  simp only [shift_x hFr h, Nat.add_zero] at a b
  rcases a h0 h1 h2 with c | c
  · exact c
  · exact absurd ⟨h0, h1, h2, c.1⟩ b

/-- The singleton after a doublet is isolated: a doublet follows. -/
theorem Pat.four (hFr : FrameStatement) (hAdj : AdjStatement) (hTh : ThreeStatement)
    (hNL : NoLowStatement) {F : Frame n} (h : Hyp F) (hp : Pat F) : F.x 4 < 0 := by
  obtain ⟨_, p1, p2, p3⟩ := hp
  rcases x_neg_or_pos hFr hAdj h 4 with h4 | h4
  · exact h4
  · have a := high hFr hTh hNL h 2 p2 p3 h4
    have b := high hFr hTh hNL (hyp_flip h) 1
    simp only [flip_x hFr h, Nat.reduceAdd] at a b
    have := b (by omega) (by omega) (by omega)
    omega

/-- The two inequalities at a high between two doublets. -/
theorem Pat.peak (hFr : FrameStatement) (hAdj : AdjStatement) (hTh : ThreeStatement)
    (hNL : NoLowStatement) (hPk : PeakStatement) {F : Frame n} (h : Hyp F) (hp : Pat F) :
    -F.x 0 - F.x 1 - F.x 3 < F.x 2 ∧ -F.x 1 - F.x 3 - F.x 4 < F.x 2 := by
  have h4 := hp.four hFr hAdj hTh hNL h
  obtain ⟨p0, p1, p2, p3⟩ := hp
  have a := hPk n F.flip h
  simp only [flip_x hFr h] at a
  have := a (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- The pattern repeats: a doublet next to a high does not border another doublet. -/
theorem Pat.next (hFr : FrameStatement) (hAdj : AdjStatement) (hTh : ThreeStatement)
    (hNF : NoFourStatement) (hDb : DoubletsStatement) (hSm : SmallerDoubletStatement)
    (hPk : PeakStatement) (hNL : NoLowStatement) {F : Frame n} (h : Hyp F) (hp : Pat F) :
    Pat (F.shift 3) := by
  have h4 := hp.four hFr hAdj hTh hNL h
  have pk := hp.peak hFr hAdj hTh hNL hPk h
  obtain ⟨p0, p1, p2, p3⟩ := hp
  have t3 := no_three hFr hNF h 3
  have t5 := no_three hFr hNF h 5
  have e5 := x_neg_or_pos hFr hAdj h 5
  have e6 := x_neg_or_pos hFr hAdj h 6
  have e7 := x_neg_or_pos hFr hAdj h 7
  simp only [Nat.reduceAdd] at t3 t5
  have h5 : 0 < F.x 5 := by omega
  simp only [Pat, shift_x hFr h, Nat.reduceAdd]
  refine ⟨p3, h4, h5, e6.resolve_right fun h6 ↦ ?_⟩
  have h7 : F.x 7 < 0 := by omega
  have a := hDb n (F.shift 2).flip h
  simp only [flip_x hFr (hyp_shift h 2), shift_x hFr h, Nat.reduceAdd] at a
  have a' := a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have b := hSm n ((F.shift 1).rev 7) h
  have r : ∀ k, k < 7 → ((F.shift 1).rev 7).x k = F.x (1 + (7 - 1 - k)) := fun k hk ↦ by
    rw [(api hFr (hyp_shift h 1)).rev_x 7 k hk, shift_x hFr h]
  rw [r 0 (by omega), r 1 (by omega), r 2 (by omega), r 3 (by omega), r 4 (by omega),
    r 5 (by omega), r 6 (by omega)] at b
  simp only [Nat.reduceAdd, Nat.reduceSub] at b
  rcases lt_or_ge (F.x 5 + F.x 6) (-F.x 3 - F.x 4) with c | c
  · have := (a'.2 (by omega)).1
    omega
  · have := b h7 h6 h5 h4 p3 p2 (by omega)
    omega

end End
end BergeFulkersonPermutation
end GraphPuzzles
