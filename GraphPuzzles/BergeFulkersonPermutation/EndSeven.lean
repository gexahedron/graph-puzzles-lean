module

public import GraphPuzzles.BergeFulkersonPermutation.EndRuns

@[expose] public section

/-!
# The final contradiction: seven steps starting at a high

Telescoping of displacements (`tele`), the exclusion of contacts at distances one to five
(`no_contact`), and the trial on seven steps `h, -a, -b, k, -c, -d, l` (`seven`): it forces the
contact `0⁻ = 7`, with `h + k + l - a - b - c - d = n + 1`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace End

variable {n : ℕ}

/-- The unreduced sum of `d` consecutive steps from the step `i`. -/
def sum (F : Frame n) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | d + 1 => sum F i d + F.x (i + d)

/-- Telescoping: the displacement is the sum of the steps modulo `2n`. -/
theorem tele {F : Frame n} (A : FrameApi F) (i d : ℕ) :
    ∃ q : ℤ, F.D i (i + d) = sum F i d + 2 * n * q := by
  induction d with
  | zero => exact ⟨0, by simp [sum, (A.D_eq_zero i i).2 rfl]⟩
  | succ d ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, -, hr⟩ := A.D_chain i (i + d) (i + d + 1)
    refine ⟨q + r, ?_⟩
    have e : F.D (i + d) (i + d + 1) = F.x (i + d) := rfl
    rw [show i + (d + 1) = i + d + 1 by omega, hr, hq, e, sum]
    ring

/-- A displacement is its unreduced sum if this lies in `(-n, n)`. -/
theorem D_eq {F : Frame n} (A : FrameApi F) (i d : ℕ) (h1 : -(n : ℤ) < sum F i d)
    (h2 : sum F i d < n) : F.D i (i + d) = sum F i d := by
  obtain ⟨q, hq⟩ := tele A i d
  have b := A.D_lt i (i + d)
  have q0 : q = 0 := by
    rcases lt_trichotomy q 0 with c | c | c
    · nlinarith
    · exact c
    · nlinarith
  rw [hq, q0]; ring

/-- There is no contact between `i` and `j`. -/
def Free (F : Frame n) (i j : ℕ) : Prop := F.D i j ≠ 1 - n ∧ F.D i j ≠ n - 1

theorem free_of_sum {F : Frame n} (A : FrameApi F) (i d : ℕ) (h1 : 1 - (n : ℤ) < sum F i d)
    (h2 : sum F i d < n - 1) : Free F i (i + d) := by
  have := D_eq A i d (by omega) (by omega)
  constructor <;> omega

/-- No contacts at distances one to five. -/
theorem no_contact (hFr : FrameStatement) (hAdj : AdjStatement) (hTh : ThreeStatement)
    (h4 : FourContactStatement) (hFl : FlankStatement) (hN5 : NoFiveStatement)
    (hNL : NoLowStatement) {F : Frame n} (h : Hyp F) (hn : 5 < n) (i d : ℕ) (hd : 1 ≤ d)
    (hd5 : d ≤ 5) (hx : d = 4 → ¬ (0 < F.x i ∧ F.x (i + 3) > 0 ∧
        F.x i + F.x (i + 1) + F.x (i + 2) + F.x (i + 3) = n + 1) ∧
      ¬ (F.x i < 0 ∧ F.x (i + 3) < 0 ∧
        F.x i + F.x (i + 1) + F.x (i + 2) + F.x (i + 3) = -n - 1)) :
    Free F i (i + d) := by
  have A := api hFr (hyp_shift h i)
  have hG : Hyp (F.shift i) := h
  have hm := A.m_iff 0 d
  have hp := A.p_iff 0 d
  rw [Nat.mod_eq_of_lt (by omega : d < n), (api hFr h).shift_D, Nat.add_zero] at hm hp
  suffices hs : (F.shift i).m 0 ≠ d ∧ (F.shift i).p 0 ≠ d from
    ⟨fun e ↦ hs.1 (hm.2 e), fun e ↦ hs.2 (hp.2 e)⟩
  have fl := (hFl n (F.shift i) hG).2.2
  have b1 := (x_bounds hFr hAdj h i).2
  obtain rfl | rfl | rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  · rw [abs_le] at b1
    constructor
    · intro e
      have a : F.x i = _ := hm.1 e
      omega
    · intro e
      have a : F.x i = _ := hp.1 e
      omega
  · exact fl
  · constructor
    · intro e
      have a := (hTh n _ hG).2.2.2.2 e
      exact hNL n _ hG a
    · intro e
      have a := (hTh n _ (hyp_flip hG)).2.2.2.2 (by rw [A.flip_m]; exact e)
      exact hNL n _ (hyp_flip hG) a
  · have hx' := hx rfl
    constructor
    · intro e
      have a := h4 n _ hG e
      simp only [shift_x hFr h, Nat.add_zero] at a
      omega
    · intro e
      have a := h4 n _ (hyp_flip hG) (by rw [A.flip_m]; exact e)
      simp only [flip_x hFr hG, shift_x hFr h, Nat.add_zero] at a
      omega
  · have a := hN5 n _ hG
    exact ⟨a.1, a.2.1⟩

/-- Without a contact between `i` and `j`, neither label is a neighbour of the other. -/
theorem Free.ne {F : Frame n} (A : FrameApi F) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : Free F i j) : F.m i ≠ j ∧ F.p i ≠ j ∧ F.m j ≠ i ∧ F.p j ≠ i := by
  have a := A.m_iff i j
  have b := A.p_iff i j
  have c := A.p_m i j
  have d := A.p_m j i
  rw [Nat.mod_eq_of_lt hj] at a b c
  rw [Nat.mod_eq_of_lt hi] at c d
  rw [Nat.mod_eq_of_lt hj] at d
  have m1 : F.m i ≠ j := fun e ↦ h.1 (a.1 e)
  have p1 : F.p i ≠ j := fun e ↦ h.2 (b.1 e)
  exact ⟨m1, p1, fun e ↦ p1 (c.2 e), fun e ↦ m1 (d.1 e)⟩

theorem ne_self {F : Frame n} (A : FrameApi F) (hn : 3 ≤ n) {i : ℕ} (hi : i < n) :
    F.m i ≠ i ∧ F.p i ≠ i := by
  have a := A.m_iff i i
  have b := A.p_iff i i
  rw [Nat.mod_eq_of_lt hi, (A.D_eq_zero i i).2 rfl] at a b
  exact ⟨fun e ↦ by have := a.1 e; omega, fun e ↦ by have := b.1 e; omega⟩

/-- Seven steps `h, -a, -b, k, -c, -d, l` with highs `h, k, l`. -/
structure Seven (F : Frame n) : Prop where
  s0 : 0 < F.x 0
  s1 : F.x 1 < 0
  s2 : F.x 2 < 0
  s3 : 0 < F.x 3
  s4 : F.x 4 < 0
  s5 : F.x 5 < 0
  s6 : 0 < F.x 6
  h0 : -F.x 1 - F.x 2 < F.x 0
  h3 : -F.x 1 - F.x 2 - F.x 4 < F.x 3
  h3' : -F.x 2 - F.x 4 - F.x 5 < F.x 3
  h6 : -F.x 4 - F.x 5 < F.x 6

/-- The two inequalities `h + k < n + P`, `k + l < n + Q`. -/
theorem Seven.last (hFr : FrameStatement) (hAdj : AdjStatement) (hN5 : NoFiveStatement)
    {F : Frame n} (h : Hyp F) (s : Seven F) :
    F.x 0 + F.x 3 < n - F.x 1 - F.x 2 ∧ F.x 3 + F.x 6 < n - F.x 4 - F.x 5 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, h0, h3, h3', h6⟩ := s
  have A := api hFr h
  have b3 := (x_bounds hFr hAdj h 3).2
  rw [abs_le] at b3
  have r1 := (hN5 n F h).2.2.2.1
  have r2 := (hN5 n (F.shift 2) h).2.2.2.2.1
  have d1 := D_eq A 1 3 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have d2 := D_eq A 3 3 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  simp only [sum, Nat.reduceAdd, Nat.add_zero] at d1 d2
  simp only [shift_x hFr h, A.shift_D, Nat.reduceAdd] at r2
  rw [d1] at r1
  rw [d2] at r2
  have := r1 s0 (by omega) s4
  have := r2 s2 (by omega) s6
  omega

/-- The trial on seven steps starting at a high forces the contact `0⁻ = 7`. -/
theorem seven (hFr : FrameStatement) (hAdj : AdjStatement) (hRu : RulesStatement)
    (hTh : ThreeStatement) (h4 : FourContactStatement) (hFl : FlankStatement)
    (hN5 : NoFiveStatement) (hNL : NoLowStatement) {F : Frame n} (h : Hyp F) (hn : 7 < n)
    (s : Seven F) : F.D 0 7 = 1 - n ∧
      F.x 0 + F.x 1 + F.x 2 + F.x 3 + F.x 4 + F.x 5 + F.x 6 = n + 1 := by
  have L := s.last hFr hAdj hN5 h
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, h0, h3, h3', h6⟩ := s
  have A := api hFr h
  have near : ∀ i d, 1 ≤ d → d ≤ 5 → i + d ≤ 7 → Free F i (i + d) := by
    intro i d h1 h5 hi
    refine no_contact hFr hAdj hTh h4 hFl hN5 hNL h (by omega) i d h1 h5 fun e ↦ ?_
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals simp only [Nat.reduceAdd]; omega
  have f06 : Free F 0 6 := free_of_sum A 0 6 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have f17 : Free F 1 7 := free_of_sum A 1 6 (by simp only [sum, Nat.reduceAdd]; omega)
    (by simp only [sum, Nat.reduceAdd]; omega)
  have hF : ∀ i j, i < j → j ≤ 7 → j ≠ i + 7 → Free F i j := by
    intro i j hij hj h7
    by_cases h5 : j ≤ i + 5
    · have := near i (j - i) (by omega) (by omega) (by omega)
      rwa [show i + (j - i) = j by omega] at this
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 6) ∨ (i = 1 ∧ j = 7) := by omega
      · exact f06
      · exact f17
  have hE : ∀ i j, i ≤ 7 → j ≤ 7 → j ≠ i + 7 → i ≠ j + 7 → F.m i ≠ j ∧ F.p i ≠ j := by
    intro i j hi hj h1 h2
    rcases lt_trichotomy i j with c | rfl | c
    · have := (hF i j c hj h1).ne A (by omega) (by omega)
      exact ⟨this.1, this.2.1⟩
    · exact ne_self A h.2.1 (by omega)
    · have := (hF j i c hi h2).ne A (by omega) (by omega)
      exact ⟨this.2.2.1, this.2.2.2⟩
  -- the contact `0⁺ = 7` is excluded by the adjacent test
  have p07 : F.p 0 ≠ 7 := by
    intro e
    have a := (hAdj n F h).2.2.1 s0
    exact (hE 1 (F.m 1) (by omega) (by omega) (by omega) (by omega)).1 rfl
  -- the rule table is violated
  have hr : ¬ Rules n (F.x 0) (F.D 1 6) (F.x 6) := by
    intro r
    have b3 := (x_bounds hFr hAdj h 3).2
    rw [abs_le] at b3
    have d := D_eq A 1 5 (by simp only [sum, Nat.reduceAdd]; omega)
      (by simp only [sum, Nat.reduceAdd]; omega)
    simp only [sum, Nat.reduceAdd] at d
    have nz : F.D 1 6 ≠ 0 := by
      rw [Ne, A.D_eq_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have r1 := r.1 s0
    have r2 := r.2.2.2.2.2.2.2 s0
    rcases lt_or_gt_of_ne nz with c | c
    · have := r2 c s6
      have := le_max_left (F.x 0) (F.x 6)
      omega
    · have := r1 c s6
      rcases max_choice (F.x 0) (F.x 6) with e | e <;> rw [e] at this <;> omega
  have m07 : F.m 0 = 7 := by
    by_contra m07
    have far : ∀ i j, i ≤ 7 → j ≤ 7 → F.m i ≠ j ∧ F.p i ≠ j := by
      intro i j hi hj
      by_cases c1 : j = i + 7
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 7 := by omega
        exact ⟨m07, p07⟩
      by_cases c2 : i = j + 7
      · obtain ⟨rfl, rfl⟩ : j = 0 ∧ i = 7 := by omega
        have a := A.p_m 0 7
        have b := A.p_m 7 0
        rw [Nat.mod_eq_of_lt hn, Nat.zero_mod] at a b
        exact ⟨fun e ↦ p07 (a.2 e), fun e ↦ m07 (b.1 e)⟩
      · exact hE i j hi hj c1 c2
    have ext : ∀ i, i ≤ 7 → 7 < F.m i ∧ 7 < F.p i := by
      intro i hi
      constructor
      · by_contra c; exact (far i _ hi (by omega)).1 rfl
      · by_contra c; exact (far i _ hi (by omega)).2 rfl
    refine hr (hRu n F 7 h (by omega) hn ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩)
    · have a := ext 0 (by omega)
      unfold Frame.mA
      split_ifs <;> first | exact a.1 | exact a.2
    · have a := ext 7 (by omega)
      unfold Frame.mB
      split_ifs <;> first | exact a.1 | exact a.2
    · have a := ext 1 (by omega)
      simpa only [Frame.mX, s0, ↓reduceIte] using a.1
    · have a := ext 6 (by omega)
      simpa only [Frame.mY, Nat.reduceSub, s6, ↓reduceIte] using a.2
  have a := A.m_iff 0 7
  rw [Nat.mod_eq_of_lt hn] at a
  have e := a.1 m07
  refine ⟨e, ?_⟩
  obtain ⟨q, hq⟩ := tele A 0 7
  simp only [sum, zero_add] at hq
  rw [e] at hq
  have q1 : q = -1 := by
    rcases lt_trichotomy q (-1) with c | c | c
    · have : q ≤ -2 := by omega
      nlinarith
    · exact c
    · have : 0 ≤ q := by omega
      nlinarith
  rw [q1] at hq
  omega

end End
end BergeFulkersonPermutation
end GraphPuzzles
