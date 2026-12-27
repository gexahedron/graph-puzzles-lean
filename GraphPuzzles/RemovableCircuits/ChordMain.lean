module

public import GraphPuzzles.RemovableCircuits.ChordTree

@[expose] public section

/-!
# The case of a Hamilton circuit of light edges: the contract theorem

* `Chord.chordStatement`: if the cubic graph of a chord diagram has no success avoiding the root,
  the intersection graph of the chords is a tree and the graph is reducible by contractions of
  triangles.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Chord

open MarkedPair

theorem rotate_val (n : ℕ) (y : Fin n) :
    (finRotate n y).1 = if y.1 + 1 = n then 0 else y.1 + 1 := by
  cases n with
  | zero => exact y.elim0
  | succ n =>
    rw [coe_finRotate]
    have : y = Fin.last n ↔ y.1 + 1 = n + 1 := by rw [Fin.ext_iff, Fin.val_last]; omega
    simp only [this]

theorem rotate_symm_val (n : ℕ) (y : Fin n) :
    ((finRotate n).symm y).1 = if y.1 = 0 then n - 1 else y.1 - 1 := by
  have h := rotate_val n ((finRotate n).symm y)
  rw [Equiv.apply_symm_apply] at h
  have := ((finRotate n).symm y).2
  split at h <;> split <;> omega

variable {k : ℕ}

theorem even_val (y : Fin (2 * k)) :
    (Chords.stepEven y).1 = if y.1 % 2 = 0 then y.1 + 1 else y.1 - 1 := by
  have := y.2
  unfold Chords.stepEven
  split
  · rw [rotate_val, ite_eq_right (by omega)]
  · rw [rotate_symm_val, ite_eq_right (by omega)]

theorem odd_val (y : Fin (2 * k)) :
    (Chords.stepOdd y).1 = if y.1 % 2 = 0 then (if y.1 = 0 then 2 * k - 1 else y.1 - 1)
      else (if y.1 + 1 = 2 * k then 0 else y.1 + 1) := by
  unfold Chords.stepOdd
  split
  · rw [rotate_symm_val]
  · rw [rotate_val]

theorem even_invol (y : Fin (2 * k)) : Chords.stepEven (Chords.stepEven y) = y := by
  apply Fin.ext
  rw [even_val, even_val]
  split <;> split <;> omega

theorem odd_invol (y : Fin (2 * k)) : Chords.stepOdd (Chords.stepOdd y) = y := by
  have := y.2
  have h1 := odd_val y
  have h2 := odd_val (Chords.stepOdd y)
  apply Fin.ext
  split at h1 <;> split at h1 <;> split at h2 <;> (try split at h2) <;> omega

theorem even_ne (y : Fin (2 * k)) : Chords.stepEven y ≠ y := by
  intro h
  have := congrArg Fin.val h
  rw [even_val] at this
  split at this <;> omega

theorem odd_ne (y : Fin (2 * k)) : Chords.stepOdd y ≠ y := by
  intro h
  have := congrArg Fin.val h
  have := y.2
  rw [odd_val] at *
  split at * <;> split at * <;> omega

variable (c : Chords k) (root : Fin k)

theorem p_pos (x : Fin k × Bool) : c ((c.toMarkedPair root).p x) = Chords.stepEven (c x) :=
  c.apply_symm_apply _

theorem q_pos (x : Fin k × Bool) : c ((c.toMarkedPair root).q x) = Chords.stepOdd (c x) :=
  c.apply_symm_apply _

theorem chord_light : Light (c.toMarkedPair root) where
  p_invol x := c.injective (by rw [p_pos, p_pos, even_invol])
  q_invol x := c.injective (by rw [q_pos, q_pos, odd_invol])
  p_ne x h := even_ne (c x) (by rw [← p_pos c root, h])
  q_ne x h := odd_ne (c x) (by rw [← q_pos c root, h])
  conn d h1 h2 := by
    have key : ∀ (n : ℕ) (hn : n < 2 * k),
        d (c.symm ⟨n, hn⟩) = d (c.symm ⟨0, by omega⟩) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [← ih (by omega)]
        by_cases he : n % 2 = 0
        · rw [← h1 (c.symm ⟨n, by omega⟩)]
          congr 1
          apply c.injective
          rw [p_pos, c.apply_symm_apply, c.apply_symm_apply]
          apply Fin.ext
          rw [even_val]
          simp [he]
        · rw [← h2 (c.symm ⟨n, by omega⟩)]
          congr 1
          apply c.injective
          rw [q_pos, c.apply_symm_apply, c.apply_symm_apply]
          apply Fin.ext
          rw [odd_val]
          simp only [he, ite_false]
          rw [ite_eq_right (by omega)]
    intro x y
    have hx := key (c x).1 (c x).2
    have hy := key (c y).1 (c y).2
    simp only [Fin.eta, Equiv.symm_apply_apply] at hx hy
    rw [hx, hy]

/-- The colour of the link of `P` at the position `y`, when the light circuit is cut at the
positions `l < h`. -/
def cutP (l h y : ℕ) : Bool :=
  if y % 2 = 0 then decide (l ≤ y ∧ y < h) else decide (l < y ∧ y ≤ h)

/-- The same for the link of `Q`. -/
def cutQ (l h y : ℕ) : Bool :=
  if y % 2 = 0 then decide (l < y ∧ y ≤ h) else decide (l ≤ y ∧ y < h)

theorem cutP_even (l h : ℕ) (y : Fin (2 * k)) :
    cutP l h (Chords.stepEven y).1 = cutP l h y.1 := by
  rw [even_val]
  unfold cutP
  by_cases he : y.1 % 2 = 0
  · rw [ite_eq_left he, ite_eq_left he, ite_eq_right (by omega), decide_eq_decide]; omega
  · rw [ite_eq_right he, ite_eq_right he, ite_eq_left (by omega), decide_eq_decide]; omega

theorem cutQ_odd {l h : ℕ} (hh : h < 2 * k) (y : Fin (2 * k)) :
    cutQ l h (Chords.stepOdd y).1 = cutQ l h y.1 := by
  have := y.2
  rw [odd_val]
  unfold cutQ
  by_cases he : y.1 % 2 = 0
  · rw [ite_eq_left he, ite_eq_left he]
    by_cases h0 : y.1 = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega), decide_eq_decide]; omega
    · rw [ite_eq_right h0, ite_eq_right (by omega), decide_eq_decide]; omega
  · rw [ite_eq_right he, ite_eq_right he]
    by_cases h0 : y.1 + 1 = 2 * k
    · rw [ite_eq_left h0, ite_eq_left (by omega), decide_eq_decide]; omega
    · rw [ite_eq_right h0, ite_eq_left (by omega), decide_eq_decide]; omega

theorem cut_xor {l h : ℕ} (hlh : l < h) (y : ℕ) :
    xor (cutP l h y) (decide (y = l ∨ y = h)) = cutQ l h y := by
  unfold cutP cutQ
  by_cases h1 : y = l
  · subst h1
    split <;> simp [hlh, hlh.le]
  · by_cases h2 : y = h
    · subst h2
      split <;> simp [hlh, hlh.le]
    · rw [decide_eq_false (p := y = l ∨ y = h) (by tauto), Bool.xor_false]
      split <;> rw [decide_eq_decide] <;> omega

/-- The first position of a chord. -/
def lo (s : Fin k) : ℕ := min (c (s, false)).1 (c (s, true)).1

/-- The last position of a chord. -/
def hi (s : Fin k) : ℕ := max (c (s, false)).1 (c (s, true)).1

theorem pos_ne (x y : Fin k × Bool) (h : x ≠ y) : (c x).1 ≠ (c y).1 :=
  fun k ↦ h (c.injective (Fin.ext k))

theorem lo_lt_hi (s : Fin k) : lo c s < hi c s := by
  have := pos_ne c (s, false) (s, true) (by simp)
  unfold lo hi
  omega

theorem mem_site (s : Fin k) (x : Fin k × Bool) :
    ((c x).1 = lo c s ∨ (c x).1 = hi c s) ↔ x.1 = s := by
  constructor
  · intro h
    by_contra hx
    have h1 := pos_ne c x (s, false) fun e ↦ hx (by rw [e])
    have h2 := pos_ne c x (s, true) fun e ↦ hx (by rw [e])
    unfold lo hi at h
    omega
  · obtain ⟨t, b⟩ := x
    rintro rfl
    unfold lo hi
    cases b
    · dsimp only; omega
    · dsimp only; omega

theorem chord_sep (s : Fin k) :
    Sep (c.toMarkedPair root) s fun x ↦ cutP (lo c s) (hi c s) (c x).1 where
  p x := by rw [p_pos, cutP_even]
  q x := by
    have h0 : ∀ x : Fin k × Bool, xor (cutP (lo c s) (hi c s) (c x).1) (decide (x.1 = s)) =
        cutQ (lo c s) (hi c s) (c x).1 := fun x ↦ by
      rw [← cut_xor (lo_lt_hi c s), decide_eq_decide.mpr (mem_site c s x)]
    rw [h0, h0, q_pos, cutQ_odd]
    have h1 := (c (s, false)).2
    have h2 := (c (s, true)).2
    unfold hi; omega

theorem chord_good : Good (c.toMarkedPair root) :=
  ⟨chord_light c root, fun s ↦ ⟨_, chord_sep c root s⟩⟩

/-- The crossing of chords read from positions is the crossing read from the light circuit. -/
theorem cross_iff (s t : Fin k) : c.Cross s t ↔ Crs (c.toMarkedPair root) s t := by
  have hc : c.Cross s t ↔ ((lo c s < (c (t, false)).1 ∧ (c (t, false)).1 < hi c s) ↔
      ¬ (lo c s < (c (t, true)).1 ∧ (c (t, true)).1 < hi c s)) := by
    unfold Chords.Cross lo hi
    simp only [Fin.lt_def, Fin.val_min, Fin.val_max]
  rw [crs_iff (chord_light c root) (chord_sep c root s), hc]
  by_cases hst : s = t
  · subst hst
    have h1 := (mem_site c s (s, false)).mpr rfl
    have h2 := (mem_site c s (s, true)).mpr rfl
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    have := lo_lt_hi c s
    omega
  · have key : ∀ b, cutP (lo c s) (hi c s) (c (t, b)).1 =
        decide (lo c s < (c (t, b)).1 ∧ (c (t, b)).1 < hi c s) := fun b ↦ by
      have h1 := mt (mem_site c s (t, b)).mp (Ne.symm hst)
      unfold cutP
      split <;> rw [decide_eq_decide] <;> omega
    rw [key, key]
    simp only [ne_eq, hst, not_false_eq_true, true_and, decide_eq_decide]
    tauto

theorem cross_symm (s t : Fin k) (h : c.Cross s t) : c.Cross t s := by
  have hst : s ≠ t := ((cross_iff c s s t).mp h).1
  have h1 := pos_ne c (s, false) (t, false) (by simp [hst])
  have h2 := pos_ne c (s, false) (t, true) (by simp [hst])
  have h3 := pos_ne c (s, true) (t, false) (by simp [hst])
  have h4 := pos_ne c (s, true) (t, true) (by simp [hst])
  have h5 := pos_ne c (s, false) (s, true) (by simp)
  have h6 := pos_ne c (t, false) (t, true) (by simp)
  unfold Chords.Cross at h ⊢
  simp only [Fin.lt_def, Fin.val_min, Fin.val_max] at h ⊢
  omega

theorem isTree_of (h : TreeLike (Crs (c.toMarkedPair root))) : c.IsTree := by
  classical
  refine ⟨fun col hc ↦ h.1 col fun i j hij ↦ hc i j ((cross_iff c root i j).mpr hij), ?_⟩
  let A := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2 ∧ c.Cross p.1 p.2
  let B := Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1 ∧ c.Cross p.1 p.2
  have hB : B = A.image Prod.swap := by
    ext ⟨s, t⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨t, s, ⟨h1, cross_symm c _ _ h2⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨h1, cross_symm c _ _ h2⟩
  have cB : B.card = A.card := by
    rw [hB, Finset.card_image_of_injective _ Prod.swap_injective]
  have hAB : (Finset.univ.filter fun p : Fin k × Fin k ↦
      Crs (c.toMarkedPair root) p.1 p.2) = A ∪ B := by
    ext ⟨s, t⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      cross_iff c root]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.1 with k | k
      · exact Or.inl ⟨k, h⟩
      · exact Or.inr ⟨k, h⟩
    · rintro (h | h) <;> exact h.2
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [A, B, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2.1 h2.2.1
  have e := h.2
  rw [Fintype.card_fin] at e
  have e' : (A ∪ B).card + 2 = 2 * k := by
    rw [← hAB, ← e]
  rw [Finset.card_union_of_disjoint hd, cB] at e'
  have eA : (Finset.univ.filter fun p : Fin k × Fin k ↦
      p.1 < p.2 ∧ c.Cross p.1 p.2).card = A.card := by
    simp only [A]
  rw [eA]
  omega

/-- **The case of a Hamilton circuit of light edges.** -/
theorem chordStatement (hRooted : RootedStatement) : ChordStatement := by
  intro k c root h
  have hV := valid_of_no_success (chord_light c root) h
  obtain ⟨h1, h2⟩ := tree_of_reducible (hRooted (Fin k) (c.toMarkedPair root) hV h)
    (chord_good c root)
  exact ⟨isTree_of c root h1, h2⟩

end Chord
end RemovableCircuits
end GraphPuzzles
