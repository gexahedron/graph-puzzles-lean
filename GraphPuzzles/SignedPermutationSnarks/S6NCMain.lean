module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Even primitive strips with one label of ratio `1`: one row of type N and one of type C

The last part of the proof of Lemma 6.8 of *Graph Puzzles V.8*. The tests that omit one label are
used in the form of `S6OmitStatement`; the direction of the second row is chosen by
`SymmetryStatement`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6NC

variable {ι : Type} [DecidableEq ι]

/-! ## The context -/

/-- The hypotheses of Lemma 6.8 are kept when the direction of the second row changes. -/
theorem primCtx_revB {T : Strip ι} {s : ι} (h : T.S6PrimCtx s) : T.revB.S6PrimCtx s where
  isOne := ⟨h.isOne.mem, h.isOne.one, h.isOne.neg⟩
  even := by simpa using h.even
  four := by simpa using h.four
  prim := (Strip.isPrimitive_revB_iff _).mpr h.prim

/-- The reversal of the second row preserves the types N, C. -/
theorem ext_of_revB (hsym : SymmetryStatement) {T : Strip ι} (h : T.revB.S6Ext true false) :
    T.S6Ext true false := by
  have h1 := (hsym ι T.revB _ _ _ _ h).2.2.1
  rw [Strip.revB_revB] at h1
  have e1 : -S6hi false = S6lo false := by decide
  have e2 : -S6lo false = S6hi false := by decide
  rw [e1, e2] at h1
  exact h1

/-- (P1): no label stands at an end of both rows. -/
theorem not_ends {T : Strip ι} {s r : ι} (h : T.S6PrimCtx s) (hr : r ∈ T.α)
    (hA : T.rkA r = 0 ∨ T.rkA r + 1 = T.len) (hB : T.rkB r = 0 ∨ T.rkB r + 1 = T.len) : False := by
  have h4 := h.four
  have hc : (T.labels.erase r).card = T.len - 1 := by
    rw [Finset.card_erase_of_mem (by simpa using hr), Strip.card_labels]
  have hb : T.IsBlockAt (T.labels.erase r) (if T.rkA r = 0 then 1 else 0)
      (if T.rkB r = 0 then 1 else 0) := by
    refine Strip.isBlockAt_of_bounds (Finset.card_pos.mp (by omega)) (Finset.erase_subset _ _)
      (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      have hi : i ∈ T.α := by simpa using hi
      have h1 := T.rkA_lt hi
      have h2 : T.rkA i ≠ T.rkA r := fun e ↦ hne ((T.rkA_inj hi hr).mp e)
      rw [hc]; split_ifs <;> omega
    · obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
      have hi : i ∈ T.α := by simpa using hi
      have h1 := T.rkB_lt hi
      have h2 : T.rkB i ≠ T.rkB r := fun e ↦ hne ((T.rkB_inj hi hr).mp e)
      rw [hc]; split_ifs <;> omega
  rcases h.prim _ hb.isBlock with h1 | h1 <;> omega

/-- (P2) at the first places: two labels do not occupy the first two places of both rows. -/
theorem not_pair {T : Strip ι} {s a b : ι} (h : T.S6PrimCtx s) (ha : a ∈ T.α) (hb : b ∈ T.α)
    (hab : a ≠ b) (h1 : T.rkA a < 2) (h2 : T.rkA b < 2) (h3 : T.rkB a < 2) (h4 : T.rkB b < 2) :
    False := by
  have hm := h.four
  have hc : ({a, b} : Finset ι).card = 2 := Finset.card_pair hab
  have hbl : T.IsBlockAt {a, b} 0 0 := by
    refine Strip.isBlockAt_of_bounds ⟨a, by simp⟩ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using ha
      · rw [Finset.mem_singleton.mp hi]; simpa using hb
    all_goals
      intro i hi
      rw [hc]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · omega
      · rw [Finset.mem_singleton.mp hi]; omega
  rcases h.prim _ hbl.isBlock with h5 | h5 <;> omega

/-! ## Payments and portions -/

/-- The payments for the occurrences of `s`. -/
theorem pay_ge (T : Strip ι) (r s : ι) (ζA ζB : ι → Bool) :
    2 * (ζA s).toNat + 2 * (ζB s).toNat ≤ T.S6pay {r} s ζA ζB := by
  unfold Strip.S6pay; omega

/-- A label that disagrees costs `2` more. -/
theorem pay_ge_of_ne {T : Strip ι} {r s i : ι} {ζA ζB : ι → Bool} (hi : i ∈ T.α) (hr : i ≠ r)
    (hs : i ≠ s) (hne : ζA i ≠ ζB i) :
    2 + 2 * (ζA s).toNat + 2 * (ζB s).toNat ≤ T.S6pay {r} s ζA ζB := by
  have h : 0 < ((T.labels \ {r}).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i).card :=
    Finset.card_pos.mpr ⟨i, by simp [hi, hr, hs, hne]⟩
  unfold Strip.S6pay; omega

/-- (Z4) for a portion that costs less than `2`. -/
theorem seg_const {l : List ι} {p q : ℕ} {π : Bool} {ζ : ι → Bool} {c : ℕ}
    (h : S6SegOK l p q π π ζ c) (hc : c < 2) {i : ι} (hi : i ∈ l) (h1 : p ≤ l.idxOf i)
    (h2 : l.idxOf i < q) : ζ i = π := by
  obtain ⟨h3, h4, -⟩ := (h (by omega)).2 rfl
  have h0 : c = 0 := by
    by_contra h0
    have := h4 h0
    omega
  exact h3 h0 _ i h1 h2 (getElem?_idxOf_of_mem hi)

omit [DecidableEq ι] in
/-- (Z3): a portion with different preferred values costs at least `1`. -/
theorem seg_pos {l : List ι} {p q : ℕ} {π π' : Bool} {ζ : ι → Bool} {c : ℕ}
    (h : S6SegOK l p q π π' ζ c) (hpq : p < q) (hne : π ≠ π') : 1 ≤ c :=
  ((h hpq).1 hne).1

/-- (Z3): if the preferred values are `0`, `1` and the cost is `1`, the labels before a label with
`ζ = 0` have `ζ = 0`. -/
theorem seg_mono {l : List ι} {p q : ℕ} {ζ : ι → Bool} (h : S6SegOK l p q false true ζ 1)
    {i j : ι} (hi : i ∈ l) (hj : j ∈ l) (h1 : p ≤ l.idxOf i) (h2 : l.idxOf i < l.idxOf j)
    (h3 : l.idxOf j < q) (hz : ζ j = false) : ζ i = false := by
  obtain ⟨k, -, -, hk⟩ := ((h (by omega)).1 (by decide)).2 rfl
  have e1 := hk _ j (by omega) h3 (getElem?_idxOf_of_mem hj)
  have e2 := hk _ i h1 (by omega) (getElem?_idxOf_of_mem hi)
  rw [hz] at e1
  have h4 : l.idxOf j < k := by
    by_contra h4
    simp [h4] at e1
  rw [e2]
  simp [show l.idxOf i < k by omega]

/-! ## The three cases -/

/-- Case 1: the first label of the first row is not `s`. -/
theorem case_one (ho : S6OmitStatement) {T : Strip ι} {s r : ι} (h : T.S6PrimCtx s)
    (hr : r ∈ T.α) (hrs : r ≠ s) (h0 : T.rkA r = 0) : T.S6Ext true false := by
  have hm := h.four
  have hs := h.isOne.mem
  have hB : 0 < T.rkB r ∧ T.rkB r + 1 < T.len := by
    have h1 := T.rkB_lt hr
    have h2 : ¬ (T.rkB r = 0 ∨ T.rkB r + 1 = T.len) := fun hB ↦ not_ends h hr (Or.inl h0) hB
    omega
  have hβ : ∀ {i}, i ∈ T.α → i ∈ T.β := fun hi ↦ T.perm.mem_iff.mp hi
  have h0' : T.α.idxOf r = 0 := h0
  have hlB : T.β.length = T.len := T.perm.length_eq.symm
  rcases ho ι T s r true false false h.isOne h.even hm hr hrs (Or.inl ⟨h0, rfl⟩)
    (Or.inr (Or.inl hB)) (fun h ↦ by cases h) (fun _ h ↦ by cases h)
    (fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by rw [h0'] at h; exact absurd h (by decide)⟩)
    (fun h ↦ by cases h) with h1 | ⟨ζA, ζB, c₁, c₂, c₃, c₄, hA, hB', hK⟩
  · exact h1
  exfalso
  have hK' : c₁ + c₂ + c₃ + c₄ + T.S6pay {r} s ζA ζB ≤ 2 := by
    simp only [S6kval, h0, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hB.2.ne] at hK
    omega
  -- the second row
  have hbef : ∀ i ∈ T.α, T.rkB i < T.rkB r → c₃ < 2 → ζB i = true := fun i hi h1 h2 ↦
    seg_const hB'.before h2 (hβ hi) (Nat.zero_le _) h1
  have haft : ∀ i ∈ T.α, T.rkB r < T.rkB i → c₄ < 2 → ζB i = true := fun i hi h1 h2 ↦
    seg_const hB'.after h2 (hβ hi) h1 (by have := T.rkB_lt hi; rw [hlB]; exact this)
  have hAz : c₂ < 2 → ∀ i ∈ T.α, i ≠ r → ζA i = false := fun h2 i hi hne ↦ by
    have h3 : T.rkA i ≠ T.rkA r := fun e ↦ hne ((T.rkA_inj hi hr).mp e)
    exact seg_const hA.after h2 hi (by change T.rkA r + 1 ≤ T.rkA i; omega) (T.rkA_lt hi)
  have hne : ∀ {i}, i ∈ T.α → i ≠ r → T.rkB i ≠ T.rkB r := fun hi hn e ↦
    hn ((T.rkB_inj hi hr).mp e)
  have hp := pay_ge T r s ζA ζB
  cases hzs : ζB s with
  | true =>
    rw [hzs, Bool.toNat_true] at hp
    -- a label other than `r` and `s`
    obtain ⟨i, hi, hir, his⟩ : ∃ i ∈ T.α, i ≠ r ∧ i ≠ s := by
      have h1 : 0 < ((T.labels.erase r).erase s).card := by
        rw [Finset.card_erase_of_mem (by simp [hs, hrs.symm]),
          Finset.card_erase_of_mem (by simpa using hr), Strip.card_labels]
        omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
      simp only [Finset.mem_erase, Strip.mem_labels] at hi
      exact ⟨i, hi.2.2, hi.2.1, hi.1⟩
    have e1 := hAz (by omega) i hi hir
    have e2 : ζB i = true := by
      rcases Nat.lt_or_gt_of_ne (hne hi hir) with h1 | h1
      · exact hbef i hi h1 (by omega)
      · exact haft i hi h1 (by omega)
    have h3 := pay_ge_of_ne (T := T) (r := r) (s := s) (ζA := ζA) (ζB := ζB) hi hir his
      (by rw [e1, e2]; decide)
    rw [hzs, Bool.toNat_true] at h3
    omega
  | false =>
    have h2 : 2 ≤ c₃ + c₄ := by
      by_contra h2
      rcases Nat.lt_or_gt_of_ne (hne hs hrs.symm) with h1 | h1
      · rw [hbef s hs h1 (by omega)] at hzs; cases hzs
      · rw [haft s hs h1 (by omega)] at hzs; cases hzs
    -- the label of the selected tip next to `r`
    obtain ⟨i, hi, hir, hiz⟩ : ∃ i ∈ T.α, i ≠ r ∧ ζB i = true := by
      rcases Nat.even_or_odd (T.rkB r) with he | he
      · obtain ⟨i, hi, hk⟩ := T.exists_rkB_eq (k := T.rkB r - 1) (by omega)
        exact ⟨i, hi, fun e ↦ by rw [e] at hk; omega,
          hB'.prev hB.1 he.add_one i (T.getElem?_β_iff.mpr ⟨hi, hk⟩)⟩
      · obtain ⟨i, hi, hk⟩ := T.exists_rkB_eq hB.2
        exact ⟨i, hi, fun e ↦ by rw [e] at hk; omega,
          hB'.next he.add_one i (T.getElem?_β_iff.mpr ⟨hi, hk⟩)⟩
    have e1 := hAz (by omega) i hi hir
    have his : i ≠ s := fun e ↦ by rw [e, hzs] at hiz; cases hiz
    have h3 := pay_ge_of_ne (T := T) (r := r) (s := s) (ζA := ζA) (ζB := ζB) hi hir his
      (by rw [e1, hiz]; decide)
    omega

/-- Case 2: the first row begins with `s, a`, and `a` stands before `s` in the second row, but
not at the first place. -/
theorem case_two (ho : S6OmitStatement) {T : Strip ι} {s a : ι} (h : T.S6PrimCtx s)
    (ha : a ∈ T.α) (hs0 : T.rkA s = 0) (ha1 : T.rkA a = 1) (hb : 0 < T.rkB a)
    (hbs : T.rkB a < T.rkB s) : T.S6Ext true false := by
  have hm := h.four
  have hs := h.isOne.mem
  have hsl := T.rkB_lt hs
  have hβ : ∀ {i}, i ∈ T.α → i ∈ T.β := fun hi ↦ T.perm.mem_iff.mp hi
  have hlB : T.β.length = T.len := T.perm.length_eq.symm
  obtain ⟨r, hr, hr0⟩ := T.exists_rkB_eq (k := 0) (by omega)
  have hrs : r ≠ s := fun e ↦ by rw [e] at hr0; omega
  have hra : r ≠ a := fun e ↦ by rw [e] at hr0; omega
  have hrA := T.rkA_lt hr
  have hA2 : 2 ≤ T.rkA r := by
    have h1 : T.rkA r ≠ T.rkA s := fun e ↦ hrs ((T.rkA_inj hr hs).mp e)
    have h2 : T.rkA r ≠ T.rkA a := fun e ↦ hra ((T.rkA_inj hr ha).mp e)
    omega
  have hA3 : T.rkA r + 1 < T.len := by
    have h2 : ¬ (T.rkA r = 0 ∨ T.rkA r + 1 = T.len) := fun hA ↦ not_ends h hr hA (Or.inl hr0)
    omega
  have hr0' : T.β.idxOf r = 0 := hr0
  rcases ho ι T s r true false true h.isOne h.even hm hr hrs (Or.inr (Or.inl ⟨by omega, hA3⟩))
    (Or.inl ⟨hr0, rfl⟩) (fun _ _ (e : T.rkA r = 1) ↦ by omega) (fun h ↦ by cases h)
    (fun h ↦ by cases h)
    (fun _ ↦ ⟨fun h ↦ by omega, fun _ e ↦ by
      have e' : T.rkB s = T.rkB r + 1 := T.rkB_eq_of_getElem? e
      omega⟩)
    with h1 | ⟨ζA, ζB, c₁, c₂, c₃, c₄, hA, hB, hK⟩
  · exact h1
  exfalso
  have hK' : c₁ + c₂ + c₃ + c₄ + T.S6pay {r} s ζA ζB ≤ 4 := by
    simp only [S6kval, hr0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hA3.ne] at hK
    omega
  have hzs : ζA s = true := hA.first rfl (by change 0 < T.rkA r; omega) s
    (T.getElem?_α_iff.mpr ⟨hs, hs0⟩)
  have h2 : 1 ≤ c₂ := seg_pos hA.after hA3 (by decide)
  have h4 : 1 ≤ c₄ := seg_pos hB.after (by rw [hr0', hlB]; omega) (by decide)
  have hp := pay_ge T r s ζA ζB
  rw [hzs, Bool.toNat_true] at hp
  have hza : ζA a = true := seg_const hA.before (by omega) ha (Nat.zero_le _)
    (by change T.rkA a < T.rkA r; omega)
  have hzB : ζB s = false := by
    cases e : ζB s with
    | false => rfl
    | true => rw [e, Bool.toNat_true] at hp; omega
  obtain rfl : c₄ = 1 := by omega
  have hzb : ζB a = false := seg_mono hB.after (hβ ha) (hβ hs) (by rw [hr0']; exact hb) hbs
    (by rw [hlB]; exact hsl) hzB
  have h5 := pay_ge_of_ne (T := T) (r := r) (s := s) (ζA := ζA) (ζB := ζB) ha hra.symm
    (fun e ↦ by rw [e] at hbs; omega) (by rw [hza, hzb]; decide)
  rw [hzs, Bool.toNat_true] at h5
  omega

/-- Case 3: the first row begins with `s, a` and the second row begins with `a`. -/
theorem case_three (ho : S6OmitStatement) {T : Strip ι} {s a : ι} (h : T.S6PrimCtx s)
    (ha : a ∈ T.α) (hs0 : T.rkA s = 0) (ha1 : T.rkA a = 1) (hb : T.rkB a = 0) :
    T.S6Ext true false := by
  have hm := h.four
  have hs := h.isOne.mem
  have has : a ≠ s := fun e ↦ by rw [e] at ha1; omega
  have hlB : T.β.length = T.len := T.perm.length_eq.symm
  obtain ⟨r, hr, hr1⟩ := T.exists_rkB_eq (k := 1) (by omega)
  have hra : r ≠ a := fun e ↦ by rw [e] at hr1; omega
  have hrs : r ≠ s := fun e ↦ by
    rw [e] at hr1
    exact not_pair h hs ha has.symm (by omega) (by omega) (by omega) (by omega)
  have hrA := T.rkA_lt hr
  have hA2 : 2 ≤ T.rkA r := by
    have h1 : T.rkA r ≠ T.rkA s := fun e ↦ hrs ((T.rkA_inj hr hs).mp e)
    have h2 : T.rkA r ≠ T.rkA a := fun e ↦ hra ((T.rkA_inj hr ha).mp e)
    omega
  have hr1' : T.β.idxOf r = 1 := hr1
  have hpl : S6Place true true (T.rkA r) T.len := by
    rcases Nat.lt_or_ge (T.rkA r + 1) T.len with h1 | h1
    · exact Or.inr (Or.inl ⟨by omega, h1⟩)
    · exact Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)
  rcases ho ι T s r true false true h.isOne h.even hm hr hrs hpl
    (Or.inr (Or.inl ⟨by omega, by omega⟩)) (fun _ _ (e : T.rkA r = 1) ↦ by omega)
    (fun h ↦ by cases h) (fun h ↦ by cases h)
    (fun _ ↦ ⟨fun _ _ e ↦ by
      have e' : T.rkB s = T.rkB r - 1 := T.rkB_eq_of_getElem? e
      exact has ((T.rkB_inj ha hs).mp (by omega)),
      fun h ↦ by rw [hr1'] at h; exact absurd h (by decide)⟩)
    with h1 | ⟨ζA, ζB, c₁, c₂, c₃, c₄, hA, hB, hK⟩
  · exact h1
  exfalso
  have hzs : ζA s = true := hA.first rfl (by change 0 < T.rkA r; omega) s
    (T.getElem?_α_iff.mpr ⟨hs, hs0⟩)
  have h3 : 1 ≤ c₃ := seg_pos hB.before (by rw [hr1']; omega) (by decide)
  have h4 : 1 ≤ c₄ := seg_pos hB.after (by rw [hr1', hlB]; omega) (by decide)
  have hK' : c₁ + c₃ + c₄ + T.S6pay {r} s ζA ζB ≤ 4 := by
    rcases Nat.lt_or_ge (T.rkA r + 1) T.len with h1 | h1
    · have h2 : 1 ≤ c₂ := seg_pos hA.after h1 (by decide)
      simp only [S6kval, hr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1.ne,
        one_ne_zero] at hK
      omega
    · have h2 : T.rkA r + 1 = T.len := by omega
      simp only [S6kval, hr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2,
        one_ne_zero] at hK
      omega
  have hp := pay_ge T r s ζA ζB
  rw [hzs, Bool.toNat_true] at hp
  have hza : ζA a = true := seg_const hA.before (by omega) ha (Nat.zero_le _)
    (by change T.rkA a < T.rkA r; omega)
  have hzb : ζB a = false := hB.prev (by rw [hr1']; omega) (by rw [hr1']; decide) a
    (T.getElem?_β_iff.mpr ⟨ha, by rw [hr1', hb]⟩)
  have h5 := pay_ge_of_ne (T := T) (r := r) (s := s) (ζA := ζA) (ζB := ζB) ha hra.symm has
    (by rw [hza, hzb]; decide)
  rw [hzs, Bool.toNat_true] at h5
  omega

/-! ## The statements -/

/-- **Lemma 6.8**, one row of each type: the first row of type N, the second of type C. -/
theorem s6NCStatement (ho : S6OmitStatement) (hsym : SymmetryStatement) : S6NCStatement := by
  intro ι _ T s h
  have hm := h.four
  have hs := h.isOne.mem
  obtain ⟨r, hr, hr0⟩ := T.exists_rkA_eq (j := 0) (by omega)
  by_cases hrs : r = s
  · subst hrs
    obtain ⟨a, ha, ha1⟩ := T.exists_rkA_eq (j := 1) (by omega)
    have hal := T.rkB_lt ha
    have hsl := T.rkB_lt hs
    have hne : T.rkB a ≠ T.rkB r := fun e ↦ by
      rw [(T.rkB_inj ha hs).mp e] at ha1; omega
    have h' := primCtx_revB h
    have e1 : T.revB.rkB a = T.len - 1 - T.rkB a := T.revB_rkB ha
    have e2 : T.revB.rkB r = T.len - 1 - T.rkB r := T.revB_rkB hs
    by_cases h1 : T.rkB a = 0
    · exact case_three ho h ha hr0 ha1 h1
    by_cases h2 : T.rkB a + 1 = T.len
    · exact ext_of_revB hsym (case_three ho h' ha hr0 ha1 (by omega))
    rcases Nat.lt_or_gt_of_ne hne with h3 | h3
    · exact case_two ho h ha hr0 ha1 (by omega) h3
    · exact ext_of_revB hsym (case_two ho h' ha hr0 ha1 (by omega) (by omega))
  · exact case_one ho h hr hrs hr0

end S6NC
end SignedPermutationSnarks
end GraphPuzzles
