module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Two positive rims: two rows of type N, the Claim and Case 1 (Lemma 6.8)

* `s6ClaimStatement`: if the test that omits the first label `a` of the first row gives nothing,
  then there is a set `W` that is an interval of the first row and for which `W ∪ {a}` is an
  initial segment of the second row.
* `s6NNaStatement`: the quadruple of type (N, N) extends if no row begins with `s`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6NNa

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- A set of labels that is an interval of ranks in the first row is a segment of this row. -/
theorem segA_of_window {W : Finset ι} {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ T.len)
    (h : ∀ i, i ∈ W ↔ i ∈ T.α ∧ p ≤ T.rkA i ∧ T.rkA i < q) :
    W.card = q - p ∧ (T.segA p W.card).toFinset = W := by
  have e : (T.segA p (q - p)).toFinset = W := by
    ext i
    rw [List.mem_toFinset, Strip.mem_segA, h, Nat.add_sub_cancel' hpq]
  have hc : W.card = q - p := by
    rw [← e, List.toFinset_card_of_nodup (T.segA_nodup _ _), Strip.length_segA]
    omega
  exact ⟨hc, by rw [hc]; exact e⟩

/-- The same for the second row. -/
theorem segB_of_window {W : Finset ι} {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ T.len)
    (h : ∀ i, i ∈ W ↔ i ∈ T.α ∧ p ≤ T.rkB i ∧ T.rkB i < q) :
    W.card = q - p ∧ (T.segB p W.card).toFinset = W :=
  segA_of_window (T := T.swap) hpq (by simpa using hq)
    (fun i ↦ by rw [Strip.mem_swap_α]; exact h i)

/-- The label of `β`-rank `k`. -/
theorem getElem?_rkB {i : ι} (h : i ∈ T.α) : T.β[T.rkB i]? = some i :=
  getElem?_idxOf_of_mem (T.perm.mem_iff.mp h)

theorem getElem?_rkA {i : ι} (h : i ∈ T.α) : T.α[T.rkA i]? = some i :=
  getElem?_idxOf_of_mem h

/-- Two labels with `ζ = 0` in the first row and `ζ = 1` in the second pay at least `4`. -/
theorem pay_two {a s x y : ι} {ζA ζB : ι → Bool} (hx : x ∈ T.α) (hy : y ∈ T.α) (hxa : x ≠ a)
    (hya : y ≠ a) (hxy : x ≠ y) (hAx : ζA x = false) (hAy : ζA y = false) (hBx : ζB x = true)
    (hBy : ζB y = true) : 4 ≤ T.S6pay {a} s ζA ζB := by
  have key : ({x, y} : Finset ι).erase s ⊆
      (T.labels \ {a}).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i := by
    intro i hi
    rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨his, rfl | rfl⟩ := hi <;>
      simp_all [Strip.labels]
  have hc := Finset.card_le_card key
  have h2 : ({x, y} : Finset ι).card = 2 := Finset.card_pair hxy
  unfold Strip.S6pay
  by_cases hs : s ∈ ({x, y} : Finset ι)
  · have hB : ζB s = true := by
      rw [Finset.mem_insert, Finset.mem_singleton] at hs
      obtain rfl | rfl := hs <;> assumption
    rw [Finset.card_erase_of_mem hs, h2] at hc
    rw [hB, Bool.toNat_true]
    omega
  · rw [Finset.erase_eq_of_notMem hs, h2] at hc
    omega

/-- Nothing is paid: no label disagrees and `ζ = 0` at both occurrences of `s`. -/
theorem pay_zero {a s : ι} {ζA ζB : ι → Bool} (h : T.S6pay {a} s ζA ζB = 0) :
    ζA s = false ∧ ζB s = false ∧ ∀ i ∈ T.α, i ≠ a → ζA i = ζB i := by
  unfold Strip.S6pay at h
  have hA : ζA s = false := by
    cases hh : ζA s
    · rfl
    · rw [hh, Bool.toNat_true] at h; omega
  have hB : ζB s = false := by
    cases hh : ζB s
    · rfl
    · rw [hh, Bool.toNat_true] at h; omega
  refine ⟨hA, hB, fun i hi hia ↦ ?_⟩
  by_cases his : i = s
  · rw [his, hA, hB]
  by_contra hne
  have h0 : ((T.labels \ {a}).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i).card = 0 := by omega
  rw [Finset.card_eq_zero] at h0
  have : i ∈ (T.labels \ {a}).filter fun i ↦ i ≠ s ∧ ζA i ≠ ζB i := by
    simp [Strip.labels, hi, hia, his, hne]
  rw [h0] at this
  exact absurd this (Finset.notMem_empty i)

/-- The Claim, from the function `ζ` of the test that omits `a`. -/
theorem claim_of_zeta {s a b : ι} (h4 : 4 ≤ T.len) (ha : T.α[0]? = some a)
    (hb : T.β[0]? = some b) (has : a ≠ s) (hp : 2 ≤ T.rkB a) {ζA ζB : ι → Bool}
    {c₁ c₂ c₃ c₄ : ℕ} (hA : S6RowOK T.α a true false ζA c₁ c₂)
    (hB : S6RowOK T.β a true true ζB c₃ c₄)
    (hK : c₁ + c₂ + c₃ + c₄ + T.S6pay {a} s ζA ζB + 4 ≤
      S6kval true false (T.rkA a) T.len + S6kval true true (T.rkB a) T.len) :
    b ≠ s ∧ ∃ W : Finset ι, b ∈ W ∧ a ∉ W ∧ s ∉ W ∧
      (∃ p, (T.segA p W.card).toFinset = W) ∧
      (T.segB 0 (W.card + 1)).toFinset = insert a W := by
  have haα : a ∈ T.α := List.mem_of_getElem? ha
  have hbα : b ∈ T.α := T.perm.mem_iff.mpr (List.mem_of_getElem? hb)
  have ra : T.rkA a = 0 := T.rkA_eq_of_getElem? ha
  have rb : T.rkB b = 0 := T.swap.rkA_eq_of_getElem? hb
  have hlt : T.rkB a < T.len := by
    have := T.swap.rkA_lt (i := a) (T.mem_swap_α.mpr haα)
    simpa using this
  have lA : T.α.length = T.len := rfl
  have lB : T.β.length = T.len := T.perm.length_eq.symm
  have hba : b ≠ a := by rintro rfl; omega
  obtain ⟨b', hb'α, rb'⟩ : ∃ i ∈ T.α, T.rkB i = 1 := by
    obtain ⟨i, hi, h⟩ := T.swap.exists_rkA_eq (j := 1) (by simp; omega)
    exact ⟨i, T.mem_swap_α.mp hi, h⟩
  have hb'a : b' ≠ a := by rintro rfl; omega
  have hbb' : b ≠ b' := by rintro rfl; omega
  -- the portions
  have eA : T.α.idxOf a = 0 := ra
  have eB : T.β.idxOf a = T.rkB a := rfl
  have pA := hA.after
  rw [eA, lA] at pA
  obtain ⟨-, pA⟩ := pA (by omega)
  obtain ⟨pA0, pA1, pA2⟩ := pA rfl
  have pB := hB.before
  rw [eB] at pB
  obtain ⟨-, pB⟩ := pB (by omega)
  obtain ⟨pB0, pB1, -⟩ := pB rfl
  have pC := hB.after
  rw [eB, lB] at pC
  have ζb : ζB b = true := hB.first rfl (by rw [eB]; omega) b hb
  -- the budget
  have bud : c₂ + c₃ + T.S6pay {a} s ζA ζB ≤ 2 ∧
      (T.rkB a + 1 < T.len → c₂ + c₃ + c₄ + T.S6pay {a} s ζA ζB ≤ 3) := by
    have k1 : S6kval true false (T.rkA a) T.len = 0 := by simp [S6kval, ra]
    rw [k1] at hK
    by_cases hl : T.rkB a + 1 = T.len
    · have k2 : S6kval true true (T.rkB a) T.len = 6 := by simp [S6kval, hl]
      rw [k2] at hK
      omega
    · have k2 : S6kval true true (T.rkB a) T.len = 7 := by simp [S6kval, hl]
      rw [k2] at hK
      have := (pC (by omega)).1 (by decide)
      omega
  -- the first row costs exactly `2`
  have rkpos : ∀ i ∈ T.α, i ≠ a → 1 ≤ T.rkA i := by
    intro i hi hia
    by_contra h
    exact hia ((T.rkA_inj hi haα).mp (by omega))
  have hc2 : c₂ ≠ 0 := by
    intro h0
    have z : ∀ i ∈ T.α, i ≠ a → ζA i = false := fun i hi hia ↦
      pA0 h0 _ i (by have := rkpos i hi hia; omega) (T.rkA_lt hi) (getElem?_rkA hi)
    have hpay : 2 ≤ T.S6pay {a} s ζA ζB := by
      by_contra hlt2
      obtain ⟨-, -, hh⟩ := pay_zero (T := T) (a := a) (s := s) (ζA := ζA) (ζB := ζB) (by
        unfold Strip.S6pay at hlt2 ⊢; omega)
      have := hh b hbα hba
      rw [z b hbα hba, ζb] at this
      exact absurd this (by decide)
    have ζb' : ζB b' = true :=
      pB0 (by omega) 1 b' (by omega) (by omega) (by rw [← rb']; exact getElem?_rkB hb'α)
    have := pay_two (T := T) (s := s) hbα hb'α hba hb'a hbb' (z b hbα hba) (z b' hb'α hb'a)
      ζb ζb'
    omega
  have hc2' := pA1 hc2
  obtain ⟨sA, sB, agree⟩ := pay_zero (T := T) (a := a) (s := s) (ζA := ζA) (ζB := ζB) (by omega)
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [h, sB] at ζb
    exact absurd ζb (by decide)
  obtain ⟨k, k', hk1, hkk, hk', hW⟩ := pA2 (by omega)
  -- the end of the initial segment of the second row
  obtain ⟨q, hq1, hq2, hq⟩ : ∃ q, T.rkB a + 1 ≤ q ∧ q ≤ T.len ∧
      ∀ i ∈ T.α, T.rkB a + 1 ≤ T.rkB i → (ζB i = true ↔ T.rkB i < q) := by
    by_cases hl : T.rkB a + 1 < T.len
    · obtain ⟨c1, c2⟩ := (pC hl).1 (by decide)
      obtain ⟨q, h1, h2, h3⟩ := c2 (by have := bud.2 hl; omega)
      refine ⟨q, h1, h2, fun i hi hr ↦ ?_⟩
      have hil : T.rkB i < T.len := by
        have := T.swap.rkA_lt (i := i) (T.mem_swap_α.mpr hi)
        simpa using this
      rw [h3 _ i hr hil (getElem?_rkB hi)]
      by_cases hh : T.rkB i < q <;> simp [hh]
    · refine ⟨T.len, by omega, le_refl _, fun i hi hr ↦ ?_⟩
      have hil : T.rkB i < T.len := by
        have := T.swap.rkA_lt (i := i) (T.mem_swap_α.mpr hi)
        simpa using this
      omega
  have memA : ∀ i, i ∈ (T.labels.filter fun i ↦ i ≠ a ∧ ζA i = true) ↔
      i ∈ T.α ∧ k ≤ T.rkA i ∧ T.rkA i < k' := by
    intro i
    rw [Finset.mem_filter, Strip.labels, List.mem_toFinset]
    refine and_congr_right fun hi ↦ ?_
    by_cases hia : i = a
    · subst hia
      simp only [ne_eq, not_true_eq_false, false_and, false_iff]
      omega
    · have := hW _ i (rkpos i hi hia) (T.rkA_lt hi) (getElem?_rkA hi)
      rw [← this]
      simp [hia]
  have memB : ∀ i, i ∈ insert a (T.labels.filter fun i ↦ i ≠ a ∧ ζA i = true) ↔
      i ∈ T.α ∧ 0 ≤ T.rkB i ∧ T.rkB i < q := by
    intro i
    rw [Finset.mem_insert, Finset.mem_filter, Strip.labels, List.mem_toFinset]
    by_cases hia : i = a
    · subst hia
      simp only [true_or, true_iff]
      exact ⟨haα, by omega, by omega⟩
    · simp only [hia, false_or, ne_eq, not_false_eq_true, true_and, Nat.zero_le]
      refine and_congr_right fun hi ↦ ?_
      rw [agree i hi hia]
      have hne : T.rkB i ≠ T.rkB a := fun h ↦
        hia ((T.swap.rkA_inj (T.mem_swap_α.mpr hi) (T.mem_swap_α.mpr haα)).mp h)
      by_cases hr : T.rkB a + 1 ≤ T.rkB i
      · exact hq i hi hr
      · have : ζB i = true :=
          pB0 (by omega) _ i (Nat.zero_le _) (by omega) (getElem?_rkB hi)
        simp only [this, true_iff]
        omega
  have naW : a ∉ (T.labels.filter fun i ↦ i ≠ a ∧ ζA i = true) := by simp
  refine ⟨T.labels.filter fun i ↦ i ≠ a ∧ ζA i = true, ?_, naW, ?_, ⟨k, ?_⟩, ?_⟩
  · simp [Strip.labels, hbα, hba, agree b hbα hba, ζb]
  · simp [sA]
  · exact (segA_of_window hkk.le hk' memA).2
  · have := (segB_of_window (Nat.zero_le q) hq2 memB).2
    rwa [Finset.card_insert_of_notMem naW] at this

/-- **The Claim** in the proof of Lemma 6.8. -/
theorem s6ClaimStatement (hOmit : S6OmitStatement) : S6ClaimStatement := by
  intro ι _ T s a b hT ha hb has hyp
  have haα : a ∈ T.α := List.mem_of_getElem? ha
  have hbα : b ∈ T.α := T.perm.mem_iff.mpr (List.mem_of_getElem? hb)
  have ra : T.rkA a = 0 := T.rkA_eq_of_getElem? ha
  have rb : T.rkB b = 0 := T.swap.rkA_eq_of_getElem? hb
  have h4 := hT.four
  have hlt : T.rkB a < T.len := by
    have := T.swap.rkA_lt (i := a) (T.mem_swap_α.mpr haα)
    simpa using this
  obtain ⟨hp, hext⟩ | ⟨hp, hbs⟩ := hyp
  · have eA : T.α.idxOf a = 0 := ra
    have eB : T.β.idxOf a = T.rkB a := rfl
    obtain h | ⟨ζA, ζB, c₁, c₂, c₃, c₄, hA, hB, hK⟩ :=
      hOmit ι T s a true true false hT.isOne hT.even h4 haα has (Or.inl ⟨ra, rfl⟩)
        (by
          by_cases hl : T.rkB a + 1 = T.len
          · exact Or.inr (Or.inr ⟨hl, rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩))
        (fun h ↦ absurd h (by decide)) (fun _ _ ↦ by rw [eB]; omega)
        (fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by rw [eA] at h; exact absurd h (by decide)⟩)
        (fun h ↦ absurd h (by decide))
    · exact absurd h hext
    · exact claim_of_zeta h4 ha hb has hp hA hB hK
  · have hba : b ≠ a := by rintro rfl; omega
    refine ⟨hbs, {b}, Finset.mem_singleton_self b, ?_, ?_, ⟨T.rkA b, ?_⟩, ?_⟩
    · simpa using hba.symm
    · simpa using hbs.symm
    · refine (segA_of_window (q := T.rkA b + 1) (by omega) (T.rkA_lt hbα) fun i ↦ ?_).2
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨hbα, by omega, by omega⟩
      · rintro ⟨hi, h1, h2⟩; exact (T.rkA_inj hi hbα).mp (by omega)
    · have := (segB_of_window (T := T) (W := insert a {b}) (p := 0) (q := 2) (by omega)
        (by omega) fun i ↦ ?_).2
      · rwa [Finset.card_insert_of_notMem (by simpa using hba.symm)] at this
      · rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨haα, by omega, by omega⟩
          · exact ⟨hbα, by omega, by omega⟩
        · rintro ⟨hi, -, h2⟩
          have inj : ∀ j ∈ T.α, T.rkB i = T.rkB j → i = j := fun j hj h ↦
            (T.swap.rkA_inj (T.mem_swap_α.mpr hi) (T.mem_swap_α.mpr hj)).mp h
          by_cases h0 : T.rkB i = 0
          · exact Or.inr (inj b hbα (by omega))
          · exact Or.inl (inj a haα (by omega))

/-- The interchange of the rows keeps the hypotheses of Lemma 6.8. -/
theorem primCtx_swap {s : ι} (h : T.S6PrimCtx s) : T.swap.S6PrimCtx s where
  isOne := ⟨T.mem_swap_α.mpr h.isOne.mem, h.isOne.one,
    fun i hi ↦ h.isOne.neg i (T.mem_swap_α.mp hi)⟩
  even := by simpa using h.even
  four := by simpa using h.four
  prim := T.isPrimitive_swap_iff.mpr h.prim

/-- (P1) for the first places: the two rows begin with different labels. -/
theorem first_ne {s a : ι} (hT : T.S6PrimCtx s) (ha : T.α[0]? = some a)
    (hb : T.β[0]? = some a) : False := by
  have h4 := hT.four
  have haα : a ∈ T.α := List.mem_of_getElem? ha
  have ra : T.rkA a = 0 := T.rkA_eq_of_getElem? ha
  have rb : T.rkB a = 0 := T.swap.rkA_eq_of_getElem? hb
  have ltB : ∀ i ∈ T.α, T.rkB i < T.len := fun i hi ↦ by
    have := T.swap.rkA_lt (i := i) (T.mem_swap_α.mpr hi)
    simpa using this
  have mem : ∀ i, i ∈ T.labels.erase a ↔ i ∈ T.α ∧ i ≠ a := fun i ↦ by
    simp [Strip.labels, and_comm]
  have hA : ∀ i, i ∈ T.labels.erase a ↔ i ∈ T.α ∧ 1 ≤ T.rkA i ∧ T.rkA i < T.len := by
    intro i
    rw [mem]
    refine and_congr_right fun hi ↦ ?_
    have h1 := T.rkA_inj hi haα
    have h2 := T.rkA_lt hi
    rw [ne_eq, ← h1]
    omega
  have hB : ∀ i, i ∈ T.labels.erase a ↔ i ∈ T.α ∧ 1 ≤ T.rkB i ∧ T.rkB i < T.len := by
    intro i
    rw [mem]
    refine and_congr_right fun hi ↦ ?_
    have h1 : T.rkB i = T.rkB a ↔ i = a :=
      T.swap.rkA_inj (T.mem_swap_α.mpr hi) (T.mem_swap_α.mpr haα)
    have h2 := ltB i hi
    rw [ne_eq, ← h1]
    omega
  have hc := (segA_of_window (T := T) (by omega) le_rfl hA).1
  have hbl := Strip.isBlockAt_of_intervals (T := T) (Finset.card_pos.mp (by omega)) le_rfl
    le_rfl hA hB
  obtain h | h := hT.prim _ hbl.isBlock <;> omega

/-- Two rows of type N, Case 1: neither row begins with `s`. -/
theorem s6NNaStatement (hOmit : S6OmitStatement) : S6NNaStatement := by
  intro ι _ T s a b hT ha hb has hbs
  by_contra hext
  have haα : a ∈ T.α := List.mem_of_getElem? ha
  have hbα : b ∈ T.α := T.perm.mem_iff.mpr (List.mem_of_getElem? hb)
  have ra : T.rkA a = 0 := T.rkA_eq_of_getElem? ha
  have rb : T.rkB b = 0 := T.swap.rkA_eq_of_getElem? hb
  have hab : a ≠ b := by rintro rfl; exact first_ne hT ha hb
  have pa : T.rkB a ≠ 0 := fun h ↦ hab
    ((T.swap.rkA_inj (T.mem_swap_α.mpr haα) (T.mem_swap_α.mpr hbα)).mp (h.trans rb.symm))
  have pb : T.rkA b ≠ 0 := fun h ↦ hab ((T.rkA_inj haα hbα).mp (ra.trans h.symm))
  obtain ⟨-, W, bW, aW, sW, ⟨k, hk⟩, hW⟩ := s6ClaimStatement hOmit ι T s a b hT ha hb has (by
    by_cases h : T.rkB a = 1
    · exact Or.inr ⟨h, hbs⟩
    · exact Or.inl ⟨by omega, hext⟩)
  obtain ⟨-, W', aW', bW', sW', ⟨k', hk'⟩, hW'⟩ :=
    s6ClaimStatement hOmit ι T.swap s b a (primCtx_swap hT) hb ha hbs (by
      rw [Strip.rkB_swap]
      by_cases h : T.rkA b = 1
      · exact Or.inr ⟨h, has⟩
      · exact Or.inl ⟨by omega, fun h ↦ hext (T.extends_swap_iff.mp h)⟩)
  rw [Strip.segA_swap] at hk'
  rw [Strip.segB_swap] at hW'
  have m1 : ∀ i, i ∈ W ↔ i ∈ T.α ∧ k ≤ T.rkA i ∧ T.rkA i < k + W.card := fun i ↦ by
    rw [← Strip.mem_segA, ← List.mem_toFinset, hk]
  have m2 : ∀ i, i = a ∨ i ∈ W ↔ i ∈ T.α ∧ 0 ≤ T.rkB i ∧ T.rkB i < 0 + (W.card + 1) :=
    fun i ↦ by rw [← Strip.mem_segB, ← List.mem_toFinset, hW, Finset.mem_insert]
  have m3 : ∀ i, i ∈ W' ↔ i ∈ T.α ∧ k' ≤ T.rkB i ∧ T.rkB i < k' + W'.card := fun i ↦ by
    rw [← Strip.mem_segB, ← List.mem_toFinset, hk']
  have m4 : ∀ i, i = b ∨ i ∈ W' ↔ i ∈ T.α ∧ 0 ≤ T.rkA i ∧ T.rkA i < 0 + (W'.card + 1) :=
    fun i ↦ by rw [← Strip.mem_segA, ← List.mem_toFinset, hW', Finset.mem_insert]
  have b1 := (m1 b).mp bW
  have b2 := (m4 b).mp (Or.inl rfl)
  have a1 := (m3 a).mp aW'
  have a2 := (m2 a).mp (Or.inl rfl)
  have uA : ∀ i, i ∈ W ∪ W' ↔
      i ∈ T.α ∧ 0 ≤ T.rkA i ∧ T.rkA i < min T.len (max (k + W.card) (W'.card + 1)) := by
    intro i
    have e : i ∈ W ∪ W' ↔ i ∈ W ∨ (i = b ∨ i ∈ W') := by
      rw [Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl bW
        · exact Or.inr h
    rw [e, m1, m4, ← and_or_left]
    refine and_congr_right fun hi ↦ ?_
    have := T.rkA_lt hi
    omega
  have uB : ∀ i, i ∈ W ∪ W' ↔
      i ∈ T.α ∧ 0 ≤ T.rkB i ∧ T.rkB i < min T.len (max (k' + W'.card) (W.card + 1)) := by
    intro i
    have e : i ∈ W ∪ W' ↔ i ∈ W' ∨ (i = a ∨ i ∈ W) := by
      rw [Finset.mem_union]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rintro (h | rfl | h)
        · exact Or.inr h
        · exact Or.inr aW'
        · exact Or.inl h
    rw [e, m3, m2, ← and_or_left]
    refine and_congr_right fun hi ↦ ?_
    have : T.rkB i < T.len := by
      have := T.swap.rkA_lt (i := i) (T.mem_swap_α.mpr hi)
      simpa using this
    omega
  have hbl := Strip.isBlockAt_of_intervals (T := T) ⟨b, Finset.mem_union_left _ bW⟩
    (min_le_left _ _) (min_le_left _ _) uA uB
  obtain h | h := hT.prim _ hbl.isBlock
  · exact hab (Finset.card_le_one.mp h a (Finset.mem_union_right _ aW') b
      (Finset.mem_union_left _ bW))
  · have hs : s ∈ W ∪ W' := by
      rw [hbl.card_eq_len_iff.mp h, Strip.labels, List.mem_toFinset]
      exact hT.isOne.mem
    obtain h | h := Finset.mem_union.mp hs
    · exact sW h
    · exact sW' h

end S6NNa
end SignedPermutationSnarks
end GraphPuzzles
