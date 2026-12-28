module

public import GraphPuzzles.PfaffianPermutation.TriFiveRow

@[expose] public section

/-!
# The case `m = 5` of Lemma 3.1: the content of the intervals, and the order of an interval of `B`
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriFive

open BergeFulkersonPermutation BergeFulkersonPermutation.Cover RemovableCircuits

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {f : Fin 5 → Fin n}

/-! ### Indices modulo `5` -/

theorem ofNat_eq {a b : ℕ} : Fin.ofNat 5 a = Fin.ofNat 5 b ↔ a % 5 = b % 5 := by
  simp [Fin.ext_iff]

theorem ofNat_add (a b : ℕ) : Fin.ofNat 5 (a + b) = Fin.ofNat 5 a + Fin.ofNat 5 b := by
  simp [Fin.ext_iff, Fin.val_add]

theorem ofNat_val (i : Fin 5) : Fin.ofNat 5 i.val = i := by
  simp

theorem lab_congr {a b : ℕ} (h : a % 5 = b % 5) : lab f a = lab f b := by
  rw [lab, lab, ofNat_eq.2 h]

theorem Frame.lab_inj (F : Frame π f) {a b : ℕ} (h : lab f a = lab f b) : a % 5 = b % 5 :=
  ofNat_eq.1 (F.inj h)

theorem Frame.adj_lab (F : Frame π f) {a b : ℕ} (h : b % 5 = (a + 1) % 5 ∨ a % 5 = (b + 1) % 5) :
    Agree π (lab f a) (lab f b) := by
  refine (F.adj _ _).2 (h.imp (fun h ↦ ?_) fun h ↦ ?_)
  · rw [ofNat_eq.2 h, ofNat_add]; rfl
  · rw [ofNat_eq.2 h, ofNat_add]; rfl

/-! ### Membership in the intervals -/

/-- The labels of the cycle in an interval of `B`. -/
theorem Frame.inB_lab (F : Frame π f) (j q : ℕ) :
    InB π f j (lab f q) ↔ q % 5 = j % 5 ∨ q % 5 = (j + 2) % 5 := by
  have h := row_lt F.monoB (3 * Fin.ofNat 5 j) (3 * Fin.ofNat 5 (j + 2)) (3 * Fin.ofNat 5 q)
  rw [rB_three, rB_three, rB_three] at h
  rw [InB, ← not_lt]
  simp only [lab]
  rw [h, ← ofNat_eq, ← ofNat_eq, ofNat_add]
  generalize Fin.ofNat 5 j = a
  generalize Fin.ofNat 5 q = b
  revert a b
  decide

theorem Frame.len_lab (F : Frame π f) (j q : ℕ) :
    off (lab f j) (lab f q) < len f j ↔ q % 5 = j % 5 := by
  have h := row_lt F.reads.1 (Fin.ofNat 5 j) (Fin.ofNat 5 q) (Fin.ofNat 5 (j + 1))
  simp only [lab, len]
  rw [h, ← ofNat_eq, ofNat_add]
  generalize Fin.ofNat 5 j = a
  generalize Fin.ofNat 5 q = b
  revert a b
  decide

theorem aux_B : ∀ a p : Fin 5,
    ¬ (3 * (a + Fin.ofNat 5 2) - 3 * a).val ≤ (p - 3 * a).val ↔ a = 2 * p := by
  decide

theorem aux_A : ∀ a k : Fin 5, ¬ (a + Fin.ofNat 5 1 - a).val ≤ (k - a).val ↔ a = k := by
  decide

/-- The place of an outside label: the interval `K` of `A` and the interval `K + l` of `B`. -/
theorem Frame.place (F : Frame π f) {t : Fin n} (ht : ∀ i, t ≠ lab f i) :
    ∃ K l : ℕ, 1 ≤ l ∧ l ≤ 3 ∧ (∀ j, InB π f j t ↔ j % 5 = (K + l) % 5) ∧
      (∀ j, off (lab f j) t ≤ len f j ↔ j % 5 = K % 5) ∧ Agree π t (lab f (K + l + 1)) := by
  obtain ⟨k, p, h1, h2, h3, h4⟩ := F.outside (t := t) fun i h ↦
    ht i.val (by rw [lab, ofNat_val]; exact h)
  obtain ⟨l, l1, l2, hl⟩ : ∃ l : ℕ, 1 ≤ l ∧ l ≤ 3 ∧ 2 * p = Fin.ofNat 5 (k.val + l) := by
    rcases h3 with h | h | h
    · exact ⟨1, by omega, by omega, by rw [h, ofNat_add, ofNat_val]; rfl⟩
    · exact ⟨2, by omega, by omega, by rw [h, ofNat_add, ofNat_val]; rfl⟩
    · exact ⟨3, by omega, by omega, by rw [h, ofNat_add, ofNat_val]; rfl⟩
  refine ⟨k.val, l, l1, l2, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have h := h2 (3 * Fin.ofNat 5 j) (3 * Fin.ofNat 5 (j + 2))
    rw [rB_three, rB_three] at h
    rw [InB, ← not_lt]
    simp only [lab]
    rw [h, ← ofNat_eq, ← hl, ofNat_add]
    exact aux_B _ _
  · have h := h1 (Fin.ofNat 5 j) (Fin.ofNat 5 (j + 1))
    rw [← not_lt]
    simp only [lab, len]
    rw [h, ← ofNat_eq, ofNat_val, ofNat_add]
    exact aux_A _ _
  · rw [lab, ofNat_add, ← hl]
    exact h4

/-! ### The letters -/

theorem Frame.len_pos (F : Frame π f) (k : ℕ) : 0 < len f k :=
  off_pos fun h ↦ by have := F.lab_inj h; omega

theorem len_lt (k : ℕ) : len f k < n := off_lt _ _

theorem sh_len (k : ℕ) : sh (lab f k) (len f k) = lab f (k + 1) := sh_off _ _

/-- The letter of a label of the cycle at the start of an interval of `A`. -/
theorem Frame.letter_zero (F : Frame π f) (k : ℕ) : letter π f k 0 = 3 := by
  rw [letter, sh_zero]
  split_ifs with h1 h2
  · have := (F.inB_lab _ _).1 h1; omega
  · have := (F.inB_lab _ _).1 h2; omega
  · rfl

theorem Frame.letter_len (F : Frame π f) (k : ℕ) : letter π f k (len f k) = 1 := by
  rw [letter, sh_len, ite_eq_left_of_eq_true]
  exact eq_true ((F.inB_lab _ _).2 (Or.inl rfl))

/-- The letter of an outside label. -/
theorem letter_place {t : Fin n} {k K l h : ℕ} (l1 : 1 ≤ l) (l2 : l ≤ 3)
    (hB : ∀ j, InB π f j t ↔ j % 5 = (K + l) % 5) (hk : k % 5 = K % 5)
    (ht : sh (lab f k) h = t) : letter π f k h = l := by
  rw [letter, ht]
  split_ifs with h1 h2
  · have := (hB _).1 h1; omega
  · have := (hB _).1 h2; omega
  · have := mt (hB _).2 h1; have := mt (hB _).2 h2; omega

theorem Frame.inner (F : Frame π f) {k h : ℕ} (h0 : 0 < h) (h1 : h < len f k) (i : ℕ) :
    sh (lab f k) h ≠ lab f i := by
  intro e
  have hh : off (lab f k) (lab f i) = h := by rw [← e, off_sh _ (h1.trans (len_lt k))]
  have := (F.len_lab k i).1 (by omega)
  rw [lab_congr this, off_self] at hh
  omega

theorem placeStatement : PlaceStatement := by
  intro n π f F
  refine ⟨fun k h hh ↦ ?_, fun k z hz ↦ ?_, fun j z hz ↦ ?_,
    fun k ↦ ⟨F.letter_zero k, F.letter_len k⟩⟩
  · rcases Nat.eq_zero_or_pos h with rfl | h0
    · rw [F.letter_zero, sh_zero, F.inB_lab]; omega
    · rcases Nat.lt_or_ge h (len f k) with h1 | h1
      · obtain ⟨K, l, l1, l2, hB, hA, -⟩ := F.place (F.inner h0 h1)
        have hk := (hA k).1 (by rw [off_sh _ (h1.trans (len_lt k))]; exact hh)
        rw [letter_place l1 l2 hB hk rfl, hB]
        omega
      · obtain rfl : h = len f k := by omega
        rw [F.letter_len, sh_len, F.inB_lab]; omega
  · by_cases hc : ∃ i, z = lab f i
    · obtain ⟨i, rfl⟩ := hc
      rcases (F.inB_lab _ _).1 hz with h | h
      · refine ⟨2, len f (k + 2), le_rfl, le_rfl, ?_, by rw [F.letter_len]⟩
        rw [sh_len]
        exact lab_congr h
      · refine ⟨0, 0, by omega, by omega, ?_, by rw [F.letter_zero]⟩
        rw [sh_zero]
        exact lab_congr (by omega)
    · obtain ⟨K, l, l1, l2, hB, hA, -⟩ := F.place fun i h ↦ hc ⟨i, h⟩
      have h := (hB _).1 hz
      have hk : (k + (3 - l)) % 5 = K % 5 := by omega
      refine ⟨3 - l, off (lab f (k + (3 - l))) z, by omega, (hA _).2 hk, (sh_off _ _).symm, ?_⟩
      rw [letter_place l1 l2 hB hk (sh_off _ _)]
      omega
  · by_cases hc : ∃ i, z = lab f i
    · obtain ⟨i, rfl⟩ := hc
      have h := (F.inB_lab _ _).1 hz
      exact F.adj_lab (by omega)
    · obtain ⟨K, l, l1, l2, hB, -, ha⟩ := F.place fun i h ↦ hc ⟨i, h⟩
      have h := (hB _).1 hz
      rw [lab_congr (f := f) (show (j + 1) % 5 = (K + l + 1) % 5 by omega)]
      exact ha

/-! ### The order of an interval of `B` -/

/-- An interval of `B` is an independent set. -/
theorem Frame.indep (F : Frame π f) {j : ℕ} {x y : Fin n} (hx : InB π f j x) (hy : InB π f j y) :
    ¬ Agree π x y := fun h ↦ by
  have hP := (placeStatement n π f F).2.2.1 j
  exact F.not_tri h (hP y hy) (hP x hx)

/-- The labels of an interval of `B` stand on `A` in the opposite order. -/
theorem Frame.opposite (F : Frame π f) {k : ℕ} {x y : Fin n} (hx : InB π f (k + 3) x)
    (hy : InB π f (k + 3) y) (h : off (lab f k) x < off (lab f k) y) :
    off (π (lab f (k + 3))) (π y) < off (π (lab f (k + 3))) (π x) := by
  have e : lab f (k + 3 + 2) = lab f k := lab_congr (by omega)
  have h0 : InB π f (k + 3) (lab f k) := (F.inB_lab _ _).2 (by omega)
  have hxy : x ≠ y := fun c ↦ by rw [c] at h; omega
  have hky : lab f k ≠ y := fun c ↦ by rw [← c, off_self] at h; omega
  have hx' := hx
  have hy' := hy
  rw [InB, e] at hx' hy'
  have nx : off (π (lab f (k + 3))) (π x) ≠ off (π (lab f (k + 3))) (π y) := fun c ↦
    hxy (π.injective (off_inj _ c))
  by_cases hkx : lab f k = x
  · subst hkx; omega
  have ny : off (π (lab f (k + 3))) (π (lab f k)) ≠ off (π (lab f (k + 3))) (π y) := fun c ↦
    hky (π.injective (off_inj _ c))
  have nk : off (π (lab f (k + 3))) (π (lab f k)) ≠ off (π (lab f (k + 3))) (π x) := fun c ↦
    hkx (π.injective (off_inj _ c))
  have t := triple_rule (π := π) F.odd hkx hxy hky
  simp only [F.indep h0 hx, F.indep hx hy, F.indep hy h0, ↓reduceIte, h, true_iff, Nat.add_zero,
    Nat.zero_mod, Nat.zero_ne_one, iff_false, not_lt] at t
  rw [off_base (π (lab f (k + 3))) (π (lab f k)) (π x),
    off_base (π (lab f (k + 3))) (π (lab f k)) (π y)] at t
  have b := off_lt (π (lab f (k + 3))) (π x)
  have b2 := off_lt (π (lab f (k + 3))) (π (lab f k))
  split_ifs at t <;> omega

theorem orderStatement : OrderStatement := by
  intro n π f F k x y hx hy h hz
  have o := F.opposite hx hy h
  let r := π (lab f (k + 3))
  have hlt : off r (π y) + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt o) (off_lt _ _)
  let z := π.symm (sh r (off r (π y) + 1))
  have ez : π z = sh r (off r (π y) + 1) := π.apply_symm_apply _
  have oz : off r (π z) = off r (π y) + 1 := by rw [ez, off_sh _ hlt]
  by_cases e : off r (π x) = off r (π y) + 1
  · right
    rw [finRotate_eq_sh]
    apply off_inj r
    rw [e, ← oz, ez, ← sh_sh, sh_off]
  · exfalso
    have hx' := hx
    rw [InB] at hx'
    have zB : InB π f (k + 3) z := by
      rw [InB]
      change off r (π z) ≤ _
      change off r (π x) ≤ _ at hx'
      change off r (π y) < off r (π x) at o
      omega
    change off r (π y) < off r (π x) at o
    have n1 : off (lab f k) z ≠ off (lab f k) x := fun c ↦ by
      rw [off_inj _ c] at oz; omega
    have n2 : off (lab f k) z ≠ off (lab f k) y := fun c ↦ by
      rw [off_inj _ c] at oz; omega
    refine hz z zB ?_ ?_
    · by_contra c
      have := F.opposite zB hx (by omega)
      change off r (π x) < off r (π z) at this
      omega
    · by_contra c
      have := F.opposite hy zB (by omega)
      change off r (π z) < off r (π y) at this
      omega

end TriFive
end PfaffianPermutation
end GraphPuzzles
