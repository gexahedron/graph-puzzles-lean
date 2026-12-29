module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The table of the tests that omit one label

One row of a test that omits only `r` (proof of Lemma 6.8 of *Graph Puzzles V.8*): the tips, their
colours, bits and preferred values, the lines of the table `eq:pos:rows`, and the conditions (T3)
and (T5) under (D1) and (D2). Throughout, `p` is the rank of `r` and `m` the length of the row.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Tab

variable {ι : Type} [DecidableEq ι] {l : List ι} {r : ι} {n κ : Bool} {p m : ℕ}

/-! ## Ordinary labels, indices, tips -/

theorem ord_eq (hl : l.Nodup) (hr : r ∈ l) (j : ℕ) :
    (S6sRow l r n κ).ord j = decide (j < l.length ∧ j ≠ l.idxOf r) := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  unfold S6Row.ord
  simp only [S6sRow]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem hj]
    simp only [Finset.mem_singleton, hj, true_and, decide_eq_decide]
    constructor
    · rintro h rfl
      exact h (List.getElem_idxOf hp)
    · rintro h rfl
      exact h (hl.idxOf_getElem j hj).symm
  · rw [List.getElem?_eq_none (by omega)]
    simp [hj]

theorem idx_eq (hl : l.Nodup) (hr : r ∈ l) (g : ℕ) (hg : g ≤ l.length) :
    (S6sRow l r n κ).idx g = if g ≤ l.idxOf r then g else g - 1 := by
  unfold S6Row.idx
  have h : ((Finset.range g).filter fun j ↦ (S6sRow l r n κ).ord j = true) =
      (Finset.range g).erase (l.idxOf r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, ord_eq hl hr, decide_eq_true_eq,
      Finset.mem_erase]
    omega
  rw [h]
  split_ifs with h1
  · rw [Finset.erase_eq_of_notMem (by simp; omega), Finset.card_range]
  · rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range]

theorem isInit_iff (hl : l.Nodup) (hr : r ∈ l) (g : ℕ) :
    (S6sRow l r n κ).isInit g = true ↔
      (g = 0 ∧ 0 < l.idxOf r) ∨ (g = l.idxOf r + 1 ∧ g < l.length) := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  simp only [S6Row.isInit, ord_eq hl hr, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem isFin_iff (hl : l.Nodup) (hr : r ∈ l) (g : ℕ) :
    (S6sRow l r n κ).isFin g = true ↔
      (g = l.idxOf r ∧ 0 < g) ∨ (g = l.length ∧ l.idxOf r + 1 < g) := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  simp only [S6Row.isFin, ord_eq hl hr, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem isTip_iff (hl : l.Nodup) (hr : r ∈ l) (g : ℕ) :
    (S6sRow l r n κ).isTip g = true ↔
      (0 < l.idxOf r ∧ (g = 0 ∨ g = l.idxOf r)) ∨
        (l.idxOf r + 1 < l.length ∧ (g = l.idxOf r + 1 ∨ g = l.length)) := by
  simp only [S6Row.isTip, Bool.or_eq_true, isInit_iff hl hr, isFin_iff hl hr]
  omega

/-! ## Bits -/

theorem bit_zero : S6sBit n κ p m 0 = n := by simp [S6sBit]

theorem bit_last (hm : 0 < m) : S6sBit n κ p m m = false := by
  simp [S6sBit, Nat.pos_iff_ne_zero.mp hm]

/-- The bit before `r`, also at the first place. -/
theorem bit_before (hp : p < m) (hm : Even m) (h : S6Place n κ p m) :
    S6sBit n κ p m p = xor (decide (Odd p)) (xor n κ) := by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    have : κ = false := by
      rcases h with h | h | h
      · exact h.2
      · omega
      · obtain ⟨k, hk⟩ := hm
        omega
    subst this
    simp [S6sBit]
  · unfold S6sBit
    simp only [h0.ne', hp.ne, ↓reduceIte]
    by_cases ho : Odd p <;> cases n <;> cases κ <;> simp [ho, parity_simps]

/-- The bit after `r`, also at the last place. -/
theorem bit_after (hm : Even m) (h : S6Place n κ p m) :
    S6sBit n κ p m (p + 1) = !xor (decide (Odd p)) (xor n κ) := by
  by_cases h0 : p + 1 = m
  · have : κ = true ∧ n = true := by
      rcases h with h | h | h
      · obtain ⟨k, hk⟩ := hm
        omega
      · omega
      · exact h.2
    obtain ⟨rfl, rfl⟩ := this
    have ho : Odd p := by
      obtain ⟨k, hk⟩ := hm
      exact ⟨k - 1, by omega⟩
    have hm0 : m ≠ 0 := by omega
    simp [S6sBit, h0, ho, hm0]
  · unfold S6sBit
    simp only [Nat.succ_ne_zero, h0, ↓reduceIte, show p + 1 ≠ p by omega]
    rcases Nat.even_or_odd p with ho | ho
    · cases n <;> cases κ <;> simp [ho, Nat.not_odd_iff_even.mpr ho, parity_simps]
    · cases n <;> cases κ <;> simp [ho, parity_simps]

theorem row_bit_zero : (S6sRow l r n κ).bit 0 = n :=
  bit_zero (κ := κ) (p := l.idxOf r) (m := l.length)

theorem row_bit_last (hr : r ∈ l) : (S6sRow l r n κ).bit l.length = false :=
  bit_last (n := n) (κ := κ) (p := l.idxOf r) (List.length_pos_of_mem hr)

theorem row_bit_before (hr : r ∈ l) (hm : Even l.length)
    (h : S6Place n κ (l.idxOf r) l.length) :
    (S6sRow l r n κ).bit (l.idxOf r) = xor (decide (Odd (l.idxOf r))) (xor n κ) :=
  bit_before (List.idxOf_lt_length_iff.mpr hr) hm h

theorem row_bit_after (hm : Even l.length)
    (h : S6Place n κ (l.idxOf r) l.length) :
    (S6sRow l r n κ).bit (l.idxOf r + 1) = !xor (decide (Odd (l.idxOf r))) (xor n κ) :=
  bit_after hm h

/-! ## Colours -/

theorem col_before (hl : l.Nodup) (hr : r ∈ l) (j : ℕ) (hj : j ≤ l.idxOf r) :
    (S6sRow l r n κ).col j = !xor (decide (Odd j)) n := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  unfold S6Row.col
  rw [idx_eq hl hr j (by omega)]
  simp only [hj, ↓reduceIte, S6sRow]
  by_cases ho : Odd j <;> cases n <;> simp [ho, parity_simps]

theorem col_after (hl : l.Nodup) (hr : r ∈ l) (j : ℕ) (hj : l.idxOf r < j) (hj' : j ≤ l.length) :
    (S6sRow l r n κ).col j = xor (decide (Odd j)) n := by
  unfold S6Row.col
  rw [idx_eq hl hr j hj']
  simp only [hj.not_ge, ↓reduceIte, S6sRow, show j - 1 + 1 = j by omega]
  by_cases ho : Odd j <;> cases n <;> simp [ho, parity_simps]

/-! ## The four possible tips -/

theorem tipCol_zero (hl : l.Nodup) (hr : r ∈ l) (h : 0 < l.idxOf r) :
    (S6sRow l r n κ).tipCol 0 = !n := by
  have hi := (isInit_iff (n := n) (κ := κ) hl hr 0).mpr (Or.inl ⟨rfl, h⟩)
  simp only [S6Row.tipCol, S6Row.tipRank, hi, ↓reduceIte]
  rw [col_before hl hr 0 h.le]
  simp

theorem tipCol_before (hl : l.Nodup) (hr : r ∈ l) (h : 0 < l.idxOf r) :
    (S6sRow l r n κ).tipCol (l.idxOf r) = xor (decide (Odd (l.idxOf r))) n := by
  have hi : ¬ (S6sRow l r n κ).isInit (l.idxOf r) = true := by
    rw [isInit_iff hl hr]
    omega
  simp only [S6Row.tipCol, S6Row.tipRank, hi]
  rw [ite_eq_right_of_eq_false _ _ (by simp), col_before hl hr _ (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, l.idxOf r = k + 1 := ⟨l.idxOf r - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  by_cases ho : Odd k <;> simp [ho, parity_simps]

theorem tipCol_after (hl : l.Nodup) (hr : r ∈ l) (h : l.idxOf r + 1 < l.length) :
    (S6sRow l r n κ).tipCol (l.idxOf r + 1) = !xor (decide (Odd (l.idxOf r))) n := by
  have hi := (isInit_iff (n := n) (κ := κ) hl hr (l.idxOf r + 1)).mpr (Or.inr ⟨rfl, h⟩)
  simp only [S6Row.tipCol, S6Row.tipRank, hi, ↓reduceIte]
  rw [col_after hl hr _ (by omega) (by omega)]
  by_cases ho : Odd (l.idxOf r) <;> simp [ho, parity_simps]

theorem tipCol_last (hl : l.Nodup) (hr : r ∈ l) (hm : Even l.length)
    (h : l.idxOf r + 1 < l.length) :
    (S6sRow l r n κ).tipCol l.length = !n := by
  have hi : ¬ (S6sRow l r n κ).isInit l.length = true := by
    rw [isInit_iff hl hr]
    omega
  simp only [S6Row.tipCol, S6Row.tipRank, hi]
  rw [ite_eq_right_of_eq_false _ _ (by simp), col_after hl hr _ (by omega) (by omega)]
  have ho : Odd (l.length - 1) := by
    obtain ⟨k, hk⟩ := hm
    exact ⟨k - 1, by omega⟩
  simp [ho]

/-! ## Counting tips -/

theorem card_pair_filter {a b : ℕ} (hab : a ≠ b) (P : ℕ → Bool) :
    (({a, b} : Finset ℕ).filter fun g ↦ P g = true).card = (P a).toNat + (P b).toNat := by
  rw [Finset.filter_insert, Finset.filter_singleton]
  cases P a <;> cases P b <;> simp [hab]

theorem mem_ite_empty (c : Prop) [Decidable c] (A : Finset ℕ) (g : ℕ) :
    g ∈ (if c then A else ∅) ↔ c ∧ g ∈ A := by
  split_ifs with h <;> simp [h]

/-- The number of tips with a property. -/
theorem count_eq (hl : l.Nodup) (hr : r ∈ l) (P : ℕ → Bool) :
    (S6sRow l r n κ).count P =
      (if 0 < l.idxOf r then (P 0).toNat + (P (l.idxOf r)).toNat else 0) +
      (if l.idxOf r + 1 < l.length then (P (l.idxOf r + 1)).toNat + (P l.length).toNat
        else 0) := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  have hset : ((Finset.range (l.length + 1)).filter
      fun g ↦ ((S6sRow l r n κ).isTip g && P g) = true) =
      ((if 0 < l.idxOf r then {0, l.idxOf r} else ∅ : Finset ℕ).filter fun g ↦ P g = true) ∪
      ((if l.idxOf r + 1 < l.length then {l.idxOf r + 1, l.length} else ∅ : Finset ℕ).filter
        fun g ↦ P g = true) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Bool.and_eq_true,
      isTip_iff hl hr]
    by_cases hP : P g = true
    · simp only [hP, and_true, mem_ite_empty, Finset.mem_insert, Finset.mem_singleton]
      omega
    · simp [hP]
  change ((Finset.range (l.length + 1)).filter
    fun g ↦ ((S6sRow l r n κ).isTip g && P g) = true).card = _
  rw [hset, Finset.card_union_of_disjoint]
  · congr 1
    · split_ifs with h
      · exact card_pair_filter (by omega) P
      · simp
    · split_ifs with h
      · exact card_pair_filter (by omega) P
      · simp
  · rw [Finset.disjoint_left]
    intro g h1 h2
    have h1 := (Finset.mem_filter.mp h1).1
    have h2 := (Finset.mem_filter.mp h2).1
    split_ifs at h1 h2 <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h1 h2
    omega

/-! ## The table -/

/-- The four counts of a row in terms of the parity of the rank of `r`. -/
theorem counts (hl : l.Nodup) (hr : r ∈ l) (hm : Even l.length)
    (h : S6Place n κ (l.idxOf r) l.length) :
    ((2 * ((S6sRow l r n κ).f1 : ℤ) - (S6sRow l r n κ).f + 4 * (S6sRow l r n κ).q0 -
        4 * (S6sRow l r n κ).q1 = if κ then 6 else -2)) ∧
    (S6sRow l r n κ).f1 + 3 * (S6sRow l r n κ).q0 =
      S6kval n κ (l.idxOf r) l.length + (S6sRow l r n κ).q1 := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  have b0 : (S6sRow l r n κ).bit 0 = n := row_bit_zero
  have b1 : (S6sRow l r n κ).bit (l.idxOf r) = _ := row_bit_before hr hm h
  have b2 : (S6sRow l r n κ).bit (l.idxOf r + 1) = _ := row_bit_after hm h
  have b3 : (S6sRow l r n κ).bit l.length = false := row_bit_last hr
  simp only [S6Row.f, S6Row.f1, S6Row.q0, S6Row.q1, count_eq hl hr, b0, b1, b2, b3]
  have ho : l.idxOf r + 1 = l.length → Odd (l.idxOf r) := by
    intro h1
    obtain ⟨k, hk⟩ := hm
    exact ⟨k - 1, by omega⟩
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, rfl, rfl⟩
  · have h2 : l.idxOf r + 1 < l.length := by
      obtain ⟨k, hk⟩ := hm
      omega
    rw [tipCol_after hl hr h2, tipCol_last hl hr hm h2]
    have h3 : 1 < l.length := by omega
    simp only [h1, S6kval]
    cases n <;> simp [h3]
  · rw [tipCol_after hl hr h2, tipCol_last hl hr hm h2, tipCol_zero hl hr h1,
      tipCol_before hl hr h1]
    simp only [h1, h2, h1.ne', h2.ne, S6kval]
    by_cases ho : Odd (l.idxOf r) <;> cases n <;> cases κ <;> simp [ho]
  · have h2 : 0 < l.idxOf r := (ho h1).pos
    rw [tipCol_zero hl hr h2, tipCol_before hl hr h2]
    simp [h1, h2, S6kval, ho h1]

/-! ## Portions and costs -/

theorem portion_before (hl : l.Nodup) (hr : r ∈ l) (h : 0 < l.idxOf r) :
    (S6sRow l r n κ).IsPortion 0 (l.idxOf r) := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  refine ⟨h, hp.le, fun j _ h2 ↦ ?_, (isInit_iff hl hr 0).mpr (Or.inl ⟨rfl, h⟩),
    (isFin_iff hl hr _).mpr (Or.inl ⟨rfl, h⟩)⟩
  rw [ord_eq hl hr, decide_eq_true_eq]
  omega

theorem portion_after (hl : l.Nodup) (hr : r ∈ l) (h : l.idxOf r + 1 < l.length) :
    (S6sRow l r n κ).IsPortion (l.idxOf r + 1) l.length := by
  refine ⟨h, le_rfl, fun j _ h2 ↦ ?_, (isInit_iff hl hr _).mpr (Or.inr ⟨rfl, h⟩),
    (isFin_iff hl hr _).mpr (Or.inr ⟨rfl, h⟩)⟩
  rw [ord_eq hl hr, decide_eq_true_eq]
  omega

theorem gapCost_eq_zero (hl : l.Nodup) (hr : r ∈ l) (ζ : ι → Bool) (g : ℕ)
    (h : (g = 0 ∧ l.idxOf r = 0) ∨ (g = l.length ∧ l.idxOf r + 1 = l.length)) :
    (S6sRow l r n κ).gapCost ζ g = 0 := by
  have h1 : ¬ (S6sRow l r n κ).isInner g = true := by
    simp only [S6Row.isInner, ord_eq hl hr, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h2 : ¬ (S6sRow l r n κ).isTip g = true := by
    rw [isTip_iff hl hr]
    omega
  simp [S6Row.gapCost, h1, h2]

theorem rowCost_eq (hl : l.Nodup) (hr : r ∈ l) (ζ : ι → Bool) :
    (S6sRow l r n κ).rowCost ζ =
      (if 0 < l.idxOf r then (S6sRow l r n κ).cost ζ 0 (l.idxOf r) else 0) +
      (if l.idxOf r + 1 < l.length then (S6sRow l r n κ).cost ζ (l.idxOf r + 1) l.length
        else 0) := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  have hset : Finset.range (l.length + 1) =
      Finset.Icc 0 (l.idxOf r) ∪ Finset.Icc (l.idxOf r + 1) l.length := by
    ext g
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.Icc 0 (l.idxOf r)) (Finset.Icc (l.idxOf r + 1) l.length) := by
    rw [Finset.disjoint_left]
    intro g
    simp only [Finset.mem_Icc]
    omega
  have h0 : (S6sRow l r n κ).rowCost ζ = (S6sRow l r n κ).cost ζ 0 (l.idxOf r) +
      (S6sRow l r n κ).cost ζ (l.idxOf r + 1) l.length := by
    unfold S6Row.rowCost S6Row.cost
    rw [← Finset.sum_union hd, ← hset]
    rfl
  rw [h0]
  congr 1
  · split_ifs with h
    · rfl
    · have h1 : l.idxOf r = 0 := by omega
      rw [h1]
      simp [S6Row.cost, gapCost_eq_zero hl hr ζ 0 (Or.inl ⟨rfl, h1⟩)]
  · split_ifs with h
    · rfl
    · have h1 : l.idxOf r + 1 = l.length := by omega
      rw [h1]
      simp [S6Row.cost, gapCost_eq_zero hl hr ζ l.length (Or.inr ⟨rfl, h1⟩)]

/-! ## Currents -/

theorem value_ne (k : ℕ) (b : Bool) : (-1 : ZMod 5) ^ k * (2 + 2 * if b then 1 else 0) ≠ 0 := by
  rcases neg_one_pow_eq_or (ZMod 5) k with h | h <;> rw [h] <;> cases b <;> decide

theorem cur_zero : (S6sRow l r n κ).cur 0 = S6lo n := by
  simp only [S6sRow, bit_zero, Nat.zero_le, ↓reduceIte]
  cases n <;> decide

theorem cur_last (hr : r ∈ l) (hm : Even l.length) :
    (S6sRow l r n κ).cur l.length = S6hi n := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  have ho : Odd (l.length - 1) := by
    obtain ⟨k, hk⟩ := hm
    exact ⟨k - 1, by omega⟩
  simp only [S6sRow, bit_last (show 0 < l.length by omega), hp.not_ge, ↓reduceIte, pow_add,
    ho.neg_one_pow]
  cases n <;> decide

theorem cur_step (hr : r ∈ l) (hm : Even l.length) (h : S6Place n κ (l.idxOf r) l.length) :
    (S6sRow l r n κ).cur (l.idxOf r + 1) - (S6sRow l r n κ).cur (l.idxOf r) =
      (if κ then -2 else 2) := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  simp only [S6sRow, bit_before hp hm h, bit_after hm h, le_refl, ↓reduceIte,
    show ¬ l.idxOf r + 1 ≤ l.idxOf r by omega, Nat.add_sub_cancel, pow_add]
  by_cases ho : Odd (l.idxOf r)
  · rw [ho.neg_one_pow]
    simp only [ho]
    cases n <;> cases κ <;> decide
  · rw [(Nat.not_odd_iff_even.mp ho).neg_one_pow]
    simp only [ho]
    cases n <;> cases κ <;> decide

/-! ## The conditions (T3) and (T5) -/

theorem valid (hl : l.Nodup) (hr : r ∈ l) (hm : Even l.length)
    (h : S6Place n κ (l.idxOf r) l.length) (s : ι) (h1 : S6D1 l r n κ) (h2 : S6D2 l s r n κ) :
    (S6sRow l r n κ).Valid s := by
  have hp := List.idxOf_lt_length_iff.mpr hr
  have b0 : (S6sRow l r n κ).bit 0 = n := row_bit_zero
  have b1 : (S6sRow l r n κ).bit (l.idxOf r) = _ := row_bit_before hr hm h
  have b2 : (S6sRow l r n κ).bit (l.idxOf r + 1) = _ := row_bit_after hm h
  have b3 : (S6sRow l r n κ).bit l.length = false := row_bit_last hr
  refine ⟨fun g _ _ ↦ value_ne _ _, fun g hg _ ↦ ?_, ?_, ?_⟩
  · rw [S6Row.value, idx_eq hl hr g hg]
    rfl
  · rintro j ⟨⟨hi, hbi⟩, hf, hbf⟩
    rw [isInit_iff hl hr] at hi
    rw [isFin_iff hl hr] at hf
    rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩
    · obtain rfl : j = 0 := by omega
      rw [b0] at hbi
      rw [hf, b1, ← hf] at hbf
      subst hbi
      cases κ
      · simp at hbf
      · exact h1 rfl rfl hf.symm
    · rw [hf, b3] at hbf
      exact Bool.false_ne_true hbf
  · intro j hs hc
    rw [Bool.eq_false_iff]
    intro hsel
    simp only [S6Row.selAt, Bool.or_eq_true, Bool.and_eq_true] at hsel
    have hs' : l[j]? = some s := hs
    rcases hsel with ⟨hi, hb⟩ | ⟨hf, hb⟩
    · rw [isInit_iff hl hr] at hi
      rcases hi with ⟨rfl, -⟩ | ⟨rfl, hj⟩
      · rw [b0] at hb
        rw [col_before hl hr 0 (Nat.zero_le _), hb] at hc
        simp at hc
      · rw [b2] at hb
        rw [col_after hl hr _ (by omega) hj.le] at hc
        have key : κ = false ∧ Even (l.idxOf r + n.toNat) := by
          revert hb hc
          rcases Nat.even_or_odd (l.idxOf r) with ho | ho
          · cases n <;> cases κ <;> simp [ho, Nat.not_odd_iff_even.mpr ho, parity_simps]
          · cases n <;> cases κ <;> simp [ho, parity_simps]
        exact (h2 key.1).2 key.2 hs'
    · rw [isFin_iff hl hr] at hf
      rcases hf with ⟨hf, -⟩ | ⟨hf, -⟩
      · rw [hf, b1] at hb
        rw [col_before hl hr j (by omega)] at hc
        have key : κ = false ∧ Odd (l.idxOf r + n.toNat) := by
          rw [← hf] at hb ⊢
          revert hb hc
          by_cases ho : Odd j <;> cases n <;> cases κ <;> simp [ho, parity_simps]
        refine (h2 key.1).1 (by omega) key.2 ?_
        rw [← hf, Nat.add_sub_cancel]
        exact hs'
      · rw [hf, b3] at hb
        exact Bool.false_ne_true hb

/-- One row of a test that omits only `r`: the table `eq:pos:rows` with the portions, costs and
currents, and the conditions (T3), (T5). -/
theorem s6TableStatement : S6TableStatement := by
  intro ι _ l r n κ hl hr hm _ h
  have hp := List.idxOf_lt_length_iff.mpr hr
  have b0 : (S6sRow l r n κ).bit 0 = n := row_bit_zero
  have b1 : (S6sRow l r n κ).bit (l.idxOf r) = _ := row_bit_before hr hm h
  have b2 : (S6sRow l r n κ).bit (l.idxOf r + 1) = _ := row_bit_after hm h
  have b3 : (S6sRow l r n κ).bit l.length = false := row_bit_last hr
  obtain ⟨c1, c2⟩ := counts hl hr hm h
  refine ⟨c1, c2, fun h0 ↦ ⟨portion_before hl hr h0, ?_, ?_⟩,
    fun h0 ↦ ⟨portion_after hl hr h0, ?_, ?_⟩, rowCost_eq hl hr, cur_zero, cur_last hr hm,
    cur_step hr hm h, fun s _ h1 h2 ↦ valid hl hr hm h s h1 h2⟩
  · rw [S6Row.pref, tipCol_zero hl hr h0, b0]
    cases n <;> rfl
  · rw [S6Row.pref, tipCol_before hl hr h0, b1]
    cases decide (Odd (l.idxOf r)) <;> cases n <;> cases κ <;> rfl
  · rw [S6Row.pref, tipCol_after hl hr h0, b2]
    cases decide (Odd (l.idxOf r)) <;> cases n <;> cases κ <;> rfl
  · rw [S6Row.pref, tipCol_last hl hr hm h0, b3]
    cases n <;> rfl

end S6Tab
end SignedPermutationSnarks
end GraphPuzzles
