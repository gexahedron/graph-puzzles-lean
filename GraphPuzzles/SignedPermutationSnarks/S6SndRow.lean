module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Second test of Lemma 6.7: general facts on rows, and the two rows of the test

`ShapeA R p m`: the ordinary ranks are `0, …, p - 1` and `p + 1, …, m - 2`.
`ShapeB R m`: the ordinary ranks are `0, …, m - 3`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Snd

variable {ι : Type} [DecidableEq ι]

/-! ## General facts -/

theorem ord_eq (R : S6Row ι) {t q : ι} {a b : ℕ} (hn : R.l.Nodup) (hom : R.om = {t, q})
    (ht : R.l[a]? = some t) (hq : R.l[b]? = some q) (j : ℕ) :
    R.ord j = decide (j < R.l.length ∧ j ≠ a ∧ j ≠ b) := by
  unfold S6Row.ord
  by_cases hj : j < R.l.length
  · obtain ⟨ha, ht⟩ := List.getElem?_eq_some_iff.mp ht
    obtain ⟨hb, hq⟩ := List.getElem?_eq_some_iff.mp hq
    rw [List.getElem?_eq_getElem hj]
    subst ht hq
    simp [hom, hj, hn.getElem_inj_iff]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hj]

theorem idx_succ (R : S6Row ι) (g : ℕ) :
    R.idx (g + 1) = R.idx g + if R.ord g = true then 1 else 0 := by
  unfold S6Row.idx
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem idx_zero (R : S6Row ι) : R.idx 0 = 0 := by simp [S6Row.idx]

/-- Counting the tips in a set that contains all of them. -/
theorem count_eq (R : S6Row ι) (S : Finset ℕ) (hS : ∀ g ∈ S, g ≤ R.l.length)
    (h : ∀ g, R.isTip g = decide (g ∈ S)) (P : ℕ → Bool) :
    R.count P = ∑ g ∈ S, (P g).toNat := by
  unfold S6Row.count
  have : (Finset.range (R.l.length + 1)).filter (fun g ↦ (R.isTip g && P g) = true) =
      S.filter fun g ↦ P g = true := by
    ext g
    have := hS g
    simp only [Finset.mem_filter, Finset.mem_range, h, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨by have := this h.1; omega, h⟩
  rw [this, Finset.card_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  cases P g <;> simp

/-! ## The first row -/

/-- The first row of the second test. -/
structure ShapeA (R : S6Row ι) (p m : ℕ) : Prop where
  len : R.l.length = m
  oddm : Odd m
  pos : 0 < p
  lt : p + 2 < m
  d : R.d = true
  ord : ∀ j, R.ord j = decide (j ≠ p ∧ j + 1 < m)
  bit : ∀ g, R.bit g = decide ((g = p ∧ p % 2 = 1) ∨ (g = p + 1 ∧ p % 2 = 0))

namespace ShapeA

variable {R : S6Row ι} {p m : ℕ} (h : ShapeA R p m)
include h

theorem idx (g : ℕ) (hg : g < m) : R.idx g = if g ≤ p then g else g - 1 := by
  induction g with
  | zero => simp [idx_zero]
  | succ g ih =>
    rw [idx_succ, ih (by omega), h.ord]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

theorem isInit (g : ℕ) : R.isInit g = decide (g = 0 ∨ g = p + 1) := by
  have h1 := h.pos
  have h2 := h.lt
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isInit, h.ord, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem isFin (g : ℕ) : R.isFin g = decide (g = p ∨ g + 1 = m) := by
  have h1 := h.pos
  have h2 := h.lt
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isFin, h.ord, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem isInner (g : ℕ) :
    R.isInner g = decide (0 < g ∧ g ≠ p ∧ g ≠ p + 1 ∧ g + 1 < m) := by
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isInner, h.ord, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem isTip (g : ℕ) : R.isTip g = decide (g ∈ ({0, p, p + 1, m - 1} : Finset ℕ)) := by
  have h2 := h.lt
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isTip, h.isInit, h.isFin, Bool.or_eq_true, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem col (j : ℕ) (hj : j < m) :
    R.col j = decide ((if j ≤ p then j else j - 1) % 2 = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [S6Row.col, h.idx j hj, h.d, decide_eq_true_eq, Bool.toNat_true, Nat.odd_iff]
  omega

theorem tipCol_zero : R.tipCol 0 = false := by
  have h2 := h.lt
  simp [S6Row.tipCol, S6Row.tipRank, h.isInit, h.col 0 (by omega)]

theorem tipCol_p : R.tipCol p = decide (p % 2 = 0) := by
  have h1 := h.pos
  have h2 := h.lt
  have : ¬ (p = 0 ∨ p = p + 1) := by omega
  rw [Bool.eq_iff_iff]
  simp only [S6Row.tipCol, S6Row.tipRank, h.isInit, decide_eq_true_eq, this, ↓reduceIte,
    h.col (p - 1) (by omega)]
  split_ifs <;> omega

theorem tipCol_succ : R.tipCol (p + 1) = decide (p % 2 = 1) := by
  have h2 := h.lt
  simp [S6Row.tipCol, S6Row.tipRank, h.isInit, h.col (p + 1) (by omega)]

theorem tipCol_last : R.tipCol (m - 1) = false := by
  have h1 := h.pos
  have h2 := h.lt
  have h3 := Nat.odd_iff.mp h.oddm
  have : ¬ (m - 1 = 0 ∨ m - 1 = p + 1) := by omega
  rw [Bool.eq_false_iff, Ne]
  simp only [S6Row.tipCol, S6Row.tipRank, h.isInit, decide_eq_true_eq, this, ↓reduceIte,
    h.col (m - 1 - 1) (by omega)]
  split_ifs <;> omega

theorem bit_zero : R.bit 0 = false := by
  have h1 := h.pos
  rw [h.bit, decide_eq_false_iff_not]; omega

theorem bit_p : R.bit p = decide (p % 2 = 1) := by
  rw [h.bit, decide_eq_decide]; omega

theorem bit_succ : R.bit (p + 1) = decide (p % 2 = 0) := by
  rw [h.bit, decide_eq_decide]; omega

theorem bit_last : R.bit (m - 1) = false := by
  have h2 := h.lt
  rw [h.bit, decide_eq_false_iff_not]; omega

theorem pref_zero : R.pref 0 = false := by simp [S6Row.pref, h.tipCol_zero, h.bit_zero]

theorem pref_p : R.pref p = true := by
  rcases Nat.mod_two_eq_zero_or_one p with e | e <;>
    simp [S6Row.pref, h.tipCol_p, h.bit_p, e]

theorem pref_succ : R.pref (p + 1) = true := by
  rcases Nat.mod_two_eq_zero_or_one p with e | e <;>
    simp [S6Row.pref, h.tipCol_succ, h.bit_succ, e]

theorem pref_last : R.pref (m - 1) = false := by simp [S6Row.pref, h.tipCol_last, h.bit_last]

theorem count (P : ℕ → Bool) : R.count P =
    (P 0).toNat + ((P p).toNat + ((P (p + 1)).toNat + (P (m - 1)).toNat)) := by
  have h1 := h.pos
  have h2 := h.lt
  have h3 := h.len
  rw [count_eq R {0, p, p + 1, m - 1} (by simp; omega) h.isTip, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem counts : R.f = 4 ∧ R.f1 = 1 ∧ R.q0 = 1 ∧ R.q1 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one p with e | e <;>
    simp [S6Row.f, S6Row.f1, S6Row.q0, S6Row.q1, h.count, h.tipCol_zero, h.tipCol_p,
      h.tipCol_succ, h.tipCol_last, h.bit_zero, h.bit_p, h.bit_succ, h.bit_last, e]

theorem portion₁ : R.IsPortion 0 p := by
  have h1 := h.pos
  have h2 := h.lt
  refine ⟨h1, by rw [h.len]; omega, fun j _ hj ↦ ?_, by simp [h.isInit], by simp [h.isFin]⟩
  rw [h.ord, decide_eq_true_eq]; omega

theorem portion₂ : R.IsPortion (p + 1) (m - 1) := by
  have h2 := h.lt
  refine ⟨by omega, by rw [h.len]; omega, fun j hj hj' ↦ ?_, by simp [h.isInit], ?_⟩
  · rw [h.ord, decide_eq_true_eq]; omega
  · rw [h.isFin, decide_eq_true_eq]; omega

theorem rowCost (ζ : ι → Bool) : R.rowCost ζ = R.cost ζ 0 p + R.cost ζ (p + 1) (m - 1) := by
  have h2 := h.lt
  have hm : R.gapCost ζ m = 0 := by
    have : m ∉ ({0, p, p + 1, m - 1} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    simp [S6Row.gapCost, h.isInner, h.isTip, this]
  unfold S6Row.rowCost S6Row.cost
  rw [h.len, Finset.sum_range_succ, hm, add_zero, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext g
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro g
    simp only [Finset.mem_Icc]
    omega

theorem selAt (j : ℕ) (hj : R.selAt j = true) :
    (j = p + 1 ∧ p % 2 = 0) ∨ (j + 1 = p ∧ p % 2 = 1) := by
  have h2 := h.lt
  simp only [S6Row.selAt, h.isInit, h.isFin, h.bit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hj
  omega

theorem valid (s : ι) (hne : ∀ g, g ≤ m → R.cur g ≠ 0)
    (hcur : ∀ g, g < m → R.cur g = R.value (R.idx g) (R.bit g)) : R.Valid s where
  cur_ne g hg _ := hne g (h.len ▸ hg)
  cur_tip g _ ht := by
    have h2 := h.lt
    simp only [h.isTip, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at ht
    exact hcur g (by omega)
  two j := by
    have h2 := h.lt
    simp only [h.isInit, h.isFin, h.bit, decide_eq_true_eq]
    omega
  atS j hj hc := by
    have h2 := h.lt
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    rw [h.len] at hl
    rw [h.col j hl, decide_eq_true_eq] at hc
    rw [Bool.eq_false_iff]
    intro hs
    have := h.selAt j hs
    split_ifs at hc <;> omega

end ShapeA

/-! ## The second row -/

/-- The second row of the second test. -/
structure ShapeB (R : S6Row ι) (m : ℕ) : Prop where
  len : R.l.length = m
  oddm : Odd m
  five : 5 ≤ m
  d : R.d = true
  ord : ∀ j, R.ord j = decide (j + 2 < m)
  bit : ∀ g, R.bit g = decide (g + 2 = m)

namespace ShapeB

variable {R : S6Row ι} {m : ℕ} (h : ShapeB R m)
include h

theorem idx (g : ℕ) (hg : g + 2 ≤ m) : R.idx g = g := by
  induction g with
  | zero => simp [idx_zero]
  | succ g ih =>
    rw [idx_succ, ih (by omega), h.ord]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

theorem isInit (g : ℕ) : R.isInit g = decide (g = 0) := by
  have h2 := h.five
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isInit, h.ord, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem isFin (g : ℕ) : R.isFin g = decide (g + 2 = m) := by
  have h2 := h.five
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isFin, h.ord, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem isInner (g : ℕ) : R.isInner g = decide (0 < g ∧ g + 2 < m) := by
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isInner, h.ord, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem isTip (g : ℕ) : R.isTip g = decide (g ∈ ({0, m - 2} : Finset ℕ)) := by
  have h2 := h.five
  rw [Bool.eq_iff_iff]
  simp only [S6Row.isTip, h.isInit, h.isFin, Bool.or_eq_true, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem col (j : ℕ) (hj : j + 2 < m) : R.col j = decide (j % 2 = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [S6Row.col, h.idx j hj.le, h.d, decide_eq_true_eq, Bool.toNat_true, Nat.odd_iff]
  omega

theorem tipCol_zero : R.tipCol 0 = false := by
  have h2 := h.five
  simp [S6Row.tipCol, S6Row.tipRank, h.isInit, h.col 0 (by omega)]

theorem tipRank_last : R.tipRank (m - 2) = m - 3 := by
  have h2 := h.five
  have : ¬ (m - 2 = 0) := by omega
  simp only [S6Row.tipRank, h.isInit, decide_eq_true_eq, this, ↓reduceIte]
  omega

theorem tipCol_last : R.tipCol (m - 2) = false := by
  have h2 := h.five
  have h3 := Nat.odd_iff.mp h.oddm
  rw [S6Row.tipCol, h.tipRank_last, h.col _ (by omega), decide_eq_false_iff_not]
  omega

theorem bit_zero : R.bit 0 = false := by
  have h2 := h.five
  rw [h.bit, decide_eq_false_iff_not]; omega

theorem bit_last : R.bit (m - 2) = true := by
  have h2 := h.five
  rw [h.bit, decide_eq_true_eq]; omega

theorem pref_zero : R.pref 0 = false := by simp [S6Row.pref, h.tipCol_zero, h.bit_zero]

theorem pref_last : R.pref (m - 2) = true := by simp [S6Row.pref, h.tipCol_last, h.bit_last]

theorem count (P : ℕ → Bool) : R.count P = (P 0).toNat + (P (m - 2)).toNat := by
  have h2 := h.five
  have h3 := h.len
  rw [count_eq R {0, m - 2} (by simp; omega) h.isTip, Finset.sum_insert, Finset.sum_singleton]
  simp only [Finset.mem_singleton]; omega

theorem counts : R.f = 2 ∧ R.f1 = 0 ∧ R.q0 = 1 ∧ R.q1 = 0 := by
  simp [S6Row.f, S6Row.f1, S6Row.q0, S6Row.q1, h.count, h.tipCol_zero, h.tipCol_last,
    h.bit_zero, h.bit_last]

theorem portion : R.IsPortion 0 (m - 2) := by
  have h2 := h.five
  refine ⟨by omega, by rw [h.len]; omega, fun j _ hj ↦ ?_, by simp [h.isInit], ?_⟩
  · rw [h.ord, decide_eq_true_eq]; omega
  · rw [h.isFin, decide_eq_true_eq]; omega

theorem rowCost (ζ : ι → Bool) : R.rowCost ζ = R.cost ζ 0 (m - 2) := by
  have h2 := h.five
  unfold S6Row.rowCost S6Row.cost
  rw [h.len]
  symm
  refine Finset.sum_subset (fun g ↦ ?_) fun g hg hg' ↦ ?_
  · simp only [Finset.mem_range, Finset.mem_Icc]; omega
  · simp only [Finset.mem_range, Finset.mem_Icc] at hg hg'
    have h3 : ¬ (0 < g ∧ g + 2 < m) := by omega
    have h4 : g ∉ ({0, m - 2} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    simp [S6Row.gapCost, h.isInner, h.isTip, h3, h4]

theorem valid (s : ι) (hne : ∀ g, g ≤ m → R.cur g ≠ 0) (h0 : R.cur 0 = R.value 0 false)
    (h1 : R.cur (m - 2) = R.value (m - 2) true) : R.Valid s where
  cur_ne g hg _ := hne g (h.len ▸ hg)
  cur_tip g _ ht := by
    have h2 := h.five
    simp only [h.isTip, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [h0, idx_zero, h.bit_zero]
    · rw [h1, h.idx _ (by omega), h.bit_last]
  two j := by
    have h2 := h.five
    simp only [h.isInit, h.isFin, h.bit, decide_eq_true_eq]
    omega
  atS j _ hc := by
    have h2 := h.five
    have h3 := Nat.odd_iff.mp h.oddm
    rw [Bool.eq_false_iff]
    intro hs
    simp only [S6Row.selAt, h.isInit, h.isFin, h.bit, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hs
    rw [h.col j (by omega), decide_eq_true_eq] at hc
    omega

end ShapeB

end S6Snd
end SignedPermutationSnarks
end GraphPuzzles
