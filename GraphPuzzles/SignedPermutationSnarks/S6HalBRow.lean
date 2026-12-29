module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The payments of Lemma 6.6: one row

`rowCost_eq` counts the tips and the row edges of one row of a test. Together with the count over
the spoke paths in `S6HalBMain.lean` it replaces the weighted degree count of the paper.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6HalB

/-- The sign of a vertex of colour `c`: `1` for the colour `0` and `-1` for the colour `1`,
counted only if `z` holds (the vertex is in the set `X`). -/
def wt (c z : Bool) : ℤ := if z = true then (if c = true then -1 else 1) else 0

variable {ι : Type} [DecidableEq ι] (R : S6Row ι)

theorem ord_lt {j : ℕ} (h : R.ord j = true) : j < R.l.length := by
  by_contra hj
  have : R.l[j]? = none := List.getElem?_eq_none (by omega)
  simp [S6Row.ord, this] at h

theorem idx_succ {j : ℕ} (h : R.ord j = true) : R.idx (j + 1) = R.idx j + 1 := by
  unfold S6Row.idx
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [h]

/-- Consecutive row vertices of a portion have different colours. -/
theorem col_succ {j : ℕ} (h : R.ord j = true) : R.col (j + 1) = !R.col j := by
  unfold S6Row.col
  rw [idx_succ R h]
  by_cases h1 : Odd (R.idx j + 1 + R.d.toNat)
  · have h2 : ¬ Odd (R.idx j + 1 + 1 + R.d.toNat) := by
      rw [Nat.odd_iff] at h1 ⊢; omega
    simp [h1, h2]
  · have h2 : Odd (R.idx j + 1 + 1 + R.d.toNat) := by
      rw [Nat.odd_iff] at h1 ⊢; omega
    simp [h1, h2]

theorem count_eq (P : ℕ → Bool) : (R.count P : ℤ) =
    ∑ g ∈ Finset.range (R.l.length + 1), if (R.isTip g && P g) = true then (1 : ℤ) else 0 := by
  unfold S6Row.count
  rw [Finset.card_filter]
  push_cast
  rfl

/-- The part of the count at one gap. -/
theorem gap_eq (ζ : ι → Bool) (g : ℕ)
    (hedge : ∀ j, R.ord j = true → R.ord (j + 1) = true →
      wt (R.col j) (R.valAt ζ j) + wt (R.col (j + 1)) (R.valAt ζ (j + 1)) =
        if R.valAt ζ j ≠ R.valAt ζ (j + 1) then 1 else 0)
    (hsel : R.sel g = true → R.valAt ζ (R.tipRank g) = R.pref g) :
    (R.gapCost ζ g : ℤ) + (if (R.isTip g && (R.bit g && !R.tipCol g)) = true then 1 else 0) =
      (if 0 < g ∧ R.ord (g - 1) = true then wt (R.col (g - 1)) (R.valAt ζ (g - 1)) else 0) +
      (if R.ord g = true then wt (R.col g) (R.valAt ζ g) else 0) +
      (if (R.isTip g && R.tipCol g) = true then 1 else 0) -
      (if (R.isTip g && (R.bit g && R.tipCol g)) = true then 1 else 0) := by
  have key : ∀ c b z : Bool, (b = true → z = xor c b) →
      ((if xor c b ≠ z then 1 else 0 : ℕ) : ℤ) + (if (b && !c) = true then 1 else 0) =
        wt c z + (if c = true then 1 else 0) - (if (b && c) = true then 1 else 0) := by
    decide
  by_cases h1 : R.ord g = true
  · by_cases h2 : 0 < g ∧ R.ord (g - 1) = true
    · obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by omega⟩
      have h3 : R.ord j = true := h2.2
      have := hedge j h3 h1
      simp [S6Row.gapCost, S6Row.isInner, S6Row.isTip, S6Row.isInit, S6Row.isFin, h1, h3, this]
    · have hi : R.isInit g = true := by
        simp only [S6Row.isInit, h1, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
          Bool.not_eq_true']
        by_cases h0 : g = 0
        · exact Or.inl h0
        · exact Or.inr (by simpa [Nat.pos_of_ne_zero h0] using h2)
      have hin : R.isInner g = false := by
        by_contra hc
        simp only [S6Row.isInner, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact h2 hc.1
      have hr : R.tipRank g = g := by simp [S6Row.tipRank, hi]
      have ht : R.isTip g = true := by simp [S6Row.isTip, hi]
      have := key (R.tipCol g) (R.bit g) (R.valAt ζ g) (by
        intro hb; rw [← hr]; rw [hsel (by simp [S6Row.sel, ht, hb]), hr]; rfl)
      simp only [S6Row.gapCost, hin, ht, hr, h1, h2, S6Row.pref, ↓reduceIte, Bool.true_and,
        Bool.false_eq_true, zero_add]
      rw [this]
      simp [S6Row.tipCol, hr]
  · have h1' : R.ord g = false := by simpa using h1
    have hi : R.isInit g = false := by simp [S6Row.isInit, h1']
    have hin : R.isInner g = false := by simp [S6Row.isInner, h1']
    by_cases h2 : 0 < g ∧ R.ord (g - 1) = true
    · have hr : R.tipRank g = g - 1 := by simp [S6Row.tipRank, hi]
      have ht : R.isTip g = true := by simp [S6Row.isTip, S6Row.isFin, h1', h2.1, h2.2]
      have := key (R.tipCol g) (R.bit g) (R.valAt ζ (g - 1)) (by
        intro hb; rw [← hr]; rw [hsel (by simp [S6Row.sel, ht, hb])]; rfl)
      simp only [S6Row.gapCost, hin, ht, hr, h1, h2, S6Row.pref, ↓reduceIte, Bool.true_and,
        Bool.false_eq_true, and_self, add_zero]
      rw [this]
      simp [S6Row.tipCol, hr]
    · have ht : R.isTip g = false := by
        by_contra hc
        simp only [S6Row.isTip, hi, S6Row.isFin, Bool.false_or, Bool.not_eq_false,
          Bool.and_eq_true, decide_eq_true_eq] at hc
        exact h2 hc.1
      simp [S6Row.gapCost, hin, ht, h1, h2]

/-- The cost of a row, by counting the two sides of every row vertex. -/
theorem rowCost_eq (ζ : ι → Bool)
    (hedge : ∀ j, R.ord j = true → R.ord (j + 1) = true →
      wt (R.col j) (R.valAt ζ j) + wt (R.col (j + 1)) (R.valAt ζ (j + 1)) =
        if R.valAt ζ j ≠ R.valAt ζ (j + 1) then 1 else 0)
    (hsel : ∀ g, g ≤ R.l.length → R.sel g = true → R.valAt ζ (R.tipRank g) = R.pref g) :
    (R.rowCost ζ : ℤ) + R.q0 =
      2 * (∑ j ∈ Finset.range R.l.length,
        if R.ord j = true then wt (R.col j) (R.valAt ζ j) else 0) + R.f1 - R.q1 := by
  have hs := Finset.sum_congr (rfl : Finset.range (R.l.length + 1) = _) fun g hg ↦
    gap_eq R ζ g hedge (hsel g (by simpa [Nat.lt_succ_iff] using hg))
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hs
  have hL := Finset.sum_range_succ' (fun g ↦ if 0 < g ∧ R.ord (g - 1) = true then
    wt (R.col (g - 1)) (R.valAt ζ (g - 1)) else 0) R.l.length
  have hR := Finset.sum_range_succ (fun g ↦ if R.ord g = true then
    wt (R.col g) (R.valAt ζ g) else 0) R.l.length
  have h0 : R.ord R.l.length = false := by
    by_contra hc
    exact absurd (ord_lt R (by simpa using hc)) (lt_irrefl _)
  simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero] at hR
  simp only [Nat.zero_lt_succ, true_and, Nat.add_sub_cancel, lt_irrefl, false_and,
    ↓reduceIte, add_zero] at hL
  unfold S6Row.q0 S6Row.q1 S6Row.f1
  rw [count_eq, count_eq, count_eq]
  unfold S6Row.rowCost
  push_cast
  linarith

/-- The vertices of colour `0` of the selected tips are at most `q₀` in number. -/
theorem card_selAt_le : ((Finset.range R.l.length).filter fun j ↦
    R.selAt j = true ∧ R.col j = false).card ≤ R.q0 := by
  have hr : ∀ j, R.selAt j = true →
      ∃ g, g ≤ j + 1 ∧ R.isTip g = true ∧ R.bit g = true ∧ R.tipRank g = j := by
    intro j hj
    simp only [S6Row.selAt, Bool.or_eq_true, Bool.and_eq_true] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨j, by omega, by simp [S6Row.isTip, h1], h2, by simp [S6Row.tipRank, h1]⟩
    · refine ⟨j + 1, le_rfl, by simp [S6Row.isTip, h1], h2, ?_⟩
      have h3 : R.isInit (j + 1) = false := by
        simp only [S6Row.isFin, Bool.and_eq_true, Bool.not_eq_true'] at h1
        simp [S6Row.isInit, h1.2]
      simp [S6Row.tipRank, h3]
  unfold S6Row.q0 S6Row.count
  refine le_trans (Finset.card_le_card (t := Finset.image R.tipRank _) ?_) Finset.card_image_le
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨g, hg, h1, h2, h3⟩ := hr j hj.2.1
  refine Finset.mem_image.mpr ⟨g, ?_, h3⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, by simp [S6Row.tipCol, h1, h2, h3, hj.2.2]⟩

theorem ord_idxOf {i : ι} (hi : i ∈ R.l) (ho : i ∉ R.om) : R.ord (R.l.idxOf i) = true := by
  simp [S6Row.ord, List.getElem?_idxOf hi, ho]

theorem exists_of_ord {j : ℕ} (h : R.ord j = true) : ∃ i, R.l[j]? = some i ∧ i ∉ R.om := by
  have hj := ord_lt R h
  refine ⟨R.l[j], List.getElem?_eq_getElem hj, ?_⟩
  simpa [S6Row.ord, List.getElem?_eq_getElem hj] using h

/-- A sum over the ordinary ranks of a row is a sum over the ordinary labels. -/
theorem sum_ord (hl : R.l.Nodup) (F : ℕ → ℤ) :
    (∑ j ∈ Finset.range R.l.length, if R.ord j = true then F j else 0) =
      ∑ i ∈ R.l.toFinset \ R.om, F (R.l.idxOf i) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ ↦ R.l.idxOf i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨List.idxOf_lt_length_iff.mpr hi.1, ord_idxOf R hi.1 hi.2⟩
  · intro i hi j hj h
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hi hj
    exact (List.idxOf_inj hi.1).mp h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨i, h1, h2⟩ := exists_of_ord R hj.2
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp h1
    refine ⟨i, ?_, ?_⟩
    · simp only [Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨h4 ▸ List.getElem_mem h3, h2⟩
    · rw [← h4]; exact hl.idxOf_getElem j h3

end S6HalB
end SignedPermutationSnarks
end GraphPuzzles
