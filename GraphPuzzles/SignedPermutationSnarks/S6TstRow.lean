module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 6.5: the currents along one row

A matching of the row vertices of one row gives bits at the inner gaps, and these give currents.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Tst

variable {ι : Type} [DecidableEq ι]

theorem ord_of_get (R : S6Row ι) {j : ℕ} {i : ι} (h : R.l[j]? = some i) :
    R.ord j = decide (i ∉ R.om) := by
  simp [S6Row.ord, h]

theorem ord_len (R : S6Row ι) : R.ord R.l.length = false := by
  simp [S6Row.ord]

theorem idx_succ (R : S6Row ι) {j : ℕ} (h : R.ord j = true) : R.idx (j + 1) = R.idx j + 1 := by
  unfold S6Row.idx
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [h]

omit [DecidableEq ι] in
theorem value_ne (R : S6Row ι) (j : ℕ) (b : Bool) : R.value j b ≠ 0 := by
  unfold S6Row.value
  rcases neg_one_pow_eq_or (ZMod 5) (j + R.d.toNat) with h | h <;> rw [h] <;> cases b <;> decide

omit [DecidableEq ι] in
/-- The equation `eq:pos:inc` of the paper: the increment at a row vertex of number `j + 1`. -/
theorem value_incr (R : S6Row ι) (j : ℕ) (a b : Bool) (h : ¬ (a = true ∧ b = true)) :
    R.value (j + 1) b - R.value j a =
      if decide (Odd (j + 1 + R.d.toNat)) = (a || b) then -1 else 1 := by
  unfold S6Row.value
  have e : j + 1 + R.d.toNat = (j + R.d.toNat) + 1 := by omega
  rw [e, pow_succ]
  rcases Nat.even_or_odd (j + R.d.toNat) with h1 | h1
  · rw [h1.neg_one_pow, decide_eq_true h1.add_one]
    revert h
    revert a b
    decide
  · rw [h1.neg_one_pow, decide_eq_false (Nat.not_odd_iff_even.mpr h1.add_one)]
    revert h
    revert a b
    decide

/-- The currents of one row. `g j j'` says that the vertex of rank `j` is matched to the vertex
of rank `j'` of the same row. The increment at an ordinary rank depends on its colour and on
whether the vertex is the vertex of a selected tip or is covered by a row edge. -/
theorem row_currents (R : S6Row ι) (s : ι) (hV : R.Valid s) (g : ℕ → ℕ → Prop)
    (hfun : ∀ j a b, g j a → g j b → a = b)
    (hg : ∀ j j', R.ord j = true → R.dAt s j = false → g j j' →
      (j' = j + 1 ∨ j = j' + 1) ∧ R.ord j' = true ∧ R.dAt s j' = false ∧ g j' j) :
    ∃ X : ℕ → ZMod 5, (∀ k, k ≤ R.l.length → X k ≠ 0) ∧
      (∀ k, R.isInner k = false → X k = R.cur k) ∧
      ∀ j, R.ord j = true → ∃ p : Bool,
        (p = true ↔ R.selAt j = true ∨ (R.dAt s j = false ∧ ∃ j', g j j')) ∧
        X (j + 1) - X j = if R.col j = p then -1 else 1 := by
  classical
  let B : ℕ → Bool := fun k ↦ if R.isInner k = true then
    decide (R.dAt s (k - 1) = false ∧ g (k - 1) k) else R.bit k
  let X : ℕ → ZMod 5 := fun k ↦ if R.isInner k = true then R.value (R.idx k) (B k) else R.cur k
  refine ⟨X, fun k hk ↦ ?_, fun k hk ↦ by simp [X, hk], fun j hj ↦ ?_⟩
  · by_cases h : R.isInner k = true
    · simpa [X, h] using value_ne R _ _
    · simpa [X, h] using hV.cur_ne k hk (by simpa using h)
  have hjl : j < R.l.length := by
    by_contra h
    simp [S6Row.ord, List.getElem?_eq_none (not_lt.mp h)] at hj
  -- the gap before the label
  have h0 : R.isInner j = !R.isInit j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp [S6Row.isInner, S6Row.isInit, hj]
    · simp [S6Row.isInner, S6Row.isInit, hj, h, h.ne']
  -- the gap after the label
  have h1 : R.isInner (j + 1) = !R.isFin (j + 1) := by
    simp [S6Row.isInner, S6Row.isFin, hj]
  have X0 : X j = R.value (R.idx j) (B j) := by
    by_cases h : R.isInner j = true
    · simp [X, h]
    · have h' : R.isInit j = true := by simpa [h0] using h
      simp only [X, B, h, Bool.false_eq_true, ↓reduceIte]
      exact hV.cur_tip j hjl.le (by simp [S6Row.isTip, h'])
  have X1 : X (j + 1) = R.value (R.idx j + 1) (B (j + 1)) := by
    rw [← idx_succ R hj]
    by_cases h : R.isInner (j + 1) = true
    · simp [X, h]
    · have h' : R.isFin (j + 1) = true := by simpa [h1] using h
      simp only [X, B, h, Bool.false_eq_true, ↓reduceIte]
      exact hV.cur_tip (j + 1) hjl (by simp [S6Row.isTip, h'])
  -- the two bits
  have B0 : B j = true ↔ (R.isInit j = true ∧ R.bit j = true) ∨
      (R.isInit j = false ∧ R.dAt s j = false ∧ 0 < j ∧ g j (j - 1)) := by
    cases hi : R.isInit j
    · have hin : R.isInner j = true := by simp [h0, hi]
      have hpos : 0 < j ∧ R.ord (j - 1) = true := by
        simp only [S6Row.isInner, Bool.and_eq_true, decide_eq_true_eq] at hin
        exact hin.1
      simp only [B, hin, ↓reduceIte, decide_eq_true_eq, Bool.false_eq_true, false_and, true_and,
        false_or]
      constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨-, -, h4, h5⟩ := hg _ _ hpos.2 h2 h3
        exact ⟨h4, hpos.1, h5⟩
      · rintro ⟨h2, -, h3⟩
        obtain ⟨-, -, h4, h5⟩ := hg _ _ hj h2 h3
        exact ⟨h4, h5⟩
    · simp [B, h0, hi]
  have B1 : B (j + 1) = true ↔ (R.isFin (j + 1) = true ∧ R.bit (j + 1) = true) ∨
      (R.isFin (j + 1) = false ∧ R.dAt s j = false ∧ g j (j + 1)) := by
    cases hi : R.isFin (j + 1) <;> simp [B, h1, hi]
  have hsel : R.selAt j = true ↔ (R.isInit j = true ∧ R.bit j = true) ∨
      (R.isFin (j + 1) = true ∧ R.bit (j + 1) = true) := by
    simp [S6Row.selAt]
  have hd : R.selAt j = true → R.dAt s j = true := fun h ↦ by simp [S6Row.dAt, h]
  have hnot : ¬ (B j = true ∧ B (j + 1) = true) := by
    rw [B0, B1]
    rintro ⟨h2 | ⟨-, h2, h2', h2''⟩, h3 | ⟨-, h3, h3'⟩⟩
    · exact hV.two j ⟨h2, h3⟩
    · rw [hd (hsel.mpr (.inl h2))] at h3
      exact Bool.noConfusion h3
    · rw [hd (hsel.mpr (.inr h3))] at h2
      exact Bool.noConfusion h2
    · have := hfun _ _ _ h2'' h3'
      omega
  refine ⟨B j || B (j + 1), ?_, ?_⟩
  · rw [Bool.or_eq_true, B0, B1, hsel]
    constructor
    · rintro ((h | ⟨-, h, -, h'⟩) | (h | ⟨-, h, h'⟩))
      · exact .inl (.inl h)
      · exact .inr ⟨h, _, h'⟩
      · exact .inl (.inr h)
      · exact .inr ⟨h, _, h'⟩
    · rintro ((h | h) | ⟨h, j', h'⟩)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · obtain ⟨h2, h3, -, -⟩ := hg _ _ hj h h'
        rcases h2 with rfl | rfl
        · refine .inr (.inr ⟨?_, h, h'⟩)
          simp [S6Row.isFin, h3]
        · refine .inl (.inr ⟨?_, h, by omega, h'⟩)
          simp [S6Row.isInit, h3]
  · rw [X0, X1, value_incr R _ _ _ hnot]
    rfl

end S6Tst
end SignedPermutationSnarks
end GraphPuzzles
