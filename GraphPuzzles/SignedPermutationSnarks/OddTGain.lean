module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 5.4: the gains of runs in the three segments

`maxGain_first`: the bound `M(X) ≥ -1` unless `X` contains all labels, for the segment
`(4; …; 2)`. `minGain_left`, `minGain_right`, `minGain_right_full`: the bounds for the minimal
gains in the segments `(2; L; 2 - a)` and `(4 - a; R; 2)`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace OddT

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
/-- A maximal run is determined by its first gap. -/
theorem run_unique {s : Seg ι} {X : Finset ι} {p q q' : ℕ} (h : s.IsMaxRun X p q)
    (h' : s.IsMaxRun X p q') : q = q' := by
  obtain ⟨h1, _, h3, _, h5⟩ := h
  obtain ⟨h1', _, h3', _, h5'⟩ := h'
  rcases lt_trichotomy q q' with hlt | heq | hlt
  · obtain ⟨i, hi, hiX⟩ := h3' q h1.le hlt
    exact absurd hiX (h5 i hi)
  · exact heq
  · obtain ⟨i, hi, hiX⟩ := h3 q' h1'.le hlt
    exact absurd hiX (h5' i hi)

omit [DecidableEq ι] in
/-- The maximal gain in the segment `(4; A; 2)`. -/
theorem maxGain_first (A : List ι) (X : Finset ι) :
    -2 ≤ (Seg.mk 4 A 2).maxGain X ∧
      (¬ (∀ i ∈ A, i ∈ X) → -1 ≤ (Seg.mk 4 A 2).maxGain X) := by
  classical
  unfold Seg.maxGain
  set s : Seg ι := Seg.mk 4 A 2 with hs
  set F := ((Finset.range (s.l.length + 1)) ×ˢ (Finset.range (s.l.length + 1))).filter
      (fun pq ↦ s.IsMaxRun X pq.1 pq.2) with hF
  have hmem : ∀ pq ∈ F, s.IsMaxRun X pq.1 pq.2 := fun pq h ↦ (Finset.mem_filter.mp h).2
  have hpos : ∀ pq ∈ F, pq.1 ≠ 0 → 0 ≤ s.cmax pq.2 - s.cmin pq.1 := by
    intro pq hpq h0
    obtain ⟨h1, h2, -⟩ := hmem pq hpq
    simp only [hs] at h2
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega
  by_cases hex : ∃ pq ∈ F, pq.1 = 0
  · obtain ⟨pq, hpq, h0⟩ := hex
    have hrest : 0 ≤ ∑ x ∈ F.erase pq, (s.cmax x.2 - s.cmin x.1) := by
      refine Finset.sum_nonneg fun x hx ↦ ?_
      obtain ⟨hne, hxF⟩ := Finset.mem_erase.mp hx
      refine hpos x hxF fun hx0 ↦ hne ?_
      have hr := hmem x hxF
      rw [hx0] at hr
      have hr' := hmem pq hpq
      rw [h0] at hr'
      exact Prod.ext (hx0.trans h0.symm) (run_unique hr hr')
    rw [← Finset.add_sum_erase F _ hpq]
    obtain ⟨h1, h2, h3, -⟩ := hmem pq hpq
    simp only [hs] at h2 h3
    constructor
    · have : -2 ≤ s.cmax pq.2 - s.cmin pq.1 := by
        simp only [Seg.cmax, Seg.cmin, hs]
        split_ifs <;> omega
      omega
    · intro hX
      have hq : pq.2 ≠ A.length := by
        intro hq
        refine hX fun i hi ↦ ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
        obtain ⟨i', hi', hi'X⟩ := h3 j (by omega) (by omega)
        rw [List.getElem?_eq_getElem hj] at hi'
        cases hi'
        exact hi'X
      have : -1 ≤ s.cmax pq.2 - s.cmin pq.1 := by
        simp only [Seg.cmax, Seg.cmin, hs]
        split_ifs <;> omega
      omega
  · have : 0 ≤ ∑ x ∈ F, (s.cmax x.2 - s.cmin x.1) :=
      Finset.sum_nonneg fun x hx ↦ hpos x hx fun h0 ↦ hex ⟨x, hx, h0⟩
    constructor
    · omega
    · intro _
      omega

omit [DecidableEq ι] in
/-- Every run of `(2; L; 2 - a)` has minimal gain at most `0`. -/
theorem minGain_left (L : List ι) (a : ℤ) (ha : a = 0 ∨ a = 1) (Y : Finset ι) :
    (Seg.mk 2 L (2 - a)).minGain Y ≤ 0 := by
  classical
  unfold Seg.minGain
  refine Finset.sum_nonpos fun pq hpq ↦ ?_
  obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.mp hpq).2
  simp only at h2
  simp only [Seg.cmax, Seg.cmin]
  split_ifs <;> omega

omit [DecidableEq ι] in
/-- Every run of `(4 - a; R; 2)` has minimal gain at most `-1`; so the sum is at most `0`, and
at most `-1` if all labels of `R` belong to `Y`. -/
theorem minGain_right (R : List ι) (a : ℤ) (ha : a = 0 ∨ a = 1) (Y : Finset ι) :
    (Seg.mk (4 - a) R 2).minGain Y ≤ 0 ∧
      (R ≠ [] → (∀ i ∈ R, i ∈ Y) → (Seg.mk (4 - a) R 2).minGain Y ≤ -1) := by
  classical
  unfold Seg.minGain
  set s : Seg ι := Seg.mk (4 - a) R 2 with hs
  set F := ((Finset.range (s.l.length + 1)) ×ˢ (Finset.range (s.l.length + 1))).filter
      (fun pq ↦ s.IsMaxRun Y pq.1 pq.2) with hF
  have hneg : ∀ pq ∈ F, s.cmin pq.2 - s.cmax pq.1 ≤ -1 := by
    intro pq hpq
    obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.mp hpq).2
    simp only [hs] at h2
    simp only [Seg.cmax, Seg.cmin, hs]
    split_ifs <;> omega
  refine ⟨Finset.sum_nonpos fun pq hpq ↦ (hneg pq hpq).trans (by norm_num), fun hR hY ↦ ?_⟩
  have hlen : 0 < R.length := List.length_pos_iff.mpr hR
  have hrun : ((0, R.length) : ℕ × ℕ) ∈ F := by
    refine Finset.mem_filter.mpr ⟨by simp [hs], hlen, le_refl _, ?_, ?_, ?_⟩
    · intro j _ hj
      exact ⟨R[j], List.getElem?_eq_getElem hj, hY _ (List.getElem_mem hj)⟩
    · intro i h0
      exact absurd h0 (lt_irrefl _)
    · intro i hi
      simp [hs] at hi
  rw [← Finset.add_sum_erase F _ hrun]
  have h1 := hneg _ hrun
  have h2 : ∑ x ∈ F.erase (0, R.length), (s.cmin x.2 - s.cmax x.1) ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ (hneg x (Finset.mem_of_mem_erase hx)).trans (by norm_num)
  omega

end OddT
end SignedPermutationSnarks
end GraphPuzzles
