module

public import GraphPuzzles.SignedPermutationSnarks.NetRuns
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Lemma 5.3: arcs and demands of one row

`segc s i k` is the number of arcs from the label `i` to the next label `k` in the segment `s`,
and `segd s i` is the demand `(c⁻_{g⁺} - c⁻_{g⁻} + 1) / 2` of the label `i`. `rowc`, `rowd` are
the sums over the segments of a row. In the second row of the problem the arcs are reversed and
the demands have the opposite sign.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Net

variable {ι : Type} [DecidableEq ι]

def segd (s : Seg ι) (i : ι) : ℤ :=
  if i ∈ s.l then (s.cmin (s.l.idxOf i + 1) - s.cmin (s.l.idxOf i) + 1) / 2 else 0

def segc (s : Seg ι) (i k : ι) : ℕ :=
  if i ∈ s.l ∧ k ∈ s.l ∧ s.l.idxOf k = s.l.idxOf i + 1 then 1 else 0

def rowd (R : List (Seg ι)) (i : ι) : ℤ := (R.map fun s ↦ segd s i).sum

def rowc (R : List (Seg ι)) (i k : ι) : ℕ := (R.map fun s ↦ segc s i k).sum

omit [DecidableEq ι] in
theorem cmin_parity {s : Seg ι} (hs : s.Valid) {j : ℕ} (hj : j ≤ s.l.length) :
    (2 : ℤ) ∣ s.cmin j - (s.u + j) := by
  obtain ⟨-, -, -, -, h, -⟩ := hs
  unfold Seg.cmin
  split_ifs with h1 h2 h3
  · subst h1; simp
  · subst h2
    convert h using 1; ring
  · omega
  · omega

omit [DecidableEq ι] in
theorem two_mul_half {s : Seg ι} (hs : s.Valid) {j : ℕ} (hj : j < s.l.length) :
    2 * ((s.cmin (j + 1) - s.cmin j + 1) / 2) = s.cmin (j + 1) - s.cmin j + 1 := by
  have h1 := cmin_parity hs hj.le
  have h2 := cmin_parity hs (j := j + 1) hj
  push_cast at h2
  omega

open Classical in
/-- A sum over the labels of `X` in a list as a sum over the positions. -/
theorem reindex {l : List ι} (hl : l.Nodup) (X : Finset ι) (G : ℕ → ℤ) :
    ∑ i ∈ X, (if i ∈ l then G (l.idxOf i) else 0) =
      ∑ j ∈ Finset.range l.length, if At l X j then G j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ l.idxOf i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hlt := List.idxOf_lt_length_iff.2 hi.2
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, i, by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf], hi.1⟩
  · intro i hi k hk e
    rw [Finset.mem_filter] at hi hk
    exact (List.idxOf_inj hi.2).1 e
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hlt, i, hi, hX⟩ := hj
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    exact ⟨l[j], by simp [hX], hl.idxOf_getElem j hlt⟩
  · intro i _; rfl

omit [DecidableEq ι] in
theorem at_getElem {l : List ι} {X : Finset ι} {j : ℕ} (hj : j < l.length) :
    At l X j ↔ l[j] ∈ X := by
  simp [At, List.getElem?_eq_getElem hj]

/-- The arcs of a segment out of the label at the position `j`. -/
theorem segc_out {s : Seg ι} (hl : s.l.Nodup) {j : ℕ} (hj : j + 1 < s.l.length) (k : ι) :
    segc s (s.l[j]) k = if k = s.l[j + 1] then 1 else 0 := by
  unfold segc
  rw [hl.idxOf_getElem j (by omega)]
  refine ite_congr (propext ⟨?_, ?_⟩) (fun _ ↦ rfl) fun _ ↦ rfl
  · rintro ⟨-, h1, h2⟩
    have := List.getElem_idxOf (List.idxOf_lt_length_iff.2 h1)
    rw [← this]
    simp only [h2]
  · rintro rfl
    exact ⟨List.getElem_mem _, List.getElem_mem _, hl.idxOf_getElem _ _⟩

/-- The arcs of a segment into the label at the position `j + 1`. -/
theorem segc_in {s : Seg ι} (hl : s.l.Nodup) {j : ℕ} (hj : j + 1 < s.l.length) (k : ι) :
    segc s k (s.l[j + 1]) = if k = s.l[j] then 1 else 0 := by
  unfold segc
  rw [hl.idxOf_getElem (j + 1) hj]
  refine ite_congr (propext ⟨?_, ?_⟩) (fun _ ↦ rfl) fun _ ↦ rfl
  · rintro ⟨h1, -, h2⟩
    have := List.getElem_idxOf (List.idxOf_lt_length_iff.2 h1)
    rw [← this]
    simp only [show s.l.idxOf k = j by omega]
  · rintro rfl
    exact ⟨List.getElem_mem _, List.getElem_mem _, by rw [hl.idxOf_getElem _ _]⟩

theorem segc_last {s : Seg ι} (hl : s.l.Nodup) {j : ℕ} (hj : j < s.l.length)
    (hj' : ¬ j + 1 < s.l.length) (k : ι) : segc s (s.l[j]) k = 0 := by
  unfold segc
  rw [hl.idxOf_getElem j hj]
  refine ite_eq_right ?_
  rintro ⟨-, h1, h2⟩
  have := List.idxOf_lt_length_iff.2 h1
  omega

theorem segc_first {s : Seg ι} (hl : s.l.Nodup) (hj : 0 < s.l.length) (k : ι) :
    segc s k (s.l[0]) = 0 := by
  unfold segc
  rw [hl.idxOf_getElem 0 hj]
  exact ite_eq_right (by simp)

theorem segc_le (s : Seg ι) (i k : ι) : segc s i k ≤ 1 := by
  unfold segc; split_ifs <;> omega

open Classical in
/-- The arcs of a segment that leave `X`. -/
theorem out_first {s : Seg ι} (hl : s.l.Nodup) {I : Finset ι} (hI : ∀ i ∈ s.l, i ∈ I)
    (X : Finset ι) :
    ∑ i ∈ X, ∑ k ∈ I \ X, (segc s i k : ℤ) = ∑ j ∈ Finset.range s.l.length,
      if At s.l X j ∧ (j + 1 < s.l.length ∧ ¬ At s.l X (j + 1)) then 1 else 0 := by
  have h := reindex hl X fun j ↦ if j + 1 < s.l.length ∧ ¬ At s.l X (j + 1) then 1 else 0
  simp only [ite_and] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s.l
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    simp only [hi, ↓reduceIte, hl.idxOf_getElem j hj]
    by_cases hj' : j + 1 < s.l.length
    · simp only [segc_out hl hj', hj', ↓reduceIte, at_getElem hj', Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.sum_ite_eq', Finset.mem_sdiff, hI _ (List.getElem_mem hj'),
        true_and]
    · simp [segc_last hl hj hj', hj']
  · simp [segc, hi]

open Classical in
/-- The reversed arcs of a segment that leave `X`. -/
theorem out_second {s : Seg ι} (hl : s.l.Nodup) {I : Finset ι} (hI : ∀ i ∈ s.l, i ∈ I)
    (X : Finset ι) :
    ∑ i ∈ X, ∑ k ∈ I \ X, (segc s k i : ℤ) = ∑ j ∈ Finset.range s.l.length,
      if At s.l X j ∧ (0 < j ∧ ¬ At s.l X (j - 1)) then 1 else 0 := by
  have h := reindex hl X fun j ↦ if 0 < j ∧ ¬ At s.l X (j - 1) then 1 else 0
  simp only [ite_and] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s.l
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    simp only [hi, ↓reduceIte, hl.idxOf_getElem j hj]
    rcases j with _ | j
    · simp [segc_first hl hj]
    · have hj' : j < s.l.length := by omega
      simp only [segc_in hl hj, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, at_getElem hj',
        Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.sum_ite_eq', Finset.mem_sdiff, hI _ (List.getElem_mem hj'),
        true_and]
  · simp [segc, hi]

open Classical in
theorem sum_segd {s : Seg ι} (hs : s.Valid) (hl : s.l.Nodup) (X : Finset ι) :
    2 * ∑ i ∈ X, segd s i = (∑ j ∈ Finset.range s.l.length,
        if At s.l X j then s.cmin (j + 1) - s.cmin j else 0) +
      ∑ i ∈ X, if i ∈ s.l then 1 else 0 := by
  unfold segd
  rw [reindex hl X fun j ↦ (s.cmin (j + 1) - s.cmin j + 1) / 2, reindex hl X fun _ ↦ 1,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs
  · exact two_mul_half hs (Finset.mem_range.1 hj)
  · rfl

/-- The first row, one segment. -/
theorem seg_first {s : Seg ι} (hs : s.Valid) (hl : s.l.Nodup) {I : Finset ι}
    (hI : ∀ i ∈ s.l, i ∈ I) (X : Finset ι) :
    2 * (∑ i ∈ X, ∑ k ∈ I \ X, (segc s i k : ℤ)) + 2 * ∑ i ∈ X, segd s i =
      s.maxGain X + ∑ i ∈ X, if i ∈ s.l then 1 else 0 := by
  rw [out_first hl hI, sum_segd hs hl, maxGain_eq]
  ring

/-- The second row, one segment. -/
theorem seg_second {s : Seg ι} (hs : s.Valid) (hl : s.l.Nodup) {I : Finset ι}
    (hI : ∀ i ∈ s.l, i ∈ I) (X : Finset ι) :
    2 * ∑ i ∈ X, segd s i = 2 * (∑ i ∈ X, ∑ k ∈ I \ X, (segc s k i : ℤ)) +
      (s.minGain X + ∑ i ∈ X, if i ∈ s.l then 1 else 0) := by
  rw [out_second hl hI, sum_segd hs hl, minGain_eq]
  ring

/-- All demands of a segment. -/
theorem seg_total {s : Seg ι} (hs : s.Valid) (hl : s.l.Nodup) {I : Finset ι}
    (hI : ∀ i ∈ s.l, i ∈ I) :
    2 * ∑ i ∈ I, segd s i = (s.u' - s.u) + ∑ i ∈ I, if i ∈ s.l then 1 else 0 := by
  classical
  rw [sum_segd hs hl]
  congr 1
  have : ∀ j ∈ Finset.range s.l.length,
      (if At s.l I j then s.cmin (j + 1) - s.cmin j else 0) = s.cmin (j + 1) - s.cmin j :=
    fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp only [at_getElem hj, hI _ (List.getElem_mem hj), ↓reduceIte]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub]
  by_cases h0 : s.l = []
  · simp [h0, hs.2.2.2.2.2 h0]
  · simp [Seg.cmin, h0]

/-! ### Rows -/

omit [DecidableEq ι] in
/-- In a sum over the segments of a row only the segment of the label `i` counts. -/
theorem pick {M : Type} [AddCommMonoid M] {R : List (Seg ι)} (hR : (R.flatMap fun s ↦ s.l).Nodup)
    {s : Seg ι} (hs : s ∈ R) {i : ι} (hi : i ∈ s.l) (F : Seg ι → M)
    (hF : ∀ r : Seg ι, i ∉ r.l → F r = 0) : (R.map F).sum = F s := by
  induction R with
  | nil => simp at hs
  | cons r R ih =>
    rw [List.flatMap_cons, List.nodup_append] at hR
    obtain ⟨-, h2, h3⟩ := hR
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hs with rfl | hs
    · have : (R.map F).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
        exact hF r fun hir ↦ h3 i hi i (List.mem_flatMap.2 ⟨r, hr, hir⟩) rfl
      rw [this, add_zero]
    · rw [ih h2 hs, hF r fun hir ↦ h3 i hir i (List.mem_flatMap.2 ⟨s, hs, hi⟩) rfl, zero_add]

omit [DecidableEq ι] in
theorem sum_row (R : List (Seg ι)) (S : Finset ι) (F : Seg ι → ι → ℤ) :
    ∑ i ∈ S, (R.map fun s ↦ F s i).sum = (R.map fun s ↦ ∑ i ∈ S, F s i).sum := by
  induction R with
  | nil => simp
  | cons r R ih => simp [Finset.sum_add_distrib, ih]

theorem cast_rowc (R : List (Seg ι)) (i k : ι) :
    (rowc R i k : ℤ) = (R.map fun s ↦ (segc s i k : ℤ)).sum := by
  unfold rowc
  induction R with
  | nil => simp
  | cons r R ih => simp [ih]

/-- The conditions on one row of a segment problem. -/
structure RowOK (R : List (Seg ι)) (I : Finset ι) : Prop where
  valid : ∀ s ∈ R, s.Valid
  nodup : (R.flatMap fun s ↦ s.l).Nodup
  eq : (R.flatMap fun s ↦ s.l).toFinset = I

namespace RowOK

variable {R : List (Seg ι)} {I : Finset ι} (h : RowOK R I)
include h

theorem mem {s : Seg ι} (hs : s ∈ R) : ∀ i ∈ s.l, i ∈ I := fun i hi ↦ by
  rw [← h.eq, List.mem_toFinset, List.mem_flatMap]
  exact ⟨s, hs, hi⟩

theorem seg_nodup {s : Seg ι} (hs : s ∈ R) : s.l.Nodup :=
  (List.nodup_flatMap.1 h.nodup).1 s hs

theorem count {X : Finset ι} (hX : X ⊆ I) :
    (R.map fun s ↦ ∑ i ∈ X, if i ∈ s.l then (1 : ℤ) else 0).sum = X.card := by
  rw [← sum_row, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := hX hi
  rw [← h.eq, List.mem_toFinset, List.mem_flatMap] at this
  obtain ⟨s, hs, his⟩ := this
  rw [pick h.nodup hs his (fun s ↦ if i ∈ s.l then (1 : ℤ) else 0) fun r hr ↦ by simp [hr]]
  simp [his]

theorem first {X : Finset ι} (hX : X ⊆ I) :
    2 * (∑ i ∈ X, ∑ k ∈ I \ X, (rowc R i k : ℤ)) + 2 * ∑ i ∈ X, rowd R i =
      (R.map fun s ↦ s.maxGain X).sum + X.card := by
  simp only [cast_rowc, rowd, sum_row]
  rw [← h.count hX, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add,
    ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun s hs ↦ ?_)
  exact seg_first (h.valid s hs) (h.seg_nodup hs) (h.mem hs) X

theorem second {X : Finset ι} (hX : X ⊆ I) :
    2 * ∑ i ∈ X, rowd R i = 2 * (∑ i ∈ X, ∑ k ∈ I \ X, (rowc R k i : ℤ)) +
      ((R.map fun s ↦ s.minGain X).sum + X.card) := by
  simp only [cast_rowc, rowd, sum_row]
  rw [← h.count hX, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add,
    ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun s hs ↦ ?_)
  exact seg_second (h.valid s hs) (h.seg_nodup hs) (h.mem hs) X

theorem total : 2 * ∑ i ∈ I, rowd R i = (R.map fun s ↦ s.u' - s.u).sum + I.card := by
  simp only [rowd, sum_row]
  rw [← h.count subset_rfl, ← List.sum_map_mul_left, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun s hs ↦ ?_)
  exact seg_total (h.valid s hs) (h.seg_nodup hs) (h.mem hs)

end RowOK

end Net
end SignedPermutationSnarks
end GraphPuzzles
