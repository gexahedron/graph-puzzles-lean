module

public import GraphPuzzles.SignedPermutationSnarks.ApiRank

@[expose] public section

/-!
# Basic lemmas: blocks of a strip
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

namespace Strip

variable (T : Strip ι)

/-! ## Segments -/

theorem mem_segA {p k : ℕ} {i : ι} :
    i ∈ T.segA p k ↔ i ∈ T.α ∧ p ≤ T.rkA i ∧ T.rkA i < p + k :=
  mem_take_drop_iff T.nodup p k i

theorem mem_segB {q k : ℕ} {i : ι} :
    i ∈ T.segB q k ↔ i ∈ T.α ∧ q ≤ T.rkB i ∧ T.rkB i < q + k := by
  rw [← mem_β_iff]; exact mem_take_drop_iff T.nodup_β q k i

theorem segA_nodup (p k : ℕ) : (T.segA p k).Nodup :=
  (T.nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

theorem segB_nodup (q k : ℕ) : (T.segB q k).Nodup := T.swap.segA_nodup q k

theorem length_segA {p k : ℕ} (h : p + k ≤ T.len) : (T.segA p k).length = k := by
  rw [segA, List.length_take, List.length_drop, length_α]; omega

theorem length_segB {q k : ℕ} (h : q + k ≤ T.len) : (T.segB q k).length = k :=
  T.swap.length_segA (by rwa [len_swap])

theorem getElem?_segA {p k j : ℕ} (h : j < k) : (T.segA p k)[j]? = T.α[p + j]? := by
  rw [segA, List.getElem?_take_of_lt h, List.getElem?_drop]

theorem getElem?_segB {q k j : ℕ} (h : j < k) : (T.segB q k)[j]? = T.β[q + j]? :=
  T.swap.getElem?_segA h

theorem α_eq_append (p k : ℕ) : T.α = T.α.take p ++ (T.segA p k ++ T.α.drop (p + k)) := by
  rw [segA, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem β_eq_append (q k : ℕ) : T.β = T.β.take q ++ (T.segB q k ++ T.β.drop (q + k)) :=
  T.swap.α_eq_append q k

@[simp] theorem segA_swap (p k : ℕ) : T.swap.segA p k = T.segB p k := rfl

@[simp] theorem segB_swap (p k : ℕ) : T.swap.segB p k = T.segA p k := rfl

variable {T} {J J' : Finset ι} {p q p' q' : ℕ}

/-! ## Elementary properties of blocks -/

namespace IsBlockAt

theorem nonempty (h : T.IsBlockAt J p q) : J.Nonempty := h.1

theorem card_pos (h : T.IsBlockAt J p q) : 0 < J.card := h.1.card_pos

theorem leA (h : T.IsBlockAt J p q) : p + J.card ≤ T.len := h.2.1

theorem leB (h : T.IsBlockAt J p q) : q + J.card ≤ T.len := h.2.2.1

theorem segA_toFinset (h : T.IsBlockAt J p q) : (T.segA p J.card).toFinset = J := h.2.2.2.1

theorem segB_toFinset (h : T.IsBlockAt J p q) : (T.segB q J.card).toFinset = J := h.2.2.2.2

theorem card_le (h : T.IsBlockAt J p q) : J.card ≤ T.len := by have := h.leA; omega

theorem len_pos (h : T.IsBlockAt J p q) : 0 < T.len := h.card_pos.trans_le h.card_le

theorem isBlock (h : T.IsBlockAt J p q) : T.IsBlock J := ⟨p, q, h⟩

/-- Membership in a block by `α`-ranks. -/
theorem mem_iff_A (h : T.IsBlockAt J p q) {i : ι} :
    i ∈ J ↔ i ∈ T.α ∧ p ≤ T.rkA i ∧ T.rkA i < p + J.card := by
  rw [← mem_segA, ← List.mem_toFinset, h.segA_toFinset]

/-- Membership in a block by `β`-ranks. -/
theorem mem_iff_B (h : T.IsBlockAt J p q) {i : ι} :
    i ∈ J ↔ i ∈ T.α ∧ q ≤ T.rkB i ∧ T.rkB i < q + J.card := by
  rw [← mem_segB, ← List.mem_toFinset, h.segB_toFinset]

theorem mem_α (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) : i ∈ T.α := (h.mem_iff_A.mp hi).1

theorem subset (h : T.IsBlockAt J p q) : J ⊆ T.labels := fun _ hi ↦
  T.mem_labels.mpr (h.mem_α hi)

theorem le_rkA (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) : p ≤ T.rkA i :=
  (h.mem_iff_A.mp hi).2.1

theorem rkA_lt (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) : T.rkA i < p + J.card :=
  (h.mem_iff_A.mp hi).2.2

theorem le_rkB (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) : q ≤ T.rkB i :=
  (h.mem_iff_B.mp hi).2.1

theorem rkB_lt (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) : T.rkB i < q + J.card :=
  (h.mem_iff_B.mp hi).2.2

/-- A label outside the block lies before it or after it in the first row. -/
theorem rkA_of_notMem (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ T.α) (hJ : i ∉ J) :
    T.rkA i < p ∨ p + J.card ≤ T.rkA i := by
  by_contra h'
  exact hJ (h.mem_iff_A.mpr ⟨hi, by omega, by omega⟩)

/-- A label outside the block lies before it or after it in the second row. -/
theorem rkB_of_notMem (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ T.α) (hJ : i ∉ J) :
    T.rkB i < q ∨ q + J.card ≤ T.rkB i := by
  by_contra h'
  exact hJ (h.mem_iff_B.mpr ⟨hi, by omega, by omega⟩)

theorem exists_rkA (h : T.IsBlockAt J p q) {j : ℕ} (hj : j < J.card) :
    ∃ i ∈ J, T.rkA i = p + j := by
  obtain ⟨i, hi, e⟩ := exists_rkA_eq (T := T) (j := p + j) (by have := h.leA; omega)
  exact ⟨i, h.mem_iff_A.mpr ⟨hi, by omega, by omega⟩, e⟩

theorem exists_rkB (h : T.IsBlockAt J p q) {j : ℕ} (hj : j < J.card) :
    ∃ i ∈ J, T.rkB i = q + j := by
  obtain ⟨i, hi, e⟩ := exists_rkB_eq (T := T) (k := q + j) (by have := h.leB; omega)
  exact ⟨i, h.mem_iff_B.mpr ⟨hi, by omega, by omega⟩, e⟩

theorem swap (h : T.IsBlockAt J p q) : T.swap.IsBlockAt J q p :=
  ⟨h.1, by rw [len_swap]; exact h.leB, by rw [len_swap]; exact h.leA, h.segB_toFinset,
    h.segA_toFinset⟩

/-- The two offsets are determined by the block. -/
theorem unique (h : T.IsBlockAt J p q) (h' : T.IsBlockAt J p' q') : p = p' ∧ q = q' := by
  obtain ⟨i, hi, e⟩ := h.exists_rkA h.card_pos
  obtain ⟨i', hi', e'⟩ := h'.exists_rkA h.card_pos
  obtain ⟨k, hk, f⟩ := h.exists_rkB h.card_pos
  obtain ⟨k', hk', f'⟩ := h'.exists_rkB h.card_pos
  have h1 := h'.le_rkA hi
  have h2 := h.le_rkA hi'
  have h3 := h'.le_rkB hk
  have h4 := h.le_rkB hk'
  omega

theorem card_eq_len_iff (h : T.IsBlockAt J p q) : J.card = T.len ↔ J = T.labels := by
  constructor
  · intro e
    exact Finset.eq_of_subset_of_card_le h.subset (by rw [card_labels, e])
  · rintro rfl
    exact T.card_labels

end IsBlockAt

theorem isBlockAt_swap_iff : T.swap.IsBlockAt J q p ↔ T.IsBlockAt J p q :=
  ⟨fun h ↦ h.swap, fun h ↦ h.swap⟩

theorem isBlock_swap_iff : T.swap.IsBlock J ↔ T.IsBlock J :=
  ⟨fun ⟨p, q, h⟩ ↦ ⟨q, p, h.swap⟩, fun ⟨p, q, h⟩ ↦ ⟨q, p, h.swap⟩⟩

theorem IsBlock.nonempty (h : T.IsBlock J) : J.Nonempty := by
  obtain ⟨p, q, h⟩ := h; exact h.nonempty

theorem IsBlock.subset (h : T.IsBlock J) : J ⊆ T.labels := by
  obtain ⟨p, q, h⟩ := h; exact h.subset

theorem IsBlock.card_le (h : T.IsBlock J) : J.card ≤ T.len := by
  obtain ⟨p, q, h⟩ := h; exact h.card_le

theorem IsBlock.card_eq_len_iff (h : T.IsBlock J) : J.card = T.len ↔ J = T.labels := by
  obtain ⟨p, q, h⟩ := h; exact h.card_eq_len_iff

/-! ## Recognizing blocks -/

omit [DecidableEq ι] in
theorem image_eq_Ico_of_bounds {f : ι → ℕ} (hf : Set.InjOn f J)
    (h : ∀ i ∈ J, p ≤ f i ∧ f i < p + J.card) : J.image f = Finset.Ico p (p + J.card) := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Ico.mpr (h i hi)
  · rw [Finset.card_image_of_injOn hf, Nat.card_Ico]; omega

theorem segA_toFinset_of_bounds (hJ : J ⊆ T.labels)
    (h : ∀ i ∈ J, p ≤ T.rkA i ∧ T.rkA i < p + J.card) : (T.segA p J.card).toFinset = J := by
  have hinj : Set.InjOn T.rkA J := T.rkA_injOn.mono (Finset.coe_subset.mpr hJ)
  have him := image_eq_Ico_of_bounds hinj h
  ext i
  rw [List.mem_toFinset, mem_segA]
  constructor
  · rintro ⟨hi, h1, h2⟩
    have : T.rkA i ∈ J.image T.rkA := by rw [him]; exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    obtain ⟨i', hi', e⟩ := Finset.mem_image.mp this
    rwa [← (rkA_inj (T.mem_labels.mp (hJ hi')) hi).mp e]
  · intro hi
    exact ⟨T.mem_labels.mp (hJ hi), h i hi⟩

theorem le_len_of_bounds (hne : J.Nonempty) (hJ : J ⊆ T.labels)
    (h : ∀ i ∈ J, p ≤ T.rkA i ∧ T.rkA i < p + J.card) : p + J.card ≤ T.len := by
  have hinj : Set.InjOn T.rkA J := T.rkA_injOn.mono (Finset.coe_subset.mpr hJ)
  have him := image_eq_Ico_of_bounds hinj h
  have hc := hne.card_pos
  have : p + J.card - 1 ∈ J.image T.rkA := by rw [him]; exact Finset.mem_Ico.mpr (by omega)
  obtain ⟨i, hi, e⟩ := Finset.mem_image.mp this
  have := Strip.rkA_lt (T.mem_labels.mp (hJ hi))
  omega

/-- A non-empty set of labels whose ranks lie in two windows of length `|J|` is a block. -/
theorem isBlockAt_of_bounds (hne : J.Nonempty) (hJ : J ⊆ T.labels)
    (hA : ∀ i ∈ J, p ≤ T.rkA i ∧ T.rkA i < p + J.card)
    (hB : ∀ i ∈ J, q ≤ T.rkB i ∧ T.rkB i < q + J.card) : T.IsBlockAt J p q := by
  have hJ' : J ⊆ T.swap.labels := by rwa [labels_swap]
  refine ⟨hne, le_len_of_bounds hne hJ hA, ?_, segA_toFinset_of_bounds hJ hA,
    segA_toFinset_of_bounds (T := T.swap) hJ' hB⟩
  rw [← len_swap]
  exact le_len_of_bounds (T := T.swap) hne hJ' hB

theorem isBlockAt_iff_bounds : T.IsBlockAt J p q ↔ J.Nonempty ∧ J ⊆ T.labels ∧
    (∀ i ∈ J, p ≤ T.rkA i ∧ T.rkA i < p + J.card) ∧
    (∀ i ∈ J, q ≤ T.rkB i ∧ T.rkB i < q + J.card) :=
  ⟨fun h ↦ ⟨h.nonempty, h.subset, fun _ hi ↦ ⟨h.le_rkA hi, h.rkA_lt hi⟩,
    fun _ hi ↦ ⟨h.le_rkB hi, h.rkB_lt hi⟩⟩, fun ⟨h1, h2, h3, h4⟩ ↦ isBlockAt_of_bounds h1 h2 h3 h4⟩

/-- If the labels of rank at least `p` and less than `p'` are those of `J`, then
`|J| = p' - p`. -/
theorem card_eq_of_mem_iff_A (hp : p' ≤ T.len)
    (h : ∀ i, i ∈ J ↔ i ∈ T.α ∧ p ≤ T.rkA i ∧ T.rkA i < p') : J.card = p' - p := by
  have hJ : J ⊆ T.labels := fun i hi ↦ T.mem_labels.mpr ((h i).mp hi).1
  have hinj : Set.InjOn T.rkA J := T.rkA_injOn.mono (Finset.coe_subset.mpr hJ)
  have : J.image T.rkA = Finset.Ico p p' := by
    ext j
    rw [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ((h i).mp hi).2
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, rfl⟩ := exists_rkA_eq (T := T) (j := j) (by omega)
      exact ⟨i, (h i).mpr ⟨hi, h1, h2⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hinj, this, Nat.card_Ico]

/-- A non-empty set of labels that is an interval of ranks in both rows is a block. -/
theorem isBlockAt_of_intervals (hne : J.Nonempty) (hp : p' ≤ T.len) (hq : q' ≤ T.len)
    (hA : ∀ i, i ∈ J ↔ i ∈ T.α ∧ p ≤ T.rkA i ∧ T.rkA i < p')
    (hB : ∀ i, i ∈ J ↔ i ∈ T.α ∧ q ≤ T.rkB i ∧ T.rkB i < q') : T.IsBlockAt J p q := by
  have h1 := card_eq_of_mem_iff_A hp hA
  have h2 := card_eq_of_mem_iff_A (T := T.swap) (J := J) (p := q) (p' := q')
    (by rwa [len_swap]) (fun i ↦ by rw [mem_swap_α]; exact hB i)
  have h3 := hne.card_pos
  exact isBlockAt_of_bounds hne (fun i hi ↦ T.mem_labels.mpr ((hA i).mp hi).1)
    (fun i hi ↦ by have := (hA i).mp hi; omega) (fun i hi ↦ by have := (hB i).mp hi; omega)

variable (T)

theorem isBlockAt_labels (h : 1 ≤ T.len) : T.IsBlockAt T.labels 0 0 := by
  refine isBlockAt_of_bounds (T.labels_nonempty_iff.mpr h) (Finset.Subset.refl _) ?_ ?_
  · intro i hi
    have := Strip.rkA_lt (T.mem_labels.mp hi)
    rw [card_labels]; omega
  · intro i hi
    have := Strip.rkB_lt (T.mem_labels.mp hi)
    rw [card_labels]; omega

variable {T}

theorem isBlockAt_singleton {i : ι} (h : i ∈ T.α) : T.IsBlockAt {i} (T.rkA i) (T.rkB i) := by
  refine isBlockAt_of_bounds (Finset.singleton_nonempty i)
    (Finset.singleton_subset_iff.mpr (T.mem_labels.mpr h)) ?_ ?_ <;>
  · intro i' hi'
    rw [Finset.mem_singleton.mp hi', Finset.card_singleton]
    omega

theorem isBlock_singleton {i : ι} (h : i ∈ T.α) : T.IsBlock {i} :=
  (isBlockAt_singleton h).isBlock

/-- The intersection of two blocks, if it is not empty, is a block. -/
theorem IsBlockAt.inter (h : T.IsBlockAt J p q) (h' : T.IsBlockAt J' p' q')
    (hne : (J ∩ J').Nonempty) : T.IsBlockAt (J ∩ J') (max p p') (max q q') := by
  have h1 := h.leA
  have h2 := h.leB
  refine isBlockAt_of_intervals (p' := min (p + J.card) (p' + J'.card))
    (q' := min (q + J.card) (q' + J'.card)) hne (by omega) (by omega) ?_ ?_
  · intro i
    rw [Finset.mem_inter, h.mem_iff_A, h'.mem_iff_A]
    constructor
    · rintro ⟨⟨a, _⟩, _⟩; exact ⟨a, by omega, by omega⟩
    · rintro ⟨a, _⟩; exact ⟨⟨a, by omega, by omega⟩, a, by omega, by omega⟩
  · intro i
    rw [Finset.mem_inter, h.mem_iff_B, h'.mem_iff_B]
    constructor
    · rintro ⟨⟨a, _⟩, _⟩; exact ⟨a, by omega, by omega⟩
    · rintro ⟨a, _⟩; exact ⟨⟨a, by omega, by omega⟩, a, by omega, by omega⟩

/-- The union of two blocks with a common label is a block. -/
theorem IsBlockAt.union (h : T.IsBlockAt J p q) (h' : T.IsBlockAt J' p' q')
    (hne : (J ∩ J').Nonempty) : T.IsBlockAt (J ∪ J') (min p p') (min q q') := by
  obtain ⟨i₀, hi₀⟩ := hne
  rw [Finset.mem_inter] at hi₀
  have a1 := h.le_rkA hi₀.1
  have a2 := h.rkA_lt hi₀.1
  have a3 := h'.le_rkA hi₀.2
  have a4 := h'.rkA_lt hi₀.2
  have b1 := h.le_rkB hi₀.1
  have b2 := h.rkB_lt hi₀.1
  have b3 := h'.le_rkB hi₀.2
  have b4 := h'.rkB_lt hi₀.2
  have h1 := h.leA
  have h2 := h.leB
  have h3 := h'.leA
  have h4 := h'.leB
  refine isBlockAt_of_intervals (p' := max (p + J.card) (p' + J'.card))
    (q' := max (q + J.card) (q' + J'.card)) (h.nonempty.mono Finset.subset_union_left)
    (by omega) (by omega) ?_ ?_
  · intro i
    rw [Finset.mem_union, h.mem_iff_A, h'.mem_iff_A, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  · intro i
    rw [Finset.mem_union, h.mem_iff_B, h'.mem_iff_B, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega

/-- Two disjoint blocks: one precedes the other in the first row. -/
theorem IsBlockAt.disjoint_A (h : T.IsBlockAt J p q) (h' : T.IsBlockAt J' p' q')
    (hd : Disjoint J J') : p + J.card ≤ p' ∨ p' + J'.card ≤ p := by
  by_contra hc
  have h1 := h.leA
  have h2 := h.card_pos
  have h3 := h'.card_pos
  obtain ⟨i, hi, e⟩ := exists_rkA_eq (T := T) (j := max p p') (by omega)
  exact Finset.disjoint_left.mp hd (h.mem_iff_A.mpr ⟨hi, by omega, by omega⟩)
    (h'.mem_iff_A.mpr ⟨hi, by omega, by omega⟩)

/-- Two disjoint blocks: one precedes the other in the second row. -/
theorem IsBlockAt.disjoint_B (h : T.IsBlockAt J p q) (h' : T.IsBlockAt J' p' q')
    (hd : Disjoint J J') : q + J.card ≤ q' ∨ q' + J'.card ≤ q :=
  h.swap.disjoint_A h'.swap hd

/-! ## Primitive strips -/

theorem isPrimitive_iff :
    T.IsPrimitive ↔ ∀ J p q, T.IsBlockAt J p q → J.card ≤ 1 ∨ J = T.labels := by
  constructor
  · intro h J p q hJ
    exact (h J hJ.isBlock).imp_right hJ.card_eq_len_iff.mp
  · rintro h J ⟨p, q, hJ⟩
    exact (h J p q hJ).imp_right hJ.card_eq_len_iff.mpr

theorem not_isPrimitive_iff :
    ¬ T.IsPrimitive ↔ ∃ J p q, T.IsBlockAt J p q ∧ 2 ≤ J.card ∧ J.card < T.len := by
  constructor
  · intro h
    simp only [IsPrimitive, not_forall] at h
    obtain ⟨J, ⟨p, q, hJ⟩, h⟩ := h
    have := hJ.card_le
    exact ⟨J, p, q, hJ, by omega, by omega⟩
  · rintro ⟨J, p, q, hJ, h1, h2⟩ h
    have := h J hJ.isBlock
    omega

theorem isPrimitive_of_len_le_two (h : T.len ≤ 2) : T.IsPrimitive := by
  rintro J ⟨p, q, hJ⟩
  have := hJ.card_le
  omega

theorem isPrimitive_swap_iff : T.swap.IsPrimitive ↔ T.IsPrimitive := by
  simp only [IsPrimitive, isBlock_swap_iff, len_swap]

end Strip
end SignedPermutationSnarks
end GraphPuzzles
