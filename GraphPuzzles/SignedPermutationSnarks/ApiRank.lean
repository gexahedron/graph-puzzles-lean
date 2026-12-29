module

public import GraphPuzzles.SignedPermutationSnarks.ApiSign

@[expose] public section

/-!
# Basic lemmas: ranks, rows, labels and ratio classes of a strip

Lemmas on the second row are obtained from those on the first row by `Strip.swap`:
`T.swap.α` is `T.β` and `T.swap.rkA` is `T.rkB` by definition.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

/-! ## Lists -/

theorem idxOf_eq_of_getElem? {l : List ι} (hl : l.Nodup) {j : ℕ} {i : ι} (h : l[j]? = some i) :
    l.idxOf i = j := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact hl.idxOf_getElem j hj

theorem getElem?_idxOf_of_mem {l : List ι} {i : ι} (h : i ∈ l) : l[l.idxOf i]? = some i :=
  List.getElem?_idxOf h

theorem getElem?_eq_some_iff_idxOf {l : List ι} (hl : l.Nodup) {j : ℕ} {i : ι} :
    l[j]? = some i ↔ i ∈ l ∧ l.idxOf i = j := by
  constructor
  · intro h
    exact ⟨List.mem_of_getElem? h, idxOf_eq_of_getElem? hl h⟩
  · rintro ⟨h, rfl⟩
    exact getElem?_idxOf_of_mem h

theorem toFinset_card_of_nodup' {l : List ι} (hl : l.Nodup) : l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup hl

/-- Membership in a segment of a list, by ranks. -/
theorem mem_take_drop_iff {l : List ι} (hl : l.Nodup) (p k : ℕ) (i : ι) :
    i ∈ (l.drop p).take k ↔ i ∈ l ∧ p ≤ l.idxOf i ∧ l.idxOf i < p + k := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
    rw [List.getElem?_take] at hj
    split_ifs at hj with hjk
    rw [List.getElem?_drop] at hj
    have := idxOf_eq_of_getElem? hl hj
    exact ⟨List.mem_of_getElem? hj, by omega, by omega⟩
  · rintro ⟨h, h1, h2⟩
    refine List.mem_iff_getElem?.mpr ⟨l.idxOf i - p, ?_⟩
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      Nat.add_sub_cancel' h1]
    exact getElem?_idxOf_of_mem h

theorem mem_take_iff_idxOf {l : List ι} (hl : l.Nodup) (k : ℕ) (i : ι) :
    i ∈ l.take k ↔ i ∈ l ∧ l.idxOf i < k := by
  simpa using mem_take_drop_iff hl 0 k i

theorem mem_drop_iff_idxOf {l : List ι} (hl : l.Nodup) (k : ℕ) (i : ι) :
    i ∈ l.drop k ↔ i ∈ l ∧ k ≤ l.idxOf i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
    rw [List.getElem?_drop] at hj
    have := idxOf_eq_of_getElem? hl hj
    exact ⟨List.mem_of_getElem? hj, by omega⟩
  · rintro ⟨h, h1⟩
    refine List.mem_iff_getElem?.mpr ⟨l.idxOf i - k, ?_⟩
    rw [List.getElem?_drop, Nat.add_sub_cancel' h1]
    exact getElem?_idxOf_of_mem h

theorem idxOf_injOn (l : List ι) {i j : ι} (hi : i ∈ l) (hj : j ∈ l)
    (h : l.idxOf i = l.idxOf j) : i = j := by
  have h1 := getElem?_idxOf_of_mem hi
  rw [h, getElem?_idxOf_of_mem hj] at h1
  exact (Option.some.inj h1).symm

namespace Strip

variable (T : Strip ι)

/-- Two strips with the same rows and the same ratios are equal. -/
theorem ext' {T U : Strip ι} (hα : T.α = U.α) (hβ : T.β = U.β) (hρ : T.ρ = U.ρ) : T = U := by
  cases T; cases U
  simp only at hα hβ hρ
  subst hα hβ hρ
  rfl

/-! ## Rows and labels -/

theorem nodup_α : T.α.Nodup := T.nodup

theorem nodup_β : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

theorem length_α : T.α.length = T.len := rfl

@[simp] theorem length_β : T.β.length = T.len := T.perm.length_eq.symm

theorem mem_β_iff {i : ι} : i ∈ T.β ↔ i ∈ T.α := T.perm.mem_iff.symm

@[simp] theorem mem_labels {i : ι} : i ∈ T.labels ↔ i ∈ T.α := List.mem_toFinset

theorem mem_labels_β {i : ι} : i ∈ T.labels ↔ i ∈ T.β := by rw [mem_labels, mem_β_iff]

theorem toFinset_α : T.α.toFinset = T.labels := rfl

theorem toFinset_β : T.β.toFinset = T.labels := by
  ext i; rw [List.mem_toFinset, mem_labels_β]

@[simp] theorem card_labels : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup

theorem len_eq_zero_iff : T.len = 0 ↔ T.α = [] := List.length_eq_zero_iff

theorem labels_nonempty_iff : T.labels.Nonempty ↔ 1 ≤ T.len := by
  rw [← Finset.card_pos, card_labels, Nat.succ_le_iff]

/-! ## Ranks -/

theorem rkA_def (i : ι) : T.rkA i = T.α.idxOf i := rfl

theorem rkB_def (i : ι) : T.rkB i = T.β.idxOf i := rfl

theorem rkA_lt_iff {i : ι} : T.rkA i < T.len ↔ i ∈ T.α := List.idxOf_lt_length_iff

theorem rkB_lt_iff {i : ι} : T.rkB i < T.len ↔ i ∈ T.α := by
  rw [← length_β, ← mem_β_iff]; exact List.idxOf_lt_length_iff

variable {T}

theorem rkA_lt {i : ι} (h : i ∈ T.α) : T.rkA i < T.len := T.rkA_lt_iff.mpr h

theorem rkB_lt {i : ι} (h : i ∈ T.α) : T.rkB i < T.len := T.rkB_lt_iff.mpr h

theorem len_pos_of_mem {i : ι} (h : i ∈ T.α) : 0 < T.len :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (rkA_lt h)

theorem getElem?_rkA {i : ι} (h : i ∈ T.α) : T.α[T.rkA i]? = some i := getElem?_idxOf_of_mem h

theorem getElem?_rkB {i : ι} (h : i ∈ T.α) : T.β[T.rkB i]? = some i :=
  getElem?_idxOf_of_mem (T.mem_β_iff.mpr h)

theorem getElem_rkA {i : ι} (h : T.rkA i < T.α.length) : T.α[T.rkA i] = i := List.getElem_idxOf h

theorem getElem_rkB {i : ι} (h : T.rkB i < T.β.length) : T.β[T.rkB i] = i := List.getElem_idxOf h

variable (T)

theorem rkA_getElem (j : ℕ) (h : j < T.α.length) : T.rkA T.α[j] = j := T.nodup.idxOf_getElem j h

theorem rkB_getElem (k : ℕ) (h : k < T.β.length) : T.rkB T.β[k] = k :=
  T.nodup_β.idxOf_getElem k h

/-- The label at the `α`-rank `j`. -/
theorem getElem?_α_iff {j : ℕ} {i : ι} : T.α[j]? = some i ↔ i ∈ T.α ∧ T.rkA i = j :=
  getElem?_eq_some_iff_idxOf T.nodup

/-- The label at the `β`-rank `k`. -/
theorem getElem?_β_iff {k : ℕ} {i : ι} : T.β[k]? = some i ↔ i ∈ T.α ∧ T.rkB i = k := by
  rw [← mem_β_iff]; exact getElem?_eq_some_iff_idxOf T.nodup_β

variable {T}

theorem rkA_eq_of_getElem? {j : ℕ} {i : ι} (h : T.α[j]? = some i) : T.rkA i = j :=
  (T.getElem?_α_iff.mp h).2

theorem rkB_eq_of_getElem? {k : ℕ} {i : ι} (h : T.β[k]? = some i) : T.rkB i = k :=
  (T.getElem?_β_iff.mp h).2

theorem mem_of_getElem?_α {j : ℕ} {i : ι} (h : T.α[j]? = some i) : i ∈ T.α :=
  (T.getElem?_α_iff.mp h).1

theorem mem_of_getElem?_β {k : ℕ} {i : ι} (h : T.β[k]? = some i) : i ∈ T.α :=
  (T.getElem?_β_iff.mp h).1

theorem exists_rkA_eq {j : ℕ} (h : j < T.len) : ∃ i ∈ T.α, T.rkA i = j :=
  ⟨T.α[j], List.getElem_mem h, T.rkA_getElem j h⟩

theorem exists_rkB_eq {k : ℕ} (h : k < T.len) : ∃ i ∈ T.α, T.rkB i = k := by
  have h' : k < T.β.length := by rwa [length_β]
  exact ⟨T.β[k], T.mem_β_iff.mp (List.getElem_mem h'), T.rkB_getElem k h'⟩

theorem rkA_inj {i j : ι} (hi : i ∈ T.α) (hj : j ∈ T.α) : T.rkA i = T.rkA j ↔ i = j :=
  ⟨idxOf_injOn _ hi hj, fun h ↦ h ▸ rfl⟩

theorem rkB_inj {i j : ι} (hi : i ∈ T.α) (hj : j ∈ T.α) : T.rkB i = T.rkB j ↔ i = j :=
  ⟨idxOf_injOn _ (T.mem_β_iff.mpr hi) (T.mem_β_iff.mpr hj), fun h ↦ h ▸ rfl⟩

variable (T)

theorem rkA_injOn : Set.InjOn T.rkA T.labels := fun _ hi _ hj h ↦
  (rkA_inj (T.mem_labels.mp hi) (T.mem_labels.mp hj)).mp h

theorem rkB_injOn : Set.InjOn T.rkB T.labels := fun _ hi _ hj h ↦
  (rkB_inj (T.mem_labels.mp hi) (T.mem_labels.mp hj)).mp h

theorem image_rkA : T.labels.image T.rkA = Finset.range T.len := by
  ext j
  simp only [Finset.mem_image, mem_labels, Finset.mem_range]
  exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ rkA_lt h, exists_rkA_eq⟩

theorem image_rkB : T.labels.image T.rkB = Finset.range T.len := by
  ext j
  simp only [Finset.mem_image, mem_labels, Finset.mem_range]
  exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ rkB_lt h, exists_rkB_eq⟩

theorem head?_α_iff {i : ι} : T.α.head? = some i ↔ i ∈ T.α ∧ T.rkA i = 0 := by
  rw [List.head?_eq_getElem?, getElem?_α_iff]

theorem head?_β_iff {i : ι} : T.β.head? = some i ↔ i ∈ T.α ∧ T.rkB i = 0 := by
  rw [List.head?_eq_getElem?, getElem?_β_iff]

theorem getLast?_α_iff {i : ι} : T.α.getLast? = some i ↔ i ∈ T.α ∧ T.rkA i = T.len - 1 := by
  rw [List.getLast?_eq_getElem?, getElem?_α_iff, length_α]

theorem getLast?_β_iff {i : ι} : T.β.getLast? = some i ↔ i ∈ T.α ∧ T.rkB i = T.len - 1 := by
  rw [List.getLast?_eq_getElem?, getElem?_β_iff, length_β]

/-! ## The exchange of the rows -/

@[simp] theorem swap_α : T.swap.α = T.β := rfl

@[simp] theorem swap_β : T.swap.β = T.α := rfl

@[simp] theorem swap_ρ : T.swap.ρ = T.ρ := rfl

@[simp] theorem swap_swap : T.swap.swap = T := rfl

@[simp] theorem rkA_swap (i : ι) : T.swap.rkA i = T.rkB i := rfl

@[simp] theorem rkB_swap (i : ι) : T.swap.rkB i = T.rkA i := rfl

@[simp] theorem len_swap : T.swap.len = T.len := T.length_β

theorem mem_swap_α {i : ι} : i ∈ T.swap.α ↔ i ∈ T.α := T.mem_β_iff

@[simp] theorem labels_swap : T.swap.labels = T.labels := T.toFinset_β

/-! ## Ratio classes -/

theorem mem_ratioClass {τ : ℤˣ} {i : ι} : i ∈ T.ratioClass τ ↔ i ∈ T.α ∧ T.ρ i = τ := by
  rw [ratioClass, Finset.mem_filter, mem_labels]

theorem ratioClass_subset (τ : ℤˣ) : T.ratioClass τ ⊆ T.labels := Finset.filter_subset _ _

theorem ratioClass_disjoint (τ : ℤˣ) : Disjoint (T.ratioClass τ) (T.ratioClass (-τ)) := by
  rw [Finset.disjoint_left]
  intro i h h'
  exact unit_ne_neg_self τ ((T.mem_ratioClass.mp h).2.symm.trans (T.mem_ratioClass.mp h').2)

theorem ratioClass_union (τ : ℤˣ) : T.ratioClass τ ∪ T.ratioClass (-τ) = T.labels := by
  ext i
  rw [Finset.mem_union, mem_ratioClass, mem_ratioClass, mem_labels, ← and_or_left, ← unit_ne_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, em _⟩⟩

theorem labels_sdiff_ratioClass (τ : ℤˣ) : T.labels \ T.ratioClass τ = T.ratioClass (-τ) := by
  rw [← T.ratioClass_union τ, Finset.union_sdiff_left,
    Finset.sdiff_eq_self_of_disjoint (T.ratioClass_disjoint τ).symm]

theorem card_ratioClass_add_neg (τ : ℤˣ) :
    (T.ratioClass τ).card + (T.ratioClass (-τ)).card = T.len := by
  rw [← Finset.card_union_of_disjoint (T.ratioClass_disjoint τ), ratioClass_union, card_labels]

theorem card_ratioClass_add : (T.ratioClass 1).card + (T.ratioClass (-1)).card = T.len :=
  T.card_ratioClass_add_neg 1

theorem card_ratioClass_le (τ : ℤˣ) : (T.ratioClass τ).card ≤ T.len := by
  have := T.card_ratioClass_add_neg τ; omega

theorem odd_card_ratioClass_neg_iff (τ : ℤˣ) (h : Odd T.len) :
    Odd (T.ratioClass (-τ)).card ↔ Even (T.ratioClass τ).card := by
  have := T.card_ratioClass_add_neg τ
  rw [Nat.odd_iff] at *
  rw [Nat.even_iff]
  omega

theorem even_card_ratioClass_neg_iff (τ : ℤˣ) (h : Even T.len) :
    Even (T.ratioClass (-τ)).card ↔ Even (T.ratioClass τ).card := by
  have := T.card_ratioClass_add_neg τ
  rw [Nat.even_iff] at *
  rw [Nat.even_iff]
  omega

theorem ratioClass_eq_labels_iff (τ : ℤˣ) : T.ratioClass τ = T.labels ↔ ∀ i ∈ T.α, T.ρ i = τ := by
  rw [ratioClass, Finset.filter_eq_self]
  simp only [mem_labels]

theorem ratioClass_eq_empty_iff (τ : ℤˣ) :
    T.ratioClass τ = ∅ ↔ ∀ i ∈ T.α, T.ρ i = -τ := by
  rw [ratioClass, Finset.filter_eq_empty_iff]
  simp only [mem_labels, ← unit_ne_iff, ne_eq]

theorem isConstant_iff_ratioClass : T.IsConstant ↔ ∃ τ, T.ratioClass τ = T.labels := by
  simp only [ratioClass_eq_labels_iff]; rfl

theorem isConstant_iff_empty : T.IsConstant ↔ T.ratioClass 1 = ∅ ∨ T.ratioClass (-1) = ∅ := by
  rw [ratioClass_eq_empty_iff, ratioClass_eq_empty_iff, neg_neg]
  constructor
  · rintro ⟨τ, h⟩
    rcases unit_cases τ with rfl | rfl
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem not_isConstant_iff :
    ¬ T.IsConstant ↔ (T.ratioClass 1).Nonempty ∧ (T.ratioClass (-1)).Nonempty := by
  rw [isConstant_iff_empty, not_or, ← Finset.ne_empty_iff_nonempty, ← Finset.ne_empty_iff_nonempty]

@[simp] theorem ratioClass_swap (τ : ℤˣ) : T.swap.ratioClass τ = T.ratioClass τ := by
  rw [ratioClass, labels_swap]; rfl

theorem isConstant_swap : T.swap.IsConstant ↔ T.IsConstant := by
  simp only [isConstant_iff_empty, ratioClass_swap]

end Strip
end SignedPermutationSnarks
end GraphPuzzles
