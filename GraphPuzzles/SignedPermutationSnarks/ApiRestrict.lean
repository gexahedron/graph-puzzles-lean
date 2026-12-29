module

public import GraphPuzzles.SignedPermutationSnarks.ApiBlock

@[expose] public section

/-!
# Basic lemmas: restriction of a strip
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

variable {ι : Type} [DecidableEq ι]

/-! ## Filtered lists -/

theorem mem_filter_mem {l : List ι} {K : Finset ι} {i : ι} :
    i ∈ l.filter (· ∈ K) ↔ i ∈ l ∧ i ∈ K := by
  rw [List.mem_filter, decide_eq_true_eq]

/-- The rank in a filtered list is the number of chosen entries of smaller rank. -/
theorem idxOf_filter {l : List ι} (hl : l.Nodup) (P : ι → Bool) {i : ι} (hi : i ∈ l)
    (hP : P i = true) :
    (l.filter P).idxOf i = (l.toFinset.filter fun a ↦ P a = true ∧ l.idxOf a < l.idxOf i).card := by
  have hlt : l.idxOf i < l.length := List.idxOf_lt_length_iff.mpr hi
  have hnd : (l.filter P).Nodup := hl.filter _
  have hsplit : l.filter P = (l.take (l.idxOf i)).filter P ++ (l.drop (l.idxOf i)).filter P := by
    rw [← List.filter_append, List.take_append_drop]
  have hdrop : (l.drop (l.idxOf i)).filter P = i :: (l.drop (l.idxOf i + 1)).filter P := by
    rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf, List.filter_cons_of_pos hP]
  have h1 : (l.filter P)[((l.take (l.idxOf i)).filter P).length]? = some i := by
    rw [hsplit, hdrop, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  rw [idxOf_eq_of_getElem? hnd h1,
    ← List.toFinset_card_of_nodup ((hl.sublist (List.take_sublist _ _)).filter _)]
  congr 1
  ext a
  rw [List.mem_toFinset, List.mem_filter, mem_take_iff_idxOf hl, Finset.mem_filter,
    List.mem_toFinset]
  tauto

theorem idxOf_filter_lt_iff {l : List ι} (hl : l.Nodup) (P : ι → Bool) {i j : ι} (hi : i ∈ l)
    (hj : j ∈ l) (hPi : P i = true) (hPj : P j = true) :
    (l.filter P).idxOf i < (l.filter P).idxOf j ↔ l.idxOf i < l.idxOf j := by
  have key : ∀ i j : ι, i ∈ l → j ∈ l → P i = true → P j = true → l.idxOf i < l.idxOf j →
      (l.filter P).idxOf i < (l.filter P).idxOf j := by
    intro i j hi hj hPi hPj h
    rw [idxOf_filter hl P hi hPi, idxOf_filter hl P hj hPj]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ ?_, fun e ↦ ?_⟩
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1, ha.2.2.trans h⟩
    · have : i ∈ l.toFinset.filter fun a ↦ P a = true ∧ l.idxOf a < l.idxOf j :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi, hPi, h⟩
      rw [← e, Finset.mem_filter] at this
      exact lt_irrefl _ this.2.2
  refine ⟨fun h ↦ ?_, key i j hi hj hPi hPj⟩
  by_contra h'
  rcases Nat.lt_or_ge (l.idxOf j) (l.idxOf i) with h2 | h2
  · exact lt_asymm h (key j i hj hi hPj hPi h2)
  · rw [idxOf_injOn l hi hj (by omega)] at h
    exact lt_irrefl _ h

namespace Strip

variable (T : Strip ι)

/-! ## Rows and labels of a restriction -/

theorem restrict_α (K : Finset ι) : (T.restrict K).α = T.α.filter (· ∈ K) := rfl

theorem restrict_β (K : Finset ι) : (T.restrict K).β = T.β.filter (· ∈ K) := rfl

@[simp] theorem restrict_ρ (K : Finset ι) : (T.restrict K).ρ = T.ρ := rfl

@[simp] theorem mem_restrict_α {K : Finset ι} {i : ι} : i ∈ (T.restrict K).α ↔ i ∈ T.α ∧ i ∈ K :=
  mem_filter_mem

@[simp] theorem restrict_swap (K : Finset ι) : T.swap.restrict K = (T.restrict K).swap := rfl

@[simp] theorem labels_restrict (K : Finset ι) : (T.restrict K).labels = T.labels ∩ K := by
  ext i; rw [mem_labels, mem_restrict_α, Finset.mem_inter, mem_labels]

theorem labels_restrict_of_subset {K : Finset ι} (h : K ⊆ T.labels) :
    (T.restrict K).labels = K := by
  rw [labels_restrict, Finset.inter_eq_right.mpr h]

theorem len_restrict (K : Finset ι) : (T.restrict K).len = (T.labels ∩ K).card := by
  rw [← card_labels, labels_restrict]

theorem len_restrict_of_subset {K : Finset ι} (h : K ⊆ T.labels) :
    (T.restrict K).len = K.card := by
  rw [← card_labels, labels_restrict_of_subset T h]

theorem ratioClass_restrict (K : Finset ι) (τ : ℤˣ) :
    (T.restrict K).ratioClass τ = T.ratioClass τ ∩ K := by
  ext i
  rw [mem_ratioClass, mem_restrict_α, Finset.mem_inter, mem_ratioClass, restrict_ρ]
  tauto

theorem restrict_congr {K K' : Finset ι} (h : T.labels ∩ K = T.labels ∩ K') :
    T.restrict K = T.restrict K' := by
  have key : ∀ i ∈ T.α, (i ∈ K ↔ i ∈ K') := by
    intro i hi
    have := Finset.ext_iff.mp h i
    simpa only [Finset.mem_inter, mem_labels, hi, true_and] using this
  refine ext' ?_ ?_ rfl
  · exact List.filter_congr fun i hi ↦ by simp only [key i hi]
  · exact List.filter_congr fun i hi ↦ by simp only [key i (T.mem_β_iff.mp hi)]

@[simp] theorem restrict_labels : T.restrict T.labels = T := by
  refine ext' ?_ ?_ rfl
  · exact List.filter_eq_self.mpr fun i hi ↦ by simpa using hi
  · exact List.filter_eq_self.mpr fun i hi ↦ by simpa using T.mem_β_iff.mp hi

theorem restrict_restrict (K K' : Finset ι) :
    (T.restrict K).restrict K' = T.restrict (K ∩ K') := by
  refine ext' ?_ ?_ rfl <;>
  · simp only [restrict_α, restrict_β, List.filter_filter]
    exact List.filter_congr fun i _ ↦ by
      rw [Bool.and_comm]; simp

theorem restrict_restrict_of_subset {K K' : Finset ι} (h : K' ⊆ K) :
    (T.restrict K).restrict K' = T.restrict K' := by
  rw [restrict_restrict, Finset.inter_eq_right.mpr h]

theorem isConstant_restrict {K : Finset ι} (h : T.IsConstant) : (T.restrict K).IsConstant := by
  obtain ⟨τ, h⟩ := h
  exact ⟨τ, fun i hi ↦ h i (T.mem_restrict_α.mp hi).1⟩

/-! ## Ranks in a restriction -/

variable {T}

/-- The rank in a restriction is the number of labels of `K` of smaller rank. -/
theorem rkA_restrict {K : Finset ι} {i : ι} (hi : i ∈ T.α) (hK : i ∈ K) :
    (T.restrict K).rkA i = ((T.labels ∩ K).filter fun a ↦ T.rkA a < T.rkA i).card := by
  rw [rkA_def, restrict_α, idxOf_filter T.nodup _ hi (by simpa using hK)]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_inter, decide_eq_true_eq, and_assoc]
  rfl

theorem rkB_restrict {K : Finset ι} {i : ι} (hi : i ∈ T.α) (hK : i ∈ K) :
    (T.restrict K).rkB i = ((T.labels ∩ K).filter fun a ↦ T.rkB a < T.rkB i).card := by
  have := rkA_restrict (T := T.swap) (T.mem_swap_α.mpr hi) hK
  rw [labels_swap] at this
  exact this

/-- A restriction keeps the order of the first row. -/
theorem rkA_restrict_lt_iff {K : Finset ι} {i j : ι} (hi : i ∈ T.α) (hj : j ∈ T.α) (hiK : i ∈ K)
    (hjK : j ∈ K) : (T.restrict K).rkA i < (T.restrict K).rkA j ↔ T.rkA i < T.rkA j :=
  idxOf_filter_lt_iff T.nodup _ hi hj (by simpa using hiK) (by simpa using hjK)

/-- A restriction keeps the order of the second row. -/
theorem rkB_restrict_lt_iff {K : Finset ι} {i j : ι} (hi : i ∈ T.α) (hj : j ∈ T.α) (hiK : i ∈ K)
    (hjK : j ∈ K) : (T.restrict K).rkB i < (T.restrict K).rkB j ↔ T.rkB i < T.rkB j :=
  rkA_restrict_lt_iff (T := T.swap) (T.mem_swap_α.mpr hi) (T.mem_swap_α.mpr hj) hiK hjK

/-! ## Restriction to a block -/

variable {J K : Finset ι} {p q p' q' : ℕ}

theorem filter_eq_segA_of_mem_iff {k : ℕ} (P : ι → Bool)
    (h : ∀ i ∈ T.α, P i = true ↔ p ≤ T.rkA i ∧ T.rkA i < p + k) : T.α.filter P = T.segA p k := by
  conv_lhs => rw [T.α_eq_append p k]
  rw [List.filter_append, List.filter_append]
  have h1 : (T.α.take p).filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := (mem_take_iff_idxOf T.nodup p a).mp ha
    rw [h a this.1, rkA_def]
    omega
  have h2 : (T.segA p k).filter P = T.segA p k := by
    rw [List.filter_eq_self]
    intro a ha
    have := T.mem_segA.mp ha
    exact (h a this.1).mpr this.2
  have h3 : (T.α.drop (p + k)).filter P = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := (mem_drop_iff_idxOf T.nodup (p + k) a).mp ha
    rw [h a this.1, rkA_def]
    omega
  rw [h1, h2, h3, List.nil_append, List.append_nil]

namespace IsBlockAt

theorem restrict_α (h : T.IsBlockAt J p q) : (T.restrict J).α = T.segA p J.card :=
  filter_eq_segA_of_mem_iff _ fun i hi ↦ by
    rw [decide_eq_true_eq, h.mem_iff_A]; exact and_iff_right hi

theorem restrict_β (h : T.IsBlockAt J p q) : (T.restrict J).β = T.segB q J.card :=
  h.swap.restrict_α

theorem len_restrict (h : T.IsBlockAt J p q) : (T.restrict J).len = J.card :=
  T.len_restrict_of_subset h.subset

theorem labels_restrict (h : T.IsBlockAt J p q) : (T.restrict J).labels = J :=
  T.labels_restrict_of_subset h.subset

theorem mem_restrict (h : T.IsBlockAt J p q) {i : ι} : i ∈ (T.restrict J).α ↔ i ∈ J := by
  rw [mem_restrict_α]; exact ⟨fun h ↦ h.2, fun hi ↦ ⟨h.mem_α hi, hi⟩⟩

theorem rkA_restrict (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) :
    (T.restrict J).rkA i = T.rkA i - p := by
  have h1 := h.le_rkA hi
  have h2 := h.rkA_lt hi
  apply rkA_eq_of_getElem?
  rw [h.restrict_α, getElem?_segA _ (by omega), Nat.add_sub_cancel' h1]
  exact getElem?_rkA (h.mem_α hi)

theorem rkB_restrict (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) :
    (T.restrict J).rkB i = T.rkB i - q :=
  h.swap.rkA_restrict hi

/-- The rank in `T`, from the rank in the restriction to a block. -/
theorem rkA_eq_add (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) :
    T.rkA i = p + (T.restrict J).rkA i := by
  rw [h.rkA_restrict hi, Nat.add_sub_cancel' (h.le_rkA hi)]

theorem rkB_eq_add (h : T.IsBlockAt J p q) {i : ι} (hi : i ∈ J) :
    T.rkB i = q + (T.restrict J).rkB i :=
  h.swap.rkA_eq_add hi

/-- A block of `T|J` is a block of `T`, with shifted offsets. -/
theorem of_restrict (h : T.IsBlockAt J p q) (hK : (T.restrict J).IsBlockAt K p' q') :
    T.IsBlockAt K (p + p') (q + q') := by
  have hKJ : K ⊆ J := fun i hi ↦ h.mem_restrict.mp (hK.mem_α hi)
  refine isBlockAt_of_bounds hK.nonempty (hKJ.trans h.subset) ?_ ?_
  · intro i hi
    have h1 := h.rkA_eq_add (hKJ hi)
    have h2 := hK.le_rkA hi
    have h3 := hK.rkA_lt hi
    omega
  · intro i hi
    have h1 := h.rkB_eq_add (hKJ hi)
    have h2 := hK.le_rkB hi
    have h3 := hK.rkB_lt hi
    omega

/-- A block of `T` contained in the block `J` is a block of `T|J`. -/
theorem restrict_of_subset (h : T.IsBlockAt J p q) (hK : T.IsBlockAt K p' q') (hKJ : K ⊆ J) :
    p ≤ p' ∧ q ≤ q' ∧ (T.restrict J).IsBlockAt K (p' - p) (q' - q) := by
  obtain ⟨i, hi, e⟩ := hK.exists_rkA hK.card_pos
  obtain ⟨k, hk, f⟩ := hK.exists_rkB hK.card_pos
  have h1 := h.le_rkA (hKJ hi)
  have h2 := h.le_rkB (hKJ hk)
  refine ⟨by omega, by omega, isBlockAt_of_bounds hK.nonempty
    (by rw [h.labels_restrict]; exact hKJ) ?_ ?_⟩
  · intro a ha
    rw [h.rkA_restrict (hKJ ha)]
    have h3 := hK.le_rkA ha
    have h4 := hK.rkA_lt ha
    omega
  · intro a ha
    rw [h.rkB_restrict (hKJ ha)]
    have h3 := hK.le_rkB ha
    have h4 := hK.rkB_lt ha
    omega

theorem isBlock_restrict_iff (h : T.IsBlockAt J p q) (hKJ : K ⊆ J) :
    (T.restrict J).IsBlock K ↔ T.IsBlock K :=
  ⟨fun ⟨_, _, hK⟩ ↦ (h.of_restrict hK).isBlock,
    fun ⟨_, _, hK⟩ ↦ (h.restrict_of_subset hK hKJ).2.2.isBlock⟩

/-- The restriction to a block is primitive if and only if the block contains no block `K` with
`2 ≤ |K| < |J|`. -/
theorem isPrimitive_restrict_iff (h : T.IsBlockAt J p q) :
    (T.restrict J).IsPrimitive ↔ ∀ K, K ⊆ J → T.IsBlock K → K.card ≤ 1 ∨ K = J := by
  constructor
  · intro hP K hKJ hK
    refine (hP K ((h.isBlock_restrict_iff hKJ).mpr hK)).imp_right fun e ↦ ?_
    exact Finset.eq_of_subset_of_card_le hKJ (by rw [e, h.len_restrict])
  · intro hP K hK
    have hKJ : K ⊆ J := by have := hK.subset; rwa [h.labels_restrict] at this
    refine (hP K hKJ ((h.isBlock_restrict_iff hKJ).mp hK)).imp_right fun e ↦ ?_
    rw [e, h.len_restrict]

end IsBlockAt

/-- Restriction keeps blocks: `J ∩ K` is a block of `T|K`, if it is not empty. -/
theorem IsBlock.inter_restrict (h : T.IsBlock J) (hne : (J ∩ K).Nonempty) :
    (T.restrict K).IsBlock (J ∩ K) := by
  obtain ⟨p, q, h⟩ := h
  have hin : ∀ i ∈ J ∩ K, i ∈ T.α ∧ i ∈ J ∧ i ∈ K := fun i hi ↦
    ⟨h.mem_α (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi)⟩
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (J ∩ K) (T.restrict K).rkA hne
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image (J ∩ K) (T.restrict K).rkA hne
  obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image (J ∩ K) (T.restrict K).rkB hne
  obtain ⟨d, hd, hdmax⟩ := Finset.exists_max_image (J ∩ K) (T.restrict K).rkB hne
  have hb' := Strip.rkA_lt (T.mem_restrict_α.mpr ⟨(hin b hb).1, (hin b hb).2.2⟩)
  have hd' := Strip.rkB_lt (T.mem_restrict_α.mpr ⟨(hin d hd).1, (hin d hd).2.2⟩)
  refine ⟨(T.restrict K).rkA a, (T.restrict K).rkB c, isBlockAt_of_intervals
    (p' := (T.restrict K).rkA b + 1) (q' := (T.restrict K).rkB d + 1) hne hb' hd' ?_ ?_⟩
  · intro i
    constructor
    · intro hi
      have h1 := hamin i hi
      have h2 := hbmax i hi
      exact ⟨T.mem_restrict_α.mpr ⟨(hin i hi).1, (hin i hi).2.2⟩, h1, by omega⟩
    · rintro ⟨hi, h1, h2⟩
      obtain ⟨hi, hiK⟩ := T.mem_restrict_α.mp hi
      have h3 : ¬ T.rkA i < T.rkA a := by
        rw [← rkA_restrict_lt_iff hi (hin a ha).1 hiK (hin a ha).2.2]; omega
      have h4 : ¬ T.rkA b < T.rkA i := by
        rw [← rkA_restrict_lt_iff (hin b hb).1 hi (hin b hb).2.2 hiK]; omega
      have h5 := h.le_rkA (hin a ha).2.1
      have h6 := h.rkA_lt (hin b hb).2.1
      exact Finset.mem_inter.mpr ⟨h.mem_iff_A.mpr ⟨hi, by omega, by omega⟩, hiK⟩
  · intro i
    constructor
    · intro hi
      have h1 := hcmin i hi
      have h2 := hdmax i hi
      exact ⟨T.mem_restrict_α.mpr ⟨(hin i hi).1, (hin i hi).2.2⟩, h1, by omega⟩
    · rintro ⟨hi, h1, h2⟩
      obtain ⟨hi, hiK⟩ := T.mem_restrict_α.mp hi
      have h3 : ¬ T.rkB i < T.rkB c := by
        rw [← rkB_restrict_lt_iff hi (hin c hc).1 hiK (hin c hc).2.2]; omega
      have h4 : ¬ T.rkB d < T.rkB i := by
        rw [← rkB_restrict_lt_iff (hin d hd).1 hi (hin d hd).2.2 hiK]; omega
      have h5 := h.le_rkB (hin c hc).2.1
      have h6 := h.rkB_lt (hin d hd).2.1
      exact Finset.mem_inter.mpr ⟨h.mem_iff_B.mpr ⟨hi, by omega, by omega⟩, hiK⟩

end Strip
end SignedPermutationSnarks
end GraphPuzzles
