module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Section 6: blocks and common intervals, Lemma 6.1

A set `J` is an arc of a cyclic row if and only if no two labels of `J` are separated by two
labels outside `J` (`NC`). This description needs no choice of a starting label.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Int

open Strip (IsCycArc)

variable {ι : Type} [DecidableEq ι]

/-! ## Arcs as non-crossing sets -/

/-- No two labels of `J` are separated in the cyclic row `l` by two labels outside `J`. -/
def NC (l : List ι) (J : Finset ι) : Prop :=
  ∀ i ∈ J, ∀ k ∈ J, ∀ j ∈ l, ∀ x ∈ l, j ∉ J → x ∉ J →
    ¬ (l.idxOf i < l.idxOf j ∧ l.idxOf j < l.idxOf k ∧ l.idxOf k < l.idxOf x) ∧
    ¬ (l.idxOf j < l.idxOf i ∧ l.idxOf i < l.idxOf x ∧ l.idxOf x < l.idxOf k)

/-- The labels of `J` are consecutive in the row `l`. -/
def Conv (l : List ι) (J : Finset ι) : Prop :=
  ∀ i ∈ J, ∀ k ∈ J, ∀ j ∈ l, l.idxOf i < l.idxOf j → l.idxOf j < l.idxOf k → j ∈ J

theorem idx_ne {l : List ι} {J : Finset ι} {i j : ι} (hi : i ∈ l) (hj : j ∈ l) (h1 : i ∈ J)
    (h2 : j ∉ J) : l.idxOf i ≠ l.idxOf j :=
  fun e ↦ h2 (idxOf_injOn l hi hj e ▸ h1)

theorem nc_of_isCycArc {l : List ι} (hl : l.Nodup) {J : Finset ι} (h : IsCycArc l J) :
    NC l J := by
  obtain ⟨r, hr, hm⟩ := h.exists_rank hl
  have key : ∀ a ∈ l, (l.idxOf a + l.length - r) % l.length =
      if r ≤ l.idxOf a then l.idxOf a - r else l.idxOf a + l.length - r := by
    intro a ha
    have h1 := List.idxOf_lt_length_iff.mpr ha
    split_ifs with h2
    · rw [show l.idxOf a + l.length - r = l.idxOf a - r + l.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  intro i hi k hk j hj x hx hj' hx'
  obtain ⟨hil, hi⟩ := (hm i).mp hi
  obtain ⟨hkl, hk⟩ := (hm k).mp hk
  have hj' : ¬ _ := fun h ↦ hj' ((hm j).mpr ⟨hj, h⟩)
  have hx' : ¬ _ := fun h ↦ hx' ((hm x).mpr ⟨hx, h⟩)
  rw [key _ hil] at hi
  rw [key _ hkl] at hk
  rw [key _ hj] at hj'
  rw [key _ hx] at hx'
  have h1 := List.idxOf_lt_length_iff.mpr hil
  have h2 := List.idxOf_lt_length_iff.mpr hkl
  have h3 := List.idxOf_lt_length_iff.mpr hj
  have h4 := List.idxOf_lt_length_iff.mpr hx
  constructor <;> rintro ⟨h5, h6, h7⟩ <;> split_ifs at hi hk hj' hx' <;> omega

/-- A set of consecutive labels is an interval of ranks. -/
theorem Conv.exists_interval {l : List ι} {J : Finset ι} (hne : J.Nonempty)
    (hJ : ∀ i ∈ J, i ∈ l) (h : Conv l J) : ∃ p p', p' ≤ l.length ∧
      ∀ i, i ∈ J ↔ i ∈ l ∧ p ≤ l.idxOf i ∧ l.idxOf i < p' := by
  obtain ⟨a, ha, hmin⟩ := J.exists_min_image (fun i ↦ l.idxOf i) hne
  obtain ⟨b, hb, hmax⟩ := J.exists_max_image (fun i ↦ l.idxOf i) hne
  refine ⟨l.idxOf a, l.idxOf b + 1, List.idxOf_lt_length_iff.mpr (hJ b hb), fun i ↦
    ⟨fun hi ↦ ⟨hJ i hi, hmin i hi, Nat.lt_succ_of_le (hmax i hi)⟩, ?_⟩⟩
  rintro ⟨hi, h1, h2⟩
  by_contra hn
  have h3 := idx_ne (hJ a ha) hi ha hn
  have h4 := idx_ne (hJ b hb) hi hb hn
  exact hn (h a ha b hb i hi (by omega) (by omega))

/-- A set of labels that are consecutive in both rows is a block. -/
theorem isBlock_of_conv {T : Strip ι} {J : Finset ι} (hne : J.Nonempty) (hJ : J ⊆ T.labels)
    (hA : Conv T.α J) (hB : Conv T.β J) : T.IsBlock J := by
  have hJ' : ∀ i ∈ J, i ∈ T.α := fun i hi ↦ List.mem_toFinset.mp (hJ hi)
  obtain ⟨p, p', hp, h1⟩ := hA.exists_interval hne hJ'
  obtain ⟨q, q', hq, h2⟩ := hB.exists_interval hne fun i hi ↦ T.perm.mem_iff.mp (hJ' i hi)
  exact ⟨p, q, Strip.isBlockAt_of_intervals (p' := p') (q' := q') hne hp
    (by rwa [← T.perm.length_eq] at hq) h1 fun i ↦ by rw [h2 i, ← T.perm.mem_iff]; rfl⟩

theorem isCycArc_of_conv {l : List ι} (hl : l.Nodup) {J : Finset ι} (hne : J.Nonempty)
    (hJ : J ⊆ l.toFinset) (hlt : J.card < l.length) (h : Conv l J) : IsCycArc l J :=
  ((isBlock_of_conv (T := ⟨l, l, fun _ ↦ 1, hl, List.Perm.refl l⟩) hne hJ h h).isCommonInterval
    hlt).1

theorem isCycArc_of_nc {l : List ι} (hl : l.Nodup) {J : Finset ι} (hne : J.Nonempty)
    (hJ : J ⊆ l.toFinset) (hlt : J.card < l.length) (h : NC l J) : IsCycArc l J := by
  by_cases hc : Conv l J
  · exact isCycArc_of_conv hl hne hJ hlt hc
  have hmem : ∀ i ∈ J, i ∈ l := fun i hi ↦ List.mem_toFinset.mp (hJ hi)
  have hcard : (l.toFinset \ J).card = l.length - J.card := by
    rw [Finset.card_sdiff_of_subset hJ, List.toFinset_card_of_nodup hl]
  have hpos := hne.card_pos
  have hc' : Conv l (l.toFinset \ J) := by
    simp only [Conv, not_forall] at hc
    obtain ⟨i, hi, k, hk, j, hj, h1, h2, h3⟩ := hc
    intro x hx z hz y hy h4 h5
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hx hz ⊢
    refine ⟨hy, fun hyJ ↦ ?_⟩
    have a1 := h i hi k hk j hj x hx.1 h3 hx.2
    have a2 := h i hi k hk j hj z hz.1 h3 hz.2
    have a3 := h i hi k hk x hx.1 j hj hx.2 h3
    have a4 := h i hi y hyJ x hx.1 z hz.1 hx.2 hz.2
    have a5 := idx_ne (hmem i hi) hx.1 hi hx.2
    have a6 := h y hyJ k hk x hx.1 z hz.1 hx.2 hz.2
    have a7 := idx_ne (hmem k hk) hz.1 hk hz.2
    omega
  have := (isCycArc_of_conv hl (by rw [← Finset.card_pos]; omega) Finset.sdiff_subset
    (by omega) hc').compl hl
  rwa [Finset.sdiff_sdiff_eq_self hJ] at this

/-! ## Intersections and unions -/

theorem NC.inter {l : List ι} {I J : Finset ι} (hI : NC l I) (hIl : I ⊆ l.toFinset)
    (hJ : NC l J) {y : ι} (hy : y ∈ l) (hyI : y ∉ I) (hyJ : y ∉ J) : NC l (I ∩ J) := by
  intro i hi k hk j hj x hx hj' hx'
  rw [Finset.mem_inter] at hi hk
  have b1 := idx_ne (List.mem_toFinset.mp (hIl hi.1)) hy hi.1 hyI
  have b2 := idx_ne (List.mem_toFinset.mp (hIl hk.1)) hy hk.1 hyI
  rw [Finset.mem_inter, not_and_or] at hj' hx'
  have main : ∀ {A B : Finset ι}, NC l A → NC l B → i ∈ A → k ∈ A → i ∈ B → k ∈ B → y ∉ A →
      y ∉ B → j ∉ A → x ∉ B →
      ¬ (l.idxOf i < l.idxOf j ∧ l.idxOf j < l.idxOf k ∧ l.idxOf k < l.idxOf x) ∧
      ¬ (l.idxOf j < l.idxOf i ∧ l.idxOf i < l.idxOf x ∧ l.idxOf x < l.idxOf k) := by
    intro A B hA hB iA kA iB kB yA yB jA xB
    have a1 := hA i iA k kA j hj y hy jA yA
    have a2 := hA i iA k kA y hy j hj yA jA
    have a3 := hB i iB k kB x hx y hy xB yB
    have a4 := hB i iB k kB y hy x hx yB xB
    omega
  rcases hj' with hj' | hj' <;> rcases hx' with hx' | hx'
  · exact hI i hi.1 k hk.1 j hj x hx hj' hx'
  · exact main hI hJ hi.1 hk.1 hi.2 hk.2 hyI hyJ hj' hx'
  · exact main hJ hI hi.2 hk.2 hi.1 hk.1 hyJ hyI hj' hx'
  · exact hJ i hi.2 k hk.2 j hj x hx hj' hx'

theorem NC.compl {l : List ι} {J : Finset ι} (h : NC l J) : NC l (l.toFinset \ J) := by
  intro i hi k hk j hj x hx hj' hx'
  simp only [Finset.mem_sdiff, List.mem_toFinset, not_and, not_not] at hi hk hj' hx'
  exact (h j (hj' hj) x (hx' hx) i hi.1 k hk.1 hi.2 hk.2).symm

/-- The union is the complement of the intersection of the complements. -/
theorem NC.union {l : List ι} {I J : Finset ι} (hIl : I ⊆ l.toFinset) (hJl : J ⊆ l.toFinset)
    (hI : NC l I) (hJ : NC l J) {m : ι} (hmI : m ∈ I) (hmJ : m ∈ J) : NC l (I ∪ J) := by
  have := (hI.compl.inter Finset.sdiff_subset hJ.compl (List.mem_toFinset.mp (hIl hmI))
    (fun h ↦ (Finset.mem_sdiff.mp h).2 hmI) fun h ↦ (Finset.mem_sdiff.mp h).2 hmJ).compl
  rwa [← Finset.sdiff_union_distrib, Finset.sdiff_sdiff_eq_self (Finset.union_subset hIl hJl)]
    at this

/-! ## Common intervals -/

theorem isCommonInterval_iff_nc {T : Strip ι} {J : Finset ι} : T.IsCommonInterval J ↔
    J.Nonempty ∧ J ⊆ T.labels ∧ J.card < T.len ∧ NC T.α J ∧ NC T.β J := by
  constructor
  · intro h
    exact ⟨h.nonempty, h.subset, h.card_lt, nc_of_isCycArc T.nodup h.1,
      nc_of_isCycArc T.nodup_β h.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨isCycArc_of_nc T.nodup h1 h2 h3 h4, isCycArc_of_nc T.nodup_β h1 ?_ ?_ h5⟩
    · rwa [Strip.toFinset_β]
    · rwa [Strip.length_β]

theorem card_lt_of_notMem {T : Strip ι} {J : Finset ι} (hJ : J ⊆ T.labels) {y : ι}
    (hy : y ∈ T.labels) (hyJ : y ∉ J) : J.card < T.len := by
  rw [← Strip.card_labels]
  exact Finset.card_lt_card ⟨hJ, fun h ↦ hyJ (h hy)⟩

theorem overlap_inter {T : Strip ι} {I J : Finset ι} (hI : T.IsCommonInterval I)
    (hJ : T.IsCommonInterval J) (hne : (I ∩ J).Nonempty) (hu : I ∪ J ≠ T.labels) :
    T.IsCommonInterval (I ∩ J) ∧ T.IsCommonInterval (I ∪ J) := by
  obtain ⟨-, i2, -, i4, i5⟩ := isCommonInterval_iff_nc.mp hI
  obtain ⟨-, j2, -, j4, j5⟩ := isCommonInterval_iff_nc.mp hJ
  have hsub := Finset.union_subset i2 j2
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ T.labels, y ∉ I ∪ J := by
    by_contra hc
    push Not at hc
    exact hu (hsub.antisymm hc)
  have hyn' := hyn
  rw [Finset.mem_union, not_or] at hyn'
  have hyα : y ∈ T.α := List.mem_toFinset.mp hy
  have hyβ : y ∈ T.β := T.perm.mem_iff.mp hyα
  have i2' : I ⊆ T.β.toFinset := by rwa [Strip.toFinset_β]
  obtain ⟨m, hm⟩ := hne
  have hm' := Finset.mem_inter.mp hm
  have hs : I ∩ J ⊆ T.labels := Finset.inter_subset_left.trans i2
  exact ⟨isCommonInterval_iff_nc.mpr ⟨⟨m, hm⟩, hs,
      card_lt_of_notMem hs hy fun h ↦ hyn'.1 (Finset.mem_inter.mp h).1,
      i4.inter i2 j4 hyα hyn'.1 hyn'.2, i5.inter i2' j5 hyβ hyn'.1 hyn'.2⟩,
    isCommonInterval_iff_nc.mpr ⟨⟨m, Finset.mem_union_left _ hm'.1⟩, hsub,
      card_lt_of_notMem hsub hy hyn, NC.union i2 j2 i4 j4 hm'.1 hm'.2,
      NC.union i2' (by rwa [Strip.toFinset_β]) i5 j5 hm'.1 hm'.2⟩⟩

theorem overlap_sdiff {T : Strip ι} {I J : Finset ι} (hI : T.IsCommonInterval I)
    (hJ : T.IsCommonInterval J) (h1 : ¬ I ⊆ J) (h2 : ¬ J ⊆ I) :
    T.IsCommonInterval (I \ J) := by
  obtain ⟨a, ha, haJ⟩ := Finset.not_subset.mp h1
  obtain ⟨b, hb, hbI⟩ := Finset.not_subset.mp h2
  have e : I ∩ (T.labels \ J) = I \ J := by
    rw [← Finset.inter_sdiff_assoc, Finset.inter_eq_left.mpr hI.subset]
  rw [← e]
  refine (overlap_inter hI hJ.compl ⟨a, ?_⟩ fun hu ↦ ?_).1
  · rw [e]
    exact Finset.mem_sdiff.mpr ⟨ha, haJ⟩
  · have := hu ▸ hJ.subset hb
    simp only [Finset.mem_union, Finset.mem_sdiff] at this
    tauto

/-- **Lemma 6.1.** -/
theorem s6OverlapStatement : S6OverlapStatement := by
  intro ι _ T I J hI hJ hne hu
  obtain ⟨h1, h2⟩ := overlap_inter hI hJ hne hu
  exact ⟨h1, h2, fun h3 h4 ↦ ⟨overlap_sdiff hI hJ h3 h4, overlap_sdiff hJ hI h4 h3⟩⟩

/-- An arc inside a proper interval of ranks is an interval of ranks. -/
theorem conv_of_nc {T : Strip ι} {I J : Finset ι} {p q : ℕ} (hI : T.IsBlockAt I p q)
    (hlt : I.card < T.len) (hJI : J ⊆ I) (h : NC T.α J) : Conv T.α J := by
  intro i hi k hk j hj h1 h2
  by_contra hn
  obtain ⟨x, hx, hxI⟩ : ∃ x ∈ T.labels, x ∉ I := by
    by_contra hc
    push Not at hc
    rw [← Strip.card_labels] at hlt
    exact absurd (Finset.card_le_card hc) (by omega)
  have hxα : x ∈ T.α := List.mem_toFinset.mp hx
  have a1 := hI.le_rkA (hJI hi)
  have a2 := hI.rkA_lt (hJI hk)
  have a3 := hI.rkA_of_notMem hxα hxI
  have a4 := h i hi k hk j hj x hxα hn fun hc ↦ hxI (hJI hc)
  have a5 := h i hi k hk x hxα j hj (fun hc ↦ hxI (hJI hc)) hn
  simp only [Strip.rkA] at a1 a2 a3
  omega

theorem nc_restrict {T : Strip ι} {J : Finset ι} (K : Finset ι) (hJ : J ⊆ T.labels)
    (h : NC T.α J) : NC (T.restrict K).α (J ∩ K) := by
  intro i hi k hk j hj x hx hj' hx'
  rw [Finset.mem_inter] at hi hk
  rw [Strip.mem_restrict_α] at hj hx
  have hi' : i ∈ T.α := List.mem_toFinset.mp (hJ hi.1)
  have hk' : k ∈ T.α := List.mem_toFinset.mp (hJ hk.1)
  have a := h i hi.1 k hk.1 j hj.1 x hx.1 (fun hc ↦ hj' (Finset.mem_inter.mpr ⟨hc, hj.2⟩))
    fun hc ↦ hx' (Finset.mem_inter.mpr ⟨hc, hx.2⟩)
  have b1 := Strip.rkA_restrict_lt_iff hi' hj.1 hi.2 hj.2
  have b2 := Strip.rkA_restrict_lt_iff hj.1 hk' hj.2 hk.2
  have b3 := Strip.rkA_restrict_lt_iff hk' hx.1 hk.2 hx.2
  have b4 := Strip.rkA_restrict_lt_iff hj.1 hi' hj.2 hi.2
  have b5 := Strip.rkA_restrict_lt_iff hi' hx.1 hi.2 hx.2
  have b6 := Strip.rkA_restrict_lt_iff hx.1 hk' hx.2 hk.2
  simp only [Strip.rkA] at b1 b2 b3 b4 b5 b6
  rw [b1, b2, b3, b4, b5, b6]
  exact a

/-- Blocks and common intervals. -/
theorem s6IntervalStatement : S6IntervalStatement := by
  intro ι _ T
  refine ⟨fun J h hlt ↦ h.isCommonInterval hlt, ?_, ?_, fun J h ↦ h.compl, ?_, ?_⟩
  · rintro I J ⟨p, q, hI⟩
    constructor
    · intro h
      have hJI : J ⊆ I := by
        have := h.subset
        rwa [hI.labels_restrict] at this
      exact ⟨(hI.isBlock_restrict_iff hJI).mp h, hJI⟩
    · rintro ⟨h, hJI⟩
      exact (hI.isBlock_restrict_iff hJI).mpr h
  · rintro I J ⟨p, q, hI⟩ hlt hJI hJ
    obtain ⟨j1, j2, -, j4, j5⟩ := isCommonInterval_iff_nc.mp hJ
    exact isBlock_of_conv j1 j2 (conv_of_nc hI hlt hJI j4)
      (conv_of_nc hI.swap (by rwa [Strip.len_swap]) hJI j5)
  · intro i hi h2
    exact (Strip.isBlock_singleton hi).isCommonInterval (by rw [Finset.card_singleton]; omega)
  · intro J K hJ hne hn
    obtain ⟨-, j2, -, j4, j5⟩ := isCommonInterval_iff_nc.mp hJ
    obtain ⟨y, hy, hyJ⟩ := Finset.not_subset.mp hn
    have hs : J ∩ K ⊆ (T.restrict K).labels := by
      rw [Strip.labels_restrict]
      exact Finset.inter_subset_inter_right j2
    refine isCommonInterval_iff_nc.mpr ⟨hne, hs, card_lt_of_notMem hs
      (by rwa [Strip.labels_restrict]) fun h ↦ hyJ (Finset.mem_inter.mp h).1,
      nc_restrict K j2 j4, ?_⟩
    have := nc_restrict (T := T.swap) K (by rwa [Strip.labels_swap]) j5
    rwa [Strip.restrict_swap] at this

end S6Int
end SignedPermutationSnarks
end GraphPuzzles
