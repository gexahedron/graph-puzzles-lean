module

public import GraphPuzzles.SignedPermutationSnarks.EncCount

@[expose] public section

/-!
# Positions and ranks, and the parity of `t` on a block
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Enc

variable {ι : Type} [DecidableEq ι]

theorem sum_card_parity (S : Finset (Finset ι)) :
    (S.card + (S.filter fun J ↦ Even J.card).card) % 2 = (∑ J ∈ S, J.card) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert J S hJ ih =>
    rw [Finset.card_insert_of_notMem hJ, Finset.sum_insert hJ, Finset.filter_insert]
    by_cases h : Even J.card
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [hJ])]
      rw [Nat.even_iff] at h
      omega
    · simp only [h, ↓reduceIte]
      rw [Nat.not_even_iff] at h
      omega

/-- Equation (4.8) for one row, at a rank `j` that is not inside a block. -/
theorem ent_parity {𝒥 : Finset (Finset ι)} {l : List ι} (hl : l.Nodup)
    (hJ : ∀ J ∈ 𝒥, ∃ p, RowAt l J p) (hd : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J')
    {j : ℕ} (hj : j ≤ l.length)
    (hb : ∀ J ∈ 𝒥, (∀ a ∈ J, l.idxOf a < j) ∨ ∀ a ∈ J, j ≤ l.idxOf a) :
    (ent 𝒥 l j + (𝒥.filter fun J ↦ Even J.card ∧ ∀ a ∈ J, l.idxOf a < j).card) % 2 = j % 2 := by
  have h1 : (l.toFinset.filter fun a ↦ l.idxOf a < j).card = j := by
    have : (l.toFinset.filter fun a ↦ l.idxOf a < j) = (l.take j).toFinset := by
      ext a
      simp only [Finset.mem_filter, List.mem_toFinset, mem_take' hl]
    rw [this, List.toFinset_card_of_nodup (hl.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have h2 : (l.toFinset.filter fun a ↦ l.idxOf a < j) =
      (l.toFinset.filter fun a ↦ l.idxOf a < j ∧ ∀ J ∈ 𝒥, a ∉ J) ∪
        (𝒥.filter fun J ↦ ∀ a ∈ J, l.idxOf a < j).biUnion id := by
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hout : ∀ J ∈ 𝒥, a ∉ J
      · exact .inl ⟨h1, h2, hout⟩
      · push Not at hout
        obtain ⟨J, h, haJ⟩ := hout
        refine .inr ⟨J, ⟨h, (hb J h).resolve_right fun h' ↦ ?_⟩, haJ⟩
        have := h' a haJ
        omega
    · rintro (⟨h1, h2, -⟩ | ⟨J, ⟨h, h2⟩, haJ⟩)
      · exact ⟨h1, h2⟩
      · obtain ⟨p, hp⟩ := hJ J h
        exact ⟨((hp.2.2 a).mp haJ).1, h2 a haJ⟩
  have h3 : Disjoint (l.toFinset.filter fun a ↦ l.idxOf a < j ∧ ∀ J ∈ 𝒥, a ∉ J)
      ((𝒥.filter fun J ↦ ∀ a ∈ J, l.idxOf a < j).biUnion id) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [Finset.mem_filter, Finset.mem_biUnion, id] at ha ha'
    obtain ⟨J, ⟨h, -⟩, haJ⟩ := ha'
    exact ha.2.2 J h haJ
  rw [h2, Finset.card_union_of_disjoint h3, Finset.card_biUnion] at h1
  · have h4 := sum_card_parity (𝒥.filter fun J ↦ ∀ a ∈ J, l.idxOf a < j)
    have h5 : ((𝒥.filter fun J ↦ ∀ a ∈ J, l.idxOf a < j).filter fun J ↦ Even J.card) =
        𝒥.filter fun J ↦ Even J.card ∧ ∀ a ∈ J, l.idxOf a < j := by
      ext J
      simp only [Finset.mem_filter]
      tauto
    rw [h5] at h4
    simp only [id] at h1
    unfold ent
    omega
  · intro J h J' h' hne
    exact hd J (Finset.mem_filter.mp h).1 J' (Finset.mem_filter.mp h').1 hne

/-- Equation (4.8) for one row. -/
theorem pos_row {𝒥 : Finset (Finset ι)} {l : List ι} (hl : l.Nodup)
    (hJ : ∀ J ∈ 𝒥, ∃ p, RowAt l J p) (hd : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J ≠ J' → Disjoint J J') :
    (∀ i ∈ l, (∀ J ∈ 𝒥, i ∉ J) → (Strip.entriesBefore 𝒥 l i +
      (𝒥.filter fun J ↦ Even J.card ∧ ∀ a ∈ J, l.idxOf a < l.idxOf i).card) % 2 =
        l.idxOf i % 2) ∧
    (Strip.numEntries 𝒥 l + (𝒥.filter fun J ↦ Even J.card).card) % 2 = l.length % 2 := by
  constructor
  · intro i hi hout
    rw [entriesBefore_eq 𝒥 hl]
    refine ent_parity hl hJ hd (List.idxOf_lt_length_iff.mpr hi).le fun J h ↦ ?_
    obtain ⟨p, hp⟩ := hJ J h
    have h1 := hout J h
    rw [hp.2.2 i] at h1
    by_cases h2 : p ≤ l.idxOf i
    · refine .inl fun a ha ↦ ?_
      have h3 := (hp.2.2 a).mp ha
      by_contra h4
      exact h1 ⟨hi, h2, by omega⟩
    · refine .inr fun a ha ↦ ?_
      have h3 := (hp.2.2 a).mp ha
      omega
  · have hlt : ∀ J ∈ 𝒥, ∀ a ∈ J, l.idxOf a < l.length := by
      intro J h a ha
      obtain ⟨p, hp⟩ := hJ J h
      exact List.idxOf_lt_length_iff.mpr ((hp.2.2 a).mp ha).1
    have h1 := ent_parity hl hJ hd le_rfl fun J h ↦ .inl (hlt J h)
    rw [numEntries_eq 𝒥 hl hJ, ← h1]
    congr 3
    ext J
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h.2, hlt J h.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩

/-- The sum of the ranks of the labels of a block. -/
theorem sum_ranks {l : List ι} {J : Finset ι} {p : ℕ} (h : RowAt l J p) :
    ∑ i ∈ J, l.idxOf i = J.card * p + ∑ k ∈ Finset.range J.card, k := by
  have hinj : Set.InjOn l.idxOf (J : Set ι) := fun a ha b _ hab ↦
    (List.idxOf_inj ((h.2.2 a).mp ha).1).mp hab
  have himg : J.image l.idxOf = Finset.Ico p (p + J.card) := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      have := (h.2.2 a).mp ha
      exact Finset.mem_Ico.mpr this.2
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
      omega
  have h1 : ∑ k ∈ J.image l.idxOf, k = ∑ i ∈ J, l.idxOf i := Finset.sum_image hinj
  rw [← h1, himg, Finset.sum_Ico_eq_sum_range, Finset.sum_add_distrib]
  simp

end Enc
end SignedPermutationSnarks
end GraphPuzzles
