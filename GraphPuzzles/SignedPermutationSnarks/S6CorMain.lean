module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# The choice of the primitive common interval

The conclusion of Section 6 of *Graph Puzzles V.8*, up to the last step. In a minimal
counterexample the maximal thin intervals are replaced by single labels of ratio `1`. If the new
display has even length, one of these intervals is put back. The resulting display of odd length
has a primitive common interval with two labels of ratio `1`, so it has a closed current system.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Cor

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {𝒥 : Finset (Finset ι)}

/-- The family of the maximal thin intervals exists. -/
theorem exists_maxThin (T : Strip ι) : ∃ 𝒥 : Finset (Finset ι), T.S6MaxThin 𝒥 := by
  classical
  refine ⟨T.labels.powerset.filter fun I ↦ T.S6Thin I ∧ ∀ J, T.S6Thin J → I ⊆ J → J = I,
    fun I ↦ ?_⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1.subset, h⟩⟩

/-- Different maximal thin intervals are disjoint. -/
theorem maxThin_disjoint (hNest : S6NestStatement) (hT : T.S6MinCex) (h𝒥 : T.S6MaxThin 𝒥)
    {I J : Finset ι} (hI : I ∈ 𝒥) (hJ : J ∈ 𝒥) (hne : I ≠ J) : Disjoint I J := by
  obtain ⟨hI1, hI2⟩ := (h𝒥 I).mp hI
  obtain ⟨hJ1, hJ2⟩ := (h𝒥 J).mp hJ
  obtain ⟨h1, h2⟩ := (hNest ι T hT).2 I J hI1 hJ1
  refine h2 fun h ↦ ?_
  rcases h1 h with h | h
  · exact hne (hI2 J hJ1 h).symm
  · exact hne (hJ2 I hI1 h)

theorem core_subset (T : Strip ι) (𝒥 : Finset (Finset ι)) : T.S6core 𝒥 ⊆ T.labels :=
  Finset.filter_subset _ _

theorem ratioClass_subset_core (T : Strip ι) (𝒥 : Finset (Finset ι)) :
    T.ratioClass 1 ⊆ T.S6core 𝒥 := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨T.ratioClass_subset 1 hi, Or.inl (T.mem_ratioClass.mp hi).2⟩

/-- The labels of ratio `1` of a smaller display are those of the display. -/
theorem ratioClass_restrict_core (T : Strip ι) (𝒥 : Finset (Finset ι)) :
    (T.restrict (T.S6core 𝒥)).ratioClass 1 = T.ratioClass 1 := by
  rw [T.ratioClass_restrict, Finset.inter_eq_left]
  exact ratioClass_subset_core T 𝒥

/-- The new label of `I` is its label of ratio `1`. -/
theorem inter_core {I : Finset ι} (hI : I ∈ 𝒥) :
    I ∩ T.S6core 𝒥 = I ∩ T.ratioClass 1 := by
  ext i
  simp only [Finset.mem_inter, Strip.S6core, Finset.mem_filter, Strip.mem_ratioClass,
    Strip.mem_labels]
  refine and_congr_right fun h ↦ and_congr_right fun _ ↦ ⟨fun h' ↦ ?_, Or.inl⟩
  exact h'.resolve_right fun h'' ↦ h'' I hI h

/-- Putting back one interval. -/
theorem core_erase {I : Finset ι} (hsub : I ⊆ T.labels)
    (hd : ∀ J ∈ 𝒥, I ≠ J → Disjoint I J) :
    T.S6core (𝒥.erase I) = T.S6core 𝒥 ∪ I := by
  ext i
  simp only [Finset.mem_union, Strip.S6core, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hi : i ∈ I
    · exact Or.inr hi
    · refine Or.inl ⟨h1, h2.imp_right fun h J hJ ↦ ?_⟩
      by_cases hJI : J = I
      · exact hJI ▸ hi
      · exact h J (Finset.mem_erase.mpr ⟨hJI, hJ⟩)
  · rintro (⟨h1, h2⟩ | hi)
    · exact ⟨h1, h2.imp_right fun h J hJ ↦ h J (Finset.mem_of_mem_erase hJ)⟩
    · refine ⟨hsub hi, Or.inr fun J hJ ↦ ?_⟩
      obtain ⟨hne, hJ⟩ := Finset.mem_erase.mp hJ
      exact Finset.disjoint_left.mp (hd J hJ hne.symm) hi

/-- A display with at least three labels has a primitive common interval with at least two labels
that avoids a given label. -/
theorem exists_prim (hInt : S6IntervalStatement) (U : Strip ι) (h3 : 3 ≤ U.len) {x : ι}
    (hx : x ∈ U.α) : ∃ P, U.S6PrimCI P ∧ 2 ≤ P.card ∧ x ∉ P := by
  classical
  obtain ⟨-, -, -, hcompl, hsingle, -⟩ := hInt ι U
  let F := U.labels.powerset.filter fun P ↦ U.IsCommonInterval P ∧ 2 ≤ P.card ∧ x ∉ P
  have hF : ∀ P, P ∈ F ↔ U.IsCommonInterval P ∧ 2 ≤ P.card ∧ x ∉ P := fun P ↦ by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.subset, h⟩⟩
  have hne : F.Nonempty := by
    refine ⟨U.labels \ {x}, (hF _).mpr ⟨hcompl _ (hsingle x hx (by omega)), ?_, by simp⟩⟩
    rw [U.card_compl (by simpa using hx), Finset.card_singleton]
    omega
  obtain ⟨P, hP, hmin⟩ := F.exists_min_image Finset.card hne
  obtain ⟨h1, h2, h4⟩ := (hF P).mp hP
  refine ⟨P, ⟨h1, fun L hL hLc ↦ ?_⟩, h2, h4⟩
  by_cases hc : L.card ≤ 1
  · exact Or.inl hc
  · exact Or.inr (Finset.eq_of_subset_of_card_le hL
      (hmin L ((hF L).mpr ⟨hLc, by omega, fun h ↦ h4 (hL h)⟩)))

/-- If the representative of the common interval `I` does not belong to `P`, then `P` remains a
primitive common interval when `I` is put back. -/
theorem prim_restore (hInt : S6IntervalStatement) (hLift : S6LiftCIStatement) (U : Strip ι)
    {K I P : Finset ι} {x : ι} (hI : U.IsCommonInterval I) (hK : K ⊆ U.labels)
    (hIK : I ∩ K = {x}) (hcov : ∀ i ∈ U.α, i ∉ K → i ∈ I) (hP : (U.restrict K).S6PrimCI P)
    (hx : x ∉ P) : U.S6PrimCI P := by
  have hPK : P ⊆ K := by
    have := hP.1.subset
    rwa [U.labels_restrict_of_subset hK] at this
  have hxK : x ∈ K := (Finset.mem_inter.mp (hIK ▸ Finset.mem_singleton_self x)).2
  have hIP : ¬ (I ∩ P).Nonempty := by
    rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
    have : i ∈ I ∩ K := Finset.mem_inter.mpr ⟨h1, hPK h2⟩
    rw [hIK, Finset.mem_singleton] at this
    exact hx (this ▸ h2)
  constructor
  · have h := hLift ι U {I} K P (by simpa using hI)
      (fun A hA B hB hne ↦ absurd ((Finset.mem_singleton.mp hA).trans
        (Finset.mem_singleton.mp hB).symm) hne) hK
      (by simp [hIK]) (fun i hi hiK ↦ ⟨I, by simp, hcov i hi hiK⟩) hP.1
    simpa [hIP] using h
  · intro L hL hLc
    refine hP.2 L hL ?_
    have hLK : L ∩ K = L := Finset.inter_eq_left.mpr (hL.trans hPK)
    have h := (hInt ι U).2.2.2.2.2 L K hLc (hLK.symm ▸ hLc.nonempty)
      fun h ↦ hx (hL (h (Finset.mem_inter.mpr ⟨hK hxK, hxK⟩)))
    rwa [hLK] at h

/-- **The choice of `P`** and the closed current system of the smaller display. -/
theorem s6CoreStatement (hInt : S6IntervalStatement) (hLift : S6LiftCIStatement)
    (hNest : S6NestStatement) (hRed : S6ReducedStatement) (hRoot : S6RootStatement) :
    S6CoreStatement := by
  intro ι _ T hT
  obtain ⟨𝒥, h𝒥⟩ := exists_maxThin T
  have hthin : ∀ I ∈ 𝒥, T.S6Thin I := fun I hI ↦ ((h𝒥 I).mp hI).1
  have hdisj : ∀ I ∈ 𝒥, ∀ J ∈ 𝒥, I ≠ J → Disjoint I J :=
    fun I hI J hJ ↦ maxThin_disjoint hNest hT h𝒥 hI hJ
  have hO := hT.1.three
  have hlen : ∀ 𝒦, (T.restrict (T.S6core 𝒦)).len = (T.S6core 𝒦).card :=
    fun 𝒦 ↦ T.len_restrict_of_subset (core_subset T 𝒦)
  have hlen3 : ∀ 𝒦, 3 ≤ (T.restrict (T.S6core 𝒦)).len := fun 𝒦 ↦ by
    rw [hlen]
    exact hO.trans (Finset.card_le_card (ratioClass_subset_core T 𝒦))
  -- Lemma 6.11 for a smaller display of odd length
  have hclose : ∀ 𝒦 P, Odd (T.S6core 𝒦).card → (T.restrict (T.S6core 𝒦)).S6PrimCI P →
      2 ≤ P.card → 2 ≤ (P ∩ T.ratioClass 1).card →
      (T.restrict (T.S6core 𝒦)).Closed 1 1 := fun 𝒦 P hodd hP h2 h2' ↦
    hRoot ι _ P (by rwa [hlen]) (hlen3 𝒦)
      (by rw [ratioClass_restrict_core]; exact hT.1.oddO) hP h2
      (by rwa [ratioClass_restrict_core])
  rcases Nat.even_or_odd (T.S6core 𝒥).card with hev | hodd
  · -- even length: some interval exists and is put back
    have hne : 𝒥.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      have h : T.S6core ∅ = T.labels := by simp [Strip.S6core]
      rw [h, T.card_labels] at hev
      exact (Nat.not_even_iff_odd.mpr hT.1.odd) hev
    obtain ⟨I, hI⟩ := hne
    have hIt := hthin I hI
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hIt.2.2
    have hIK : I ∩ T.S6core 𝒥 = {x} := by rw [inter_core hI, hx]
    have hxK : x ∈ T.S6core 𝒥 := (Finset.mem_inter.mp (hIK ▸ Finset.mem_singleton_self x)).2
    obtain ⟨P, hP, hP2, hxP⟩ := exists_prim hInt (T.restrict (T.S6core 𝒥)) (hlen3 𝒥) (x := x)
      (T.mem_restrict_α.mpr ⟨T.mem_labels.mp (core_subset T 𝒥 hxK), hxK⟩)
    have hPO := hRed ι T 𝒥 P hT h𝒥 hP.1 hP2
    have hcore := core_erase hIt.1.subset (hdisj I hI)
    have hKK : T.S6core 𝒥 ⊆ T.S6core (𝒥.erase I) := hcore ▸ Finset.subset_union_left
    have hIK' : I ⊆ T.S6core (𝒥.erase I) := hcore ▸ Finset.subset_union_right
    refine ⟨𝒥.erase I, fun J hJ ↦ hthin J (Finset.mem_of_mem_erase hJ),
      fun A hA B hB ↦ hdisj A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB),
      hclose _ P ?_ ?_ hP2 hPO⟩
    · have h := Finset.card_union_add_card_inter (T.S6core 𝒥) I
      rw [Finset.inter_comm, hIK, Finset.card_singleton, ← hcore] at h
      have h4 := ((hNest ι T hT).1 I hIt).1
      rw [Nat.even_iff] at hev h4
      rw [Nat.odd_iff]
      omega
    · have hlab := T.labels_restrict_of_subset (core_subset T (𝒥.erase I))
      refine prim_restore hInt hLift _ (K := T.S6core 𝒥) (I := I) (x := x) ?_
        (hlab.symm ▸ hKK) hIK ?_ ?_ hxP
      · have h := (hInt ι T).2.2.2.2.2 I (T.S6core (𝒥.erase I)) hIt.1
        rw [Finset.inter_eq_left.mpr hIK'] at h
        refine h hIt.1.nonempty fun hsub ↦ ?_
        have h1 : T.ratioClass 1 ⊆ I ∩ T.ratioClass 1 := fun i hi ↦
          Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mpr
            ⟨T.ratioClass_subset 1 hi, ratioClass_subset_core T _ hi⟩), hi⟩
        have h2 := Finset.card_le_card h1
        rw [hIt.2.2] at h2
        omega
      · intro i hi hiK
        have := (T.mem_restrict_α.mp hi).2
        rw [hcore, Finset.mem_union] at this
        exact this.resolve_left hiK
      · rwa [T.restrict_restrict_of_subset hKK]
  · -- odd length: `x` is any label
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := hlen3 𝒥; rw [hlen] at this; omega :
      0 < (T.S6core 𝒥).card)
    obtain ⟨P, hP, hP2, -⟩ := exists_prim hInt (T.restrict (T.S6core 𝒥)) (hlen3 𝒥) (x := x)
      (T.mem_restrict_α.mpr ⟨T.mem_labels.mp (core_subset T 𝒥 hx), hx⟩)
    exact ⟨𝒥, hthin, hdisj, hclose 𝒥 P hodd hP hP2 (hRed ι T 𝒥 P hT h𝒥 hP.1 hP2)⟩

end S6Cor
end SignedPermutationSnarks
end GraphPuzzles
