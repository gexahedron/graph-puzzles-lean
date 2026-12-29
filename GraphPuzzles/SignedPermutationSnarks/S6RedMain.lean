module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Common intervals after the replacement of the maximal thin intervals

A step of the proof of Proposition 2.5 of *Graph Puzzles V.8*: replace every maximal thin interval
of a minimal counterexample by one label of ratio `1`. Then every common interval of the new
display with at least two labels contains at least two labels of `𝒪`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Red

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- Distinct maximal thin intervals of a minimal counterexample are disjoint. -/
theorem maxThin_disjoint (hNest : S6NestStatement) (hT : T.S6MinCex) {𝒥 : Finset (Finset ι)}
    (h𝒥 : T.S6MaxThin 𝒥) {I J : Finset ι} (hI : I ∈ 𝒥) (hJ : J ∈ 𝒥) (hne : I ≠ J) :
    Disjoint I J := by
  obtain ⟨hIt, hIm⟩ := (h𝒥 I).1 hI
  obtain ⟨hJt, hJm⟩ := (h𝒥 J).1 hJ
  obtain ⟨h1, h2⟩ := (hNest ι T hT).2 I J hIt hJt
  apply h2
  intro hs
  rcases h1 hs with h | h
  · exact hne (hIm J hJt h).symm
  · exact hne (hJm I hIt h)

/-- Every thin interval is contained in a maximal one. -/
theorem exists_maxThin {𝒥 : Finset (Finset ι)} (h𝒥 : T.S6MaxThin 𝒥) {I : Finset ι}
    (hI : T.S6Thin I) : ∃ J ∈ 𝒥, I ⊆ J := by
  classical
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    (T.labels.powerset.filter fun J ↦ T.S6Thin J ∧ I ⊆ J) Finset.card
    ⟨I, by simp [hI, hI.1.subset]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hJ hmax
  refine ⟨J, (h𝒥 J).2 ⟨hJ.2.1, fun J' hJ' hs ↦ ?_⟩, hJ.2.2⟩
  exact (Finset.eq_of_subset_of_card_le hs
    (hmax J' ⟨hJ'.1.subset, hJ', hJ.2.2.trans hs⟩)).symm

/-- A replaced interval has only its label of `𝒪` in the new display. -/
theorem inter_core {𝒥 : Finset (Finset ι)} {I : Finset ι} (hI : I ∈ 𝒥) :
    I ∩ T.S6core 𝒥 = I ∩ T.ratioClass 1 := by
  ext i
  simp only [Strip.S6core, Strip.ratioClass, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨hi, hl, h | h⟩
    · exact ⟨hi, hl, h⟩
    · exact absurd hi (h I hI)
  · rintro ⟨hi, hl, h⟩
    exact ⟨hi, hl, Or.inl h⟩

/-- After the maximal thin intervals of a minimal counterexample are replaced by labels of
ratio `1`, every common interval with at least two labels contains two labels of ratio `1`. -/
theorem s6ReducedStatement (hLift : S6LiftCIStatement) (hBasic : S6BasicStatement)
    (hNest : S6NestStatement) : S6ReducedStatement := by
  intro ι _ T 𝒥 L hT h𝒥 hL h2
  have hKl : T.S6core 𝒥 ⊆ T.labels := Finset.filter_subset _ _
  have hLK : L ⊆ T.S6core 𝒥 := by
    have h := hL.subset
    rwa [T.labels_restrict_of_subset hKl] at h
  have hone : ∀ I ∈ 𝒥, (I ∩ T.S6core 𝒥).card = 1 := fun I hI ↦ by
    rw [inter_core hI]
    exact ((h𝒥 I).1 hI).1.2.2
  have hstar := hLift ι T 𝒥 (T.S6core 𝒥) L (fun I hI ↦ ((h𝒥 I).1 hI).1.1)
    (fun I hI J hJ hne ↦ maxThin_disjoint hNest hT h𝒥 hI hJ hne) hKl hone
    (fun i hi hiK ↦ by
      by_contra hno
      push Not at hno
      exact hiK (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, Or.inr hno⟩)) hL
  -- `S` is the set `L*` of the paper
  generalize hS : (L ∪ 𝒥.biUnion fun I ↦ if (I ∩ L).Nonempty then I else ∅) = S at hstar
  have hLS : L ⊆ S := hS ▸ Finset.subset_union_left
  have hO : S ∩ T.ratioClass 1 = L ∩ T.ratioClass 1 := by
    refine Finset.Subset.antisymm ?_ (Finset.inter_subset_inter_right hLS)
    intro i hi
    obtain ⟨hiS, hi1⟩ := Finset.mem_inter.1 hi
    refine Finset.mem_inter.2 ⟨?_, hi1⟩
    rw [← hS, Finset.mem_union, Finset.mem_biUnion] at hiS
    rcases hiS with h | ⟨I, hI, h⟩
    · exact h
    · split_ifs at h with hne
      · obtain ⟨j, hj⟩ := hne
        obtain ⟨hjI, hjL⟩ := Finset.mem_inter.1 hj
        have hiK : i ∈ I ∩ T.S6core 𝒥 := by
          rw [inter_core hI]
          exact Finset.mem_inter.2 ⟨h, hi1⟩
        have hij : i = j := Finset.card_le_one.1 (hone I hI).le i hiK j
          (Finset.mem_inter.2 ⟨hjI, hLK hjL⟩)
        exact hij ▸ hjL
      · simp at h
  have hS2 : 2 ≤ S.card := h2.trans (Finset.card_le_card hLS)
  by_contra hlt
  have h01 : (L ∩ T.ratioClass 1).card = 0 ∨ (L ∩ T.ratioClass 1).card = 1 := by omega
  rcases h01 with h0 | h1
  · -- no label of `𝒪`
    refine (hBasic ι T S hT hstar).2 hS2 fun i hi ↦ ?_
    rw [← hO, Finset.card_eq_zero] at h0
    rw [← T.labels_sdiff_ratioClass 1, Finset.mem_sdiff]
    refine ⟨hstar.subset hi, fun h ↦ ?_⟩
    have h' := Finset.mem_inter.2 ⟨hi, h⟩
    rw [h0] at h'
    simp at h'
  · -- one label of `𝒪`: `L*` is thin
    obtain ⟨I, hI, hSI⟩ := exists_maxThin h𝒥 (I := S) ⟨hstar, hS2, by rw [hO, h1]⟩
    have h := Finset.card_le_card (Finset.subset_inter (hLS.trans hSI) hLK)
    rw [hone I hI] at h
    omega

end S6Red
end SignedPermutationSnarks
end GraphPuzzles
