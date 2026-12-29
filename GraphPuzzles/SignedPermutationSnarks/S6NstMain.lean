module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S6Statements

@[expose] public section

/-!
# Thin intervals of a minimal counterexample are nested or disjoint

Lemma 6.9 of *Graph Puzzles V.8*, with the remark before it: in a minimal counterexample every
thin interval has even size at least `4`; two thin intervals with the same label of `𝒪` are
nested, and two thin intervals with different labels of `𝒪` are disjoint.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Nst

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- The remark before Lemma 6.9: a thin interval has even size at least `4`. -/
theorem thin_even (hBasic : S6BasicStatement) (hOdd : S6OddStatement) (hT : T.S6MinCex)
    {I : Finset ι} (hI : T.S6Thin I) : Even I.card ∧ 4 ≤ I.card := by
  obtain ⟨hc, h2, h1⟩ := hI
  have hb := (hBasic ι T I hT hc).1
  have he : Even I.card := by
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    exact hOdd ι T I hT hc h (by omega) h1
  exact ⟨he, by omega⟩

/-- A thin interval is not the disjoint union of two common intervals one of which contains no
label of `𝒪`. -/
theorem no_split (hBasic : S6BasicStatement) (hOdd : S6OddStatement) (hT : T.S6MinCex)
    {I X Y : Finset ι} (hI : T.S6Thin I) (hX : T.IsCommonInterval X) (hY : T.IsCommonInterval Y)
    (hd : Disjoint X Y) (hu : X ∪ Y = I) (h0 : ∀ i ∈ X, i ∉ T.ratioClass 1) : False := by
  obtain ⟨he, h4⟩ := thin_even hBasic hOdd hT hI
  have hXE : X ⊆ T.ratioClass (-1) := by
    intro i hi
    rw [← T.labels_sdiff_ratioClass 1]
    exact Finset.mem_sdiff.mpr ⟨hX.subset hi, h0 i hi⟩
  have hX1 : X.card = 1 := by
    have h1 := (hBasic ι T X hT hX).2
    have h2 : 0 < X.card := hX.1.1.card_pos
    by_contra h
    exact h1 (by omega) hXE
  have hcard : X.card + Y.card = I.card := by
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hYO : Y ∩ T.ratioClass 1 = I ∩ T.ratioClass 1 := by
    ext i
    rw [← hu]
    simp only [Finset.mem_inter, Finset.mem_union]
    have := h0 i
    tauto
  refine hOdd ι T Y hT hY ?_ (by omega) (by rw [hYO]; exact hI.2.2)
  rw [Nat.even_iff] at he
  rw [Nat.odd_iff]
  omega

/-- Two thin intervals do not cover all labels, since `|𝒪| ≥ 3`. -/
theorem union_ne (hT : T.S6MinCex) {I J : Finset ι} (hI : T.S6Thin I) (hJ : T.S6Thin J) :
    I ∪ J ≠ T.labels := by
  intro h
  have h3 := hT.1.three
  have hsub : T.ratioClass 1 ⊆ (I ∩ T.ratioClass 1) ∪ (J ∩ T.ratioClass 1) := by
    intro i hi
    have : i ∈ I ∪ J := h ▸ T.ratioClass_subset 1 hi
    rw [← Finset.union_inter_distrib_right]
    exact Finset.mem_inter.mpr ⟨this, hi⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (I ∩ T.ratioClass 1) (J ∩ T.ratioClass 1)
  rw [hI.2.2, hJ.2.2] at h2
  omega

/-- **Lemma 6.9**, with the remark before it. -/
theorem s6NestStatement (hOverlap : S6OverlapStatement) (hBasic : S6BasicStatement)
    (hOdd : S6OddStatement) : S6NestStatement := by
  intro ι _ T hT
  refine ⟨fun I hI ↦ thin_even hBasic hOdd hT hI, fun I J hI hJ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, hsI, hsJ⟩
    by_contra hn
    rw [not_or] at hn
    obtain ⟨hcu, hdiff⟩ := hOverlap ι T I J hI.1 hJ.1
    obtain ⟨hcap, -⟩ := hcu ⟨s, Finset.mem_inter.mpr ⟨hsI, hsJ⟩⟩ (union_ne hT hI hJ)
    refine no_split hBasic hOdd hT hI (hdiff hn.1 hn.2).1 hcap
      (Finset.disjoint_sdiff_inter I J) (Finset.sdiff_union_inter I J) ?_
    intro i hi hiO
    rw [Finset.mem_sdiff] at hi
    have := Finset.card_le_one.mp hI.2.2.le i (Finset.mem_inter.mpr ⟨hi.1, hiO⟩) s
      (Finset.mem_inter.mpr ⟨hsI, hs⟩)
    exact hi.2 (this ▸ hsJ)
  · intro hs
    by_contra hn
    rw [Finset.not_disjoint_iff_nonempty_inter] at hn
    have key : ∀ {A B : Finset ι}, T.S6Thin A → (¬ ∃ s ∈ T.ratioClass 1, s ∈ A ∧ s ∈ B) →
        ¬ A ⊆ B := by
      intro A B hA hAB hsub
      obtain ⟨s, h⟩ := Finset.card_pos.mp (hA.2.2 ▸ Nat.one_pos)
      rw [Finset.mem_inter] at h
      exact hAB ⟨s, h.2, h.1, hsub h.1⟩
    obtain ⟨hcu, hdiff⟩ := hOverlap ι T I J hI.1 hJ.1
    obtain ⟨hcap, -⟩ := hcu hn (union_ne hT hI hJ)
    refine no_split hBasic hOdd hT hI hcap
      (hdiff (key hI hs) (key hJ fun ⟨s, h, h1, h2⟩ ↦ hs ⟨s, h, h2, h1⟩)).1
      (Finset.disjoint_sdiff_inter I J).symm
      (by rw [Finset.union_comm]; exact Finset.sdiff_union_inter I J) ?_
    intro i hi hiO
    rw [Finset.mem_inter] at hi
    exact hs ⟨i, hiO, hi⟩

end S6Nst
end SignedPermutationSnarks
end GraphPuzzles
