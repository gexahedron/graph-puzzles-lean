module

public import GraphPuzzles.NineHalves.S6CorMain
public import GraphPuzzles.NineHalves.S2NumMain
public import GraphPuzzles.NineHalves.S2FiveMain

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: no substantial cut splits the region

v1 Lemma 6.3 (`loc:nosplit`) and the form in which it is used later. The only hypothesis is
`LocSubstantialStatement`, the bound of nine vertices for the shores of a substantial cut.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S6Spl

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] {F : Frame n} {X Z : Finset (Frame.Vertex n)}

/-- A shore of a substantial cut that is contained in a smallest shore `X` is equal to `X`. -/
theorem subset_of_subset (hmin : ∀ Y, F.IsSubstantial Y → X.card ≤ Y.card)
    (hZ : F.IsSubstantial Z) (h : Z ⊆ X) : X ⊆ Z :=
  (Finset.eq_of_subset_of_card_le h (hmin Z hZ)).ge

/-- In a cubic graph a set of at least six vertices that is left by five edges contains a cycle. -/
theorem hasCycle_of_card (h5 : cutCard F.graph Z = 5) (h : 5 < Z.card) : HasCycle F.graph Z := by
  by_contra hno
  have := S2Gen.preForestStatement _ _ F.graph (S2Num.preGraphStatement n F).1 Z hno
  omega

/-- The proof of v1 Lemma 6.3 in the case in which the corner `X ∩ Z` is odd. -/
theorem not_splits_of_odd (hSub : LocSubstantialStatement) (hF : F.IsCounter)
    (hX : F.IsSubstantial X) (hmin : ∀ Y, F.IsSubstantial Y → X.card ≤ Y.card)
    (hZ : F.IsSubstantial Z) (hodd : Odd (X ∩ Z).card) : ¬ Splits Z X := by
  rintro ⟨h1, h2⟩
  obtain ⟨hZ', -, hZ9, -⟩ := hSub n F hF Z hZ
  obtain ⟨-, -, hX9, -⟩ := hSub n F hF X hX
  have h3 : (Z \ X).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    exact Finset.sdiff_nonempty.1 h2 (subset_of_subset hmin hZ h)
  have h4 : (X ∪ Z)ᶜ.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have hu : ∀ v, v ∈ X ∪ Z := fun v ↦ by
      by_contra hv
      exact Finset.notMem_empty v (h ▸ Finset.mem_compl.2 hv)
    have hs : X ⊆ Zᶜ := subset_of_subset hmin hZ' fun v hv ↦
      (Finset.mem_union.1 (hu v)).resolve_right (Finset.mem_compl.1 hv)
    obtain ⟨v, hv⟩ := h1
    rw [Finset.mem_inter] at hv
    exact Finset.mem_compl.1 (hs hv.1) hv.2
  obtain ⟨c1, -, c2⟩ := S6Cor.locCornerStatement S2Num.preGraphStatement S2Five.preFivecutStatement
    n F hF.cyc hF.seven X Z hX.1 hX.2.1 hZ.1 hZ.2.1 h1 h2 h3 h4 hodd
  have e1 := Finset.card_inter_add_card_sdiff X Z
  have e2 := Finset.card_inter_add_card_sdiff Z X
  rw [Finset.inter_comm] at e2
  have h6 : 5 < (X ∩ Z).card := by omega
  have hsub : Xᶜ ⊆ (X ∩ Z)ᶜ := Finset.compl_subset_compl.2 Finset.inter_subset_left
  have hC : F.IsSubstantial (X ∩ Z) :=
    ⟨⟨hasCycle_of_card c1 h6, Shore.HasCycle.mono hX.1.2 hsub⟩, c1, h6,
      hX.2.2.2.trans_le (Finset.card_le_card hsub)⟩
  have hle := hmin _ hC
  have hpos := Finset.card_pos.2 h2
  omega

/-- **v1 Lemma 6.3** (`loc:nosplit`). -/
theorem locNosplitStatement (hSub : LocSubstantialStatement) : LocNosplitStatement := by
  intro n _ F X I h Z hZ hs
  rcases h.cases with ⟨hX, hmin⟩ | ⟨hno, -⟩
  swap
  · exact hno Z hZ
  by_cases hodd : Odd (X ∩ Z).card
  · exact not_splits_of_odd hSub h.counter hX hmin hZ hodd hs
  have e1 : X ∩ Zᶜ = X \ Z := (Finset.sdiff_eq_inter_compl X Z).symm
  have e2 : X \ Zᶜ = X ∩ Z := by
    ext v
    simp
  have hodd' : Odd (X ∩ Zᶜ).card := by
    have hc := Finset.card_inter_add_card_sdiff X Z
    have hXo := (hSub n F h.counter X hX).2.1.1
    rw [e1]
    rw [Nat.odd_iff] at hodd hXo ⊢
    omega
  refine not_splits_of_odd hSub h.counter hX hmin (hSub n F h.counter Z hZ).1 hodd' ?_
  unfold Splits
  rw [e1, e2]
  exact ⟨hs.2, hs.1⟩

/-- The form in which v1 Lemma 6.3 is applied. -/
theorem locLabelStatement (hSub : LocSubstantialStatement) : LocLabelStatement := by
  intro n _ F X I h Z hZ
  have hside : X ⊆ Z ∨ Disjoint X Z := by
    by_contra hcon
    rw [not_or, Finset.disjoint_iff_inter_eq_empty, ← ne_eq, Finset.ne_empty_iff_nonempty,
      ← Finset.sdiff_nonempty] at hcon
    exact locNosplitStatement hSub n F X I h Z hZ ⟨hcon.2, hcon.1⟩
  refine ⟨fun u hu ↦ ?_, hside⟩
  rw [h.full, S2Cut.mem_fullLabels] at hu
  unfold Frame.IsSplit
  rw [not_not]
  rcases hside with hs | hs
  · exact iff_of_true (hs hu.1) (hs hu.2)
  · exact iff_of_false (Finset.disjoint_left.1 hs hu.1) (Finset.disjoint_left.1 hs hu.2)

end S6Spl
end NineHalves
end GraphPuzzles
