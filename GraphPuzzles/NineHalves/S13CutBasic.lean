module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.FrankPermutation.FCutsMain
public import GraphPuzzles.FrankPermutation.FColourMain
public import GraphPuzzles.FrankPermutation.JBlockCuts

@[expose] public section

/-!
# Short rims and small cuts in the model display

* `fcBasicStatement`: a cyclically `5`-edge-connected cycle permutation graph has rims of length at
  least five and no two labels adjacent on both rims.
* `fcReduceStatement`: the shores of a small cyclic cut of a permutation snark.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Cut

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation
open FrankPermutation (CommonInterval IsInterval over rimCross spokeCross)
open FrankPermutation.JBlock (mem_over_false mem_over_true common_compl over_compl cross_over
  four_le cutCard_eq card_interval off_eq)

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- The vertices over a common interval with at least two labels contain a cycle. -/
theorem hasCycle_over {I : Finset (Fin n)} (h : CommonInterval π I) (h2 : 2 ≤ I.card) :
    HasCycle (permGraph π) (over π I) := by
  by_contra hc
  have h1 : 2 * I.card ≤ (over π I).card := by
    have h3 : ((Finset.univ : Finset Bool) ×ˢ I).card ≤ (over π I).card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ (x.1, if x.1 then π x.2 else x.2)) ?_ ?_
      · rintro ⟨b, i⟩ hi
        have hi' : i ∈ I := (Finset.mem_product.1 (Finset.mem_coe.1 hi)).2
        cases b
        · exact Finset.mem_coe.2 (mem_over_false.2 hi')
        · exact Finset.mem_coe.2 (mem_over_true.2 (Finset.mem_image_of_mem _ hi'))
      · rintro ⟨b, i⟩ - ⟨b', i'⟩ - hab
        obtain ⟨h4, h5⟩ := Prod.ext_iff.1 hab
        obtain rfl : b = b' := h4
        cases b
        · exact Prod.ext rfl h5
        · exact Prod.ext rfl (π.injective h5)
    rwa [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h3
  have h3 := Forest.forestStatement _ _ (permGraph π) Path.degree_perm (over π I)
    (Finset.card_pos.1 (by omega)) hc
  have h4 := cross_over h
  rw [cutCard_eq] at h3
  omega

/-- The first rim is a shore of a cyclic cut with `n` edges. -/
theorem rims_cut (hn : 0 < n) :
    ∃ X, IsCyclicCut (permGraph π) X ∧ cutCard (permGraph π) X = n := by
  let X : Finset (Bool × Fin n) := Finset.univ.filter fun v ↦ v.1 = false
  have hf : ∀ i, (false, i) ∈ X := fun i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have ht : ∀ i, (true, i) ∉ X := fun i h ↦ by simpa using (Finset.mem_filter.1 h).2
  have hc : cutCard (permGraph π) X = n := by
    rw [cutCard_eq, FrankPermutation.FCuts.rimCross_const (.inl hf),
      FrankPermutation.FCuts.rimCross_const (.inr ht)]
    unfold spokeCross
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    · omega
    · exact fun i _ ↦ .inl ⟨hf i, ht (π i)⟩
  have hle : ∀ (b : Bool) (Y : Finset (Bool × Fin n)), (∀ i, (b, i) ∈ Y) → n ≤ Y.card := by
    intro b Y hY
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n))) (t := Y)
      (fun i ↦ (b, i)) (fun i _ ↦ Finset.mem_coe.2 (hY i))
      fun a _ c _ hac ↦ (Prod.ext_iff.1 hac).2
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hcyc : ∀ (b : Bool) (Y : Finset (Bool × Fin n)), (∀ i, (b, i) ∈ Y) →
      cutCard (permGraph π) Y = n → HasCycle (permGraph π) Y := by
    intro b Y hY hYn
    by_contra h
    have h1 := hle b Y hY
    have h2 := Forest.forestStatement _ _ (permGraph π) Path.degree_perm Y
      (Finset.card_pos.1 (by omega)) h
    omega
  exact ⟨X, ⟨hcyc false X hf hc, hcyc true Xᶜ (fun i ↦ Finset.mem_compl.2 (ht i))
    (by rw [Shore.cutCard_compl, hc])⟩, hc⟩

/-- Two consecutive positions form an interval. -/
theorem interval_pair (h3 : 3 ≤ n) (s : Fin n) : IsInterval {s, finRotate n s} := by
  refine ⟨s, 2, by omega, by omega, fun i ↦ ?_⟩
  have hs := s.isLt
  have hi := i.isLt
  rw [Finset.mem_insert, Finset.mem_singleton, off_eq, Fin.ext_iff, Fin.ext_iff,
    Tait.rotate_val]
  split_ifs <;> omega

/-- Two labels adjacent on both rims form a common interval with two elements. -/
theorem exists_pair (h3 : 3 ≤ n) (h : ¬ NoCommonAdjacency π) :
    ∃ I, CommonInterval π I ∧ I.card = 2 := by
  unfold NoCommonAdjacency at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hne : i ≠ finRotate n i := by
    intro hc
    have := congrArg Fin.val hc
    rw [Tait.rotate_val] at this
    split_ifs at this <;> omega
  refine ⟨{i, finRotate n i}, ⟨interval_pair h3 i, ?_⟩, Finset.card_pair hne⟩
  rw [Finset.image_insert, Finset.image_singleton]
  by_cases h1 : π (finRotate n i) = finRotate n (π i)
  · rw [h1]
    exact interval_pair h3 _
  · rw [← hi h1, Finset.pair_comm]
    exact interval_pair h3 _

/-- **Short rims** (`pre:basic`) for the model display. -/
theorem fcBasicStatement : FcBasicStatement := by
  intro n π h3 hcyc
  have h5 : 5 ≤ n := by
    obtain ⟨X, hX, hc⟩ := rims_cut (π := π) (by omega)
    have := hcyc X hX
    omega
  have hN : NoCommonAdjacency π := by
    by_contra h
    obtain ⟨I, hI, h2⟩ := exists_pair h3 h
    have h4 := hcyc (over π I) ⟨hasCycle_over hI (by omega), by
      rw [← over_compl]
      refine hasCycle_over (common_compl hI) ?_
      rw [Finset.card_compl, Fintype.card_fin]
      omega⟩
    have := cross_over hI
    rw [cutCard_eq] at h4
    omega
  refine ⟨h5, hN, ?_, fun he ↦ ?_⟩
  · rintro rfl
    obtain ⟨f, -⟩ := Bridge.exists_petersen_iso π hN
    exact ⟨f⟩
  · exact PfaffianPermutation.Bridge.taitOfColourableStatement n π (by omega)
      ⟨_, Tait.even_colouring (Nat.even_iff.1 he) π⟩

/-- **Reduce**. -/
theorem fcReduceStatement : FcReduceStatement := by
  intro n π h3 hcol
  obtain ⟨hodd, hN, -⟩ := FrankPermutation.FColour.snarkModelStatement n π h3 hcol
  have h5 : 5 ≤ n := by
    by_contra h
    obtain rfl : n = 3 := by omega
    exact Tait.three_adjacency π hN
  refine ⟨⟨Nat.odd_iff.2 hodd, h5⟩, fun hcyc ↦ ?_⟩
  unfold NoCyclicCutBelow at hcyc
  push Not at hcyc
  obtain ⟨X, hX, hlt⟩ := hcyc
  obtain ⟨h4, hcut⟩ := (FrankPermutation.FCuts.modelCutsStatement n π h3).2.2 h5 X hX
  obtain ⟨-, -, -, I, hI, rfl⟩ := hcut (by omega)
  have h1 := four_le h5 hN hI hX.1
  have h2 := four_le h5 hN (common_compl hI) (by rw [over_compl]; exact hX.2)
  have h6 : Iᶜ.card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]
  rcases Nat.even_or_odd I.card with he | ho
  · have := Nat.even_iff.1 he
    exact ⟨Iᶜ, common_compl hI, Nat.odd_iff.2 (by omega), by omega, by omega,
      cross_over (common_compl hI)⟩
  · exact ⟨I, hI, ho, by omega, by omega, cross_over hI⟩

end S13Cut
end NineHalves
end GraphPuzzles
