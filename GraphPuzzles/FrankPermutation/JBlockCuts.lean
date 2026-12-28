module

public import GraphPuzzles.FrankPermutation.JBlockBasic
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.FiveFlowOddness.FrameBasic
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# Common intervals and cyclic 4-edge cuts

Lemma 13.3 of *Graph Puzzles IV.9*.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JBlock

open LoopMultigraph RemovableCircuits FiveFlowOddness SixFlow BergeFulkersonPermutation

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

theorem mem_over {I : Finset (Fin n)} {v : Bool × Fin n} : v ∈ over π I ↔ lab π v ∈ I := by
  unfold over
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem mem_over_false {I : Finset (Fin n)} {i : Fin n} : (false, i) ∈ over π I ↔ i ∈ I :=
  mem_over

theorem mem_over_true {I : Finset (Fin n)} {i : Fin n} :
    (true, i) ∈ over π I ↔ i ∈ I.image π := by
  rw [mem_over, Finset.mem_image]
  change π.symm i ∈ I ↔ _
  exact ⟨fun h ↦ ⟨_, h, π.apply_symm_apply i⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩

theorem cutCard_eq (X : Finset (Bool × Fin n)) : cutCard (permGraph π) X =
    rimCross π X false + rimCross π X true + spokeCross π X := by
  unfold cutCard rimCross spokeCross
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  omega

/-- An interval has one entrance and one exit. -/
theorem card_cross {J : Finset (Fin n)} (hJ : IsInterval J) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i, p i ↔ (i ∈ J ∧ finRotate n i ∉ J) ∨ (i ∉ J ∧ finRotate n i ∈ J)) :
    (Finset.univ.filter p).card = 2 := by
  obtain ⟨s, l, h0, hl, h⟩ := hJ
  have h1 : Finset.univ.filter p = {sh s (l - 1), sh s (n - 1)} := by
    ext i
    have hs := s.isLt
    have hi := i.isLt
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hp, h, h, off_eq, off_eq,
      Tait.rotate_val, Fin.ext_iff, Fin.ext_iff, sh_val s (by omega), sh_val s (by omega)]
    simp only [Finset.mem_univ, true_and]
    split_ifs <;> omega
  rw [h1, Finset.card_pair]
  intro h2
  have := (Cover.sh_inj s (by omega) (by omega)).1 h2
  omega

theorem cross_over {I : Finset (Fin n)} (h : CommonInterval π I) :
    rimCross π (over π I) false = 2 ∧ rimCross π (over π I) true = 2 ∧
      spokeCross π (over π I) = 0 := by
  refine ⟨card_cross h.1 _ fun i ↦ ?_, card_cross h.2 _ fun i ↦ ?_, ?_⟩
  · rw [← mem_over_false (π := π), ← mem_over_false (π := π)]
    exact Iff.rfl
  · rw [← mem_over_true, ← mem_over_true]
    exact Iff.rfl
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hc ↦ ?_)
    have h1 : ((false, i) ∈ over π I ∧ (true, π i) ∉ over π I) ∨
      ((false, i) ∉ over π I ∧ (true, π i) ∈ over π I) := hc
    have h2 : π i ∈ I.image π ↔ i ∈ I := by simp
    rw [mem_over_false, mem_over_true, h2] at h1
    tauto

/-- The vertices over a common interval of size at least four contain a cycle. -/
theorem hasCycle_over {I : Finset (Fin n)} (h : CommonInterval π I) (h4 : 4 ≤ I.card) :
    HasCycle (permGraph π) (over π I) := by
  by_contra hc
  have h1 : I.card ≤ (over π I).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ (false, i))
      (fun i hi ↦ Finset.mem_coe.2 (mem_over_false.2 (Finset.mem_coe.1 hi))) ?_
    exact fun a _ b _ hab ↦ (Prod.ext_iff.1 hab).2
  have h2 := Forest.forestStatement _ _ (permGraph π) Path.degree_perm (over π I)
    (Finset.card_pos.1 (by omega)) hc
  have h3 := cross_over h
  rw [cutCard_eq] at h2
  omega

/-- A cycle has an edge of a rim. -/
theorem rim_of_cycle {X : Finset (Bool × Fin n)} (h : HasCycle (permGraph π) X) :
    ∃ b i, (b, i) ∈ X ∧ (b, finRotate n i) ∈ X := by
  obtain ⟨C, ⟨e, he⟩, -, hev, hin⟩ := h
  by_contra hc
  have hrim : ∀ x : Bool × Fin n, (Sum.inl x : PEdge n) ∉ C := fun x hx ↦
    hc ⟨x.1, x.2, hin _ hx⟩
  rcases e with x | i
  · exact hrim x he
  · have h1 := (Frame.even_iff C).1 hev (false, i)
    rw [Cover.degreeIn_perm] at h1
    have h2 : Cover.ind C (.inr (spokeAt π (false, i))) = 1 := Cover.ind_eq_one.2 he
    rw [h2] at h1
    simp only [Cover.ind, hrim, ↓reduceIte] at h1
    exact absurd h1 (by decide)

theorem four_le {I : Finset (Fin n)} (h5 : 5 ≤ n) (hπ : NoCommonAdjacency π)
    (h : CommonInterval π I) (hc : HasCycle (permGraph π) (over π I)) : 4 ≤ I.card := by
  have h23 := card_ne hπ h
  obtain ⟨b, i, h1, h2⟩ := rim_of_cycle hc
  have hne : finRotate n i ≠ i := by
    intro hi
    have := congrArg Fin.val hi
    rw [Tait.rotate_val] at this
    split_ifs at this <;> omega
  have h3 : 1 < I.card := by
    cases b
    · exact Finset.one_lt_card.2 ⟨_, mem_over_false.1 h1, _, mem_over_false.1 h2, hne.symm⟩
    · rw [← Finset.card_image_of_injective I π.injective]
      exact Finset.one_lt_card.2 ⟨_, mem_over_true.1 h1, _, mem_over_true.1 h2, hne.symm⟩
  omega

/-- Lemma 13.3 (`jt:lem:intervals`). -/
theorem intervals (hM : ModelCutsStatement) : IntervalsStatement := by
  intro n π h5 hπ
  have hcut := (hM n π (by omega)).2.2 h5
  refine ⟨fun I hI ↦ ⟨common_compl hI, over_compl π I⟩, fun I hI ↦ card_ne hπ hI,
    fun X hX ↦ (hcut X hX).1, fun X ↦ ⟨?_, ?_⟩, fun I hI _ _ ↦ cross_over hI⟩
  · rintro ⟨hX, h4⟩
    obtain ⟨-, -, -, I, hI, rfl⟩ := (hcut X hX).2 h4
    have h1 := four_le h5 hπ hI hX.1
    have h2 := four_le h5 hπ (common_compl hI) (by rw [over_compl]; exact hX.2)
    rw [Finset.card_compl, Fintype.card_fin] at h2
    exact ⟨I, hI, h1, by omega, rfl⟩
  · rintro ⟨I, hI, h4, h4', rfl⟩
    refine ⟨⟨hasCycle_over hI h4, ?_⟩, ?_⟩
    · rw [← over_compl]
      refine hasCycle_over (common_compl hI) ?_
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    · have := cross_over hI
      rw [cutCard_eq]
      omega

end JBlock
end FrankPermutation
end GraphPuzzles
