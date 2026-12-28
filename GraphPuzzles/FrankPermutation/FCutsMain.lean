module

public import GraphPuzzles.FrankPermutation.FCutsForest
public import GraphPuzzles.FrankPermutation.FCutsRim
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.FiveFlowOddness.FrameBasic
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# Small cuts

Lemmas 2.4 and 2.5 of *Graph Puzzles IV.9*: the size of the cut of a vertex set inducing a forest,
and the small cuts of a cycle permutation graph.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FCuts

open LoopMultigraph RemovableCircuits FiveFlowOddness SixFlow BergeFulkersonPermutation

universe u v

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {X : Finset (Bool × Fin n)}

/-- Lemma 2.4 (`pre:forest`). -/
theorem forestCutStatement : ForestCutStatement.{u, v} := forestCut

/-- The positions of the rim `b` in `X`. -/
def pos (X : Finset (Bool × Fin n)) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (b, i) ∈ X

theorem mem_pos {b : Bool} {i : Fin n} : i ∈ pos X b ↔ (b, i) ∈ X := by simp [pos]

/-- The cut has twice as many edges of a rim as `X` has entrances there. -/
theorem rimCross_eq (b : Bool) : rimCross π X b = 2 * (ins (pos X b)).card := by
  unfold rimCross
  refine card_cross _ _ fun i ↦ ?_
  rw [mem_pos, mem_pos]
  exact Iff.rfl

theorem spoke_iff (h : spokeCross π X = 0) (i : Fin n) : (false, i) ∈ X ↔ (true, π i) ∈ X := by
  have h1 : ¬ Crosses (permGraph π) X (.inr i) := fun hc ↦ by
    have : i ∈ Finset.univ.filter fun i : Fin n ↦ Crosses (permGraph π) X (.inr i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
    unfold spokeCross at h
    rw [Finset.card_eq_zero.1 h] at this
    exact Finset.notMem_empty _ this
  have h2 : ¬ (((false, i) ∈ X ∧ (true, π i) ∉ X) ∨ ((false, i) ∉ X ∧ (true, π i) ∈ X)) := h1
  tauto

/-- A cut consists of its edges on the two rims and its spokes. -/
theorem cutCard_eq : cutCard (permGraph π) X =
    rimCross π X false + rimCross π X true + spokeCross π X := by
  unfold cutCard rimCross spokeCross
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  omega

/-- A set that avoids one rim and contains a cycle contains the other rim. -/
theorem rim_of_cycle {b : Bool} (hb : ∀ i, (!b, i) ∉ X) (h : HasCycle (permGraph π) X)
    (j : Fin n) : (b, j) ∈ X := by
  obtain ⟨C, ⟨e, he⟩, -, hev, hin⟩ := h
  have hspoke : ∀ i, (Sum.inr i : PEdge n) ∉ C := by
    intro i hi
    have h1 : (false, i) ∈ X ∧ (true, π i) ∈ X := hin _ hi
    cases b
    · exact hb _ h1.2
    · exact hb _ h1.1
  have hstep : ∀ i, (Sum.inl (b, i) : PEdge n) ∈ C →
      (Sum.inl (b, finRotate n i) : PEdge n) ∈ C := by
    intro i hi
    have h1 := (Frame.even_iff C).1 hev (b, finRotate n i)
    rw [Cover.degreeIn_perm, Equiv.symm_apply_apply, Cover.ind_eq_one.2 hi] at h1
    by_contra hc
    simp only [Cover.ind, hc, hspoke, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  rcases e with ⟨b', i⟩ | i
  · have hbb : b' = b := by
      by_contra hne
      have : b' = !b := by cases b <;> cases b' <;> simp_all
      have h1 : (b', i) ∈ X := (hin _ he).1
      rw [this] at h1
      exact hb _ h1
    subst hbb
    have h1 : (b', j) ∈ X ∧ (b', finRotate n j) ∈ X :=
      hin _ (all_of_step (p := fun i ↦ (Sum.inl (b', i) : PEdge n) ∈ C) hstep he j)
    exact h1.1
  · exact absurd he (hspoke i)

theorem rimCross_const {b : Bool} (h : (∀ i, (b, i) ∈ X) ∨ ∀ i, (b, i) ∉ X) :
    rimCross π X b = 0 := by
  unfold rimCross
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hc ↦ ?_)
  have h1 : ((b, i) ∈ X ∧ (b, finRotate n i) ∉ X) ∨
    ((b, i) ∉ X ∧ (b, finRotate n i) ∈ X) := hc
  rcases h with h | h
  · rcases h1 with h1 | h1
    · exact h1.2 (h _)
    · exact h1.1 (h _)
  · rcases h1 with h1 | h1
    · exact h _ h1.1
    · exact h _ h1.2

/-- If a cyclic cut does not split the rim `b`, its shores are the two rims. -/
theorem rims_of_unsplit (hX : IsCyclicCut (permGraph π) X) {b : Bool}
    (h : rimCross π X b = 0) :
    ((∀ i, (b, i) ∈ X) ∧ ∀ i, (!b, i) ∉ X) ∨ ((∀ i, (b, i) ∉ X) ∧ ∀ i, (!b, i) ∈ X) := by
  rw [rimCross_eq] at h
  rcases trivial_of_ins (by omega : (ins (pos X b)).card = 0) with h1 | h1
  · have h2 : ∀ i, (b, i) ∈ X := fun i ↦ mem_pos.1 (h1 i)
    refine .inl ⟨h2, fun i ↦ Finset.mem_compl.1 (rim_of_cycle (b := !b) (fun j ↦ ?_) hX.2 i)⟩
    rw [Bool.not_not, Finset.mem_compl, not_not]
    exact h2 j
  · have h2 : ∀ i, (b, i) ∉ X := fun i hi ↦ h1 i (mem_pos.2 hi)
    refine .inr ⟨h2, fun i ↦ rim_of_cycle (b := !b) (fun j ↦ ?_) hX.1 i⟩
    rw [Bool.not_not]
    exact h2 j

/-- Lemma 2.5(i). -/
theorem cyclicCut (hX : IsCyclicCut (permGraph π) X) :
    (2 ≤ rimCross π X false ∧ 2 ≤ rimCross π X true) ∨
      (rimCross π X false = 0 ∧ rimCross π X true = 0 ∧ spokeCross π X = n) := by
  have key : ∀ b, rimCross π X b = 0 →
      rimCross π X false = 0 ∧ rimCross π X true = 0 ∧ spokeCross π X = n := by
    intro b hb
    have h := rims_of_unsplit hX hb
    have h' : ((∀ i, (false, i) ∈ X) ∧ ∀ i, (true, i) ∉ X) ∨
        ((∀ i, (false, i) ∉ X) ∧ ∀ i, (true, i) ∈ X) := by
      cases b
      · exact h
      · exact h.symm.imp And.symm And.symm
    refine ⟨rimCross_const (h'.imp And.left And.left),
      rimCross_const (h'.symm.imp And.right And.right), ?_⟩
    unfold spokeCross
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro i _
    exact h'.imp (fun h ↦ ⟨h.1 i, h.2 (π i)⟩) fun h ↦ ⟨h.1 i, h.2 (π i)⟩
  by_cases h0 : rimCross π X false = 0
  · exact .inr (key _ h0)
  by_cases h1 : rimCross π X true = 0
  · exact .inr (key _ h1)
  rw [rimCross_eq] at h0 h1 ⊢
  rw [rimCross_eq]
  omega

/-- Lemma 2.5 (`pre:cuts`). -/
theorem modelCutsStatement : ModelCutsStatement := by
  intro n π hn
  refine ⟨fun X hX ↦ cyclicCut hX, fun X hX hX' ↦ ?_, fun h5 X hX ↦ ?_⟩
  · by_cases h1 : HasCycle (permGraph π) X
    · by_cases h2 : HasCycle (permGraph π) Xᶜ
      · have := cyclicCut (π := π) ⟨h1, h2⟩
        rw [cutCard_eq]
        omega
      · obtain ⟨w, hw⟩ := hX'
        have hne : (Xᶜ).Nonempty := ⟨w, Finset.mem_compl.2 hw⟩
        have h3 := Forest.forestStatement _ _ (permGraph π) Path.degree_perm Xᶜ hne h2
        have := Finset.card_pos.2 hne
        rw [Shore.cutCard_compl] at h3
        omega
    · have h3 := Forest.forestStatement _ _ (permGraph π) Path.degree_perm X hX h1
      have := Finset.card_pos.2 hX
      omega
  · have h := cyclicCut hX
    rw [cutCard_eq]
    refine ⟨by omega, fun h4 ↦ ?_⟩
    have hf : rimCross π X false = 2 := by omega
    have ht : rimCross π X true = 2 := by omega
    have hs : spokeCross π X = 0 := by omega
    have hsp := spoke_iff hs
    refine ⟨hf, ht, hs, pos X false, ⟨?_, ?_⟩, ?_⟩
    · rw [rimCross_eq] at hf
      exact interval_of_ins (by omega)
    · have : (pos X false).image π = pos X true := by
        ext p
        rw [Finset.mem_image, mem_pos]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (hsp i).1 (mem_pos.1 hi)
        · intro hp
          refine ⟨π.symm p, mem_pos.2 ((hsp _).2 ?_), π.apply_symm_apply p⟩
          rwa [π.apply_symm_apply]
      rw [this]
      rw [rimCross_eq] at ht
      exact interval_of_ins (by omega)
    · ext ⟨b, p⟩
      unfold over
      rw [Finset.mem_filter, mem_pos]
      cases b
      · simp [lab]
      · simp [lab, hsp]

end FCuts
end FrankPermutation
end GraphPuzzles
