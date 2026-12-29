module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Edge cuts of the model display (Lemma 2.3 (a))

A set of vertices is split into its traces on the two rims. A trace that is neither empty nor
the whole rim is left by at least two rim edges.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Cut

open LoopMultigraph SignedFlowSix RemovableCircuits

/-- A property of positions preserved by the rotation and true somewhere is true everywhere. -/
theorem all_of_step {n : ℕ} (p : Fin n → Prop) (h : ∀ i, p i → p (finRotate n i))
    {i : Fin n} (hi : p i) (j : Fin n) : p j := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have key : ∀ k : ℕ, p (i + (Fin.ofNat (m + 1) k)) := by
      intro k
      induction k with
      | zero => simpa using hi
      | succ k ih =>
        have h1 := h _ ih
        rw [finRotate_apply] at h1
        convert h1 using 1
        apply Fin.ext
        simp [Fin.val_add, Nat.add_assoc]
    have h2 := key (j - i).val
    have h3 : Fin.ofNat (m + 1) (j - i).val = j - i := by
      apply Fin.ext
      simp
    rw [h3] at h2
    simpa using h2

/-- The rim edges, given by their first ends, that leave the set `p` of positions. -/
def rimCut {n : ℕ} (p : Fin n → Prop) [DecidablePred p] : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (p i ∧ ¬ p (finRotate n i)) ∨ (¬ p i ∧ p (finRotate n i))

/-- At least two rim edges leave a proper nonempty set of positions. -/
theorem two_le_rimCut {n : ℕ} (p : Fin n → Prop) [DecidablePred p] {i j : Fin n} (hi : p i)
    (hj : ¬ p j) : 2 ≤ (rimCut p).card := by
  have h1 : ∃ k, p k ∧ ¬ p (finRotate n k) := by
    by_contra hc
    push Not at hc
    exact hj (all_of_step p hc hi j)
  have h2 : ∃ k, ¬ p k ∧ p (finRotate n k) := by
    by_contra hc
    push Not at hc
    exact all_of_step (fun k ↦ ¬ p k) hc hj i hi
  obtain ⟨k, hk, hk'⟩ := h1
  obtain ⟨l, hl, hl'⟩ := h2
  have hne : k ≠ l := fun e ↦ hl (e ▸ hk)
  exact Finset.one_lt_card.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨hk, hk'⟩⟩,
    l, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨hl, hl'⟩⟩, hne⟩

/-- The spokes, given by their positions on `C_A`, that leave the set with traces `p`, `q`. -/
def spokeCut {n : ℕ} (π : Equiv.Perm (Fin n)) (p q : Fin n → Prop) [DecidablePred p]
    [DecidablePred q] : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (p i ∧ ¬ q (π i)) ∨ (¬ p i ∧ q (π i))

/-- A cut consists of rim edges of either rim and of spokes. -/
theorem card_cutEdges {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Finset (Bool × Fin n)) :
    (cutEdges (permGraph π) X).card =
      (rimCut fun i ↦ (true, i) ∈ X).card + (rimCut fun i ↦ (false, i) ∈ X).card +
        (spokeCut π (fun i ↦ (false, i) ∈ X) (fun i ↦ (true, i) ∈ X)).card := by
  simp only [cutEdges, rimCut, spokeCut, Finset.card_filter, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- A set of vertices is counted by its traces. -/
theorem card_traces {n : ℕ} (X : Finset (Bool × Fin n)) :
    X.card = (Finset.univ.filter fun i ↦ (true, i) ∈ X).card +
      (Finset.univ.filter fun i ↦ (false, i) ∈ X).card := by
  have h : X.card = (Finset.univ.filter fun v ↦ v ∈ X).card := by simp
  rw [h]
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Positions on `C_B` may be counted along the spokes. -/
theorem card_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (q : Fin n → Prop) [DecidablePred q] :
    (Finset.univ.filter fun i ↦ q (π i)).card = (Finset.univ.filter q).card := by
  simp only [Finset.card_filter]
  exact Equiv.sum_comp π fun i ↦ if q i then 1 else 0

/-- **Lemma 2.3 (a)** for the model display. -/
theorem modelCutStatement : ModelCutStatement := by
  intro n π X hn hne hun
  have hcut := card_cutEdges π X
  have hX := card_traces X
  have hXc := card_traces Xᶜ
  simp only [Finset.mem_compl] at hXc
  have pos : ∀ (p : Fin n → Prop) [DecidablePred p] (i : Fin n), p i →
      1 ≤ (Finset.univ.filter p).card := fun p _ i hi ↦
    Finset.card_pos.2 ⟨i, by simpa using hi⟩
  have hπ := card_perm π fun i ↦ (true, i) ∈ X
  have hπ' := card_perm π fun i ↦ (true, i) ∉ X
  by_cases hA1 : ∀ i, (false, i) ∈ X
  · by_cases hB1 : ∀ i, (true, i) ∈ X
    · exact absurd (Finset.eq_univ_iff_forall.2 fun ⟨b, i⟩ ↦ by cases b <;> simp [hA1, hB1]) hun
    · push Not at hB1
      obtain ⟨j, hj⟩ := hB1
      have hs : (spokeCut π (fun i ↦ (false, i) ∈ X) (fun i ↦ (true, i) ∈ X)).card =
          (Finset.univ.filter fun i ↦ (true, i) ∉ X).card := by
        rw [← hπ']; simp [spokeCut, hA1]
      have hp := pos (fun i ↦ (true, i) ∉ X) j hj
      by_cases hB0 : ∀ i, (true, i) ∉ X
      · have hf : (Finset.univ.filter fun i ↦ (true, i) ∉ X).card = n := by simp [hB0]
        omega
      · push Not at hB0
        obtain ⟨i, hi⟩ := hB0
        have hr := two_le_rimCut (fun i ↦ (true, i) ∈ X) hi hj
        simp only [hA1, not_true_eq_false, Finset.filter_false, Finset.card_empty] at hXc
        exact ⟨by omega, fun _ h ↦ Or.inr (by omega)⟩
  · push Not at hA1
    obtain ⟨j, hj⟩ := hA1
    by_cases hA0 : ∀ i, (false, i) ∉ X
    · have hs : (spokeCut π (fun i ↦ (false, i) ∈ X) (fun i ↦ (true, i) ∈ X)).card =
          (Finset.univ.filter fun i ↦ (true, i) ∈ X).card := by
        rw [← hπ]; simp [spokeCut, hA0]
      have hB : ∃ i, (true, i) ∈ X := by
        obtain ⟨⟨b, i⟩, hv⟩ := hne
        cases b
        · exact absurd hv (hA0 i)
        · exact ⟨i, hv⟩
      obtain ⟨i, hi⟩ := hB
      have hp := pos (fun i ↦ (true, i) ∈ X) i hi
      by_cases hB1 : ∀ i, (true, i) ∈ X
      · have hf : (Finset.univ.filter fun i ↦ (true, i) ∈ X).card = n := by simp [hB1]
        omega
      · push Not at hB1
        obtain ⟨k, hk⟩ := hB1
        have hr := two_le_rimCut (fun i ↦ (true, i) ∈ X) hi hk
        simp only [hA0, Finset.filter_false, Finset.card_empty] at hX
        exact ⟨by omega, fun _ h ↦ Or.inl (by omega)⟩
    · push Not at hA0
      obtain ⟨i, hi⟩ := hA0
      have hr := two_le_rimCut (fun i ↦ (false, i) ∈ X) hi hj
      by_cases hB1 : ∀ i, (true, i) ∈ X
      · have hs : (spokeCut π (fun i ↦ (false, i) ∈ X) (fun i ↦ (true, i) ∈ X)).card =
            (Finset.univ.filter fun i ↦ (false, i) ∉ X).card := by
          simp [spokeCut, hB1]
        have hp := pos (fun i ↦ (false, i) ∉ X) j hj
        simp only [hB1, not_true_eq_false, Finset.filter_false, Finset.card_empty] at hXc
        exact ⟨by omega, fun _ h ↦ Or.inr (by omega)⟩
      · push Not at hB1
        obtain ⟨k, hk⟩ := hB1
        by_cases hB0 : ∀ i, (true, i) ∉ X
        · have hs : (spokeCut π (fun i ↦ (false, i) ∈ X) (fun i ↦ (true, i) ∈ X)).card =
              (Finset.univ.filter fun i ↦ (false, i) ∈ X).card := by
            simp [spokeCut, hB0]
          have hp := pos (fun i ↦ (false, i) ∈ X) i hi
          simp only [hB0, Finset.filter_false, Finset.card_empty] at hX
          exact ⟨by omega, fun _ h ↦ Or.inl (by omega)⟩
        · push Not at hB0
          obtain ⟨l, hl⟩ := hB0
          have hr' := two_le_rimCut (fun i ↦ (true, i) ∈ X) hl hk
          omega

end Cut
end SignedPermutationSnarks
end GraphPuzzles
