module

public import GraphPuzzles.RemovableCircuits.PetersenBasic

@[expose] public section

/-!
# The standard weighted Petersen pair is a minimal contra pair

The weight is two on the spokes and one on the rims. Parity of cuts gives admissibility. Any circuit
of a faithful cover would be removable. After the deletion of a spoke three explicit circuits form a
faithful cover: they alternate on the two rims.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Petersen

open LoopMultigraph
open scoped BigOperators

section Chain

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem reach_of_chain (G : LoopMultigraph V E) (F : Finset E) : ∀ (l : List E) (r : E),
    (∀ x ∈ r :: l, x ∈ F) → (r :: l).IsChain G.EdgeAdjacent → ∀ e ∈ r :: l,
      Relation.ReflTransGen (fun x y : E ↦ x ∈ F ∧ y ∈ F ∧ G.EdgeAdjacent x y) r e := by
  intro l
  induction l with
  | nil =>
    intro r _ _ e he
    rw [List.mem_singleton.mp he]
  | cons b l ih =>
    intro r hF hc e he
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp he with rfl | he
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head ⟨hF r (by simp), hF b (by simp), hc.1⟩
        (ih b (fun x hx ↦ hF x (List.mem_cons_of_mem _ hx)) hc.2 e he)

omit [DecidableEq V] in
/-- A chain of successively adjacent edges is connected. -/
theorem edgeConnected_of_chain (G : LoopMultigraph V E) (r : E) (l : List E)
    (h : (r :: l).IsChain G.EdgeAdjacent) : G.EdgeConnected (r :: l).toFinset :=
  ⟨r, by simp, fun e he ↦ reach_of_chain G _ l r (fun x hx ↦ List.mem_toFinset.mpr hx) h e
    (List.mem_toFinset.mp he)⟩

end Chain

instance : DecidableRel petersen.EdgeAdjacent := fun e f ↦ by
  unfold EdgeAdjacent
  infer_instance

/-! ### The three circuits avoiding the spoke `k` -/

/-- The circuit through the four spokes other than `k`. -/
def cycA (k : Fin 5) : petersen.OrdinaryCircuit where
  edges := [outer (k + 1), spoke (k + 2), inner (k + 2), spoke (k + 4), outer (k + 3), spoke (k + 3),
    inner (k + 1), spoke (k + 1)].toFinset
  nonempty := ⟨outer (k + 1), by simp⟩
  connected := edgeConnected_of_chain _ _ _ (by revert k; decide +kernel)
  twoRegular := by revert k; decide +kernel

/-- The circuit through the spokes `k + 2` and `k + 3`. -/
def cycB (k : Fin 5) : petersen.OrdinaryCircuit where
  edges := [outer (k + 2), spoke (k + 3), inner (k + 3), inner k, spoke (k + 2)].toFinset
  nonempty := ⟨outer (k + 2), by simp⟩
  connected := edgeConnected_of_chain _ _ _ (by revert k; decide +kernel)
  twoRegular := by revert k; decide +kernel

/-- The circuit through the spokes `k + 1` and `k + 4`. -/
def cycC (k : Fin 5) : petersen.OrdinaryCircuit where
  edges := [outer (k + 4), outer k, spoke (k + 1), inner (k + 4), spoke (k + 4)].toFinset
  nonempty := ⟨outer (k + 4), by simp⟩
  connected := edgeConnected_of_chain _ _ _ (by revert k; decide +kernel)
  twoRegular := by revert k; decide +kernel

theorem cover_spoke : ∀ k : Fin 5, ∀ e,
    (([cycA k, cycB k, cycC k] : List petersen.OrdinaryCircuit).filter fun C ↦ e ∈ C.edges).length =
      Function.update petersenWeight (spoke k) 0 e := by
  decide +kernel

theorem heavy_cases : ∀ s, petersenWeight s = 2 → ∃ k, s = spoke k := by decide

/-! ### Cubic and bridgeless -/

theorem degree_eq : ∀ v, petersen.degree v = 3 := by
  decide +kernel

theorem loopless : ∀ e, petersen.endAt e 0 ≠ petersen.endAt e 1 := by
  decide

theorem mem_cycA : ∀ e, ∃ k, e ∈ (cycA k).edges := by
  decide +kernel

/-- Every edge lies on a circuit, so there is no bridge. -/
theorem bridgeless : petersen.IsBridgeless := by
  intro e c hc
  obtain ⟨k, hk⟩ := mem_cycA e
  exact Weighted.even_no_single (cycA k).even hk c fun f _ hf ↦ hc f hf

/-! ### Admissibility -/

theorem rim_even : petersen.IsEvenEdgeSet petersenRim := by
  rw [petersen.isEvenEdgeSet_iff_even_degree]
  decide +kernel

theorem weight_eq (e : Fin 15) : petersenWeight e = 1 ∨ petersenWeight e = 2 := by
  unfold petersenWeight
  split_ifs <;> simp

theorem eulerian : IsEulerianWeight petersen petersenWeight := by
  intro X
  have h := Weighted.even_cut rim_even X
  have h1 : ∑ e ∈ cutEdges petersen X, petersenWeight e +
      (petersenRim.filter fun e ↦ e ∈ cutEdges petersen X).card =
        ∑ _e ∈ cutEdges petersen X, 2 := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
      Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    unfold petersenWeight
    split_ifs <;> rfl
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 : Even ((cutEdges petersen X).card * 2) := even_two.mul_left _
  rw [← h1] at h2
  exact (Nat.even_add.mp h2).mpr h

theorem admissible : IsAdmissibleWeight petersen petersenWeight := by
  refine ⟨eulerian, fun X e he ↦ ?_⟩
  -- the cut contains a second edge
  obtain ⟨f, hf, hfe⟩ : ∃ f ∈ cutEdges petersen X, f ≠ e := by
    by_contra hno
    push Not at hno
    refine Weighted.mem_cutEdges.mp he (decide_eq_decide.mp
      (bridgeless e (fun v ↦ decide (v ∈ X)) fun f hf ↦ ?_))
    by_contra hne
    exact hf (hno f (Weighted.mem_cutEdges.mpr fun h ↦ hne (decide_eq_decide.mpr h)))
  have h1 := Finset.sum_le_sum_of_subset (f := petersenWeight)
    (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf))
  rw [Finset.sum_pair hfe.symm] at h1
  obtain ⟨m, hm⟩ := eulerian X
  rcases weight_eq e with h | h <;> rcases weight_eq f with h' | h' <;> omega

/-! ### No faithful cover and no removable circuit -/

theorem light_iff (C : petersen.OrdinaryCircuit) :
    (C.edges.filter fun e ↦ petersenWeight e = 1) = C.edges ∩ petersenRim := by
  ext e
  rw [Finset.mem_filter, Finset.mem_inter]
  unfold petersenWeight
  by_cases h : e ∈ petersenRim <;> simp [h]

theorem no_removable : ¬ HasWeightedRemovableCircuit petersen petersenWeight := by
  rintro ⟨C, hC⟩
  rw [light_iff] at hC
  exact not_bridgeless C hC

/-- Every circuit of a faithful cover is removable: the edges that remain lie on the other circuits
of the cover, and these remain entirely. -/
theorem removable_of_cover {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : LoopMultigraph V E} {w : E → ℕ} (hw : ∀ e, w e = 1 ∨ w e = 2) (C : G.OrdinaryCircuit)
    (L : List G.OrdinaryCircuit) (h : IsFaithfulCover G w (C :: L)) :
    (deleteEdges G (C.edges.filter fun e ↦ w e = 1)).IsBridgeless := by
  have hcount : ∀ e, (L.filter fun C' ↦ e ∈ C'.edges).length + (if e ∈ C.edges then 1 else 0) =
      w e := by
    intro e
    rw [← h e, List.filter_cons]
    by_cases he : e ∈ C.edges <;> simp [he]
  rintro ⟨e, he⟩ c hc
  obtain ⟨C', hC'L, hC'⟩ : ∃ C' ∈ L, e ∈ C'.edges := by
    have h1 := hcount e
    have h2 : 0 < (L.filter fun C' ↦ e ∈ C'.edges).length := by
      by_cases heC : e ∈ C.edges
      · have h3 : w e ≠ 1 := fun h3 ↦ he (Finset.mem_filter.mpr ⟨heC, h3⟩)
        rw [ite_eq_left heC] at h1
        have := hw e
        omega
      · rw [ite_eq_right heC] at h1
        have := hw e
        omega
    obtain ⟨C', hC'⟩ := List.exists_mem_of_length_pos h2
    rw [List.mem_filter] at hC'
    exact ⟨C', hC'.1, by simpa using hC'.2⟩
  refine Weighted.even_no_single C'.even hC' c fun f hf hfe ↦ ?_
  refine hc ⟨f, fun hfC ↦ ?_⟩ fun h ↦ hfe (congrArg Subtype.val h)
  obtain ⟨hfC, hf1⟩ := Finset.mem_filter.mp hfC
  have h1 := hcount f
  rw [ite_eq_left hfC, hf1] at h1
  have h2 : C' ∈ L.filter fun C' ↦ f ∈ C'.edges := List.mem_filter.mpr ⟨hC'L, by simpa using hf⟩
  have := List.length_pos_of_mem h2
  omega

theorem no_cover : ¬ ∃ L, IsFaithfulCover petersen petersenWeight L := by
  rintro ⟨L, hL⟩
  cases L with
  | nil => exact absurd (hL 0) (by decide)
  | cons C L => exact no_removable ⟨C, removable_of_cover weight_eq C L hL⟩

/-- The standard weighted Petersen pair is a minimal contra pair on a bridgeless cubic graph. -/
theorem petersenPairStatement : PetersenPairStatement := by
  refine ⟨degree_eq, bridgeless, admissible, no_cover, no_removable, fun s hs ↦ ?_⟩
  obtain ⟨k, rfl⟩ := heavy_cases s hs
  exact ⟨[cycA k, cycB k, cycC k], cover_spoke k⟩

end Petersen
end RemovableCircuits
end GraphPuzzles
