module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.WeightedBasic

@[expose] public section

/-!
# Covers of the model display: degrees and layers

`degreeIn_perm`: the degree of a vertex in an edge set counts its two rim edges and its spoke.
`layerCoverStatement`: the circuits contained in the layers of a layer cover form a spoke cover.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Path

open LoopMultigraph
open scoped BigOperators

section General

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem degreeIn_eq_sum (F : Finset E) (x : V) :
    G.degreeIn F x = ∑ e, if e ∈ F then
      ((if G.endAt e 0 = x then 1 else 0) + if G.endAt e 1 = x then 1 else 0) else 0 := by
  rw [LoopMultigraph.degreeIn, Finset.card_filter, Finset.sum_product, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

/-- An edge of a set with all degrees zero or two that meets a circuit of the set lies on the
circuit. -/
theorem mem_of_meets {H : Finset E} (hH : ∀ v, G.degreeIn H v = 0 ∨ G.degreeIn H v = 2)
    (C : G.OrdinaryCircuit) (hC : C.edges ⊆ H) {e : E} (he : e ∈ H) {i : Fin 2}
    (hx : G.endAt e i ∈ G.edgeSupport C.edges) : e ∈ C.edges := by
  have h1 := C.twoRegular _ hx
  have h0 := hH (G.endAt e i)
  rw [Weighted.degreeIn_eq] at h0 h1
  have hsub : ((Weighted.inc G (G.endAt e i)).filter fun h ↦ h.1 ∈ C.edges) ⊆
      (Weighted.inc G (G.endAt e i)).filter fun h ↦ h.1 ∈ H :=
    Finset.monotone_filter_right _ fun h _ hh ↦ hC hh
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have : (e, i) ∈ (Weighted.inc G (G.endAt e i)).filter fun h ↦ h.1 ∈ H :=
    Finset.mem_filter.mpr ⟨Weighted.mem_inc.mpr rfl, he⟩
  rw [← heq] at this
  exact (Finset.mem_filter.mp this).2

theorem mem_of_adjacent {H : Finset E} (hH : ∀ v, G.degreeIn H v = 0 ∨ G.degreeIn H v = 2)
    (C : G.OrdinaryCircuit) (hC : C.edges ⊆ H) {e e' : E} (he : e ∈ C.edges) (he' : e' ∈ H)
    (h : G.EdgeAdjacent e e') : e' ∈ C.edges := by
  obtain ⟨i, j, hij⟩ := h
  exact mem_of_meets hH C hC he' (i := j) (hij ▸ Weighted.mem_support he i)

/-- Two circuits of such a set with a common edge are equal. -/
theorem edges_eq {H : Finset E} (hH : ∀ v, G.degreeIn H v = 0 ∨ G.degreeIn H v = 2)
    (C D : G.OrdinaryCircuit) (hC : C.edges ⊆ H) (hD : D.edges ⊆ H) {e : E}
    (he : e ∈ C.edges) (he' : e ∈ D.edges) : C.edges = D.edges := by
  have key : ∀ C D : G.OrdinaryCircuit, C.edges ⊆ H → D.edges ⊆ H → e ∈ C.edges →
      e ∈ D.edges → D.edges ⊆ C.edges := by
    intro C D hC hD he he' f hf
    obtain ⟨r, hr, hconn⟩ := D.connected
    have iff_r : ∀ g ∈ D.edges, (g ∈ C.edges ↔ r ∈ C.edges) := by
      intro g hg
      have := hconn g hg
      clear hg
      induction this with
      | refl => rfl
      | tail _ hab ih =>
        obtain ⟨ha, hb, i, j, hij⟩ := hab
        exact Iff.trans ⟨fun h ↦ mem_of_adjacent hH C hC h (hD ha) ⟨j, i, hij.symm⟩,
          fun h ↦ mem_of_adjacent hH C hC h (hD hb) ⟨i, j, hij⟩⟩ ih
    exact (iff_r f hf).mpr ((iff_r e he').mp he)
  exact (key D C hD hC he' he).antisymm (key C D hC hD he he')

/-- Every edge of such a set lies on a circuit of the set. -/
theorem exists_circuit {H : Finset E} (hH : ∀ v, G.degreeIn H v = 0 ∨ G.degreeIn H v = 2)
    {e : E} (he : e ∈ H) : ∃ C : G.OrdinaryCircuit, e ∈ C.edges ∧ C.edges ⊆ H := by
  obtain ⟨L, hL⟩ := G.decompose_even_edge_set_ordinary H (by
    rw [G.isEvenEdgeSet_iff_even_degree]
    intro v
    rcases hH v with h | h <;> rw [h] <;> decide)
  have hpos : 0 < (L.filter fun C ↦ e ∈ C.edges).length := by rw [hL e]; simp [he]
  obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter, decide_eq_true_eq] at hC
  refine ⟨C, hC.2, fun f hf ↦ ?_⟩
  by_contra hfl
  have h0 := hL f
  rw [ite_eq_right hfl, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
  exact h0 C hC.1 (by simpa using hf)

end General

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- The degree of a vertex counts its two rim edges and its spoke. -/
theorem degreeIn_perm (S : Finset (PermEdge n)) (b : Bool) (i : Fin n) :
    (permGraph π).degreeIn S (b, i) = (if Sum.inl (b, i) ∈ S then 1 else 0) +
      (if Sum.inl (b, (finRotate n).symm i) ∈ S then 1 else 0) +
      if Sum.inr (lab π (b, i)) ∈ S then 1 else 0 := by
  rw [degreeIn_eq_sum, Fintype.sum_sum_type]
  have h1 : ∀ x : Bool × Fin n, (if (Sum.inl x : PermEdge n) ∈ S then
      ((if (permGraph π).endAt (Sum.inl x) 0 = (b, i) then 1 else 0) +
        if (permGraph π).endAt (Sum.inl x) 1 = (b, i) then 1 else 0) else 0) =
      (if x = (b, i) then (if (Sum.inl (b, i) : PermEdge n) ∈ S then 1 else 0) else 0) +
      if x = (b, (finRotate n).symm i) then
        (if (Sum.inl (b, (finRotate n).symm i) : PermEdge n) ∈ S then 1 else 0) else 0 := by
    rintro ⟨b', j⟩
    have e1 : (permGraph π).endAt (Sum.inl (b', j)) 1 = (b, i) ↔
        (b', j) = (b, (finRotate n).symm i) := by
      change (b', finRotate n j) = (b, i) ↔ _
      rw [Prod.mk.injEq, Prod.mk.injEq, Equiv.eq_symm_apply]
    have e0 : (permGraph π).endAt (Sum.inl (b', j)) 0 = (b, i) ↔ (b', j) = (b, i) := by
      simp [permGraph]
    simp only [e0, e1]
    generalize (b', j) = x
    by_cases h : x = (b, i)
    · by_cases h' : x = (b, (finRotate n).symm i)
      · rw [← h, ← h']
        split_ifs <;> simp_all
      · rw [← h]
        simp [h', -finRotate_symm_apply]
    · by_cases h' : x = (b, (finRotate n).symm i)
      · rw [← h']
        simp [h]
      · simp [h, h', -finRotate_symm_apply]
  have h2 : ∀ j : Fin n, (if (Sum.inr j : PermEdge n) ∈ S then
      ((if (permGraph π).endAt (Sum.inr j) 0 = (b, i) then 1 else 0) +
        if (permGraph π).endAt (Sum.inr j) 1 = (b, i) then 1 else 0) else 0) =
      if j = lab π (b, i) then (if (Sum.inr (lab π (b, i)) : PermEdge n) ∈ S then 1 else 0)
        else 0 := by
    intro j
    have e : ((if (permGraph π).endAt (Sum.inr j) 0 = (b, i) then 1 else 0) +
        if (permGraph π).endAt (Sum.inr j) 1 = (b, i) then 1 else 0) =
        if j = lab π (b, i) then 1 else 0 := by
      cases b <;> simp [permGraph, lab, Equiv.eq_symm_apply]
    rw [e]
    by_cases h : j = lab π (b, i) <;> simp [h]
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_congr rfl fun x _ ↦ h2 x,
    Finset.sum_add_distrib]
  simp

theorem mem_support_perm {S : Finset (PermEdge n)} {b : Bool} {i : Fin n} :
    (b, i) ∈ (permGraph π).edgeSupport S ↔ Sum.inl (b, i) ∈ S ∨
      Sum.inl (b, (finRotate n).symm i) ∈ S ∨ Sum.inr (lab π (b, i)) ∈ S := by
  rw [← (permGraph π).degreeIn_pos_iff_mem_edgeSupport, degreeIn_perm]
  split_ifs <;> simp_all

/-- A circuit contains a rim edge. -/
theorem exists_rim (C : (permGraph π).OrdinaryCircuit) :
    ∃ x : Bool × Fin n, Sum.inl x ∈ C.edges := by
  obtain ⟨e, he⟩ := C.nonempty
  rcases e with x | j
  · exact ⟨x, he⟩
  · have hs : (false, j) ∈ (permGraph π).edgeSupport C.edges :=
      mem_support_perm.mpr (Or.inr (Or.inr (by simpa [lab] using he)))
    have h := C.twoRegular _ hs
    rw [degreeIn_perm] at h
    by_contra hno
    push Not at hno
    simp only [hno, ite_false] at h
    split_ifs at h
    simp at h

theorem layerCoverStatement : LayerCoverStatement := by
  classical
  intro n π s Hs hH
  let F : Finset (Finset (PermEdge n)) := Finset.univ.filter fun S ↦
    ∃ H ∈ Hs, ∃ C : (permGraph π).OrdinaryCircuit, C.edges = S ∧ S ⊆ H
  have memF : ∀ S, S ∈ F ↔ ∃ H ∈ Hs, ∃ C : (permGraph π).OrdinaryCircuit,
      C.edges = S ∧ S ⊆ H := fun S ↦ by simp [F]
  have hget : ∀ i : Fin Hs.length, Hs.get i ∈ Hs := fun i ↦ List.get_mem _ _
  -- members of different layers are different
  have hlayer : ∀ (i i' : Fin Hs.length) (C : (permGraph π).OrdinaryCircuit),
      C.edges ⊆ Hs.get i → C.edges ⊆ Hs.get i' → i = i' := by
    intro i i' C h h'
    obtain ⟨x, hx⟩ := exists_rim C
    have h1 := hH.rim x
    rw [Weighted.filter_length] at h1
    exact Finset.card_le_one.mp h1.le i (by simpa using h hx) i' (by simpa using h' hx)
  have count : ∀ e : PermEdge n, (F.filter fun S ↦ e ∈ S).card =
      (Hs.filter fun H ↦ e ∈ H).length := by
    intro e
    rw [Weighted.filter_length]
    symm
    have hex : ∀ i ∈ Finset.univ.filter fun i : Fin Hs.length ↦
        decide (e ∈ Hs.get i) = true,
        ∃ C : (permGraph π).OrdinaryCircuit, e ∈ C.edges ∧ C.edges ⊆ Hs.get i := by
      intro i hi
      exact exists_circuit (hH.regular _ (hget i)) (by simpa using hi)
    choose C hC hCH using hex
    refine Finset.card_bij (fun i hi ↦ (C i hi).edges) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(memF _).mpr ⟨_, hget i, _, rfl, hCH i hi⟩, hC i hi⟩
    · intro i hi i' hi' h
      exact hlayer i i' (C i hi) (hCH i hi) (by
        have := hCH i' hi'
        rwa [← h] at this)
    · intro S hS
      obtain ⟨hS, he⟩ := Finset.mem_filter.mp hS
      obtain ⟨H, hHm, D, rfl, hD⟩ := (memF S).mp hS
      obtain ⟨i, rfl⟩ := List.get_of_mem hHm
      have hi : i ∈ Finset.univ.filter fun i : Fin Hs.length ↦
        decide (e ∈ Hs.get i) = true := by simpa using hD he
      exact ⟨i, hi, edges_eq (hH.regular _ (hget i)) _ _ (hCH i hi) hD (hC i hi) he⟩
  refine ⟨F, ⟨?_, fun x ↦ (count _).trans (hH.rim x), fun j ↦ (count _).trans (hH.spoke j)⟩,
    ?_, ?_⟩
  · intro S hS
    obtain ⟨-, -, C, hC, -⟩ := (memF S).mp hS
    exact ⟨C, hC⟩
  · intro S hS
    obtain ⟨H, hHm, C, rfl, hC⟩ := (memF S).mp hS
    exact ⟨H, hHm, hC, fun e he e' he' h ↦ mem_of_adjacent (hH.regular H hHm) C hC he he' h⟩
  · intro H hHm e he
    obtain ⟨C, hC, hCH⟩ := exists_circuit (hH.regular H hHm) he
    exact ⟨C.edges, (memF _).mpr ⟨H, hHm, C, rfl, hCH⟩, hC, hCH⟩

end Path
end RemovableCircuits
end GraphPuzzles
