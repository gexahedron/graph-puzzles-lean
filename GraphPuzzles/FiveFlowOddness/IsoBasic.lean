module

public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.Circuits.OrdinaryCircuit

@[expose] public section

/-!
# Degrees in edge sets, and odd components without missed vertices

* additivity and monotonicity of `degreeIn`;
* `exists_degreeIn_ne_one`: if `P ⊆ S`, every component of `S` of odd order contains a vertex
  whose degree in `P` is not one;
* `card_oddComponents_le`: hence the number of odd components of `S` is at most the number of
  vertices whose degree in `P` is not one.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Iso

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem degreeIn_union (G : LoopMultigraph V E) {S T : Finset E} (h : Disjoint S T) (w : V) :
    G.degreeIn (S ∪ T) w = G.degreeIn S w + G.degreeIn T w := by
  unfold degreeIn
  rw [Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.disjoint_product.mpr (Or.inl h))

omit [DecidableEq E] in
theorem degreeIn_mono (G : LoopMultigraph V E) {S T : Finset E} (h : S ⊆ T) (w : V) :
    G.degreeIn S w ≤ G.degreeIn T w :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product_left h))

omit [DecidableEq E] in
theorem degreeIn_le_degree (G : LoopMultigraph V E) (S : Finset E) (w : V) :
    G.degreeIn S w ≤ G.degree w := by
  have h : G.degreeIn Finset.univ w = G.degree w :=
    (Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = w)).symm
  exact h ▸ degreeIn_mono G (Finset.subset_univ S) w

theorem degreeIn_add_compl (G : LoopMultigraph V E) (S : Finset E) (w : V) :
    G.degreeIn S w + G.degreeIn Sᶜ w = G.degree w := by
  rw [← degreeIn_union G disjoint_compl_right, Finset.union_compl]
  exact (Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = w)).symm

omit [DecidableEq E] in
theorem degreeIn_pos (G : LoopMultigraph V E) {S : Finset E} {w : V} :
    0 < G.degreeIn S w ↔ ∃ e ∈ S, ∃ i : Fin 2, G.endAt e i = w := by
  rw [G.degreeIn_pos_iff_mem_edgeSupport, G.mem_edgeSupport_iff]

/-! ### Components -/

section Components

omit [DecidableEq V] [DecidableEq E]

theorem FAdj.symm {G : LoopMultigraph V E} {S : Finset E} {a b : V} (h : FAdj G S a b) :
    FAdj G S b a := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem FConn.symm {G : LoopMultigraph V E} {S : Finset E} {a b : V} (h : FConn G S a b) :
    FConn G S b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (FAdj.symm hbc) ih

theorem mem_comp {G : LoopMultigraph V E} {S : Finset E} {a b : V} :
    b ∈ comp G S a ↔ FConn G S a b := by
  simp [comp]

theorem comp_eq_of_mem {G : LoopMultigraph V E} {S : Finset E} {a b : V}
    (h : b ∈ comp G S a) : comp G S b = comp G S a := by
  rw [mem_comp] at h
  ext w
  rw [mem_comp, mem_comp]
  exact ⟨fun hw ↦ h.trans hw, fun hw ↦ (FConn.symm h).trans hw⟩

/-- No edge of `S` leaves a component of `S`. -/
theorem not_crosses_comp {G : LoopMultigraph V E} {S : Finset E} (a : V) {e : E} (he : e ∈ S) :
    ¬ Crosses G (comp G S a) e := by
  have h : FAdj G S (G.endAt e 0) (G.endAt e 1) := ⟨e, he, .inl ⟨rfl, rfl⟩⟩
  unfold Crosses
  simp only [mem_comp]
  rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
  · exact h1 (Relation.ReflTransGen.tail h0 h)
  · exact h0 (Relation.ReflTransGen.tail h1 (FAdj.symm h))

end Components

omit [DecidableEq E] in
theorem exists_degreeIn_ne_one (G : LoopMultigraph V E) {P S : Finset E} (hPS : P ⊆ S)
    {K : Finset V} (hK : K ∈ oddComponents G S) : ∃ w ∈ K, G.degreeIn P w ≠ 1 := by
  by_contra hcon
  push Not at hcon
  simp only [oddComponents, comps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and] at hK
  obtain ⟨⟨a, rfl⟩, hodd⟩ := hK
  have h := Forest.sum_boundary G (comp G S a) P
  have hempty : P.filter (Crosses G (comp G S a)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun e he ↦ not_crosses_comp a (hPS he)
  have hone : ∀ w ∈ comp G S a, G.boundary P w = 1 := fun w hw ↦ by
    have h1 := G.degreeIn_cast P w
    rw [hcon w hw, Nat.cast_one] at h1
    exact h1.symm
  rw [hempty, Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_empty, Nat.cast_zero] at h
  exact (Nat.not_even_iff_odd.2 hodd) ((ZMod.natCast_eq_zero_iff_even).1 h)

omit [DecidableEq E] in
theorem card_oddComponents_le (G : LoopMultigraph V E) {P S : Finset E} (hPS : P ⊆ S) :
    (oddComponents G S).card ≤ (Finset.univ.filter fun w ↦ G.degreeIn P w ≠ 1).card := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.filter fun w ↦ G.degreeIn P w ≠ 1).image
    (comp G S)) fun K hK ↦ ?_).trans Finset.card_image_le
  obtain ⟨w, hw, h1⟩ := exists_degreeIn_ne_one G hPS hK
  refine Finset.mem_image.2 ⟨w, by simpa using h1, ?_⟩
  simp only [oddComponents, comps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and] at hK
  obtain ⟨⟨a, rfl⟩, -⟩ := hK
  exact comp_eq_of_mem hw

end Iso
end FiveFlowOddness
end GraphPuzzles
