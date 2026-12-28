module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Components of a factor: the partition into components, parity

The components `comp G F v` partition the vertices; the number of vertices of degree three of a
graph with degrees two and three is even.
-/

namespace GraphPuzzles.FiveFlowOddness.Fact

open LoopMultigraph SixFlow
open scoped BigOperators

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
variable {G : LoopMultigraph V E} {F : Finset E}

theorem FAdj.symm {a b : V} (h : FAdj G F a b) : FAdj G F b a := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

theorem FConn.symm {a b : V} (h : FConn G F a b) : FConn G F b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (FAdj.symm hbc) ih

theorem mem_comp {a b : V} : b ∈ comp G F a ↔ FConn G F a b := by
  simp [comp]

theorem self_mem_comp (a : V) : a ∈ comp G F a := mem_comp.2 .refl

theorem comp_eq_of_mem {a b : V} (h : b ∈ comp G F a) : comp G F b = comp G F a := by
  rw [mem_comp] at h
  ext w
  rw [mem_comp, mem_comp]
  exact ⟨fun hw ↦ h.trans hw, fun hw ↦ (FConn.symm h).trans hw⟩

variable [DecidableEq V]

theorem comp_mem_comps (a : V) : comp G F a ∈ comps G F := by
  unfold comps
  exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

theorem mem_comps {K : Finset V} : K ∈ comps G F ↔ ∃ a, comp G F a = K := by
  simp [comps]

/-- A vertex lies in the component `K` exactly when `K` is its component. -/
theorem comp_eq_iff {K : Finset V} (hK : K ∈ comps G F) (a : V) : comp G F a = K ↔ a ∈ K := by
  obtain ⟨b, rfl⟩ := mem_comps.1 hK
  exact ⟨fun h ↦ h ▸ self_mem_comp a, comp_eq_of_mem⟩

theorem sum_cubicCount_comps (G : LoopMultigraph V E) (F : Finset E) :
    ∑ K ∈ comps G F, cubicCount G K = cubicCount G Finset.univ := by
  unfold cubicCount
  rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun v ↦ G.degree v = 3) (f := comp G F) (t := comps G F)
    (fun a _ ↦ comp_mem_comps a)]
  refine Finset.sum_congr rfl fun K hK ↦ congrArg Finset.card ?_
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp_eq_iff hK]
  tauto

/-- The degree as a sum over the edges. -/
theorem degree_eq_sum (G : LoopMultigraph V E) (a : V) :
    G.degree a = ∑ e, ((if G.endAt e 0 = a then 1 else 0) +
      (if G.endAt e 1 = a then 1 else 0)) := by
  unfold degree halfEdgesAt
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [Fin.sum_univ_two]; rfl

/-- The degree sum is twice the number of edges. -/
theorem sum_degree (G : LoopMultigraph V E) : ∑ a, G.degree a = 2 * Fintype.card E := by
  simp_rw [degree_eq_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq, mul_comm]

theorem even_cubicCount (G : LoopMultigraph V E) (h : ∀ w, G.degree w = 2 ∨ G.degree w = 3) :
    Even (cubicCount G Finset.univ) := by
  have h1 : ∀ w, G.degree w = 2 + if G.degree w = 3 then 1 else 0 := by
    intro w
    rcases h w with h | h <;> simp [h]
  have h2 := sum_degree G
  rw [Finset.sum_congr rfl fun w _ ↦ h1 w, Finset.sum_add_distrib, ← Finset.card_filter] at h2
  simp only [Finset.sum_const, smul_eq_mul] at h2
  unfold cubicCount
  rw [Nat.even_iff]
  omega

theorem even_card_oddComps₃ (F : Finset E) (h : ∀ w, G.degree w = 2 ∨ G.degree w = 3) :
    Even (oddComps₃ G F).card := by
  have h1 := even_cubicCount G h
  rw [← sum_cubicCount_comps G F] at h1
  exact (Finset.even_sum_iff_even_card_odd _).1 h1

theorem oddComps₃_eq (F : Finset E) (h : ∀ w, G.degree w = 3) :
    oddComps₃ G F = oddComponents G F := by
  unfold oddComps₃ oddComponents cubicCount
  simp [h]

theorem fullOdd_add_le (G : LoopMultigraph V E) (F : Finset E) (X : Finset V) :
    fullOdd G F X + fullOdd G F Xᶜ ≤ (oddComponents G F).card := by
  unfold fullOdd
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro K h1 h2
    rw [Finset.mem_filter] at h1 h2
    have hK := (Finset.mem_filter.1 h1.1).2
    obtain ⟨a, ha⟩ := Finset.card_pos.1 hK.pos
    exact Finset.mem_compl.1 (h2.2 ha) (h1.2 ha)

end GraphPuzzles.FiveFlowOddness.Fact
