module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-! # Replaced graphs: ends of edges, flows and degrees -/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Cap

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E) (X : Finset V) {k j : ℕ} (att : E → Fin k)
  (tree : Fin j → Fin 2 → Fin k)

omit [DecidableEq E] in
theorem end_inl_iff (e : KeptEdge G X) (i : Fin 2) (a : V) (ha : a ∈ X) :
    (capGraph G X att tree).endAt (.inl e) i = .inl ⟨a, ha⟩ ↔ G.endAt e.1 i = a := by
  by_cases h : G.endAt e.1 i ∈ X
  · simp [capGraph, h]
  · have : G.endAt e.1 i ≠ a := fun h' ↦ h (h' ▸ ha)
    simp [capGraph, h, this]

omit [DecidableEq E] in
theorem end_inr_iff (e : KeptEdge G X) (i : Fin 2) (t : Fin k) :
    (capGraph G X att tree).endAt (.inl e) i = .inr t ↔ G.endAt e.1 i ∉ X ∧ att e.1 = t := by
  by_cases h : G.endAt e.1 i ∈ X <;> simp [capGraph, h]

omit [DecidableEq E] in
theorem end_of_mem (e : KeptEdge G X) (i : Fin 2) (h : G.endAt e.1 i ∈ X) :
    (capGraph G X att tree).endAt (.inl e) i = .inl ⟨_, h⟩ := by
  simp [capGraph, h]

omit [DecidableEq E] in
theorem end_of_not_mem (e : KeptEdge G X) (i : Fin 2) (h : G.endAt e.1 i ∉ X) :
    (capGraph G X att tree).endAt (.inl e) i = .inr (att e.1) := by
  simp [capGraph, h]

omit [DecidableEq E] in
@[simp] theorem end_new (n : Fin j) (i : Fin 2) :
    (capGraph G X att tree).endAt (.inr n) i = .inr (tree n i) := rfl

omit [DecidableEq E] in
/-- A sum over the kept edges as a sum over all edges. -/
theorem sum_kept {M : Type*} [AddCommMonoid M] (f : E → M) :
    ∑ e : KeptEdge G X, f e.1 = ∑ e, if Meets G X e then f e else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (Meets G X)) (by simp) f).symm

omit [DecidableEq E] in
theorem degree_eq_sum {V' : Type*} {E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    (H : LoopMultigraph V' E') (w : V') :
    H.degree w = ∑ e, ∑ i : Fin 2, if H.endAt e i = w then 1 else 0 := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  rfl

theorem capDegreeStatement : CapDegreeStatement.{u, v} := by
  intro V E _ _ _ _ G X k j att tree
  constructor
  · intro a ha
    rw [degree_eq_sum, degree_eq_sum, Fintype.sum_sum_type]
    simp only [end_inl_iff, end_new, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
    rw [sum_kept G X fun e ↦ ∑ i : Fin 2, if G.endAt e i = a then 1 else 0]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : Meets G X e
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      unfold Meets at h
      push Not at h
      have h0 : G.endAt e 0 ≠ a := fun h' ↦ h.1 (h' ▸ ha)
      have h1 : G.endAt e 1 ≠ a := fun h' ↦ h.2 (h' ▸ ha)
      rw [Fin.sum_univ_two]
      simp [h0, h1]
  · intro t
    rw [degree_eq_sum, Fintype.sum_sum_type]
    simp only [end_inr_iff, end_new, Sum.inr.injEq]
    congr 1
    · rw [sum_kept G X fun e ↦ ∑ i : Fin 2, if G.endAt e i ∉ X ∧ att e = t then 1 else 0]
      rw [ports, Finset.filter_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Fin.sum_univ_two]
      by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;>
        simp [Meets, Crosses, h0, h1]
    · rw [Finset.card_filter, Fintype.sum_prod_type]

theorem capRealizeStatement : CapRealizeStatement.{u, v} := by
  intro V E _ _ _ _ G X k j att tree ⟨φ, hφ, hnz⟩
  let ψ : E → ZMod 5 := fun e ↦ if h : Meets G X e then φ (.inl ⟨e, h⟩) else 0
  have hψ : ∀ e : KeptEdge G X, φ (.inl e) = ψ e.1 := fun e ↦ by simp [ψ, e.2]
  have hψ0 : ∀ e, ¬ Meets G X e → ψ e = 0 := fun e h ↦ by simp [ψ, h]
  refine ⟨ψ, fun n ↦ φ (.inr n), ⟨ψ, ⟨fun e h ↦ ?_, hψ0, fun a ha ↦ ?_⟩, fun _ _ ↦ rfl⟩,
    fun n ↦ hnz _, fun t ↦ ?_⟩
  · rw [← hψ ⟨e, h⟩]
    exact hnz _
  · have h := hφ (.inl ⟨a, ha⟩)
    unfold div at h ⊢
    simp only [Fintype.sum_sum_type, end_inl_iff, end_new, reduceCtorEq, ite_false,
      Finset.sum_const_zero, add_zero, hψ] at h
    rw [sum_kept G X fun e ↦ if G.endAt e 0 = a then ψ e else 0,
      sum_kept G X fun e ↦ if G.endAt e 1 = a then ψ e else 0] at h
    refine Eq.trans ?_ h
    congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;> by_cases hm : Meets G X e <;>
      simp [hm, hψ0]
  · have h := hφ (.inr t)
    unfold div at h
    simp only [Fintype.sum_sum_type, end_inr_iff, end_new, Sum.inr.injEq, hψ] at h
    rw [sum_kept G X fun e ↦ if G.endAt e 0 ∉ X ∧ att e = t then ψ e else 0,
      sum_kept G X fun e ↦ if G.endAt e 1 ∉ X ∧ att e = t then ψ e else 0] at h
    have key : (∑ e ∈ (ports G X).filter (fun e ↦ att e = t), outVal G X ψ e) =
        (∑ e, if Meets G X e then (if G.endAt e 1 ∉ X ∧ att e = t then ψ e else 0) else 0) -
          ∑ e, if Meets G X e then (if G.endAt e 0 ∉ X ∧ att e = t then ψ e else 0) else 0 := by
      rw [ports, Finset.filter_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;>
        by_cases ht : att e = t <;> simp [Meets, Crosses, outVal, h0, h1, ht]
    rw [key]
    refine sub_eq_zero.mp (Eq.trans ?_ (neg_eq_zero.mpr h))
    ring

end Cap
end FiveFlowOddness
end GraphPuzzles
