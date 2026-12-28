module

public import GraphPuzzles.FiveFlowOddness.FactPartner

@[expose] public section

/-!
# The factor of a replaced graph: adjacency, walks, degrees, parity
-/

namespace GraphPuzzles.FiveFlowOddness.Fact

open LoopMultigraph SixFlow
open scoped BigOperators

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V} {k j : ℕ} {att : E → Fin k}
  {tree : Fin j → Fin 2 → Fin k} {J : Finset (Fin j)}

section Ends

omit [DecidableEq E]

theorem endAt_inl_eq_inl (e : KeptEdge G X) (i : Fin 2) (a : {w : V // w ∈ X}) :
    (capGraph G X att tree).endAt (.inl e) i = .inl a ↔ G.endAt e.1 i = a.1 := by
  obtain ⟨a, ha⟩ := a
  simp only [capGraph]
  split_ifs with h
  · simp
  · simp only [false_iff]
    rintro rfl
    exact h ha

theorem endAt_inl_eq_inr (e : KeptEdge G X) (i : Fin 2) (t : Fin k) :
    (capGraph G X att tree).endAt (.inl e) i = .inr t ↔ G.endAt e.1 i ∉ X ∧ att e.1 = t := by
  simp only [capGraph]
  split_ifs with h <;> simp [h]

theorem endAt_inr_eq_inl (n : Fin j) (i : Fin 2) (a : {w : V // w ∈ X}) :
    ¬ (capGraph G X att tree).endAt (.inr n) i = .inl a := by
  simp [capGraph]

theorem endAt_inr_eq_inr (n : Fin j) (i : Fin 2) (t : Fin k) :
    (capGraph G X att tree).endAt (.inr n) i = .inr t ↔ tree n i = t := by
  simp [capGraph]

end Ends

theorem inl_mem_capFactor (e : KeptEdge G X) :
    (Sum.inl e : KeptEdge G X ⊕ Fin j) ∈ capFactor G X F J ↔ e.1 ∈ F := by
  simp [capFactor]

theorem inr_mem_capFactor (n : Fin j) :
    (Sum.inr n : KeptEdge G X ⊕ Fin j) ∈ capFactor G X F J ↔ n ∈ J := by
  simp [capFactor]

theorem fadj_inl_inl (a b : V) (ha : a ∈ X) (hb : b ∈ X) :
    FAdj (capGraph G X att tree) (capFactor G X F J) (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) ↔
      FAdj G F a b := by
  constructor
  · rintro ⟨e | n, he, h⟩
    · simp only [endAt_inl_eq_inl] at h
      exact ⟨e.1, (inl_mem_capFactor e).1 he, h⟩
    · simp only [endAt_inr_eq_inl, false_and, or_self] at h
  · rintro ⟨e, he, h⟩
    have hm : Meets G X e := by
      unfold Meets
      rcases h with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact .inl (by assumption)
    refine ⟨.inl ⟨e, hm⟩, (inl_mem_capFactor _).2 he, ?_⟩
    simpa only [endAt_inl_eq_inl] using h

theorem fadj_inl_inr (a : V) (ha : a ∈ X) (t : Fin k) :
    FAdj (capGraph G X att tree) (capFactor G X F J) (.inl ⟨a, ha⟩) (.inr t) ↔
      ∃ e ∈ ports G X, e ∈ F ∧ innerEnd G X e = a ∧ att e = t := by
  constructor
  · rintro ⟨e | n, he, h⟩
    · simp only [endAt_inl_eq_inl, endAt_inl_eq_inr] at h
      refine ⟨e.1, ?_, (inl_mem_capFactor e).1 he, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases h with ⟨h0, h1, -⟩ | ⟨⟨h0, -⟩, h1⟩
        · exact .inl ⟨h0 ▸ ha, h1⟩
        · exact .inr ⟨h0, h1 ▸ ha⟩
      · unfold innerEnd
        rcases h with ⟨h0, h1, h2⟩ | ⟨⟨h0, h2⟩, h1⟩
        · exact ⟨by rw [ite_eq_left (h0 ▸ ha), h0], h2⟩
        · exact ⟨by rw [ite_eq_right h0, h1], h2⟩
    · simp only [endAt_inr_eq_inl, false_and, and_false, or_self] at h
  · rintro ⟨e, he, heF, hea, het⟩
    have hc := (Finset.mem_filter.1 he).2
    have hm : Meets G X e := by unfold Meets; unfold Crosses at hc; tauto
    refine ⟨.inl ⟨e, hm⟩, (inl_mem_capFactor _).2 heF, ?_⟩
    simp only [endAt_inl_eq_inl, endAt_inl_eq_inr]
    unfold innerEnd at hea
    rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [ite_eq_left h0] at hea
      exact .inl ⟨hea, h1, het⟩
    · rw [ite_eq_right h0] at hea
      exact .inr ⟨⟨h0, het⟩, hea⟩

theorem fadj_inr_inr (t t' : Fin k) :
    FAdj (capGraph G X att tree) (capFactor G X F J) (.inr t) (.inr t') ↔
      ∃ n ∈ J, (tree n 0 = t ∧ tree n 1 = t') ∨ (tree n 0 = t' ∧ tree n 1 = t) := by
  constructor
  · rintro ⟨e | n, he, h⟩
    · simp only [endAt_inl_eq_inr] at h
      have hm := e.2
      unfold Meets at hm
      tauto
    · simp only [endAt_inr_eq_inr] at h
      exact ⟨n, (inr_mem_capFactor n).1 he, h⟩
  · rintro ⟨n, hn, h⟩
    refine ⟨.inr n, (inr_mem_capFactor _).2 hn, ?_⟩
    simpa only [endAt_inr_eq_inr] using h

theorem fconn_of_inConn (a b : V) (ha : a ∈ X) (hb : b ∈ X) (h : InConn G F X a b) :
    FConn (capGraph G X att tree) (capFactor G X F J) (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨e, he, hin, h⟩ := hbc
    have hbX : b ∈ X := by
      rcases h with ⟨h0, -⟩ | ⟨-, h0⟩
      · exact h0 ▸ hin.1
      · exact h0 ▸ hin.2
    exact (ih hbX).tail ((fadj_inl_inl b c hbX hb).2 ⟨e, he, h⟩)

/-! ### Sums over the kept edges -/

omit [DecidableEq E] in
theorem sum_kept {M : Type*} [AddCommMonoid M] (f : E → M) (h : ∀ e, ¬ Meets G X e → f e = 0) :
    ∑ e : KeptEdge G X, f e.1 = ∑ e, f e := by
  rw [← Finset.sum_subtype (Finset.univ.filter (Meets G X)) (fun e ↦ by simp) f]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ h e fun hm ↦ he ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩

omit [DecidableEq E] in
/-- The degree of an old vertex does not change. -/
theorem degree_inl (a : {w : V // w ∈ X}) :
    (capGraph G X att tree).degree (.inl a) = G.degree a.1 := by
  rw [degree_eq_sum, degree_eq_sum, Fintype.sum_sum_type]
  simp only [endAt_inl_eq_inl, endAt_inr_eq_inl, ite_false, add_zero, Finset.sum_const_zero]
  refine sum_kept (G := G) (X := X) (fun e ↦ (if G.endAt e 0 = a.1 then 1 else 0) +
      (if G.endAt e 1 = a.1 then 1 else 0)) fun e he ↦ ?_
  have h0 : G.endAt e 0 ≠ a.1 := fun h ↦ he (.inl (h ▸ a.2))
  have h1 : G.endAt e 1 ≠ a.1 := fun h ↦ he (.inr (h ▸ a.2))
  simp [h0, h1]

theorem sum_kept_factor {M : Type*} [AddCommMonoid M] (f : E → M)
    (h : ∀ e, ¬ Meets G X e → f e = 0) :
    ∑ e ∈ Finset.univ.filter (fun e : KeptEdge G X ↦ e.1 ∈ F), f e.1 = ∑ e ∈ F, f e := by
  rw [Finset.sum_filter, sum_kept (G := G) (X := X) (fun e ↦ if e ∈ F then f e else 0)
    fun e he ↦ by simp [h e he]]
  simp

theorem even_capFactor (hF : G.IsEvenEdgeSet F)
    (h : ∀ t : Fin k, Even (((ports G X).filter fun e ↦ e ∈ F ∧ att e = t).card +
      ((J ×ˢ (Finset.univ : Finset (Fin 2))).filter fun p ↦ tree p.1 p.2 = t).card)) :
    (capGraph G X att tree).IsEvenEdgeSet (capFactor G X F J) := by
  rintro (a | t)
  · unfold capFactor
    rw [Finset.sum_disjSum]
    simp only [edgeIncidence, endAt_inl_eq_inl, endAt_inr_eq_inl, ite_false, add_zero,
      Finset.sum_const_zero]
    rw [sum_kept_factor (G := G) (X := X) (fun e ↦ ((if G.endAt e 0 = a.1 then 1 else 0) +
      (if G.endAt e 1 = a.1 then 1 else 0) : F₂))]
    · exact hF a.1
    · intro e he
      have h0 : G.endAt e 0 ≠ a.1 := fun h ↦ he (.inl (h ▸ a.2))
      have h1 : G.endAt e 1 ≠ a.1 := fun h ↦ he (.inr (h ▸ a.2))
      simp [h0, h1]
  · unfold capFactor
    rw [Finset.sum_disjSum]
    simp only [edgeIncidence, endAt_inl_eq_inr, endAt_inr_eq_inr]
    have h1 : ∀ e : KeptEdge G X,
        ((if G.endAt e.1 0 ∉ X ∧ att e.1 = t then 1 else 0) +
          (if G.endAt e.1 1 ∉ X ∧ att e.1 = t then 1 else 0) : F₂) =
        if Crosses G X e.1 ∧ att e.1 = t then 1 else 0 := by
      intro e
      have hm := e.2
      unfold Meets at hm
      unfold Crosses
      by_cases h0 : G.endAt e.1 0 ∈ X <;> by_cases h1 : G.endAt e.1 1 ∈ X <;>
        by_cases h2 : att e.1 = t <;> simp_all
    simp only [h1]
    rw [sum_kept_factor (G := G) (X := X)
      (fun e ↦ (if Crosses G X e ∧ att e = t then 1 else 0 : F₂))]
    · have h2 := h t
      rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add, Finset.card_filter, Finset.card_filter,
        Finset.sum_product, ports, Finset.sum_filter] at h2
      push_cast at h2
      simp only [Fin.sum_univ_two] at h2
      refine Eq.trans ?_ h2
      congr 1
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · intro e he
      have : ¬ Crosses G X e := by unfold Meets at he; unfold Crosses; tauto
      simp [this]

end GraphPuzzles.FiveFlowOddness.Fact
