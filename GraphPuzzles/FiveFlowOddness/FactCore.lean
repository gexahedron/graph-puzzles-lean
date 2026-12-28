module

public import GraphPuzzles.FiveFlowOddness.FactCap

@[expose] public section

/-!
# Components of the factor of a replaced graph

A component without new vertices is the copy of a component of `F` contained in the shore.
-/

namespace GraphPuzzles.FiveFlowOddness.Fact

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V} {k j : ℕ} {att : E → Fin k}
  {tree : Fin j → Fin 2 → Fin k} {J : Finset (Fin j)}

/-- The copy of `K ∩ X` in a replaced graph. -/
def copy (X : Finset V) (k : ℕ) (K : Finset V) : Finset ({w : V // w ∈ X} ⊕ Fin k) :=
  (K.subtype (· ∈ X)).map Function.Embedding.inl

omit [Fintype V] in
theorem inl_mem_copy {K : Finset V} {a : {w : V // w ∈ X}} :
    (Sum.inl a : {w : V // w ∈ X} ⊕ Fin k) ∈ copy X k K ↔ a.1 ∈ K := by
  simp [copy]

omit [Fintype V] in
theorem inr_notMem_copy {K : Finset V} {t : Fin k} :
    (Sum.inr t : {w : V // w ∈ X} ⊕ Fin k) ∉ copy X k K := by
  simp [copy]

/-- A walk of `F` from `a` stays in the shore when no new vertex is joined to `a`. -/
theorem fconn_lift (a : {w : V // w ∈ X})
    (hno : ∀ t : Fin k,
      ¬ FConn (capGraph G X att tree) (capFactor G X F J) (.inl a) (.inr t))
    {b : V} (h : FConn G F a.1 b) :
    ∃ hb : b ∈ X, FConn (capGraph G X att tree) (capFactor G X F J) (.inl a) (.inl ⟨b, hb⟩) := by
  induction h with
  | refl => exact ⟨a.2, .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, ih⟩ := ih
    by_cases hc : c ∈ X
    · exact ⟨hc, ih.tail ((fadj_inl_inl b c hb hc).2 hbc)⟩
    · exfalso
      obtain ⟨e, he, h⟩ := hbc
      refine hno (att e) (ih.tail ((fadj_inl_inr b hb (att e)).2 ⟨e, ?_, he, ?_, rfl⟩))
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        unfold Crosses
        rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> tauto
      · unfold innerEnd
        rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [h0, ite_eq_left hb]
        · rw [h0, h1, ite_eq_right hc]

/-- A walk of the replaced factor without new vertices is a walk of `F`. -/
theorem fconn_drop (a : {w : V // w ∈ X})
    (hno : ∀ t : Fin k,
      ¬ FConn (capGraph G X att tree) (capFactor G X F J) (.inl a) (.inr t))
    {z : {w : V // w ∈ X} ⊕ Fin k}
    (h : FConn (capGraph G X att tree) (capFactor G X F J) (.inl a) z) :
    ∃ b, z = .inl b ∧ FConn G F a.1 b.1 := by
  induction h with
  | refl => exact ⟨a, rfl, .refl⟩
  | @tail y z hy hyz ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    rcases z with c | t
    · exact ⟨c, rfl, hb.tail ((fadj_inl_inl b.1 c.1 b.2 c.2).1 hyz)⟩
    · exact absurd (hy.tail hyz) (hno t)

/-- A component without new vertices is the copy of a component of `F` inside the shore. -/
theorem comp_eq_copy (a : {w : V // w ∈ X})
    (hno : ∀ t : Fin k,
      ¬ FConn (capGraph G X att tree) (capFactor G X F J) (.inl a) (.inr t)) :
    comp G F a.1 ⊆ X ∧
      comp (capGraph G X att tree) (capFactor G X F J) (.inl a) = copy X k (comp G F a.1) := by
  refine ⟨fun b hb ↦ (fconn_lift a hno (mem_comp.1 hb)).1, ?_⟩
  ext z
  rw [mem_comp]
  constructor
  · intro h
    obtain ⟨b, rfl, hb⟩ := fconn_drop a hno h
    exact inl_mem_copy.2 (mem_comp.2 hb)
  · intro h
    rcases z with b | t
    · exact (fconn_lift a hno (mem_comp.1 (inl_mem_copy.1 h))).2
    · exact absurd h inr_notMem_copy

omit [DecidableEq E] in
theorem cubicCount_copy (hG : ∀ w, G.degree w = 3) {K : Finset V} (hK : K ⊆ X) :
    cubicCount (capGraph G X att tree) (copy X k K) = K.card := by
  unfold cubicCount
  rw [Finset.filter_true_of_mem]
  · unfold copy
    rw [Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem hK]
  · rintro (a | t) h
    · rw [degree_inl, hG]
    · exact absurd h inr_notMem_copy

theorem factorCore (hG : ∀ w, G.degree w = 3) :
    (oddComps₃ (capGraph G X att tree) (capFactor G X F J)).card ≤
      fullOdd G F X +
        (((Finset.univ : Finset (Fin k)).image fun t ↦
          comp (capGraph G X att tree) (capFactor G X F J) (.inr t)).filter fun K ↦
            Odd (cubicCount (capGraph G X att tree) K)).card := by
  refine (Finset.card_le_card (t := ((oddComponents G F).filter fun K ↦ K ⊆ X).image (copy X k) ∪
    (((Finset.univ : Finset (Fin k)).image fun t ↦
      comp (capGraph G X att tree) (capFactor G X F J) (.inr t)).filter fun K ↦
        Odd (cubicCount (capGraph G X att tree) K))) ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  intro K hK
  obtain ⟨hK, hodd⟩ := Finset.mem_filter.1 hK
  rw [Finset.mem_union]
  by_cases hnew : ∃ t : Fin k, .inr t ∈ K
  · obtain ⟨t, ht⟩ := hnew
    right
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨t, Finset.mem_univ _,
      (comp_eq_iff hK _).2 ht⟩, hodd⟩
  · left
    obtain ⟨a | t, rfl⟩ := mem_comps.1 hK
    · obtain ⟨hsub, heq⟩ := comp_eq_copy (G := G) (F := F) (att := att) (tree := tree) (J := J) a
        fun t ht ↦ hnew ⟨t, mem_comp.2 ht⟩
      rw [heq, cubicCount_copy hG hsub] at hodd
      exact Finset.mem_image.2 ⟨_, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨comp_mem_comps _, hodd⟩, hsub⟩, heq.symm⟩
    · exact absurd ⟨t, self_mem_comp _⟩ hnew

end GraphPuzzles.FiveFlowOddness.Fact
