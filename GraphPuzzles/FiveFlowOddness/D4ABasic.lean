module

public import GraphPuzzles.FiveFlowOddness.CapMain
public import GraphPuzzles.FiveFlowOddness.FactMain
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.SuppressMain

@[expose] public section

/-!
# A replaced graph of a minimum counterexample has a 5-flow

General lemmas for any number of new vertices: `newOdd` counts the odd components through the new
vertices, and `exists_flow` applies the induction hypothesis to a replaced graph.
-/

namespace GraphPuzzles.FiveFlowOddness.D4A

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V} {k j : ℕ} {att : E → Fin k}
  {tree : Fin j → Fin 2 → Fin k} {J : Finset (Fin j)}

/-- The number of odd components of the factor through the new vertices. -/
noncomputable def newOdd (G : LoopMultigraph V E) (F : Finset E) (X : Finset V) {k j : ℕ}
    (att : E → Fin k) (tree : Fin j → Fin 2 → Fin k) (J : Finset (Fin j)) : ℕ :=
  (((Finset.univ : Finset (Fin k)).image fun t ↦
    comp (capGraph G X att tree) (capFactor G X F J) (.inr t)).filter fun K ↦
      Odd (cubicCount (capGraph G X att tree) K)).card

/-- A replaced graph with degrees two and three, a small even factor and fewer vertices than the
minimum counterexample has a 5-flow. -/
theorem exists_flow (hG : MinCounter G) (hb : (capGraph G X att tree).IsBridgeless)
    (hdeg : ∀ t, (capGraph G X att tree).degree (.inr t) = 2 ∨
      (capGraph G X att tree).degree (.inr t) = 3)
    (htree : ∀ n, (capGraph G X att tree).degree (.inr (tree n 0)) = 3)
    (hev : (capGraph G X att tree).IsEvenEdgeSet (capFactor G X F J))
    (hodd : fullOdd G F X + newOdd G F X att tree J ≤ 5)
    (hsize : X.card + k < Fintype.card V) : HasFiveFlow (capGraph G X att tree) := by
  have hold := (Cap.capDegreeStatement V E G X k j att tree).1
  have hdeg' : ∀ w, (capGraph G X att tree).degree w = 2 ∨
      (capGraph G X att tree).degree w = 3 := by
    rintro (⟨a, ha⟩ | t)
    · exact .inr ((hold a ha).trans (hG.adm.cubic a))
    · exact hdeg t
  refine Suppress.suppressStatement _ hG.smaller _ _ _ ?_ ⟨hb, hdeg', ?_, _, hev, ?_⟩
  · refine lt_of_le_of_lt (Finset.card_le_univ _) ?_
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    exact hsize
  · rintro (e | n)
    · rcases e.2 with h | h
      · left
        rw [Cap.end_of_mem _ _ _ _ _ _ h, hold _ h]
        exact hG.adm.cubic _
      · right
        rw [Cap.end_of_mem _ _ _ _ _ _ h, hold _ h]
        exact hG.adm.cubic _
    · exact .inl (htree n)
  · have h1 : (oddComps₃ (capGraph G X att tree) (capFactor G X F J)).card ≤
        fullOdd G F X + newOdd G F X att tree J :=
      Fact.factorCoreStatement V E G X F k j att tree J hG.adm.cubic
    have h2 := Fact.parityStatement _ _ (capGraph G X att tree) (capFactor G X F J) hdeg'
    rw [Nat.even_iff] at h2
    omega

theorem newOdd_le : newOdd G F X att tree J ≤ k := by
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

/-- With two new vertices there is at most one odd component through them when they are joined
or one of their components is not odd. -/
theorem newOdd_le_one {att : E → Fin 2} {tree : Fin j → Fin 2 → Fin 2}
    (h : Odd (cubicCount (capGraph G X att tree)
        (comp (capGraph G X att tree) (capFactor G X F J) (.inr 0))) →
      Odd (cubicCount (capGraph G X att tree)
        (comp (capGraph G X att tree) (capFactor G X F J) (.inr 1))) →
      FConn (capGraph G X att tree) (capFactor G X F J) (.inr 0) (.inr 1)) :
    newOdd G F X att tree J ≤ 1 := by
  refine Finset.card_le_one.2 fun K hK L hL ↦ ?_
  obtain ⟨hK, hK'⟩ := Finset.mem_filter.1 hK
  obtain ⟨hL, hL'⟩ := Finset.mem_filter.1 hL
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hK
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hL
  have key := fun h0 h1 ↦ Fact.comp_eq_of_mem (Fact.mem_comp.2 (h h0 h1))
  fin_cases s <;> fin_cases t
  · rfl
  · exact (key hK' hL').symm
  · exact key hL' hK'
  · rfl

/-- A new vertex of degree two without edges of the factor is a component without vertices of
degree three. -/
theorem not_odd_isolated {t : Fin k} (hdeg : (capGraph G X att tree).degree (.inr t) = 2)
    (hp : ∀ e ∈ ports G X, e ∈ F → att e ≠ t) :
    ¬ Odd (cubicCount (capGraph G X att tree)
      (comp (capGraph G X att tree) (capFactor G X F ∅) (.inr t))) := by
  have hc : ∀ z, FConn (capGraph G X att tree) (capFactor G X F ∅) (.inr t) z → z = .inr t := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail y z _ hyz ih =>
      subst ih
      exfalso
      rcases z with ⟨a, ha⟩ | s
      · obtain ⟨e, he, heF, -, het⟩ := (Fact.fadj_inl_inr a ha t).1 (Fact.FAdj.symm hyz)
        exact hp e he heF het
      · obtain ⟨n, hn, -⟩ := (Fact.fadj_inr_inr t s).1 hyz
        exact absurd hn (Finset.notMem_empty n)
  have h0 : cubicCount (capGraph G X att tree)
      (comp (capGraph G X att tree) (capFactor G X F ∅) (.inr t)) = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z hz ↦ ?_)
    rw [hc z (Fact.mem_comp.1 hz), hdeg]
    decide
  rw [h0]
  decide

/-- Two new vertices are joined when they carry cut edges of `F` joined inside the shore. -/
theorem fconn_new {e e' : E} (he : e ∈ ports G X) (heF : e ∈ F) (he' : e' ∈ ports G X)
    (heF' : e' ∈ F) (h : InConn G F X (innerEnd G X e) (innerEnd G X e')) :
    FConn (capGraph G X att tree) (capFactor G X F J) (.inr (att e)) (.inr (att e')) := by
  have h1 : FAdj (capGraph G X att tree) (capFactor G X F J)
      (.inl ⟨_, Fact.innerEnd_mem he⟩) (.inr (att e)) :=
    (Fact.fadj_inl_inr _ _ _).2 ⟨e, he, heF, rfl, rfl⟩
  have h2 : FAdj (capGraph G X att tree) (capFactor G X F J)
      (.inl ⟨_, Fact.innerEnd_mem he'⟩) (.inr (att e')) :=
    (Fact.fadj_inl_inr _ _ _).2 ⟨e', he', heF', rfl, rfl⟩
  exact (Relation.ReflTransGen.head (Fact.FAdj.symm h1)
    (Fact.fconn_of_inConn _ _ _ _ h)).tail h2

end GraphPuzzles.FiveFlowOddness.D4A
