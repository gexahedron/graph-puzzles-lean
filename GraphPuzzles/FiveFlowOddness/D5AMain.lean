module

public import GraphPuzzles.FiveFlowOddness.D5ACap

@[expose] public section

/-!
# Five cut edges: closing a pair

`pair5Statement`: which pairs of cut edges are opposite in some flow on the shore, and the
uniqueness of an unrealised pair among four cut edges of the even subgraph.
-/

namespace GraphPuzzles.FiveFlowOddness.D5A

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V}

omit [DecidableEq V] [DecidableEq E] in
theorem InConn.symm {a b : V} (h : InConn G F X a b) : InConn G F X b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨e, he, hin, h⟩ := hbc
    exact Relation.ReflTransGen.head ⟨e, he, hin, h.symm⟩ ih

omit [DecidableEq E] in
theorem fullOdd_le_four (hc : CutCtx G F X 5) : fullOdd G F X ≤ 4 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans hc.odd

/-- An unrealised pair: the new vertices lie in two different odd components, and the shore
contains four odd components. -/
theorem odd_of_not_realizes (hc : CutCtx G F X 5) {p q : E} (hp : p ∈ ports G X)
    (hq : q ∈ ports G X) (hpq : p ≠ q) (hF : p ∈ F ↔ q ∈ F) (hno : ¬ RealizesPair G X p q) :
    4 ≤ fullOdd G F X ∧
    (∀ t : Fin 2, Odd (cubicCount (pairCap G X {p, q})
      (comp (pairCap G X {p, q}) (pairFactor G X F) (.inr t)))) ∧
    comp (pairCap G X {p, q}) (pairFactor G X F) (.inr 0) ≠
      comp (pairCap G X {p, q}) (pairFactor G X F) (.inr 1) := by
  have h6 := six_le_of_not_realizes hc hp hq hpq hF hno
  have hr := fullOdd_le_four hc
  have hcore : 6 ≤ fullOdd G F X + (((Finset.univ : Finset (Fin 2)).image fun t ↦
      comp (pairCap G X {p, q}) (pairFactor G X F) (.inr t)).filter fun K ↦
        Odd (cubicCount (pairCap G X {p, q}) K)).card := h6.trans
    (Fact.factorCoreStatement V E G X F 2 0 (att2 {p, q}) noTree ∅ hc.min.adm.cubic)
  have h2 : (((Finset.univ : Finset (Fin 2)).image fun t ↦
      comp (pairCap G X {p, q}) (pairFactor G X F) (.inr t)).filter fun K ↦
        Odd (cubicCount (pairCap G X {p, q}) K)).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have key := card_le_one_of (fun t ↦ comp (pairCap G X {p, q}) (pairFactor G X F) (.inr t))
    (fun K ↦ Odd (cubicCount (pairCap G X {p, q}) K))
  have hn := mt key (by clear key; omega)
  refine ⟨by omega, fun t ↦ ?_, fun h ↦ hn (.inr (.inr h))⟩
  by_contra hodd
  fin_cases t
  · exact hn (.inl hodd)
  · exact hn (.inr (.inl hodd))

/-- The first part of the statement. -/
theorem realizes_first (hc : CutCtx G F X 5) {p q : E} (hp : p ∈ ports G X)
    (hq : q ∈ ports G X) (hpq : p ≠ q)
    (h : (fports G F X).card = 0 ∨ ((fports G F X).card = 2 ∧ p ∉ F ∧ q ∉ F) ∨
      ((fports G F X).card = 4 ∧ p ∈ F ∧ q ∈ F ∧ fullOdd G F X ≤ 3)) :
    RealizesPair G X p q := by
  have hcase : (p ∉ F ∧ q ∉ F) ∨ (p ∈ F ∧ q ∈ F ∧ fullOdd G F X ≤ 3) := by
    rcases h with h | h | h
    · rw [Finset.card_eq_zero] at h
      have h0 : ∀ e ∈ ports G X, e ∉ F := fun e he heF ↦ by
        have : e ∈ fports G F X := Finset.mem_filter.2 ⟨he, heF⟩
        simp [h] at this
      exact .inl ⟨h0 p hp, h0 q hq⟩
    · exact .inl h.2
    · exact .inr h.2
  by_contra hno
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨-, hodd, -⟩ := odd_of_not_realizes hc hp hq hpq (by tauto) hno
    have h0 := hodd 0
    rw [comp_isolated] at h0
    · unfold cubicCount at h0
      rw [Finset.filter_singleton, degree_zero hp hq hpq] at h0
      simp at h0
    · intro e he hS
      have heF := (Finset.mem_filter.1 he).2
      rw [att2_eq_zero, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact h1 heF
      · exact h2 heF
  · have := (odd_of_not_realizes hc hp hq hpq (by tauto) hno).1
    omega

/-- An unrealised pair of cut edges of `F` is a full class of `InConn`. -/
theorem class_of_not_realizes (hc : CutCtx G F X 5) {p q : E} (hp : p ∈ fports G F X)
    (hq : q ∈ fports G F X) (hpq : p ≠ q) (hno : ¬ RealizesPair G X p q) :
    ∀ e₀ ∈ ({p, q} : Finset E), ∀ e ∈ fports G F X,
      e ∈ ({p, q} : Finset E) ↔ InConn G F X (innerEnd G X e₀) (innerEnd G X e) := by
  obtain ⟨hpP, hpF⟩ := Finset.mem_filter.1 hp
  obtain ⟨hqP, hqF⟩ := Finset.mem_filter.1 hq
  have hne := (odd_of_not_realizes hc hpP hqP hpq (by tauto) hno).2.2
  -- no cut edge outside the pair is joined to the pair
  have hout : ∀ e₀ ∈ ({p, q} : Finset E), ∀ e ∈ fports G F X,
      InConn G F X (innerEnd G X e₀) (innerEnd G X e) → e ∈ ({p, q} : Finset E) := by
    intro e₀ h₀ e he hcon
    by_contra heS
    obtain ⟨heP, heF⟩ := Finset.mem_filter.1 he
    have h₀' : e₀ ∈ fports G F X := by
      rcases Finset.mem_insert.1 h₀ with rfl | h
      · exact hp
      · exact Finset.mem_singleton.1 h ▸ hq
    obtain ⟨h₀P, h₀F⟩ := Finset.mem_filter.1 h₀'
    refine hne (Fact.comp_eq_of_mem (Fact.mem_comp.2 ?_)).symm
    refine Relation.ReflTransGen.head (Fact.FAdj.symm ((Fact.fadj_inl_inr _
      (Fact.innerEnd_mem h₀P) 0).2 ⟨e₀, h₀P, h₀F, rfl, att2_eq_zero.2 h₀⟩)) ?_
    exact (Fact.fconn_of_inConn _ _ (Fact.innerEnd_mem h₀P) (Fact.innerEnd_mem heP) hcon).tail
      ((Fact.fadj_inl_inr _ (Fact.innerEnd_mem heP) 1).2 ⟨e, heP, heF, rfl, att2_eq_one.2 heS⟩)
  have hjoin : InConn G F X (innerEnd G X p) (innerEnd G X q) := by
    obtain ⟨a, haP, haF, hap, hcon⟩ :=
      Fact.partnerStatement Forest.factorPortsEvenStatement V E G F X hc.even p hpP hpF
    have := hout p (by simp) a (Finset.mem_filter.2 ⟨haP, haF⟩) hcon
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact absurd rfl hap
    · exact hcon
  intro e₀ h₀ e he
  refine ⟨fun heS ↦ ?_, hout e₀ h₀ e he⟩
  rw [Finset.mem_insert, Finset.mem_singleton] at h₀ heS
  rcases h₀ with rfl | rfl <;> rcases heS with rfl | rfl
  · exact .refl
  · exact hjoin
  · exact InConn.symm hjoin
  · exact .refl

/-- The second part of the statement. -/
theorem unrealised_unique (hc : CutCtx G F X 5) (h4 : (fports G F X).card = 4) {p q p' q' : E}
    (hp : p ∈ fports G F X) (hq : q ∈ fports G F X) (hp' : p' ∈ fports G F X)
    (hq' : q' ∈ fports G F X) (hpq : p ≠ q) (hpq' : p' ≠ q') (hno : ¬ RealizesPair G X p q)
    (hno' : ¬ RealizesPair G X p' q') : ({p, q} : Finset E) = {p', q'} := by
  obtain ⟨hpP, hpF⟩ := Finset.mem_filter.1 hp
  obtain ⟨hqP, hqF⟩ := Finset.mem_filter.1 hq
  obtain ⟨hpP', hpF'⟩ := Finset.mem_filter.1 hp'
  obtain ⟨hqP', hqF'⟩ := Finset.mem_filter.1 hq'
  have hcl := class_of_not_realizes hc hp hq hpq hno
  have hcl' := class_of_not_realizes hc hp' hq' hpq' hno'
  have hjoin' := (hcl' p' (by simp) q' hq').1 (by simp)
  by_cases hS : p' ∈ ({p, q} : Finset E)
  · have hqS := (hcl p' hS q' hq').2 hjoin'
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · exact Finset.insert_subset hS (Finset.singleton_subset_iff.2 hqS)
    · rw [Finset.card_pair hpq, Finset.card_pair hpq']
  · exfalso
    have hqS : q' ∉ ({p, q} : Finset E) := fun h ↦
      hS ((hcl q' h p' hp').2 (InConn.symm hjoin'))
    -- the four cut edges of `F`
    have hcompl : ∀ e ∈ fports G F X,
        e ∉ ({p, q} : Finset E) ↔ e ∈ ({p', q'} : Finset E) := by
      have hsub : ({p', q'} : Finset E) ⊆
          (fports G F X).filter fun e ↦ e ∉ ({p, q} : Finset E) :=
        Finset.insert_subset (Finset.mem_filter.2 ⟨hp', hS⟩)
          (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hq', hqS⟩))
      have hcard := card_filter_not_pair hp hq hpq
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hpq']
        omega)
      intro e he
      rw [heq, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨he, h⟩, fun h ↦ h.2⟩
    have hodd := (odd_of_not_realizes hc hpP hqP hpq (by tauto) hno).2.1 1
    have hodd' := (odd_of_not_realizes hc hpP' hqP' hpq' (by tauto) hno').2.1 0
    rw [cubicCount_new hc.min.adm.cubic hp' fun e he ↦ by
      rw [att2_eq_one, hcompl e he]
      exact hcl' p' (by simp) e he, degree_one (card_ports hc) hpP hqP hpq] at hodd
    rw [cubicCount_new hc.min.adm.cubic hp' fun e he ↦ by
      rw [att2_eq_zero]
      exact hcl' p' (by simp) e he, degree_zero hpP' hqP' hpq'] at hodd'
    rw [Nat.odd_iff] at hodd hodd'
    simp at hodd hodd'
    omega

theorem pair5Statement : Pair5Statement.{u, v} := by
  intro V E _ _ _ _ G F X hc
  exact ⟨fun p q hp hq hpq h ↦ realizes_first hc hp hq hpq h,
    fun h4 p q p' q' hp hq hp' hq' hpq hpq' hno hno' ↦
      unrealised_unique hc h4 hp hq hp' hq' hpq hpq' hno hno'⟩

end GraphPuzzles.FiveFlowOddness.D5A
