module

public import GraphPuzzles.FiveFlowOddness.ShoreFlowMain
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.FiveFlowOddness.FactMain
public import GraphPuzzles.FiveFlowOddness.CapMain
public import GraphPuzzles.FiveFlowOddness.SuppressMain
public import GraphPuzzles.FiveFlowOddness.ConnMain

@[expose] public section

/-!
# Five cut edges: the replaced graph of a pair

* `six_le_of_not_realizes`: an unrealised pair forces six odd components in the replaced graph;
* `cubicCount_comp`: the component of a new vertex when its cut edges form a class of `InConn`.
-/

namespace GraphPuzzles.FiveFlowOddness.D5A

open LoopMultigraph SixFlow
open scoped BigOperators

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V}

/-- The shore with one new vertex at the cut edges of `S` and one at the others. -/
abbrev pairCap (G : LoopMultigraph V E) (X : Finset V) (S : Finset E) :=
  capGraph G X (att2 S) (noTree (k := 2))

/-- The factor of the replaced graph. -/
abbrev pairFactor (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) :
    Finset (KeptEdge G X ⊕ Fin 0) := capFactor G X F ∅

omit [Fintype E] in
theorem att2_eq_zero {S : Finset E} {e : E} : att2 S e = 0 ↔ e ∈ S := by
  unfold att2; split_ifs with h <;> simp [h]

omit [Fintype E] in
theorem att2_eq_one {S : Finset E} {e : E} : att2 S e = 1 ↔ e ∉ S := by
  unfold att2; split_ifs with h <;> simp [h]

omit [Fintype E] in
theorem filter_pair {P : Finset E} {p q : E} (hp : p ∈ P) (hq : q ∈ P) :
    P.filter (fun e ↦ e ∈ ({p, q} : Finset E)) = {p, q} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h ↦ h.2
  · rintro (rfl | rfl) <;> simp [hp, hq]

omit [Fintype E] in
theorem card_filter_not_pair {P : Finset E} {p q : E} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    (P.filter fun e ↦ e ∉ ({p, q} : Finset E)).card + 2 = P.card := by
  have h := Finset.card_filter_add_card_filter_not (s := P) (fun e ↦ e ∈ ({p, q} : Finset E))
  rw [filter_pair hp hq, Finset.card_pair hpq] at h
  omega

omit [DecidableEq E] in
theorem card_ports {d : ℕ} (hc : CutCtx G F X d) : (ports G X).card = d := hc.card

section Degree

variable {p q : E}

theorem degree_new (S : Finset E) (t : Fin 2) : (pairCap G X S).degree (.inr t) =
    ((ports G X).filter fun e ↦ att2 S e = t).card := by
  rw [(Cap.capDegreeStatement V E G X 2 0 (att2 S) noTree).2 t]
  simp

theorem degree_zero (hp : p ∈ ports G X) (hq : q ∈ ports G X) (hpq : p ≠ q) :
    (pairCap G X {p, q}).degree (.inr 0) = 2 := by
  rw [degree_new]
  simp only [att2_eq_zero]
  rw [filter_pair hp hq, Finset.card_pair hpq]

theorem degree_one (h5 : (ports G X).card = 5) (hp : p ∈ ports G X) (hq : q ∈ ports G X)
    (hpq : p ≠ q) : (pairCap G X {p, q}).degree (.inr 1) = 3 := by
  rw [degree_new]
  simp only [att2_eq_one]
  have := card_filter_not_pair hp hq hpq
  omega

end Degree

/-- An unrealised pair forces six odd components in the replaced graph. -/
theorem six_le_of_not_realizes (hc : CutCtx G F X 5) {p q : E} (hp : p ∈ ports G X)
    (hq : q ∈ ports G X) (hpq : p ≠ q) (hF : p ∈ F ↔ q ∈ F) (hno : ¬ RealizesPair G X p q) :
    6 ≤ (oddComps₃ (pairCap G X {p, q}) (pairFactor G X F)).card := by
  have hcub := hc.min.adm.cubic
  have h5 := card_ports hc
  have hd0 := degree_zero hp hq hpq
  have hd1 := degree_one h5 hp hq hpq
  have hdin : ∀ a, (pairCap G X {p, q}).degree (.inl a) = 3 := fun a ↦
    ((Cap.capDegreeStatement V E G X 2 0 (att2 {p, q}) noTree).1 a.1 a.2).trans (hcub _)
  have hdeg : ∀ w, (pairCap G X {p, q}).degree w = 2 ∨ (pairCap G X {p, q}).degree w = 3 := by
    rintro (a | t)
    · exact .inr (hdin a)
    · fin_cases t
      · exact .inl hd0
      · exact .inr hd1
  have hpar := Fact.parityStatement _ _ (pairCap G X {p, q}) (pairFactor G X F) hdeg
  by_contra hlt
  have h4 : (oddComps₃ (pairCap G X {p, q}) (pairFactor G X F)).card ≤ 4 := by
    rw [Nat.even_iff] at hpar
    omega
  apply hno
  have hgood : GoodShore G X := Shore.goodShoreStatement V E G hcub hc.min.adm.bridgeless
    (Conn.connectedStatement V E G hc.min) 5 X (by omega) le_rfl hc.below hc.cyclic hc.card
  have heven : (pairCap G X {p, q}).IsEvenEdgeSet (pairFactor G X F) := by
    refine Fact.capFactorEvenStatement V E G X F 2 0 (att2 {p, q}) noTree ∅ hc.even fun t ↦ ?_
    have htot := Forest.factorPortsEvenStatement V E G F X hc.even
    have h0 : Even ((ports G X).filter fun e ↦ e ∈ F ∧ e ∈ ({p, q} : Finset E)).card := by
      by_cases hpF : p ∈ F
      · rw [show ((ports G X).filter fun e ↦ e ∈ F ∧ e ∈ ({p, q} : Finset E)) = {p, q} from ?_,
          Finset.card_pair hpq]
        · exact even_two
        · refine Eq.trans ?_ (filter_pair hp hq)
          refine Finset.filter_congr fun e _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
          rcases Finset.mem_insert.1 h with rfl | h
          · exact hpF
          · exact Finset.mem_singleton.1 h ▸ hF.1 hpF
      · rw [Finset.filter_eq_empty_iff.2]
        · simp
        · rintro e - ⟨he, h⟩
          rcases Finset.mem_insert.1 h with rfl | h
          · exact hpF he
          · exact hpF (hF.2 (Finset.mem_singleton.1 h ▸ he))
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (ports G X).filter fun e ↦ e ∈ F) (fun e ↦ e ∈ ({p, q} : Finset E))
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, add_zero]
    fin_cases t
    · simpa only [Fin.zero_eta, att2_eq_zero] using h0
    · simp only [Fin.mk_one, att2_eq_one]
      rw [Nat.even_iff] at *
      omega
  have hadm : Admissible₂ (pairCap G X {p, q}) := by
    refine ⟨?_, hdeg, ?_, _, heven, h4⟩
    · refine (Cap.capBridgelessTwoStatement V E G X hgood {p, q} ?_ ?_).1
      · rw [filter_pair hp hq, Finset.card_pair hpq]
      · have := card_filter_not_pair hp hq hpq
        omega
    · rintro (⟨e, h | h⟩ | n)
      · left
        rw [(Fact.endAt_inl_eq_inl (att := att2 {p, q}) (tree := noTree)
          (⟨e, .inl h⟩ : KeptEdge G X) 0 ⟨_, h⟩).2 rfl]
        exact hdin _
      · right
        rw [(Fact.endAt_inl_eq_inl (att := att2 {p, q}) (tree := noTree)
          (⟨e, .inr h⟩ : KeptEdge G X) 1 ⟨_, h⟩).2 rfl]
        exact hdin _
      · exact n.elim0
  have hsmall : cubicCount (pairCap G X {p, q}) Finset.univ < Fintype.card V := by
    have h2 : 2 ≤ Xᶜ.card := Forest.cycleCardStatement V E G
      (Forest.looplessStatement V E G hc.min.adm.bridgeless hcub) Xᶜ hc.cyclic.2
    have hXc := Finset.card_add_card_compl X
    have h1 : cubicCount (pairCap G X {p, q}) Finset.univ ≤
        ((Finset.univ : Finset ({w : V // w ∈ X} ⊕ Fin 2)).erase (.inr 0)).card := by
      refine Finset.card_le_card fun w hw ↦ Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      have := (Finset.mem_filter.1 hw).2
      omega
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_fin] at h1
    omega
  obtain ⟨x, g, hx, -, hsum⟩ := Cap.capRealizeStatement V E G X 2 0 (att2 {p, q}) noTree
    (Suppress.suppressStatement _ hc.min.smaller _ _ _ hsmall hadm)
  refine ⟨x, hx, ?_⟩
  have h := hsum 0
  simp only [att2_eq_zero] at h
  rw [filter_pair hp hq, Finset.sum_pair hpq] at h
  simpa using h

/-! ### The components of the new vertices -/

open Classical in
/-- The vertices of the shore joined to the inner end of `e`. -/
noncomputable def cls (G : LoopMultigraph V E) (F : Finset E) (X : Finset V) (e : E) : Finset V :=
  X.filter fun w ↦ InConn G F X (innerEnd G X e) w

omit [DecidableEq E] in
theorem mem_cls {e : E} {w : V} :
    w ∈ cls G F X e ↔ w ∈ X ∧ InConn G F X (innerEnd G X e) w := by
  simp [cls]

theorem comp_new {S : Finset E} {t : Fin 2} {e₀ : E} (h₀ : e₀ ∈ fports G F X)
    (hcl : ∀ e ∈ fports G F X, att2 S e = t ↔ InConn G F X (innerEnd G X e₀) (innerEnd G X e)) :
    comp (pairCap G X S) (pairFactor G X F) (.inr t) =
      insert (.inr t) (Fact.copy X 2 (cls G F X e₀)) := by
  obtain ⟨hP, hF₀⟩ := Finset.mem_filter.1 h₀
  have hin := Fact.innerEnd_mem hP
  ext z
  rw [Fact.mem_comp, Finset.mem_insert]
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | @tail y z _ hyz ih =>
      rcases ih with rfl | ih
      · rcases z with ⟨c, hc⟩ | t'
        · obtain ⟨e, he, heF, rfl, het⟩ := (Fact.fadj_inl_inr c hc t).1 (Fact.FAdj.symm hyz)
          right
          exact Fact.inl_mem_copy.2 (mem_cls.2
            ⟨hc, (hcl e (Finset.mem_filter.2 ⟨he, heF⟩)).1 het⟩)
        · obtain ⟨n, -, -⟩ := (Fact.fadj_inr_inr t t').1 hyz
          exact n.elim0
      · rcases y with ⟨b, hb⟩ | t'
        · have hbc := (mem_cls.1 (Fact.inl_mem_copy.1 ih)).2
          rcases z with ⟨c, hc⟩ | t'
          · obtain ⟨e, heF, h⟩ := (Fact.fadj_inl_inl b c hb hc).1 hyz
            right
            refine Fact.inl_mem_copy.2 (mem_cls.2 ⟨hc, hbc.tail ⟨e, heF, ?_, h⟩⟩)
            unfold Inside
            rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> exact ⟨by assumption, by assumption⟩
          · obtain ⟨e, he, heF, rfl, het⟩ := (Fact.fadj_inl_inr b hb t').1 hyz
            left
            rw [← het, (hcl e (Finset.mem_filter.2 ⟨he, heF⟩)).2 hbc]
        · exact absurd ih Fact.inr_notMem_copy
  · rintro (rfl | h)
    · exact .refl
    · rcases z with ⟨b, hb⟩ | t'
      · have hbc := (mem_cls.1 (Fact.inl_mem_copy.1 h)).2
        refine Relation.ReflTransGen.head (Fact.FAdj.symm ((Fact.fadj_inl_inr _ hin t).2
          ⟨e₀, hP, hF₀, rfl, (hcl e₀ h₀).2 .refl⟩)) ?_
        exact Fact.fconn_of_inConn _ b hin hb hbc
      · exact absurd h Fact.inr_notMem_copy

theorem cubicCount_new (hcub : ∀ w, G.degree w = 3) {S : Finset E} {t : Fin 2} {e₀ : E}
    (h₀ : e₀ ∈ fports G F X)
    (hcl : ∀ e ∈ fports G F X, att2 S e = t ↔ InConn G F X (innerEnd G X e₀) (innerEnd G X e)) :
    cubicCount (pairCap G X S) (comp (pairCap G X S) (pairFactor G X F) (.inr t)) =
      (cls G F X e₀).card + if (pairCap G X S).degree (.inr t) = 3 then 1 else 0 := by
  have h := Fact.cubicCount_copy (k := 2) (att := att2 S) (tree := noTree) hcub
    (K := cls G F X e₀) (X := X) fun w hw ↦ (mem_cls.1 hw).1
  rw [comp_new h₀ hcl, ← h]
  unfold cubicCount
  rw [Finset.filter_insert]
  split_ifs with hd
  · rw [Finset.card_insert_of_notMem]
    exact fun h ↦ Fact.inr_notMem_copy (Finset.mem_filter.1 h).1
  · rfl

/-- A new vertex without cut edges of `F` is a component. -/
theorem comp_isolated {S : Finset E} {t : Fin 2} (h : ∀ e ∈ fports G F X, att2 S e ≠ t) :
    comp (pairCap G X S) (pairFactor G X F) (.inr t) = {.inr t} := by
  ext z
  rw [Fact.mem_comp, Finset.mem_singleton]
  constructor
  · intro hz
    induction hz with
    | refl => rfl
    | @tail y z _ hyz ih =>
      subst ih
      rcases z with ⟨c, hc⟩ | t'
      · obtain ⟨e, he, heF, -, het⟩ := (Fact.fadj_inl_inr c hc t).1 (Fact.FAdj.symm hyz)
        exact absurd het (h e (Finset.mem_filter.2 ⟨he, heF⟩))
      · obtain ⟨n, -, -⟩ := (Fact.fadj_inr_inr t t').1 hyz
        exact n.elim0
  · rintro rfl
    exact .refl

theorem card_le_one_of {α : Type*} [DecidableEq α] (K : Fin 2 → α) (P : α → Prop)
    [DecidablePred P] (h : ¬ P (K 0) ∨ ¬ P (K 1) ∨ K 0 = K 1) :
    (((Finset.univ : Finset (Fin 2)).image K).filter P).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨⟨i, rfl⟩, hi⟩ := ha
  obtain ⟨⟨j, rfl⟩, hj⟩ := hb
  fin_cases i <;> fin_cases j <;> simp_all

end GraphPuzzles.FiveFlowOddness.D5A
