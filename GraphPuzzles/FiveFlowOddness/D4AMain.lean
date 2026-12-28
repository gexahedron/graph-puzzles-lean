module

public import GraphPuzzles.FiveFlowOddness.D4ABasic
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.FiveFlowOddness.ConnMain

@[expose] public section

/-!
# Four cut edges: the pair cap and the tree cap
-/

namespace GraphPuzzles.FiveFlowOddness.D4A

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V} {a b : E}

/-- Both shores are good, and two new vertices are fewer than the vertices they replace. -/
theorem good (h : CutCtx G F X 4) : GoodShore G X ∧ X.card + 2 < Fintype.card V := by
  have hc := h.min.adm.cubic
  have hbr := h.min.adm.bridgeless
  have hconn := Conn.connectedStatement V E G h.min
  have hcard' : cutCard G Xᶜ = 4 := (Shore.cutCard_compl G X).trans h.card
  have hcyc' : IsCyclicCut G Xᶜ := by
    unfold IsCyclicCut
    rw [compl_compl]
    exact h.cyclic.symm
  have h2 := (Shore.goodShoreStatement V E G hc hbr hconn 4 Xᶜ (by omega) (by omega) h.below hcyc'
    hcard').large
  refine ⟨Shore.goodShoreStatement V E G hc hbr hconn 4 X (by omega) (by omega) h.below h.cyclic
    h.card, ?_⟩
  have h3 : (ports G Xᶜ).card = 4 := hcard'
  have h4 := Finset.card_add_card_compl X
  omega

section Count

variable (P : Finset E) (ha : a ∈ P) (hb : b ∈ P)
include ha hb

omit [Fintype E] in
theorem filter_pair : P.filter (fun e ↦ e ∈ ({a, b} : Finset E)) = {a, b} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h ↦ h.2
  · rintro (rfl | rfl)
    · exact ⟨ha, .inl rfl⟩
    · exact ⟨hb, .inr rfl⟩

omit [Fintype E] in
theorem card_pair (hab : a ≠ b) (hP : P.card = 4) :
    (P.filter fun e ↦ e ∈ ({a, b} : Finset E)).card = 2 ∧
      (P.filter fun e ↦ e ∉ ({a, b} : Finset E)).card = 2 := by
  have h1 : (P.filter fun e ↦ e ∈ ({a, b} : Finset E)).card = 2 := by
    rw [filter_pair P ha hb, Finset.card_pair hab]
  have h2 := Finset.card_filter_add_card_filter_not (s := P) (fun e ↦ e ∈ ({a, b} : Finset E))
  exact ⟨h1, by omega⟩

omit [Fintype E] in
/-- The numbers of edges of `F` at the two new vertices. -/
theorem card_factor (F : Finset E) (hab : a ≠ b) :
    (P.filter fun e ↦ e ∈ F ∧ e ∈ ({a, b} : Finset E)).card =
        (if a ∈ F then 1 else 0) + (if b ∈ F then 1 else 0) ∧
      (P.filter fun e ↦ e ∈ F ∧ e ∈ ({a, b} : Finset E)).card +
        (P.filter fun e ↦ e ∈ F ∧ e ∉ ({a, b} : Finset E)).card =
          (P.filter fun e ↦ e ∈ F).card := by
  constructor
  · have : P.filter (fun e ↦ e ∈ F ∧ e ∈ ({a, b} : Finset E)) =
        ({a, b} : Finset E).filter fun e ↦ e ∈ F := by
      have h := congrArg (Finset.filter fun e ↦ e ∈ F) (filter_pair P ha hb)
      rw [← h, Finset.filter_filter]
      exact Finset.filter_congr fun e _ ↦ and_comm
    rw [this, Finset.card_filter, Finset.sum_pair hab]
  · rw [← Finset.filter_filter, ← Finset.filter_filter]
    exact Finset.card_filter_add_card_filter_not _

end Count

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem att2_zero {S : Finset E} (e : E) : att2 S e = 0 ↔ e ∈ S := by
  unfold att2
  split_ifs with h <;> simp [h]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem att2_one {S : Finset E} (e : E) : att2 S e = 1 ↔ e ∉ S := by
  unfold att2
  split_ifs with h <;> simp [h]

/-- The pair cap. -/
theorem realizesPair_of (h : CutCtx G F X 4) (ha : a ∈ ports G X) (hb : b ∈ ports G X)
    (hab : a ≠ b) (hlike : a ∈ F ↔ b ∈ F)
    (hodd : fullOdd G F X + newOdd G F X (att2 {a, b}) (noTree (k := 2)) ∅ ≤ 5) :
    RealizesPair G X a b := by
  obtain ⟨hX, hsize⟩ := good h
  obtain ⟨c0, c1⟩ := card_pair (ports G X) ha hb hab h.card
  obtain ⟨f0, f1⟩ := card_factor (ports G X) ha hb F hab
  have fe := Forest.factorPortsEvenStatement V E G F X h.even
  have hdeg : ∀ t, (capGraph G X (att2 {a, b}) (noTree (k := 2))).degree (.inr t) = 2 := by
    intro t
    rw [(Cap.capDegreeStatement V E G X 2 0 (att2 {a, b}) noTree).2 t]
    fin_cases t
    · simpa [att2_zero] using c0
    · simpa [att2_one] using c1
  have hflow := exists_flow (F := F) (J := ∅) h.min
    (Cap.capBridgelessTwoStatement V E G X hX {a, b} c0.ge c1.ge).1
    (fun t ↦ .inl (hdeg t)) (fun n ↦ n.elim0)
    (Fact.capFactorEvenStatement V E G X F 2 0 _ _ ∅ h.even (by
      have e0 : Even ((ports G X).filter fun e ↦ e ∈ F ∧ e ∈ ({a, b} : Finset E)).card := by
        rw [f0]
        by_cases haF : a ∈ F
        · simp [haF, hlike.1 haF]
        · simp [haF, mt hlike.2 haF]
      have e1 : Even ((ports G X).filter fun e ↦ e ∈ F ∧ e ∉ ({a, b} : Finset E)).card := by
        rw [← f1] at fe
        exact (Nat.even_add.1 fe).1 e0
      intro t
      simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, add_zero]
      fin_cases t
      · simpa only [Fin.zero_eta, att2_zero] using e0
      · simpa only [Fin.mk_one, att2_one] using e1)) hodd hsize
  obtain ⟨x, g, hx, -, hsum⟩ := Cap.capRealizeStatement V E G X 2 0 _ _ hflow
  refine ⟨x, hx, ?_⟩
  have h0 := hsum 0
  simp only [att2_zero] at h0
  rw [filter_pair _ ha hb, Finset.sum_pair hab] at h0
  simpa using h0

/-- The tree cap. -/
theorem realizesApart_of (h : CutCtx G F X 4) (ha : a ∈ ports G X) (hb : b ∈ ports G X)
    (hab : a ≠ b) (J : Finset (Fin 1))
    (he0 : Even (((ports G X).filter fun e ↦ e ∈ F ∧ e ∈ ({a, b} : Finset E)).card + J.card))
    (he1 : Even (((ports G X).filter fun e ↦ e ∈ F ∧ e ∉ ({a, b} : Finset E)).card + J.card))
    (hodd : fullOdd G F X + newOdd G F X (att2 {a, b}) tree1 J ≤ 5) :
    RealizesApart G X a b := by
  obtain ⟨hX, hsize⟩ := good h
  obtain ⟨c0, c1⟩ := card_pair (ports G X) ha hb hab h.card
  have ht : ∀ t : Fin 2, ((Finset.univ : Finset (Fin 1 × Fin 2)).filter
      fun p ↦ tree1 p.1 p.2 = t).card = 1 := by decide
  have hJ : ∀ (J : Finset (Fin 1)) (t : Fin 2), ((J ×ˢ (Finset.univ : Finset (Fin 2))).filter
      fun p ↦ tree1 p.1 p.2 = t).card = J.card := by decide
  have hdeg : ∀ t, (capGraph G X (att2 {a, b}) tree1).degree (.inr t) = 3 := by
    intro t
    rw [(Cap.capDegreeStatement V E G X 2 1 (att2 {a, b}) tree1).2 t, ht]
    fin_cases t
    · simpa only [Fin.zero_eta, att2_zero] using congrArg (· + 1) c0
    · simpa only [Fin.mk_one, att2_one] using congrArg (· + 1) c1
  have hflow := exists_flow (F := F) (J := J) h.min
    (Cap.capBridgelessTwoStatement V E G X hX {a, b} c0.ge c1.ge).2
    (fun t ↦ .inr (hdeg t)) (fun n ↦ hdeg _)
    (Fact.capFactorEvenStatement V E G X F 2 1 _ _ J h.even (by
      intro t
      rw [hJ]
      fin_cases t
      · simpa only [Fin.zero_eta, att2_zero] using he0
      · simpa only [Fin.mk_one, att2_one] using he1)) hodd hsize
  obtain ⟨x, g, hx, hg, hsum⟩ := Cap.capRealizeStatement V E G X 2 1 _ _ hflow
  refine ⟨x, hx, ?_⟩
  have h0 := hsum 0
  simp only [att2_zero] at h0
  rw [filter_pair _ ha hb, Finset.sum_pair hab] at h0
  rw [h0]
  simpa [tree1] using hg 0

/-- The pair cap with at most two cut edges in `F`: one new vertex is isolated. -/
theorem newOdd_pair (h : CutCtx G F X 4) (ha : a ∈ ports G X) (hb : b ∈ ports G X)
    (hab : a ≠ b) (hlike : a ∈ F ↔ b ∈ F) (hf : (fports G F X).card ≤ 2) :
    newOdd G F X (att2 {a, b}) (noTree (k := 2)) ∅ ≤ 1 := by
  obtain ⟨c0, c1⟩ := card_pair (ports G X) ha hb hab h.card
  obtain ⟨f0, f1⟩ := card_factor (ports G X) ha hb F hab
  have hdeg : ∀ t, (capGraph G X (att2 {a, b}) (noTree (k := 2))).degree (.inr t) = 2 := by
    intro t
    rw [(Cap.capDegreeStatement V E G X 2 0 (att2 {a, b}) noTree).2 t]
    fin_cases t
    · simpa [att2_zero] using c0
    · simpa [att2_one] using c1
  refine newOdd_le_one fun h0 h1 ↦ ?_
  exfalso
  by_cases haF : a ∈ F
  · refine not_odd_isolated (hdeg 1) (fun e he heF het ↦ ?_) h1
    rw [att2_one] at het
    have hpos := Finset.card_pos.2
      ⟨e, (Finset.mem_filter (p := fun e ↦ e ∈ F ∧ e ∉ ({a, b} : Finset E))).2 ⟨he, heF, het⟩⟩
    rw [f0, ite_eq_left haF, ite_eq_left (hlike.1 haF)] at f1
    unfold fports at hf
    omega
  · refine not_odd_isolated (hdeg 0) (fun e he heF het ↦ ?_) h0
    rw [att2_zero, Finset.mem_insert, Finset.mem_singleton] at het
    rcases het with rfl | rfl
    · exact haF heF
    · exact haF (hlike.2 heF)

omit [DecidableEq E] in
theorem fullOdd_le_four (h : CutCtx G F X 4) : fullOdd G F X ≤ 4 :=
  (Finset.card_filter_le _ _).trans h.odd

theorem pair4 (h : CutCtx G F X 4) (ha : a ∈ ports G X) (hb : b ∈ ports G X)
    (hab : a ≠ b) (hlike : a ∈ F ↔ b ∈ F)
    (hf : (fports G F X).card ≤ 2 ∨ fullOdd G F X ≤ 3) : RealizesPair G X a b := by
  refine realizesPair_of h ha hb hab hlike ?_
  rcases hf with hf | hf
  · have h1 := newOdd_pair h ha hb hab hlike hf
    have h2 := fullOdd_le_four h
    omega
  · have h1 := newOdd_le (G := G) (F := F) (X := X) (att := att2 {a, b}) (tree := noTree) (J := ∅)
    omega

omit [Fintype E] in
/-- Among four cut edges, at most two of them in `F`, two are alike. -/
theorem exists_like (P : Finset E) (hP : P.card = 4) (F : Finset E) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ (a ∈ F ↔ b ∈ F) := by
  obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := P) (t := (Finset.univ : Finset Bool)) (f := fun e ↦ decide (e ∈ F))
    (by rw [hP]; decide) (fun _ _ ↦ Finset.mem_univ _)
  exact ⟨a, ha, b, hb, hab, by simpa using he⟩

omit [Fintype E] in
theorem all_mem {P : Finset E} (h : P.card ≤ (P.filter fun e ↦ e ∈ F).card) : ∀ e ∈ P, e ∈ F := by
  intro e he
  rw [← Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h] at he
  exact (Finset.mem_filter.1 he).2

/-- Some tuple is realized. -/
theorem exists_realizes (h : CutCtx G F X 4) : ∃ x, Realizes G X x := by
  have hP : (ports G X).card = 4 := h.card
  by_cases hf : (fports G F X).card ≤ 2
  · obtain ⟨a, ha, b, hb, hab, hlike⟩ := exists_like _ hP F
    obtain ⟨x, hx, -⟩ := pair4 h ha hb hab hlike (.inl hf)
    exact ⟨x, hx⟩
  · have fe := Forest.factorPortsEvenStatement V E G F X h.even
    have hle : (fports G F X).card ≤ (ports G X).card := Finset.card_filter_le _ _
    have hall : ∀ e ∈ ports G X, e ∈ F := by
      refine all_mem ?_
      unfold fports at hf hle
      rw [Nat.even_iff] at fe
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (ports G X).card)
    obtain ⟨a', ha', haF', hne, hin⟩ := Fact.partnerStatement Forest.factorPortsEvenStatement
      V E G F X h.even a ha (hall a ha)
    obtain ⟨b, hb, hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {a, a'}) (t := ports G X) (lt_of_le_of_lt Finset.card_le_two (by omega))
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hbn
    have hj := fconn_new (att := att2 {a, b}) (tree := noTree) (J := ∅) ha (hall a ha) ha' haF' hin
    rw [(att2_zero a).2 (by simp), (att2_one a').2 (by simp [hne, Ne.symm hbn.2])] at hj
    have h1 := newOdd_le_one (G := G) (F := F) (X := X) fun _ _ ↦ hj
    have h2 := fullOdd_le_four h
    obtain ⟨x, hx, -⟩ := realizesPair_of h ha hb (Ne.symm hbn.1)
      (by simp [hall a ha, hall b hb]) (by omega)
    exact ⟨x, hx⟩

theorem pair4Statement : Pair4Statement.{u, v} := by
  intro V E _ _ _ _ G F X h
  exact ⟨exists_realizes h, fun a b ha hb hab hlike hf ↦ pair4 h ha hb hab hlike hf⟩

theorem tree4Statement : Tree4Statement.{u, v} := by
  intro V E _ _ _ _ G F X h a b ha hb hab hcase
  obtain ⟨f0, f1⟩ := card_factor (ports G X) ha hb F hab
  have h2 := fullOdd_le_four h
  rcases hcase with ⟨hf, hun⟩ | ⟨hf, hr⟩
  · have f0' : ((ports G X).filter fun e ↦ e ∈ F ∧ e ∈ ({a, b} : Finset E)).card = 1 := by
      rw [f0]
      by_cases haF : a ∈ F
      · simp [haF, hun.1 haF]
      · simp [haF, not_not.1 fun hb ↦ haF (hun.2 hb)]
    unfold fports at hf
    have f1' : ((ports G X).filter fun e ↦ e ∈ F ∧ e ∉ ({a, b} : Finset E)).card = 1 := by omega
    refine realizesApart_of h ha hb hab {0} (by rw [f0']; decide) (by rw [f1']; decide) ?_
    have h1 : newOdd G F X (att2 {a, b}) tree1 {0} ≤ 1 := newOdd_le_one fun _ _ ↦
      .single ((Fact.fadj_inr_inr 0 1).2 ⟨0, by simp, .inl ⟨rfl, rfl⟩⟩)
    omega
  · have hP : (ports G X).card = 4 := h.card
    have hall : ∀ e ∈ ports G X, e ∈ F := by
      refine all_mem ?_
      unfold fports at hf
      omega
    have f0' : ((ports G X).filter fun e ↦ e ∈ F ∧ e ∈ ({a, b} : Finset E)).card = 2 := by
      rw [f0, ite_eq_left (hall a ha), ite_eq_left (hall b hb)]
    unfold fports at hf
    have f1' : ((ports G X).filter fun e ↦ e ∈ F ∧ e ∉ ({a, b} : Finset E)).card = 2 := by omega
    refine realizesApart_of h ha hb hab ∅ (by rw [f0']; decide) (by rw [f1']; decide) ?_
    have h1 := newOdd_le (G := G) (F := F) (X := X) (att := att2 {a, b}) (tree := tree1) (J := ∅)
    omega

end GraphPuzzles.FiveFlowOddness.D4A
