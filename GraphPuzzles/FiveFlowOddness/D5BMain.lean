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
# Lane `d5b`: the path cap of a cut of five edges

The shore `Xᶜ` is replaced by a path of three new vertices of degree three, with the cut edges
`a, b` at the first, `m` at the second and `c, d` at the third.
-/

namespace GraphPuzzles.FiveFlowOddness.D5B

open LoopMultigraph SixFlow

universe u v

section Five

variable {E : Type v} [DecidableEq E]

/-- Five different edges. -/
structure Distinct5 (a b m c d : E) : Prop where
  ab : a ≠ b
  am : a ≠ m
  ac : a ≠ c
  ad : a ≠ d
  bm : b ≠ m
  bc : b ≠ c
  bd : b ≠ d
  mc : m ≠ c
  md : m ≠ d
  cd : c ≠ d

variable {a b m c d : E}

theorem sum_five (h : Distinct5 a b m c d) {M : Type*} [AddCommMonoid M] (f : E → M) :
    ∑ e ∈ ({a, b, m, c, d} : Finset E), f e = f a + (f b + (f m + (f c + f d))) := by
  rw [Finset.sum_insert (by simp [h.ab, h.am, h.ac, h.ad]),
    Finset.sum_insert (by simp [h.bm, h.bc, h.bd]), Finset.sum_insert (by simp [h.mc, h.md]),
    Finset.sum_insert (by simp [h.cd]), Finset.sum_singleton]

theorem card_five (h : Distinct5 a b m c d) (P : E → Prop) [DecidablePred P] :
    (({a, b, m, c, d} : Finset E).filter P).card =
      (if P a then 1 else 0) + ((if P b then 1 else 0) + ((if P m then 1 else 0) +
        ((if P c then 1 else 0) + if P d then 1 else 0))) := by
  rw [Finset.card_filter, sum_five h]

/-- The new vertices of the five cut edges. -/
theorem att_five (h : Distinct5 a b m c d) :
    att3 {a, b} {c, d} a = 0 ∧ att3 {a, b} {c, d} b = 0 ∧ att3 {a, b} {c, d} m = 1 ∧
      att3 {a, b} {c, d} c = 2 ∧ att3 {a, b} {c, d} d = 2 := by
  simp [att3, h.am.symm, h.bm.symm, h.mc, h.md, h.ac.symm, h.bc.symm, h.ad.symm, h.bd.symm]

end Five

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {X : Finset V} {a b m c d : E}

/-- The shore `X` closed by a path of three new vertices. -/
abbrev pathCap (G : LoopMultigraph V E) (X : Finset V) (a b c d : E) :
    LoopMultigraph ({w : V // w ∈ X} ⊕ Fin 3) (KeptEdge G X ⊕ Fin 2) :=
  capGraph G X (att3 {a, b} {c, d}) tree2

theorem cubic_pathCap (hG : ∀ w, G.degree w = 3) (hP : ports G X = {a, b, m, c, d})
    (h : Distinct5 a b m c d) (w) : (pathCap G X a b c d).degree w = 3 := by
  obtain ⟨h1, h2⟩ := Cap.capDegreeStatement V E G X 3 2 (att3 {a, b} {c, d}) tree2
  obtain ⟨ha, hb, hm, hc, hd⟩ := att_five h
  rcases w with ⟨w, hw⟩ | t
  · exact (h1 w hw).trans (hG w)
  · rw [h2 t, hP, card_five h, ha, hb, hm, hc, hd]
    revert t
    decide

theorem bridgeless_pathCap (hX : GoodShore G X) (hP : ports G X = {a, b, m, c, d})
    (h : Distinct5 a b m c d) : (pathCap G X a b c d).IsBridgeless := by
  refine Cap.capBridgelessThreeStatement V E G X hX {a, b} {c, d} ?_ ?_ ?_ ?_
  · simp [h.ac.symm, h.bc.symm, h.ad.symm, h.bd.symm]
  all_goals
    rw [hP, card_five h]
    simp [h.am.symm, h.bm.symm, h.mc, h.md, h.ac, h.ad, h.bc, h.bd, h.ac.symm, h.bc.symm,
      h.ad.symm, h.bd.symm]

/-- Two edges of the factor at one end of the path and the new edges in the first case. -/
theorem even_two (hF : G.IsEvenEdgeSet F) (hP : ports G X = {a, b, m, c, d})
    (h : Distinct5 a b m c d) (hab : a ∈ F ↔ b ∉ F) (hcd : c ∈ F ↔ d ∉ F) (hm : m ∉ F) :
    (pathCap G X a b c d).IsEvenEdgeSet (capFactor G X F {0, 1}) := by
  refine Fact.capFactorEvenStatement V E G X F 3 2 _ _ _ hF fun t ↦ ?_
  obtain ⟨ea, eb, em, ec, ed⟩ := att_five h
  rw [hP, card_five h, ea, eb, em, ec, ed]
  by_cases hb : b ∈ F <;> by_cases hd : d ∈ F <;> simp only [hab, hcd, hm, hb, hd] <;>
    revert t <;> decide

theorem even_four (hF : G.IsEvenEdgeSet F) (hP : ports G X = {a, b, m, c, d})
    (h : Distinct5 a b m c d) (ha : a ∈ F) (hb : b ∈ F) (hm : m ∈ F) (hcd : c ∈ F ↔ d ∉ F) :
    (pathCap G X a b c d).IsEvenEdgeSet (capFactor G X F {1}) := by
  refine Fact.capFactorEvenStatement V E G X F 3 2 _ _ _ hF fun t ↦ ?_
  obtain ⟨ea, eb, em, ec, ed⟩ := att_five h
  rw [hP, card_five h, ea, eb, em, ec, ed]
  by_cases hd : d ∈ F <;> simp only [ha, hb, hcd, hm, hd] <;> revert t <;> decide

/-- A new edge in `J` puts its ends in one component. -/
theorem comp_new {k j : ℕ} {att : E → Fin k} {tree : Fin j → Fin 2 → Fin k}
    {J : Finset (Fin j)} {n : Fin j} (hn : n ∈ J) :
    comp (capGraph G X att tree) (capFactor G X F J) (.inr (tree n 1)) =
      comp (capGraph G X att tree) (capFactor G X F J) (.inr (tree n 0)) :=
  Fact.comp_eq_of_mem (Fact.mem_comp.2 (.single
    (((Fact.factorAdjStatement V E G X F k j att tree J).2.2 _ _).2 ⟨n, hn, .inl ⟨rfl, rfl⟩⟩)))

/-- With both new edges the three new vertices lie in one component. -/
theorem odd_two (hG : ∀ w, G.degree w = 3) :
    (oddComps₃ (pathCap G X a b c d) (capFactor G X F {0, 1})).card ≤ fullOdd G F X + 1 := by
  classical
  refine (Fact.factorCoreStatement V E G X F 3 2 _ _ _ hG).trans (Nat.add_le_add_left ?_ _)
  have h0 := comp_new (G := G) (X := X) (F := F) (att := att3 {a, b} {c, d}) (tree := tree2)
    (J := {0, 1}) (n := 0) (by simp)
  have h1 := comp_new (G := G) (X := X) (F := F) (att := att3 {a, b} {c, d}) (tree := tree2)
    (J := {0, 1}) (n := 1) (by simp)
  refine (Finset.card_filter_le _ _).trans (Finset.card_le_one.2 ?_)
  have key : ∀ t : Fin 3, comp (pathCap G X a b c d) (capFactor G X F {0, 1}) (.inr t) =
      comp (pathCap G X a b c d) (capFactor G X F {0, 1}) (.inr 0) := by
    intro t
    fin_cases t
    · rfl
    · exact h0
    · exact h1.trans h0
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩
  exact (key t).trans (key t').symm

/-- With one new edge the three new vertices lie in at most two components. -/
theorem odd_four (hG : ∀ w, G.degree w = 3) :
    (oddComps₃ (pathCap G X a b c d) (capFactor G X F {1})).card ≤ fullOdd G F X + 2 := by
  classical
  refine (Fact.factorCoreStatement V E G X F 3 2 _ _ _ hG).trans (Nat.add_le_add_left ?_ _)
  have h1 := comp_new (G := G) (X := X) (F := F) (att := att3 {a, b} {c, d}) (tree := tree2)
    (J := {1}) (n := 1) (by simp)
  refine (Finset.card_filter_le _ _).trans ((Finset.card_le_card (t :=
    {comp (pathCap G X a b c d) (capFactor G X F {1}) (.inr 0),
      comp (pathCap G X a b c d) (capFactor G X F {1}) (.inr 1)}) ?_).trans Finset.card_le_two)
  intro K hK
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hK
  rw [Finset.mem_insert, Finset.mem_singleton]
  fin_cases t
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr h1

/-- A flow of the replaced graph gives the required tuple. -/
theorem realize_of_flow (hP : ports G X = {a, b, m, c, d}) (h : Distinct5 a b m c d)
    (hflow : HasFiveFlow (pathCap G X a b c d)) :
    ∃ x, Realizes G X x ∧ outVal G X x a + outVal G X x b ≠ 0 ∧
      outVal G X x c + outVal G X x d ≠ 0 := by
  obtain ⟨x, g, hx, hg, hs⟩ := Cap.capRealizeStatement V E G X 3 2 _ _ hflow
  obtain ⟨ea, eb, em, ec, ed⟩ := att_five h
  have h0 := hs 0
  have h2 := hs 2
  rw [hP, Finset.sum_filter, sum_five h, ea, eb, em, ec, ed] at h0 h2
  refine ⟨x, hx, ?_, ?_⟩
  · have : outVal G X x a + outVal G X x b = g 0 := by
      simpa [tree2, Fin.sum_univ_two] using h0
    rw [this]
    exact hg 0
  · have : outVal G X x c + outVal G X x d = -g 1 := by
      simpa [tree2, Fin.sum_univ_two] using h2
    rw [this]
    exact neg_ne_zero.2 (hg 1)

theorem path5Statement : Path5Statement.{u, v} := by
  intro V E _ _ _ _ G F X hC a b m c d hP hab ham hac had hbm hbc hbd hmc hmd hcd hcase
  have h : Distinct5 a b m c d := ⟨hab, ham, hac, had, hbm, hbc, hbd, hmc, hmd, hcd⟩
  have hG := hC.min.adm.cubic
  have hB := hC.min.adm.bridgeless
  have hconn := Conn.connectedStatement V E G hC.min
  have hX := Shore.goodShoreStatement V E G hG hB hconn 5 X (by norm_num) le_rfl hC.below
    hC.cyclic hC.card
  have hcyc' : IsCyclicCut G Xᶜ := ⟨hC.cyclic.2, by rw [compl_compl]; exact hC.cyclic.1⟩
  have hX' := Shore.goodShoreStatement V E G hG hB hconn 5 Xᶜ (by norm_num) le_rfl hC.below
    hcyc' ((Shore.cutCard_compl G X).trans hC.card)
  have hlarge : 5 ≤ Xᶜ.card := by
    have h1 := hX'.large
    rw [ShoreFlow.ports_compl] at h1
    exact hC.card.symm.le.trans h1
  have h3 := cubic_pathCap hG hP h
  have hfactor : ∃ F', (pathCap G X a b c d).IsEvenEdgeSet F' ∧
      (oddComps₃ (pathCap G X a b c d) F').card ≤ 4 := by
    rcases hcase with ⟨-, h1, h2, hm⟩ | ⟨-, ha, hb, hm, h2, h0⟩
    · refine ⟨_, even_two hC.even hP h h1 h2 hm, ?_⟩
      have k1 := odd_two (F := F) (X := X) (a := a) (b := b) (c := c) (d := d) hG
      have k2 := Fact.fullOddAddStatement V E G F X
      have k3 := hC.odd
      obtain ⟨r, hr⟩ := Fact.parityStatement _ _ (pathCap G X a b c d) (capFactor G X F {0, 1})
        fun w ↦ .inr (h3 w)
      omega
    · refine ⟨_, even_four hC.even hP h ha hb hm h2, ?_⟩
      have k1 := odd_four (F := F) (X := X) (a := a) (b := b) (c := c) (d := d) hG
      omega
  refine realize_of_flow hP h (Suppress.suppressStatement _ hC.min.smaller _ _ _ ?_
    ⟨bridgeless_pathCap hX hP h, fun w ↦ .inr (h3 w), fun e ↦ .inl (h3 _), hfactor⟩)
  refine (Finset.card_filter_le _ _).trans_lt ?_
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have := Finset.card_add_card_compl X
  omega

end GraphPuzzles.FiveFlowOddness.D5B
