module

public import GraphPuzzles.FlowPolynomial.Descent

@[expose] public section

/-!
# `H` is `G - uv` with `u` and `v` suppressed

For the edge `e₀ = uv` of a simple `3`-edge-connected cubic multigraph `G` (`EdgeNbhd`), the
planarity lane suppresses a vertex of degree two by contracting one of its edges
(`Planarity.contract`).  We suppress `u` (contracting `a 0` into `xo 0`) and then `v`
(contracting `b 0` into `yo 0`) in `G - e₀`, and identify the result with the graph `H` of the
descent (`isoSuppress`).  Hence

* `H` is bridgeless, since contraction keeps bridgelessness and `G - e₀` is bridgeless
  (`bridgeless_descH`);
* if `H` is planar, so is `G - e₀`, by the planarity lane's theorem that suppressing a vertex of
  degree two reflects planarity (`isPlanar_deleteEdge_of_descH`).

With the descent inequality and the minimality of a counterexample this gives
`isPlanar_deleteEdge_of_gap`: if `Δ(G) = 0` and the bridgeless cubic multigraphs with fewer
vertices and `Δ = 0` are planar, then `G - e₀` is planar.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

set_option linter.unusedSectionVars false

universe u v

theorem mergeVertex_val {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {G : LoopMultigraph V E} {e : E}
    {i : Fin 2} (he : G.endAt e i ≠ G.endAt e (Fin.rev i)) (w : V) :
    (Planarity.mergeVertex he w).1 = if w = G.endAt e (Fin.rev i) then G.endAt e i else w := by
  unfold Planarity.mergeVertex; split_ifs <;> rfl

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace EdgeNbhd

variable {G : LoopMultigraph V E} {e₀ : E} (N : EdgeNbhd G e₀) (hs : Planarity.IsSimple G)
include N hs

theorem ends_a (k j : Fin 2) : G.endAt (N.a k) j = G.endAt e₀ 0 ∨ G.endAt (N.a k) j = N.xo k := by
  rcases eq_or_eq_rev (N.ia k) j with rfl | rfl
  · exact Or.inl (N.a_end k)
  · exact Or.inr rfl

theorem ends_b (k j : Fin 2) : G.endAt (N.b k) j = G.endAt e₀ 1 ∨ G.endAt (N.b k) j = N.yo k := by
  rcases eq_or_eq_rev (N.ib k) j with rfl | rfl
  · exact Or.inl (N.b_end k)
  · exact Or.inr rfl

/-! ### Suppressing `u` -/

/-- `a 0` as an edge of `G - e₀`. -/
def aDel : {f // f ≠ e₀} := ⟨N.a 0, N.a_ne 0⟩

theorem U1_eq : (Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (Fin.rev (N.ia 0))) =
    G.endAt e₀ 0 := by
  show G.endAt (N.a 0) (Fin.rev (Fin.rev (N.ia 0))) = _
  rw [Fin.rev_rev, N.a_end]

theorem he₁ : (Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (N.ia 0)) ≠
    (Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (Fin.rev (N.ia 0))) := by
  rw [N.U1_eq hs]; exact N.xo_ne_u hs 0

/-- `G - e₀` with `u` suppressed. -/
abbrev C1 := Planarity.contract (Planarity.deleteEdge G e₀) (N.aDel) (Fin.rev (N.ia 0))
  (N.he₁ hs)

theorem val_C1 (w : V) : (Planarity.mergeVertex (N.he₁ hs) w).1 =
    if w = G.endAt e₀ 0 then N.xo 0 else w := by
  rw [mergeVertex_val, N.U1_eq hs]; rfl

/-! ### Suppressing `v` -/

/-- `b 0` as an edge of `C1`. -/
def bDel : {f : {f // f ≠ e₀} // f ≠ N.aDel} :=
  ⟨⟨N.b 0, N.b_ne 0⟩, fun h ↦ N.a_ne_b hs 0 0 (congrArg Subtype.val h).symm⟩

theorem R2_val : ((N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0)))).1 = G.endAt e₀ 1 := by
  show (Planarity.mergeVertex (N.he₁ hs) (G.endAt (N.b 0) (Fin.rev (Fin.rev (N.ib 0))))).1 = _
  rw [N.val_C1 hs, Fin.rev_rev, N.b_end, ite_eq_right (N.u_ne_v hs).symm]

theorem K2_val : ((N.C1 hs).endAt (N.bDel hs) (Fin.rev (N.ib 0))).1 = N.yo 0 := by
  show (Planarity.mergeVertex (N.he₁ hs) (N.yo 0)).1 = _
  rw [N.val_C1 hs, ite_eq_right (N.yo_ne_u hs 0)]

theorem he₂ : (N.C1 hs).endAt (N.bDel hs) (Fin.rev (N.ib 0)) ≠
    (N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0))) := fun h ↦ by
  have := congrArg Subtype.val h
  rw [N.K2_val hs, N.R2_val hs] at this
  exact N.yo_ne_v hs 0 this

/-- `G - e₀` with `u` and `v` suppressed. -/
abbrev C2 := Planarity.contract (N.C1 hs) (N.bDel hs) (Fin.rev (N.ib 0)) (N.he₂ hs)

/-- Suppressing `u` and `v` moves `u` to `xo 0` and `v` to `yo 0`. -/
def sup (w : V) : V :=
  if w = G.endAt e₀ 0 then N.xo 0 else if w = G.endAt e₀ 1 then N.yo 0 else w

theorem val_C2 (f : {f : {f : {f // f ≠ e₀} // f ≠ N.aDel} // f ≠ N.bDel hs}) (j : Fin 2) :
    ((N.C2 hs).endAt f j).1.1 = N.sup (G.endAt f.1.1.1 j) := by
  show (Planarity.mergeVertex (N.he₂ hs) ((N.C1 hs).endAt f.1 j)).1.1 = _
  rw [mergeVertex_val, apply_ite Subtype.val]
  have key : ((N.C1 hs).endAt f.1 j).1 =
      if G.endAt f.1.1.1 j = G.endAt e₀ 0 then N.xo 0 else G.endAt f.1.1.1 j :=
    N.val_C1 hs _
  unfold sup
  by_cases hu : G.endAt f.1.1.1 j = G.endAt e₀ 0
  · have hne : (N.C1 hs).endAt f.1 j ≠
        (N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0))) := fun h ↦ by
      have := congrArg Subtype.val h
      rw [key, ite_eq_left hu, N.R2_val hs] at this
      exact N.xo_ne_v hs 0 this
    rw [ite_eq_right hne, key, ite_eq_left hu, ite_eq_left hu]
  · by_cases hv : G.endAt f.1.1.1 j = G.endAt e₀ 1
    · have heq : (N.C1 hs).endAt f.1 j =
          (N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0))) :=
        Subtype.ext (by rw [key, ite_eq_right hu, N.R2_val hs, hv])
      rw [ite_eq_left heq, N.K2_val hs, ite_eq_right hu, ite_eq_left hv]
    · have hne : (N.C1 hs).endAt f.1 j ≠
          (N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0))) := fun h ↦ by
        have := congrArg Subtype.val h
        rw [key, ite_eq_right hu, N.R2_val hs] at this
        exact hv this
      rw [ite_eq_right hne, key, ite_eq_right hu, ite_eq_right hu, ite_eq_right hv]

/-! ### The identification with `H` -/

/-- The value of a vertex of `H` in `G`. -/
def valH : ((VP (G := G) (e₀ := e₀)) ⊕ Empty) ⊕ Empty → V :=
  Sum.elim (Sum.elim Subtype.val Empty.elim) Empty.elim

theorem valH_ne_u (x : ((VP (G := G) (e₀ := e₀)) ⊕ Empty) ⊕ Empty) :
    valH x ≠ G.endAt e₀ 0 := by
  rcases x with (x | x) | x
  · exact x.2.1
  · exact x.elim
  · exact x.elim

theorem valH_ne_v (x : ((VP (G := G) (e₀ := e₀)) ⊕ Empty) ⊕ Empty) :
    valH x ≠ G.endAt e₀ 1 := by
  rcases x with (x | x) | x
  · exact x.2.2
  · exact x.elim
  · exact x.elim

/-- The vertices of `H` and of `C2`. -/
def vertSup : ((VP (G := G) (e₀ := e₀)) ⊕ Empty) ⊕ Empty ≃
    {z : {z // z ≠ (Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (Fin.rev (N.ia 0)))} //
      z ≠ (N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0)))} where
  toFun x := ⟨⟨valH x, by rw [N.U1_eq hs]; exact N.valH_ne_u hs x⟩, fun h ↦
    N.valH_ne_v hs x (by rw [← N.R2_val hs, ← h])⟩
  invFun z := Sum.inl (Sum.inl ⟨z.1.1, by rw [← N.U1_eq hs]; exact z.1.2, fun h ↦
    z.2 (Subtype.ext (by rw [N.R2_val hs]; exact h))⟩)
  left_inv x := by
    rcases x with (x | x) | x
    · rfl
    · exact x.elim
    · exact x.elim
  right_inv z := rfl

/-- The edges of `H` and of `C2`: `b 1` is the edge of `Z`, `a 1` the closing edge. -/
def edgeSup : ((EP (G := G) (e₀ := e₀)) ⊕ Unit) ⊕ Unit ≃
    {f : {f : {f // f ≠ e₀} // f ≠ N.aDel} // f ≠ N.bDel hs} where
  toFun x := match x with
    | Sum.inl (Sum.inl e) => ⟨⟨⟨e.1, N.ep_ne_e₀ hs e⟩, fun h ↦ N.ep_ne_a hs e 0
        (congrArg Subtype.val h)⟩, fun h ↦ N.ep_ne_b hs e 0 (congrArg (fun f ↦ f.1.1) h)⟩
    | Sum.inl (Sum.inr _) => ⟨⟨⟨N.b 1, N.b_ne 1⟩, fun h ↦ N.a_ne_b hs 0 1
        (congrArg Subtype.val h).symm⟩, fun h ↦ N.b_inj (congrArg (fun f ↦ f.1.1) h).symm⟩
    | Sum.inr _ => ⟨⟨⟨N.a 1, N.a_ne 1⟩, fun h ↦ N.a_inj (congrArg Subtype.val h).symm⟩,
        fun h ↦ N.a_ne_b hs 1 0 (congrArg (fun f ↦ f.1.1) h)⟩
  invFun f := if h : ∀ i, G.endAt f.1.1.1 i ≠ G.endAt e₀ 0 ∧ G.endAt f.1.1.1 i ≠ G.endAt e₀ 1
    then Sum.inl (Sum.inl ⟨f.1.1.1, h⟩)
    else if f.1.1.1 = N.b 1 then Sum.inl (Sum.inr ()) else Sum.inr ()
  left_inv x := by
    rcases x with (e | _) | _
    · simp [e.2]
    · have hb : ¬ ∀ i, G.endAt (N.b 1) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.b 1) i ≠ G.endAt e₀ 1 :=
        fun h ↦ (h (N.ib 1)).2 (N.b_end 1)
      simp [hb]
    · have ha : ¬ ∀ i, G.endAt (N.a 1) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.a 1) i ≠ G.endAt e₀ 1 :=
        fun h ↦ (h (N.ia 1)).1 (N.a_end 1)
      simp [ha, N.a_ne_b hs 1 1]
  right_inv f := by
    obtain ⟨⟨⟨g, hg0⟩, hg1⟩, hg2⟩ := f
    have hga : g ≠ N.a 0 := fun h ↦ hg1 (Subtype.ext h)
    have hgb : g ≠ N.b 0 := fun h ↦ hg2 (Subtype.ext (Subtype.ext h))
    rcases N.classify hs g with h | h | ⟨k, h⟩ | ⟨k, h⟩
    · simp only [dite_eq_left h]
    · exact absurd h hg0
    · rcases fin2_cases k with rfl | rfl
      · exact absurd h hga
      · subst h
        have ha : ¬ ∀ i, G.endAt (N.a 1) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.a 1) i ≠ G.endAt e₀ 1 :=
          fun h ↦ (h (N.ia 1)).1 (N.a_end 1)
        simp [ha, N.a_ne_b hs 1 1]
    · rcases fin2_cases k with rfl | rfl
      · exact absurd h hgb
      · subst h
        have hb : ¬ ∀ i, G.endAt (N.b 1) i ≠ G.endAt e₀ 0 ∧ G.endAt (N.b 1) i ≠ G.endAt e₀ 1 :=
          fun h ↦ (h (N.ib 1)).2 (N.b_end 1)
        simp [hb]

theorem sup_of_ne (w : V) (hu : w ≠ G.endAt e₀ 0) (hv : w ≠ G.endAt e₀ 1) : N.sup w = w := by
  simp [sup, hu, hv]

/-- **`H ≅ C2`**: `H` is `G - uv` with `u` and `v` suppressed. -/
def isoSuppress : EndpointIso (N.descH hs) (N.C2 hs) :=
  EndpointIso.ofEnds (N.vertSup hs) (N.edgeSup hs)
    (Sum.elim (Sum.elim (fun _ ↦ false) fun _ ↦ decide (Fin.rev (N.ib 1) = 0))
      fun _ ↦ decide (Fin.rev (N.ia 1) = 0)) fun x i ↦ by
    refine Subtype.ext (Subtype.ext ?_)
    rw [N.val_C2 hs]
    show _ = valH _
    rcases x with (e | _) | _
    · exact N.sup_of_ne hs _ (e.2 i).1 (e.2 i).2
    · refine fin2_match (fun i ↦ N.sup (G.endAt (N.b 1) i))
        (fun j ↦ valH ((N.descH hs).endAt (Sum.inl (Sum.inr ())) j)) (Fin.rev (N.ib 1)) ?_ ?_ i
      · show N.sup (G.endAt (N.b 1) (Fin.rev (Fin.rev (N.ib 1)))) = N.yo 0
        rw [Fin.rev_rev, N.b_end]
        simp [sup, (N.u_ne_v hs).symm]
      · exact N.sup_of_ne hs _ (N.yo_ne_u hs 1) (N.yo_ne_v hs 1)
    · refine fin2_match (fun i ↦ N.sup (G.endAt (N.a 1) i))
        (fun j ↦ valH ((N.descH hs).endAt (Sum.inr ()) j)) (Fin.rev (N.ia 1)) ?_ ?_ i
      · show N.sup (G.endAt (N.a 1) (Fin.rev (Fin.rev (N.ia 1)))) = N.xo 0
        rw [Fin.rev_rev, N.a_end]
        simp [sup]
      · exact N.sup_of_ne hs _ (N.xo_ne_u hs 1) (N.xo_ne_v hs 1)

/-- `H` is bridgeless. -/
theorem bridgeless_descH (h3 : Planarity.IsThreeEdgeConnected G) : (N.descH hs).IsBridgeless :=
  EndpointIso.bridgeless (EndpointIso.symm (N.isoSuppress hs))
    (bridgeless_contract _ (bridgeless_contract _ (bridgeless_deleteEdge h3 e₀)))

/-- **If `H` is planar, so is `G - uv`**: undo the two suppressions. -/
theorem isPlanar_deleteEdge_of_descH (hcub : ∀ x, G.degree x = 3)
    (hH : Planarity.IsPlanar (N.descH hs)) : Planarity.IsPlanar (Planarity.deleteEdge G e₀) := by
  have hC2 : Planarity.IsPlanar (N.C2 hs) := (Planarity.isPlanar_congr (N.isoSuppress hs)).mp hH
  have hdel : ∀ w, w ≠ G.endAt e₀ 0 → w ≠ G.endAt e₀ 1 →
      (Planarity.deleteEdge G e₀).degree w = 3 := fun w hu hv ↦ by
    rw [degree_deleteEdge_of_ne G e₀ w (Ne.symm hu) (Ne.symm hv), hcub]
  have hdu : (Planarity.deleteEdge G e₀).degree (G.endAt e₀ 0) = 2 := by
    have := degree_deleteEdge_end G e₀ (hs.1 e₀) 0
    rw [hcub] at this; omega
  have hdv : (Planarity.deleteEdge G e₀).degree (G.endAt e₀ 1) = 2 := by
    have := degree_deleteEdge_end G e₀ (hs.1 e₀) 1
    rw [hcub] at this; omega
  -- undo the suppression of `v`
  have hvU : G.endAt e₀ 1 ≠
      (Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (Fin.rev (N.ia 0))) := by
    rw [N.U1_eq hs]; exact (N.u_ne_v hs).symm
  have hyU : N.yo 0 ≠
      (Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (Fin.rev (N.ia 0))) := by
    rw [N.U1_eq hs]; exact N.yo_ne_u hs 0
  have hR2 : (N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0))) = ⟨G.endAt e₀ 1, hvU⟩ :=
    Subtype.ext (N.R2_val hs)
  have hK2 : (N.C1 hs).endAt (N.bDel hs) (Fin.rev (N.ib 0)) = ⟨N.yo 0, hyU⟩ :=
    Subtype.ext (N.K2_val hs)
  have hav : ∀ j, G.endAt e₀ 1 ≠ (Planarity.deleteEdge G e₀).endAt (N.aDel) j := fun j h ↦ by
    rcases N.ends_a hs 0 j with h' | h'
    · exact N.u_ne_v hs (h'.symm.trans h.symm)
    · exact N.xo_ne_v hs 0 (h'.symm.trans h.symm)
  have hw₂ : (N.C1 hs).degree ((N.C1 hs).endAt (N.bDel hs) (Fin.rev (Fin.rev (N.ib 0)))) = 2 := by
    rw [hR2, degree_contract_of_ne _ _ (hav 0) (hav 1), hdv]
  have hq₂ : 2 ≤ (N.C1 hs).degree ((N.C1 hs).endAt (N.bDel hs) (Fin.rev (N.ib 0))) := by
    rw [hK2]
    have : _ ≤ (N.C1 hs).degree ⟨N.yo 0, hyU⟩ + 1 := degree_le_contract (N.he₁ hs) (N.yo 0) hyU
    rw [hdel _ (N.yo_ne_u hs 0) (N.yo_ne_v hs 0)] at this
    omega
  have hC1 : Planarity.IsPlanar (N.C1 hs) :=
    Planarity.Claims.isPlanar_of_isPlanar_suppress (N.he₂ hs) hw₂ hq₂ hC2
  -- undo the suppression of `u`
  have hw₁ : (Planarity.deleteEdge G e₀).degree
      ((Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (Fin.rev (N.ia 0)))) = 2 := by
    rw [N.U1_eq hs, hdu]
  have hq₁ : 2 ≤ (Planarity.deleteEdge G e₀).degree
      ((Planarity.deleteEdge G e₀).endAt (N.aDel) (Fin.rev (N.ia 0))) := by
    show 2 ≤ (Planarity.deleteEdge G e₀).degree (N.xo 0)
    rw [hdel _ (N.xo_ne_u hs 0) (N.xo_ne_v hs 0)]; omega
  exact Planarity.Claims.isPlanar_of_isPlanar_suppress (N.he₁ hs) hw₁ hq₁ hC1

end EdgeNbhd

/-- **The descent step of the minimal counterexample.**  Let `G` be a simple `3`-edge-connected
cubic multigraph with `Δ(G) = 0`, such that every bridgeless cubic multigraph with fewer vertices
and `Δ = 0` is planar.  Then `G - e₀` is planar for every edge `e₀`. -/
theorem isPlanar_deleteEdge_of_gap {G : LoopMultigraph V E} (hcub : ∀ x, G.degree x = 3)
    (hs : Planarity.IsSimple G) (h3 : Planarity.IsThreeEdgeConnected G) (hgap : gap G = 0)
    (IH : ∀ (V' : Type u) (E' : Type v) [Fintype V'] [Fintype E'] [DecidableEq V']
      [DecidableEq E'] (G' : LoopMultigraph V' E'), Fintype.card V' < Fintype.card V →
      (∀ x, G'.degree x = 3) → G'.IsBridgeless → gap G' = 0 → Planarity.IsPlanar G')
    (e₀ : E) : Planarity.IsPlanar (Planarity.deleteEdge G e₀) := by
  obtain ⟨N⟩ := nonempty_edgeNbhd G hcub hs.1 e₀
  have hcH := N.cubic_descH hs hcub
  have hbH := N.bridgeless_descH hs h3
  have hdesc := N.gap_descent hs hcub h3
  have hnn := gap_nonneg _ hcH hbH
  have hφ : 0 < phi ^ 3 := pow_pos phi_pos 3
  have hH0 : gap (N.descH hs) = 0 := by
    rw [hgap] at hdesc
    nlinarith
  have hcard := N.card_descH hs
  exact N.isPlanar_deleteEdge_of_descH hs hcub
    (IH _ _ (N.descH hs) (by omega) hcH hbH hH0)

end GraphPuzzles.FlowPolynomial
