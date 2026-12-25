module

public import GraphPuzzles.FlowPolynomial.K33Flow
public import GraphPuzzles.FlowPolynomial.Wakelin
public import GraphPuzzles.Planarity.Claims

@[expose] public section

/-!
# Isomorphisms, degrees and bridges: tools for the equality case

* `EndpointIso.ofEnds`: an endpoint isomorphism from vertex and edge bijections that match the
  ends of every edge up to a reversal; `EndpointIso.comp`; transport of degrees, bridgelessness
  and `Δ` along isomorphisms; `mapEquiv`, a copy of a multigraph on other vertex and edge types.
* Degrees in glued multigraphs: `closeTwo` and the join of two multipoles.
* The planarity lane's `deleteEdge` and `contract`: degrees, and bridgelessness (contraction
  keeps it; deleting an edge of a `3`-edge-connected multigraph leaves a bridgeless one).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

set_option linter.unusedSectionVars false

section Iso

variable {V₁ E₁ V₂ E₂ V₃ E₃ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]
  [Fintype V₃] [Fintype E₃] [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
  [DecidableEq V₃] [DecidableEq E₃]
  {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂} {G₃ : LoopMultigraph V₃ E₃}

/-- The reversal of `Fin 2` selected by a flag. -/
def flipEquiv (b : Bool) : Fin 2 ≃ Fin 2 := if b then Fin.revPerm else Equiv.refl _

theorem flipEquiv_apply (b : Bool) (i : Fin 2) :
    flipEquiv b i = if b then Fin.rev i else i := by
  unfold flipEquiv; cases b <;> simp

/-- An endpoint isomorphism from bijections that match the ends of each edge up to a flip. -/
def EndpointIso.ofEnds (σ : V₁ ≃ V₂) (τ : E₁ ≃ E₂) (fl : E₁ → Bool)
    (h : ∀ e i, G₂.endAt (τ e) i = σ (G₁.endAt e (if fl e then Fin.rev i else i))) :
    EndpointIso G₁ G₂ where
  vertexEquiv := σ
  edgeEquiv := τ
  endEquiv e := flipEquiv (fl e)
  map_endAt e i := by
    rw [h, flipEquiv_apply]
    cases fl e <;> simp

/-- Composition of endpoint isomorphisms. -/
def EndpointIso.comp (f : EndpointIso G₁ G₂) (g : EndpointIso G₂ G₃) : EndpointIso G₁ G₃ where
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  edgeEquiv := f.edgeEquiv.trans g.edgeEquiv
  endEquiv e := (f.endEquiv e).trans (g.endEquiv (f.edgeEquiv e))
  map_endAt e i := by
    simp only [Equiv.trans_apply]
    rw [f.map_endAt, g.map_endAt]

theorem EndpointIso.degree_eq (f : EndpointIso G₁ G₂) (v : V₁) :
    G₂.degree (f.vertexEquiv v) = G₁.degree v :=
  degree_relabel (Relabel.ofEndpointIso f) f.vertexEquiv (fun _ ↦ rfl) v

theorem EndpointIso.cubic (f : EndpointIso G₁ G₂) (h : ∀ v, G₁.degree v = 3) :
    ∀ v, G₂.degree v = 3 := fun v ↦ by
  rw [← f.vertexEquiv.apply_symm_apply v, EndpointIso.degree_eq f]; exact h _

theorem endAt_flip_iff (G : LoopMultigraph V₁ E₁) (c : V₁ → Bool) (b : Bool) (e : E₁) :
    c (G.endAt e (if b then Fin.rev 0 else 0)) = c (G.endAt e (if b then Fin.rev 1 else 1)) ↔
      c (G.endAt e 0) = c (G.endAt e 1) := by
  cases b
  · rfl
  · show c (G.endAt e (Fin.rev 0)) = c (G.endAt e (Fin.rev 1)) ↔ _
    exact eq_comm

/-- A relabelling carries bridgeless multigraphs to bridgeless multigraphs. -/
theorem bridgeless_of_relabel (R : Relabel G₁ G₂) (h : G₁.IsBridgeless) : G₂.IsBridgeless := by
  intro e c hc
  have key : ∀ f, c (G₂.endAt (R.edge f) 0) = c (G₂.endAt (R.edge f) 1) ↔
      (c ∘ R.vert) (G₁.endAt f 0) = (c ∘ R.vert) (G₁.endAt f 1) := by
    intro f
    rw [R.endAt_edge, R.endAt_edge]
    exact endAt_flip_iff G₁ (c ∘ R.vert) (R.flip f) f
  have h1 := h (R.edge.symm e) (c ∘ R.vert) fun f hf ↦ (key f).mp (hc _ fun h' ↦ hf (by
    rw [← h', Equiv.symm_apply_apply]))
  have h2 := (key _).mpr h1
  rwa [Equiv.apply_symm_apply] at h2

theorem EndpointIso.bridgeless (f : EndpointIso G₁ G₂) (h : G₁.IsBridgeless) :
    G₂.IsBridgeless :=
  bridgeless_of_relabel (Relabel.ofEndpointIso f) h

theorem EndpointIso.gap_eq (f : EndpointIso G₁ G₂) : gap G₁ = gap G₂ :=
  gap_eq_of_relabel (Relabel.ofEndpointIso f)

/-- A copy of `G` on other vertex and edge types. -/
def mapEquiv (G : LoopMultigraph V₁ E₁) (σ : V₁ ≃ V₂) (τ : E₁ ≃ E₂) : LoopMultigraph V₂ E₂ :=
  ⟨fun e i ↦ σ (G.endAt (τ.symm e) i)⟩

/-- `G` is isomorphic to its copy. -/
def isoMapEquiv (G : LoopMultigraph V₁ E₁) (σ : V₁ ≃ V₂) (τ : E₁ ≃ E₂) :
    EndpointIso G (mapEquiv G σ τ) :=
  EndpointIso.ofEnds σ τ (fun _ ↦ false) fun e i ↦ by simp [mapEquiv]

end Iso

/-! ### Degrees in glued multigraphs -/

section Glue

universe uV uE uD uW uF

variable {V : Type uV} {E : Type uE} {D : Type uD} {W : Type uW} {F : Type uF}
variable [Fintype V] [Fintype E] [Fintype D] [Fintype W] [Fintype F] [DecidableEq V]
  [DecidableEq E] [DecidableEq D] [DecidableEq W] [DecidableEq F]

theorem place_eq_inr (p : D → V) (x : D ⊕ W) (w : W) :
    place p x = Sum.inr w ↔ x = Sum.inr w := by
  rcases x with d | w' <;> simp [place]

theorem degree_glue_inr (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (w : W) :
    (glue K p r).degree (Sum.inr w) = ∑ f, ∑ i : Fin 2, if r f i = Sum.inr w then 1 else 0 := by
  rw [degree_eq_sum, Fintype.sum_sum_type]
  simp only [glue_inl, glue_inr, reduceCtorEq, ite_false, Finset.sum_const_zero, zero_add,
    place_eq_inr]

theorem degree_closeTwo_inl (G : LoopMultigraph V E) (att : Fin 2 → V) (v : V) :
    (closeTwo G att).degree (Sum.inl v) = mdeg G att v := by
  rw [degree_glue_inl]
  unfold mdeg
  simp only [Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, rZ_zero, rZ_one,
    place_inl, Sum.inl.injEq]

theorem degree_join_inl {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E'] (G : LoopMultigraph V E) (att : D → V) (G' : LoopMultigraph V' E')
    (att' : D → V') (v : V) :
    (glue G att (rJoin G' att')).degree (Sum.inl v) = mdeg G att v := by
  rw [degree_glue_inl, Fintype.sum_sum_type]
  simp [mdeg, place, Fin.sum_univ_two, rJoin]

theorem degree_join_inr {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E'] (G : LoopMultigraph V E) (att : D → V) (G' : LoopMultigraph V' E')
    (att' : D → V') (w : V') :
    (glue G att (rJoin G' att')).degree (Sum.inr w) = mdeg G' att' w := by
  rw [degree_glue_inr, Fintype.sum_sum_type, mdeg, degree_eq_sum]
  simp [Fin.sum_univ_two, rJoin]

end Glue

/-! ### The planarity lane's deletion and contraction -/

section PlanarOps

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

theorem degree_deleteEdge_add (G : LoopMultigraph V E) (e : E) (x : V) :
    (Planarity.deleteEdge G e).degree x + ∑ i : Fin 2, (if G.endAt e i = x then 1 else 0) =
      G.degree x := by
  rw [degree_eq_sum, degree_eq_sum G, sum_split_ne _ e, add_comm]
  rfl

theorem degree_deleteEdge_of_ne (G : LoopMultigraph V E) (e : E) (x : V)
    (h0 : G.endAt e 0 ≠ x) (h1 : G.endAt e 1 ≠ x) :
    (Planarity.deleteEdge G e).degree x = G.degree x := by
  have := degree_deleteEdge_add G e x
  rw [Fin.sum_univ_two, ite_eq_right h0, ite_eq_right h1] at this
  exact this

theorem degree_deleteEdge_end (G : LoopMultigraph V E) (e : E) (he : G.endAt e 0 ≠ G.endAt e 1)
    (i : Fin 2) : (Planarity.deleteEdge G e).degree (G.endAt e i) + 1 = G.degree (G.endAt e i) := by
  have := degree_deleteEdge_add G e (G.endAt e i)
  rcases fin2_cases i with rfl | rfl
  · rwa [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right (Ne.symm he)] at this
  · rwa [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right he] at this

theorem mergeVertex_eq_self {e : E} {i : Fin 2} (he : G.endAt e i ≠ G.endAt e (Fin.rev i))
    {y : V} (hy : y ≠ G.endAt e (Fin.rev i)) (w : V) (hyi : y ≠ G.endAt e i) :
    Planarity.mergeVertex he w = ⟨y, hy⟩ ↔ w = y := by
  unfold Planarity.mergeVertex
  by_cases hw : w = G.endAt e (Fin.rev i)
  · simp only [hw, dite_true, Subtype.mk.injEq]
    exact ⟨fun h ↦ absurd h.symm hyi, fun h ↦ absurd h.symm hy⟩
  · simp [hw]

theorem degree_contract_of_ne {e : E} {i : Fin 2} (he : G.endAt e i ≠ G.endAt e (Fin.rev i))
    (y : V) (h0 : y ≠ G.endAt e 0) (h1 : y ≠ G.endAt e 1) (hy : y ≠ G.endAt e (Fin.rev i)) :
    (Planarity.contract G e i he).degree ⟨y, hy⟩ = G.degree y := by
  have hyi : y ≠ G.endAt e i := by rcases fin2_cases i with rfl | rfl <;> assumption
  rw [degree_eq_sum, degree_eq_sum G, sum_split_ne _ e]
  simp only [Fin.sum_univ_two, Ne.symm h0, Ne.symm h1, ite_false, add_zero, zero_add]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Planarity.contract, mergeVertex_eq_self he hy _ hyi]

theorem degree_le_contract {e : E} {i : Fin 2} (he : G.endAt e i ≠ G.endAt e (Fin.rev i))
    (y : V) (hy : y ≠ G.endAt e (Fin.rev i)) :
    G.degree y ≤ (Planarity.contract G e i he).degree ⟨y, hy⟩ + 1 := by
  rw [degree_eq_sum (Planarity.contract G e i he), degree_eq_sum G, sum_split_ne _ e]
  have hmerge : ∀ w, w = y → Planarity.mergeVertex he w = ⟨y, hy⟩ := by
    rintro w rfl
    unfold Planarity.mergeVertex
    simp [hy]
  have hle : ∑ x : {x // x ≠ e}, ∑ j : Fin 2, (if G.endAt x.1 j = y then 1 else 0) ≤
      ∑ x : {x // x ≠ e}, ∑ j : Fin 2,
        (if (Planarity.contract G e i he).endAt x j = ⟨y, hy⟩ then 1 else 0) := by
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : G.endAt x.1 j = y
    · simp [h, Planarity.contract, hmerge y rfl]
    · simp [h]
  have hone : ∑ j : Fin 2, (if G.endAt e j = y then 1 else 0) ≤ 1 := by
    have hne : G.endAt e 0 ≠ G.endAt e 1 := by
      rcases fin2_cases i with rfl | rfl
      · exact he
      · exact fun h ↦ he h.symm
    simp only [Fin.sum_univ_two]
    by_cases h0 : G.endAt e 0 = y
    · have : G.endAt e 1 ≠ y := fun h1 ↦ hne (h0.trans h1.symm)
      simp [h0, this]
    · split_ifs <;> simp
  omega

/-- Contraction keeps a multigraph bridgeless. -/
theorem bridgeless_contract {e : E} {i : Fin 2} (he : G.endAt e i ≠ G.endAt e (Fin.rev i))
    (hG : G.IsBridgeless) : (Planarity.contract G e i he).IsBridgeless := by
  intro h c hc
  refine hG h.1 (fun x ↦ c (Planarity.mergeVertex he x)) fun f hf ↦ ?_
  by_cases hfe : f = e
  · subst hfe
    congr 1
    rw [Planarity.mergeVertex_eq_iff]
    rcases fin2_cases i with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact hc ⟨f, hfe⟩ fun h' ↦ hf (congrArg Subtype.val h')

/-- Deleting an edge of a `3`-edge-connected multigraph leaves a bridgeless multigraph. -/
theorem bridgeless_deleteEdge (h3 : Planarity.IsThreeEdgeConnected G) (e : E) :
    (Planarity.deleteEdge G e).IsBridgeless := by
  intro h c hc
  exact h3 e h.1 c (fun g hge hgh ↦ hc ⟨g, hge⟩ fun h' ↦ hgh (congrArg Subtype.val h')) _ _

end PlanarOps

end GraphPuzzles.FlowPolynomial
