module

public import GraphPuzzles.FlowPolynomial.Cycles
public import GraphPuzzles.FlowPolynomial.Evaluator

@[expose] public section

/-!
# Gluing a local piece to a graph with terminals

A graph `K` on `V` with terminals `p : D → V` is glued to a *local piece*: new vertices `W` and new
edges `F`, whose ends `r f i : D ⊕ W` are either terminals of `K` or new vertices.  The result
`glue K p r` lives on `V ⊕ W` with edges `E ⊕ F`.

Deletion, contraction and loop removal of an internal edge of `K` commute with gluing
(`flowPoly_glue_delete_contract`, `flowPoly_glue_loop`, and the corresponding statements for the
cycle rank `b₁`).  We also record a criterion for relabelling a graph to the graph of an edge
list (`Relabel.ofLeftInverse`) and the identification of the flow polynomial of an edge list by
finitely many evaluations (`flowPoly_listGraph_eq`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

universe uV uE uD uW uF

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} {D : Type uD} {W : Type uW} {F : Type uF}
variable [Fintype V] [Fintype E] [Fintype W] [Fintype F] [DecidableEq V] [DecidableEq E]
  [DecidableEq W] [DecidableEq F]

/-- Where an end of a local edge lies. -/
def place (p : D → V) : D ⊕ W → V ⊕ W := Sum.elim (fun d ↦ Sum.inl (p d)) Sum.inr

/-- Gluing a local piece to `K` along the terminals `p`. -/
def glue (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) :
    LoopMultigraph (V ⊕ W) (E ⊕ F) :=
  ⟨fun x i ↦ match x with
    | Sum.inl e => Sum.inl (K.endAt e i)
    | Sum.inr f => place p (r f i)⟩

@[simp] theorem glue_inl (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (e : E)
    (i : Fin 2) : (glue K p r).endAt (Sum.inl e) i = Sum.inl (K.endAt e i) := rfl

@[simp] theorem glue_inr (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (f : F)
    (i : Fin 2) : (glue K p r).endAt (Sum.inr f) i = place p (r f i) := rfl

/-- The edges other than `inl e`. -/
def glueEdgeEquiv (e : E) : {x : E ⊕ F // x ≠ Sum.inl e} ≃ {y : E // y ≠ e} ⊕ F where
  toFun x := match x with
    | ⟨Sum.inl y, h⟩ => Sum.inl ⟨y, fun h' ↦ h (by rw [h'])⟩
    | ⟨Sum.inr f, _⟩ => Sum.inr f
  invFun y := match y with
    | Sum.inl y => ⟨Sum.inl y.1, fun h ↦ y.2 (Sum.inl_injective h)⟩
    | Sum.inr f => ⟨Sum.inr f, Sum.inr_ne_inl⟩
  left_inv x := by
    rcases x with ⟨x | x, h⟩ <;> rfl
  right_inv y := by
    rcases y with y | y <;> rfl

theorem glueEdgeEquiv_symm_inl (e : E) (y : {y : E // y ≠ e}) :
    ((glueEdgeEquiv (F := F) e).symm (Sum.inl y)).1 = Sum.inl y.1 := rfl

theorem glueEdgeEquiv_symm_inr (e : E) (f : F) :
    ((glueEdgeEquiv (F := F) e).symm (Sum.inr f)).1 = Sum.inr f := rfl

/-- Deleting an internal edge commutes with gluing. -/
def glueDeleteRelabel (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (e : E) :
    Relabel (glue (deleteEdge K e) p r) (deleteEdge (glue K p r) (Sum.inl e)) :=
  Relabel.ofEdgeEquiv (glueEdgeEquiv e).symm fun x i ↦ by
    rcases x with y | f
    · rfl
    · rfl

theorem contractVertex_glue_inl (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W)
    (e : E) (v : V) :
    contractVertex (glue K p r) (Sum.inl e) (Sum.inl v) = Sum.inl (contractVertex K e v) := by
  unfold contractVertex
  simp only [glue_inl, Sum.inl.injEq]
  split_ifs <;> rfl

theorem contractVertex_glue_inr (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W)
    (e : E) (w : W) : contractVertex (glue K p r) (Sum.inl e) (Sum.inr w) = Sum.inr w := by
  unfold contractVertex
  simp

/-- Contracting an internal edge commutes with gluing. -/
def glueContractRelabel (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (e : E) :
    Relabel (glue (contractEdge K e) (fun d ↦ contractVertex K e (p d)) r)
      (contractEdge (glue K p r) (Sum.inl e)) :=
  Relabel.ofEdgeEquiv (glueEdgeEquiv e).symm fun x i ↦ by
    rcases x with y | f
    · change contractVertex (glue K p r) (Sum.inl e) (Sum.inl (K.endAt y.1 i)) = _
      rw [contractVertex_glue_inl]; rfl
    · change contractVertex (glue K p r) (Sum.inl e) (place p (r f i)) = place _ (r f i)
      rcases r f i with d | w
      · exact contractVertex_glue_inl K p r e (p d)
      · exact contractVertex_glue_inr K p r e w

theorem flowPoly_glue_delete_contract (K : LoopMultigraph V E) (p : D → V)
    (r : F → Fin 2 → D ⊕ W) (e : E) (he : K.endAt e 0 ≠ K.endAt e 1) :
    flowPoly (glue K p r) = flowPoly (glue (contractEdge K e) (fun d ↦ contractVertex K e (p d)) r) -
      flowPoly (glue (deleteEdge K e) p r) := by
  rw [flowPoly_delete_contract (glue K p r) (Sum.inl e) (by simpa using he),
    flowPoly_eq_of_relabel (glueDeleteRelabel K p r e),
    flowPoly_eq_of_relabel (glueContractRelabel K p r e)]

theorem flowPoly_glue_loop (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (e : E)
    (he : K.endAt e 0 = K.endAt e 1) :
    flowPoly (glue K p r) = (X - 1) * flowPoly (glue (deleteEdge K e) p r) := by
  rw [flowPoly_loop (glue K p r) (Sum.inl e) (by simpa using he),
    flowPoly_eq_of_relabel (glueDeleteRelabel K p r e)]

theorem b1_glue_contract (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (e : E)
    (he : K.endAt e 0 ≠ K.endAt e 1) :
    b1 (glue (contractEdge K e) (fun d ↦ contractVertex K e (p d)) r) = b1 (glue K p r) := by
  rw [b1_eq_of_relabel (glueContractRelabel K p r e)]
  exact b1_contract _ _ (by simpa using he)

theorem b1_glue_delete_add_one (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W)
    (e : E) (h : ∃ z : E ⊕ F → F₂, IsFlow (glue K p r) z ∧ z (Sum.inl e) = 1) :
    b1 (glue (deleteEdge K e) p r) + 1 = b1 (glue K p r) := by
  rw [b1_eq_of_relabel (glueDeleteRelabel K p r e)]
  exact b1_delete_add_one _ _ h

theorem b1_glue_loop (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (e : E)
    (he : K.endAt e 0 = K.endAt e 1) :
    b1 (glue (deleteEdge K e) p r) + 1 = b1 (glue K p r) := by
  rw [b1_eq_of_relabel (glueDeleteRelabel K p r e)]
  exact b1_loop _ _ (by simpa using he)

/-! ### Relabelling onto an edge list -/

/-- A relabelling with the identity orientation, whose vertex map has a left inverse on the ends
of edges. -/
def Relabel.ofLeftInverse {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'} (τ : E ≃ E') (σ : V → V') (ψ : V' → V)
    (hψ : ∀ e i, ψ (σ (G.endAt e i)) = G.endAt e i)
    (h : ∀ e i, G'.endAt (τ e) i = σ (G.endAt e i)) : Relabel G G' where
  edge := τ
  vert := σ
  flip := fun _ ↦ false
  endAt_edge e i := by simpa using h e i
  inj e i e' i' hσ := by rw [← hψ e i, ← hψ e' i', hσ]

/-- The flow polynomial of an edge list from its values at `0, 1, …, |E|`. -/
theorem flowPoly_listGraph_eq {n : ℕ} (L : List (ℕ × ℕ)) (hL : Valid n L) (P : Polynomial ℤ)
    (g : ℤ → ℤ) (hg : ∀ x, P.eval x = g x) (hdeg : P.natDegree ≤ L.length)
    (hev : (List.range (L.length + 1)).map (fun i : ℕ ↦ fpEvalF (i : ℤ) L.length L) =
      (List.range (L.length + 1)).map (fun i : ℕ ↦ g i)) :
    flowPoly (listGraph n L hL) = P := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (L.length + 1) ↦ ((i : ℕ) : ℤ))
    (fun a b h ↦ Fin.ext (by simpa using h)) (fun i ↦ ?_) ?_
  · rw [eval_flowPoly_listGraph', hg]
    exact List.map_inj_left.mp hev i (List.mem_range.mpr i.2)
  · have := natDegree_flowPoly_le (listGraph n L hL)
    simp only [Fintype.card_fin] at this ⊢
    omega

end GraphPuzzles.FlowPolynomial
