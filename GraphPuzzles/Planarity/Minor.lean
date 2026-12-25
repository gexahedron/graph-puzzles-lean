module

public import GraphPuzzles.Planarity.TwoSum

@[expose] public section

/-!
# Minors

A **minor model** of a loopless multigraph `K` in `G` assigns to each vertex `w` of `K` a nonempty
set of vertices of `G` (its *branch set*) inducing a connected subgraph, the branch sets being
disjoint, and to each edge of `K` a distinct edge of `G` between the corresponding branch sets
(Diestel, *Graph Theory*, §1.7).  Planarity is closed under minors: contract the edges inside the
branch sets one at a time, then `K` is a subgraph (Diestel, Proposition 4.4.1 for plane graphs).
Hence a multigraph with a `K₅` or a `K₃,₃` minor is not planar.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

section Model

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype W]
  [Fintype F]

/-- Adjacency inside a vertex set. -/
def AdjIn (G : LoopMultigraph V E) (S : V → Prop) (x y : V) : Prop :=
  S x ∧ S y ∧ ∃ e, G.endAt e 0 = x ∧ G.endAt e 1 = y

/-- A minor model of `K` in `G`. -/
structure MinorModel (K : LoopMultigraph W F) (G : LoopMultigraph V E) where
  /-- The branch set containing a vertex, if any. -/
  branch : V → Option W
  nonempty : ∀ w, ∃ v, branch v = some w
  connected : ∀ w a b, branch a = some w → branch b = some w →
    EqvGen (AdjIn G fun x ↦ branch x = some w) a b
  /-- The edge of `G` representing an edge of `K`. -/
  edge : F → E
  edge_injective : Function.Injective edge
  endMap : F → Fin 2 ≃ Fin 2
  edge_ends : ∀ f i, branch (G.endAt (edge f) (endMap f i)) = some (K.endAt f i)

theorem eq_of_eqvGen_of_forall {α : Type*} {r : α → α → Prop} (hno : ∀ x y, r x y → x = y)
    {a b : α} (h : EqvGen r a b) : a = b := by
  induction h with
  | rel x y hxy => exact hno x y hxy
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem exists_step_of_eqvGen {α : Type*} {r : α → α → Prop} {a b : α} (h : EqvGen r a b)
    (hab : a ≠ b) : ∃ x y, r x y ∧ x ≠ y := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  exact hab (eq_of_eqvGen_of_forall hno h)

/-- Mapping an `EqvGen` chain along a function. -/
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → EqvGen p (f a) (f b)) {x y : α} (hxy : EqvGen r x y) :
    EqvGen p (f x) (f y) := by
  have hp := EqvGen.equivalence p
  exact eqvGen_le_of_steps (p := fun a b ↦ EqvGen p (f a) (f b))
    ⟨fun _ ↦ hp.refl _, fun h ↦ hp.symm h, fun h1 h2 ↦ hp.trans h1 h2⟩ h hxy

variable {K : LoopMultigraph W F} {G : LoopMultigraph V E}

theorem MinorModel.branch_mergeVertex (M : MinorModel K G) {e : E}
    (he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0)) {w : W} (h0 : M.branch (G.endAt e 0) = some w)
    (h1 : M.branch (G.endAt e 1) = some w) (v : V) :
    M.branch (mergeVertex he v).1 = M.branch v := by
  unfold mergeVertex
  split_ifs with hv
  · rw [hv]; exact h0.trans h1.symm
  · rfl

/-- Contracting an edge inside a branch set keeps the minor model. -/
def MinorModel.contract (M : MinorModel K G) (hK : ∀ f, K.endAt f 0 ≠ K.endAt f 1) (e : E)
    (he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0)) (w : W) (h0 : M.branch (G.endAt e 0) = some w)
    (h1 : M.branch (G.endAt e 1) = some w) : MinorModel K (Planarity.contract G e 0 he) where
  branch v := M.branch v.1
  nonempty w' := by
    obtain ⟨v, hv⟩ := M.nonempty w'
    exact ⟨mergeVertex he v, by rw [M.branch_mergeVertex he h0 h1]; exact hv⟩
  connected w' a b ha hb := by
    have hc := M.connected w' a.1 b.1 ha hb
    have hfix : ∀ v : {x // x ≠ G.endAt e (Fin.rev 0)}, mergeVertex he v.1 = v := by
      intro v
      unfold mergeVertex
      rw [dite_eq_right v.2]
    rw [← hfix a, ← hfix b]
    refine eqvGen_map (mergeVertex he) (fun x y hxy ↦ ?_) hc
    obtain ⟨hx, hy, f, rfl, rfl⟩ := hxy
    by_cases hf : f = e
    · subst hf
      have : mergeVertex he (G.endAt f 1) = mergeVertex he (G.endAt f 0) := by
        unfold mergeVertex
        have h1' : G.endAt f 1 = G.endAt f (Fin.rev 0) := rfl
        rw [dite_eq_left h1', dite_eq_right he]
      rw [this]
      exact EqvGen.refl _
    · refine EqvGen.rel _ _ ⟨?_, ?_, ⟨f, hf⟩, rfl, rfl⟩
      · change M.branch (mergeVertex he _).1 = some w'
        rw [M.branch_mergeVertex he h0 h1]; exact hx
      · change M.branch (mergeVertex he _).1 = some w'
        rw [M.branch_mergeVertex he h0 h1]; exact hy
  edge f := ⟨M.edge f, by
    intro hfe
    apply hK f
    have hb : ∀ j, M.branch (G.endAt e j) = some w := by
      intro j; fin_cases j
      · exact h0
      · exact h1
    have k0 := M.edge_ends f 0
    have k1 := M.edge_ends f 1
    rw [hfe, hb] at k0 k1
    exact (Option.some_injective _ k0).symm.trans (Option.some_injective _ k1)⟩
  edge_injective f f' h := M.edge_injective (congrArg Subtype.val h)
  endMap := M.endMap
  edge_ends f i := by
    change M.branch (mergeVertex he _).1 = _
    rw [M.branch_mergeVertex he h0 h1]
    exact M.edge_ends f i

end Model

section Closed

universe u v

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]

theorem isPlanar_of_minorModel_aux (K : LoopMultigraph W F)
    (hK : ∀ f, K.endAt f 0 ≠ K.endAt f 1) :
    ∀ (n : ℕ) {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), Fintype.card V = n → IsPlanar G → MinorModel K G →
        IsPlanar K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ _ G hn hG M
  by_cases hsingle : ∀ a b w, M.branch a = some w → M.branch b = some w → a = b
  · classical
    let vm : W → V := fun w ↦ Classical.choose (M.nonempty w)
    have hvm : ∀ w, M.branch (vm w) = some w := fun w ↦ Classical.choose_spec (M.nonempty w)
    refine hG.of_embedding
      { vertexMap := vm
        vertexMap_injective := fun w w' h ↦ by
          have := hvm w
          rw [h, hvm w'] at this
          exact (Option.some_injective _ this).symm
        edgeMap := M.edge
        edgeMap_injective := M.edge_injective
        endMap := M.endMap
        map_endAt := fun f i ↦ hsingle _ _ (K.endAt f i) (hvm _) (M.edge_ends f i) }
  · simp only [not_forall] at hsingle
    obtain ⟨a, b, w, ha, hb, hab⟩ := hsingle
    obtain ⟨x, y, ⟨hx, hy, e, rfl, rfl⟩, hxy⟩ := exists_step_of_eqvGen (M.connected w a b ha hb) hab
    have hcard : Fintype.card {v // v ≠ G.endAt e (Fin.rev 0)} < n :=
      hn ▸ Fintype.card_subtype_lt (x := G.endAt e (Fin.rev 0)) (by simp)
    exact ih _ hcard _ rfl (hG.contract e 0 hxy) (M.contract hK e hxy w hx hy)

/-- **Planarity is closed under minors.** -/
theorem IsPlanar.of_minorModel {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {K : LoopMultigraph W F} {G : LoopMultigraph V E} (hG : IsPlanar G)
    (M : MinorModel K G) (hK : ∀ f, K.endAt f 0 ≠ K.endAt f 1) : IsPlanar K :=
  isPlanar_of_minorModel_aux K hK _ G rfl hG M

end Closed

/-- A multigraph with a `K₃,₃` minor is not planar. -/
theorem not_isPlanar_of_minor_K33 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} (M : MinorModel K33 G) : ¬ IsPlanar G :=
  fun h ↦ not_isPlanar_K33 (h.of_minorModel M (by unfold K33; decide))

/-- A multigraph with a `K₅` minor is not planar. -/
theorem not_isPlanar_of_minor_K5 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} (M : MinorModel K5 G) : ¬ IsPlanar G :=
  fun h ↦ not_isPlanar_K5 (h.of_minorModel M (by unfold K5; decide))

end GraphPuzzles.Planarity
