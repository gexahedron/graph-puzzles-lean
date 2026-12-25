module

public import GraphPuzzles.Planarity.Rotation
public import GraphPuzzles.Graph.LoopMultigraphIso

@[expose] public section

/-!
# Closure properties of planarity: subgraphs, isomorphisms, components

* `isPlanar_of_map` transfers a planar combinatorial map to a planar rotation system along an
  identification of darts.
* `IsPlanar.of_embedding`: a multigraph that embeds into a planar multigraph (injective on
  vertices and edges, ends preserved up to reversal) is planar.  Isomorphism invariance and
  closure under deleting edges and vertices are special cases.
* `isPlanar_iff_induce`: if a vertex set is a union of components, the multigraph is planar iff
  both the part on the set and the part on its complement are planar.  Hence a multigraph is
  planar iff all of its components are.
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

/-- Every permutation of `Fin 2` commutes with reversal. -/
theorem perm_fin_two_rev (p : Fin 2 ≃ Fin 2) (i : Fin 2) : p (Fin.rev i) = Fin.rev (p i) := by
  have key : ∀ x y : Fin 2, x ≠ y → x = Fin.rev y := by decide
  apply key
  intro h
  have := p.injective h
  revert this
  fin_cases i <;> decide

section Transfer

variable {V E D : Type*} [Fintype V] [Fintype E] [Fintype D]

/-- Transfer a planar map on darts `D` to a planar rotation system of `G`, along an identification
of the half-edges of `G` with `D` that carries end reversal to the edge involution. -/
theorem isPlanar_of_map (G : LoopMultigraph V E) (σ α : Perm D) (hp : IsPlanarMap σ α)
    (ε : HalfEdge E ≃ D) (hα : ∀ h, ε (endFlip E h) = α (ε h))
    (hvert : ∀ h, G.vertex (ε.symm (σ (ε h))) = G.vertex h)
    (hcyc : ∀ h h', G.vertex h = G.vertex h' → σ.SameCycle (ε h) (ε h')) : IsPlanar G := by
  rw [isPlanar_iff_map]
  refine ⟨⟨ε.symm.permCongr σ, fun h ↦ by simpa using hvert h, fun h h' hh ↦ ?_⟩, ?_⟩
  · have := (sameCycle_permCongr_iff ε.symm σ (ε h) (ε h')).mpr (hcyc h h' hh)
    simpa using this
  · have hflip : endFlip E = ε.symm.permCongr α := by
      refine Equiv.ext fun h ↦ ?_
      simp only [permCongr_apply, symm_symm]
      rw [← hα, symm_apply_apply]
    simp only
    rw [hflip, isPlanarMap_permCongr_iff]
    exact hp

end Transfer

/-! ### Embeddings -/

section Embedding

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [Fintype V₂] [Fintype E₂]

/-- An embedding of `H` into `G` as a subgraph: injective on vertices and on edges, mapping the
ends of each edge to the ends of its image (possibly reversed). -/
structure SubgraphEmbedding (H : LoopMultigraph V₁ E₁) (G : LoopMultigraph V₂ E₂) where
  vertexMap : V₁ → V₂
  vertexMap_injective : Function.Injective vertexMap
  edgeMap : E₁ → E₂
  edgeMap_injective : Function.Injective edgeMap
  endMap : E₁ → Fin 2 ≃ Fin 2
  map_endAt : ∀ e i, vertexMap (H.endAt e i) = G.endAt (edgeMap e) (endMap e i)

/-- Subgraphs of planar multigraphs are planar. -/
theorem IsPlanar.of_embedding [DecidableEq E₂] {H : LoopMultigraph V₁ E₁}
    {G : LoopMultigraph V₂ E₂} (hG : IsPlanar G) (f : SubgraphEmbedding H G) : IsPlanar H := by
  classical
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  let S : HalfEdge E₂ → Prop := fun h ↦ h.1 ∈ Set.range f.edgeMap
  let L : List (HalfEdge E₂) := (Finset.univ.filter fun h ↦ ¬ S h).toList
  have hL : ∀ h, h ∈ L ↔ ¬ S h := by intro h; simp [L]
  let σ := spliceList ρ.rot L
  have hσfix : ∀ h, ¬ S h → σ h = h := fun h hh ↦ spliceList_apply_mem _ L h ((hL h).mpr hh)
  have hσS : ∀ h, S (σ h) ↔ S h := by
    intro h
    by_cases hh : S h
    · refine iff_of_true ?_ hh
      by_contra hn
      have h2 := σ.injective (hσfix _ hn)
      rw [h2] at hn
      exact hn hh
    · rw [hσfix h hh]
  have hαS : ∀ h, S (endFlip E₂ h) ↔ S h := fun h ↦ Iff.rfl
  have hplanar : IsPlanarMap σ (endFlip E₂) := isPlanarMap_spliceList endFlip_endFlip hρ L
  have hres := ((isPlanarMap_iff_restrict S endFlip_endFlip hσS hαS).mp hplanar).1
  -- identify the half-edges of `H` with the half-edges of `G` on the image edges
  let ε₀ : HalfEdge E₁ → {h : HalfEdge E₂ // S h} := fun h ↦
    ⟨(f.edgeMap h.1, f.endMap h.1 h.2), ⟨h.1, rfl⟩⟩
  have hε₀ : Function.Bijective ε₀ := by
    constructor
    · rintro ⟨e, i⟩ ⟨e', i'⟩ hh
      have hpair : (f.edgeMap e, f.endMap e i) = (f.edgeMap e', f.endMap e' i') :=
        congrArg Subtype.val hh
      have he := f.edgeMap_injective (congrArg Prod.fst hpair)
      subst e'
      exact Prod.ext rfl ((f.endMap e).injective (congrArg Prod.snd hpair))
    · rintro ⟨⟨e₂, j⟩, e, he⟩
      simp only at he
      subst he
      exact ⟨(e, (f.endMap e).symm j), by simp [ε₀]⟩
  let ε := Equiv.ofBijective ε₀ hε₀
  have hεv : ∀ h, f.vertexMap (H.vertex h) = G.vertex (ε h).1 := fun h ↦ f.map_endAt h.1 h.2
  refine isPlanar_of_map H _ _ hres ε ?_ ?_ ?_
  · intro h
    apply Subtype.ext
    change (f.edgeMap h.1, f.endMap h.1 (Fin.rev h.2)) =
      (f.edgeMap h.1, Fin.rev (f.endMap h.1 h.2))
    rw [perm_fin_two_rev]
  · intro h
    apply f.vertexMap_injective
    rw [hεv, apply_symm_apply]
    simp only [Perm.subtypePerm_apply]
    rw [spliceList_invariant ρ.rot L G.vertex ρ.vertex_rot, ← hεv]
  · intro h h' hh
    rw [Perm.sameCycle_subtypePerm]
    have hu : (ε h).1 ∉ L := fun hm ↦ (hL _).mp hm (ε h).2
    have hw : (ε h').1 ∉ L := fun hm ↦ (hL _).mp hm (ε h').2
    rw [sameCycle_spliceList_iff _ L hu hw]
    apply ρ.sameCycle
    rw [← hεv, ← hεv, hh]

/-- An endpoint isomorphism is a subgraph embedding. -/
def SubgraphEmbedding.ofIso [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂} (f : EndpointIso G₁ G₂) :
    SubgraphEmbedding G₁ G₂ where
  vertexMap := f.vertexEquiv
  vertexMap_injective := f.vertexEquiv.injective
  edgeMap := f.edgeEquiv
  edgeMap_injective := f.edgeEquiv.injective
  endMap := f.endEquiv
  map_endAt := f.map_endAt

/-- Planarity is invariant under endpoint isomorphisms. -/
theorem IsPlanar.of_iso [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂} (h : IsPlanar G₁)
    (f : EndpointIso G₁ G₂) : IsPlanar G₂ :=
  h.of_embedding (SubgraphEmbedding.ofIso f.symm)

theorem isPlanar_congr [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {G₁ : LoopMultigraph V₁ E₁} {G₂ : LoopMultigraph V₂ E₂} (f : EndpointIso G₁ G₂) :
    IsPlanar G₁ ↔ IsPlanar G₂ :=
  ⟨fun h ↦ h.of_iso f, fun h ↦ h.of_iso f.symm⟩

end Embedding

/-! ### Edge deletion -/

section Delete

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The spanning subgraph on an edge set. -/
def restrictEdges (G : LoopMultigraph V E) (F : Finset E) : LoopMultigraph V {e // e ∈ F} :=
  ⟨fun e i ↦ G.endAt e.1 i⟩

/-- Deleting an edge. -/
def deleteEdge (G : LoopMultigraph V E) (e : E) : LoopMultigraph V {f // f ≠ e} :=
  ⟨fun f i ↦ G.endAt f.1 i⟩

theorem IsPlanar.restrictEdges {G : LoopMultigraph V E} (h : IsPlanar G) (F : Finset E) :
    IsPlanar (restrictEdges G F) :=
  h.of_embedding
    { vertexMap := id
      vertexMap_injective := Function.injective_id
      edgeMap := Subtype.val
      edgeMap_injective := Subtype.val_injective
      endMap := fun _ ↦ Equiv.refl _
      map_endAt := fun _ _ ↦ rfl }

theorem IsPlanar.deleteEdge {G : LoopMultigraph V E} (h : IsPlanar G) (e : E) :
    IsPlanar (deleteEdge G e) :=
  h.of_embedding
    { vertexMap := id
      vertexMap_injective := Function.injective_id
      edgeMap := Subtype.val
      edgeMap_injective := Subtype.val_injective
      endMap := fun _ ↦ Equiv.refl _
      map_endAt := fun _ _ ↦ rfl }

end Delete

/-! ### Unions of components -/

section Induce

variable {V E : Type*} [Fintype V] [Fintype E]

/-- A vertex set closed under the edges, that is, a union of connected components. -/
def IsClosedSet (G : LoopMultigraph V E) (W : V → Prop) : Prop :=
  ∀ e, W (G.endAt e 0) ↔ W (G.endAt e 1)

theorem IsClosedSet.endAt {G : LoopMultigraph V E} {W : V → Prop} (hW : IsClosedSet G W)
    {e : E} (he : W (G.endAt e 0)) (i : Fin 2) : W (G.endAt e i) := by
  fin_cases i
  · exact he
  · exact (hW e).mp he

theorem IsClosedSet.compl {G : LoopMultigraph V E} {W : V → Prop} (hW : IsClosedSet G W) :
    IsClosedSet G fun v ↦ ¬ W v := fun e ↦ not_congr (hW e)

/-- The part of a multigraph on a union of components. -/
def induce (G : LoopMultigraph V E) (W : V → Prop) [DecidablePred W] (hW : IsClosedSet G W) :
    LoopMultigraph {v // W v} {e // W (G.endAt e 0)} :=
  ⟨fun e i ↦ ⟨G.endAt e.1 i, hW.endAt e.2 i⟩⟩

variable [DecidableEq E]

/-- The part on a union of components embeds in the multigraph. -/
def induceEmbedding (G : LoopMultigraph V E) (W : V → Prop) [DecidablePred W]
    (hW : IsClosedSet G W) : SubgraphEmbedding (induce G W hW) G where
  vertexMap := Subtype.val
  vertexMap_injective := Subtype.val_injective
  edgeMap := Subtype.val
  edgeMap_injective := Subtype.val_injective
  endMap := fun _ ↦ Equiv.refl _
  map_endAt := fun _ _ ↦ rfl

/-- Half-edges of the part on `W` are the half-edges of the multigraph at vertices of `W`. -/
def induceHalfEdgeEquiv (G : LoopMultigraph V E) (W : V → Prop) (hW : IsClosedSet G W) :
    HalfEdge {e // W (G.endAt e 0)} ≃ {h : HalfEdge E // W (G.vertex h)} where
  toFun h := ⟨(h.1.1, h.2), hW.endAt h.1.2 h.2⟩
  invFun h := (⟨h.1.1, by
    have := h.2
    change W (G.endAt h.1.1 h.1.2) at this
    rcases h with ⟨⟨e, i⟩, hi⟩
    fin_cases i
    · exact hi
    · exact (hW e).mpr hi⟩, h.1.2)
  left_inv h := rfl
  right_inv h := rfl

/-- **Gluing along components.** If `W` is a union of components, `G` is planar iff its parts
on `W` and on the complement of `W` are planar. -/
theorem isPlanar_iff_induce (G : LoopMultigraph V E) (W : V → Prop) [DecidablePred W]
    (hW : IsClosedSet G W) :
    IsPlanar G ↔ IsPlanar (induce G W hW) ∧ IsPlanar (induce G (fun v ↦ ¬ W v) hW.compl) := by
  classical
  constructor
  · intro h
    exact ⟨h.of_embedding (induceEmbedding G W hW),
      h.of_embedding (induceEmbedding G _ hW.compl)⟩
  rintro ⟨h₁, h₂⟩
  obtain ⟨ρ₁, hρ₁⟩ := isPlanar_iff_map.mp h₁
  obtain ⟨ρ₂, hρ₂⟩ := isPlanar_iff_map.mp h₂
  set ε₁ := induceHalfEdgeEquiv G W hW
  set ε₂ := induceHalfEdgeEquiv G (fun v ↦ ¬ W v) hW.compl
  let S : HalfEdge E → Prop := fun h ↦ W (G.vertex h)
  let σ : Perm (HalfEdge E) := Perm.subtypeCongr (p := S) (ε₁.permCongr ρ₁.rot)
    (ε₂.permCongr ρ₂.rot)
  have hσ₁ : ∀ (h : HalfEdge E) (hh : S h), σ h = (ε₁ (ρ₁.rot (ε₁.symm ⟨h, hh⟩))).1 := by
    intro h hh
    simp [σ, Perm.subtypeCongr.left_apply _ _ hh]
  have hσ₂ : ∀ (h : HalfEdge E) (hh : ¬ S h), σ h = (ε₂ (ρ₂.rot (ε₂.symm ⟨h, hh⟩))).1 := by
    intro h hh
    simp [σ, Perm.subtypeCongr.right_apply _ _ hh]
  have hv₁ : ∀ (h : HalfEdge E) (hh : S h), G.vertex (σ h) = G.vertex h := by
    intro h hh
    rw [hσ₁ h hh]
    have := ρ₁.vertex_rot (ε₁.symm ⟨h, hh⟩)
    exact congrArg Subtype.val this
  have hv₂ : ∀ (h : HalfEdge E) (hh : ¬ S h), G.vertex (σ h) = G.vertex h := by
    intro h hh
    rw [hσ₂ h hh]
    have := ρ₂.vertex_rot (ε₂.symm ⟨h, hh⟩)
    exact congrArg Subtype.val this
  have hv : ∀ h, G.vertex (σ h) = G.vertex h := fun h ↦
    if hh : S h then hv₁ h hh else hv₂ h hh
  have hσS : ∀ h, S (σ h) ↔ S h := fun h ↦ by
    change W (G.vertex (σ h)) ↔ W (G.vertex h)
    rw [hv]
  have hαS : ∀ h, S (endFlip E h) ↔ S h := fun h ↦ by
    rcases h with ⟨e, i⟩
    fin_cases i
    · exact (hW e).symm
    · exact hW e
  have hres₁ : σ.subtypePerm hσS = ε₁.permCongr ρ₁.rot := by
    refine Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext ?_
    simp [hσ₁ h hh]
  have hres₂ : σ.subtypePerm (p := fun x ↦ ¬ S x) (fun x ↦ not_congr (hσS x)) =
      ε₂.permCongr ρ₂.rot := by
    refine Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext ?_
    simp [hσ₂ h hh]
  have hflip₁ : (endFlip E).subtypePerm hαS = ε₁.permCongr (endFlip _) := by
    exact Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext rfl
  have hflip₂ : (endFlip E).subtypePerm (p := fun x ↦ ¬ S x) (fun x ↦ not_congr (hαS x)) =
      ε₂.permCongr (endFlip _) := by
    exact Equiv.ext fun ⟨h, hh⟩ ↦ Subtype.ext rfl
  have hsc : ∀ h h', G.vertex h = G.vertex h' → σ.SameCycle h h' := by
    intro h h' hhv
    by_cases hh : S h
    · have hh' : S h' := by change W (G.vertex h'); rw [← hhv]; exact hh
      have key := (sameCycle_permCongr_iff ε₁ ρ₁.rot (ε₁.symm ⟨h, hh⟩)
        (ε₁.symm ⟨h', hh'⟩)).mpr (ρ₁.sameCycle _ _ (Subtype.ext hhv))
      simp only [apply_symm_apply] at key
      rw [← hres₁] at key
      exact Perm.sameCycle_subtypePerm.mp key
    · have hh' : ¬ S h' := by change ¬ W (G.vertex h'); rw [← hhv]; exact hh
      have key := (sameCycle_permCongr_iff ε₂ ρ₂.rot (ε₂.symm ⟨h, hh⟩)
        (ε₂.symm ⟨h', hh'⟩)).mpr (ρ₂.sameCycle _ _ (Subtype.ext hhv))
      simp only [apply_symm_apply] at key
      rw [← hres₂] at key
      exact Perm.sameCycle_subtypePerm.mp key
  refine isPlanar_iff_map.mpr ⟨⟨σ, hv, hsc⟩, ?_⟩
  refine (isPlanarMap_iff_restrict S endFlip_endFlip hσS hαS).mpr ⟨?_, ?_⟩
  · rw [hres₁, hflip₁, isPlanarMap_permCongr_iff]; exact hρ₁
  · rw [hres₂, hflip₂, isPlanarMap_permCongr_iff]; exact hρ₂

end Induce

end GraphPuzzles.Planarity
