module

public import GraphPuzzles.FrankPermutation.FrankStatementsBridge

@[expose] public section

/-!
# Orientations, signed assignments and components along an isomorphism

An `EndpointIso` may exchange the numbered ends of an edge. The orientation `mapOrientation f o`
follows the exchange, and the signed assignment `mapSigned f w` changes its sign on the exchanged
edges, so that both describe the same directions of the edges.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FBridge

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

/-! ### Orientations -/

/-- The orientation of `H` corresponding to the orientation `o` of `G`. -/
def mapOrientation (f : EndpointIso G H) (o : Orientation E) : Orientation E' :=
  fun e' ↦ f.endEquiv (f.edgeEquiv.symm e') (o (f.edgeEquiv.symm e'))

theorem mapOrientation_apply (f : EndpointIso G H) (o : Orientation E) (e : E) :
    mapOrientation f o (f.edgeEquiv e) = f.endEquiv e (o e) := by
  unfold mapOrientation
  rw [Equiv.symm_apply_apply]

theorem perm_rev : ∀ (s : Fin 2 ≃ Fin 2) (i : Fin 2), Fin.rev (s i) = s (Fin.rev i) := by
  decide

theorem tail_map (f : EndpointIso G H) (o : Orientation E) (e : E) :
    tail H (mapOrientation f o) (f.edgeEquiv e) = f.vertexEquiv (tail G o e) := by
  unfold tail
  rw [mapOrientation_apply, f.map_endAt]

theorem head_map (f : EndpointIso G H) (o : Orientation E) (e : E) :
    head H (mapOrientation f o) (f.edgeEquiv e) = f.vertexEquiv (head G o e) := by
  unfold head
  rw [mapOrientation_apply, f.map_endAt, perm_rev]

theorem reaches_map (f : EndpointIso G H) (o : Orientation E) {X : Set E} {X' : Set E'}
    (hX : ∀ e, f.edgeEquiv e ∈ X' → e ∈ X) {a b : V} (h : Reaches G o X a b) :
    Reaches H (mapOrientation f o) X' (f.vertexEquiv a) (f.vertexEquiv b) := by
  refine Relation.ReflTransGen.lift f.vertexEquiv ?_ _ _ h
  rintro x y ⟨e, he, rfl, rfl⟩
  exact ⟨f.edgeEquiv e, fun h ↦ he (hX e h), tail_map f o e, head_map f o e⟩

theorem isStrong_map (f : EndpointIso G H) {o : Orientation E} (h : IsStrong G o) :
    IsStrong H (mapOrientation f o) := by
  intro a b
  have := reaches_map f o (X' := ∅) (fun _ h ↦ h.elim)
    (h (f.vertexEquiv.symm a) (f.vertexEquiv.symm b))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem isDeletable_map (f : EndpointIso G H) {o : Orientation E} {e : E}
    (h : IsDeletable G o e) : IsDeletable H (mapOrientation f o) (f.edgeEquiv e) := by
  intro a b
  have := reaches_map f o (X' := {f.edgeEquiv e}) (fun _ h ↦ f.edgeEquiv.injective h)
    (h (f.vertexEquiv.symm a) (f.vertexEquiv.symm b))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-! ### Signed assignments -/

/-- The signed assignment of `H` corresponding to the signed assignment `w` of `G`. -/
def mapSigned (f : EndpointIso G H) (w : E → ℤ) : E' → ℤ := fun e' ↦
  if f.endEquiv (f.edgeEquiv.symm e') 0 = 0 then w (f.edgeEquiv.symm e')
  else -w (f.edgeEquiv.symm e')

/-- Either the numbered ends and the value are kept, or the ends are exchanged and the value
changes its sign. -/
theorem edge_cases (f : EndpointIso G H) (e : E) :
    (H.endAt (f.edgeEquiv e) 0 = f.vertexEquiv (G.endAt e 0) ∧
      H.endAt (f.edgeEquiv e) 1 = f.vertexEquiv (G.endAt e 1) ∧
      ∀ w, mapSigned f w (f.edgeEquiv e) = w e) ∨
    (H.endAt (f.edgeEquiv e) 0 = f.vertexEquiv (G.endAt e 1) ∧
      H.endAt (f.edgeEquiv e) 1 = f.vertexEquiv (G.endAt e 0) ∧
      ∀ w, mapSigned f w (f.edgeEquiv e) = -w e) := by
  have key : ∀ s : Fin 2 ≃ Fin 2, (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) := by decide
  rw [f.map_endAt, f.map_endAt]
  unfold mapSigned
  simp only [Equiv.symm_apply_apply]
  rcases key (f.endEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    simp [h0, h1]
  · right
    simp [h0, h1]

theorem mapSigned_f (f : EndpointIso G H) (F U : E → ℤ) :
    fOf (mapSigned f F) (mapSigned f U) = mapSigned f (fOf F U) := by
  funext e'
  unfold fOf mapSigned
  split_ifs <;> ring

theorem mapSigned_g (f : EndpointIso G H) (F U : E → ℤ) :
    gOf (mapSigned f F) (mapSigned f U) = mapSigned f (gOf F U) := by
  funext e'
  unfold gOf mapSigned
  split_ifs <;> ring

variable [DecidableEq V] [DecidableEq V']

theorem divergence_map (f : EndpointIso G H) (w : E → ℤ) (v : V) :
    divergence H (mapSigned f w) (f.vertexEquiv v) = divergence G w v := by
  unfold divergence
  rw [← Equiv.sum_comp f.edgeEquiv]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases edge_cases f e with ⟨h0, h1, hw⟩ | ⟨h0, h1, hw⟩
  · rw [h0, h1, hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [h0, h1, hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> ring

theorem outWeight_map (f : EndpointIso G H) (w : E → ℤ) (S : Finset V') :
    outWeight H (mapSigned f w) S =
      outWeight G w (Finset.univ.filter fun v ↦ f.vertexEquiv v ∈ S) := by
  unfold outWeight
  rw [← Equiv.sum_comp f.edgeEquiv]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases edge_cases f e with ⟨h0, h1, hw⟩ | ⟨h0, h1, hw⟩
  · rw [h0, h1, hw]
  · rw [h0, h1, hw, neg_neg, add_comm]

theorem cutCondition_map (f : EndpointIso G H) {w : E → ℤ} (h : CutCondition G w) :
    CutCondition H (mapSigned f w) := by
  intro S hS hne
  rw [outWeight_map]
  refine h _ ?_ fun hu ↦ hne ?_
  · obtain ⟨x, hx⟩ := hS
    exact ⟨f.vertexEquiv.symm x, by simpa using hx⟩
  · refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
    have := Finset.eq_univ_iff_forall.mp hu (f.vertexEquiv.symm x)
    simpa using this

/-! ### Components -/

omit [DecidableEq V] [DecidableEq V'] in
theorem fConn_map (f : EndpointIso G H) (L : Finset E) {a b : V} (h : FConn G L a b) :
    FConn H (f.mapEdges L) (f.vertexEquiv a) (f.vertexEquiv b) := by
  refine Relation.ReflTransGen.lift f.vertexEquiv ?_ _ _ h
  rintro x y ⟨e, he, hxy⟩
  refine ⟨f.edgeEquiv e, (f.mem_mapEdges L e).mpr he, ?_⟩
  rcases edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1] <;>
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

omit [DecidableEq V] [DecidableEq V'] in
theorem fConn_map_iff (f : EndpointIso G H) (L : Finset E) (a b : V) :
    FConn H (f.mapEdges L) (f.vertexEquiv a) (f.vertexEquiv b) ↔ FConn G L a b := by
  refine ⟨fun h ↦ ?_, fConn_map f L⟩
  have := fConn_map f.symm _ h
  rw [f.symm_mapEdges_mapEdges] at this
  simpa [EndpointIso.symm] using this

omit [DecidableEq V] [DecidableEq V'] in
theorem comp_map (f : EndpointIso G H) (L : Finset E) (v : V) :
    comp H (f.mapEdges L) (f.vertexEquiv v) = (comp G L v).map f.vertexEquiv.toEmbedding := by
  ext x
  obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
  simp [comp, fConn_map_iff]

theorem oddComponents_map (f : EndpointIso G H) (L : Finset E) :
    oddComponents H (f.mapEdges L) =
      (oddComponents G L).map (Finset.mapEmbedding f.vertexEquiv.toEmbedding).toEmbedding := by
  classical
  ext K
  simp only [oddComponents, comps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    obtain ⟨x, rfl⟩ := f.vertexEquiv.surjective x
    rw [comp_map] at h ⊢
    exact ⟨_, ⟨⟨x, rfl⟩, by rwa [Finset.card_map] at h⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, rfl⟩, h⟩, rfl⟩
    exact ⟨⟨f.vertexEquiv x, comp_map f L x⟩, by rwa [Finset.card_map]⟩

end FBridge
end FrankPermutation
end GraphPuzzles
