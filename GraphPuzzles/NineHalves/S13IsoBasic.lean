module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.FrankPermutation.FBridgeMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Flows, cuts and cycles along an isomorphism

An edge whose numbered ends are exchanged by the isomorphism gets the opposite value.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Iso

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

/-- The edge function of `H` corresponding to the edge function `w` of `G`. -/
def mapFlow {A : Type*} [AddCommGroup A] (f : EndpointIso G H) (w : E → A) : E' → A := fun e' ↦
  if f.endEquiv (f.edgeEquiv.symm e') 0 = 0 then w (f.edgeEquiv.symm e')
  else -w (f.edgeEquiv.symm e')

/-- Either the numbered ends and the value are kept, or the ends are exchanged and the value
changes its sign. -/
theorem mapFlow_cases {A : Type*} [AddCommGroup A] (f : EndpointIso G H) (w : E → A) (e : E) :
    (H.endAt (f.edgeEquiv e) 0 = f.vertexEquiv (G.endAt e 0) ∧
      H.endAt (f.edgeEquiv e) 1 = f.vertexEquiv (G.endAt e 1) ∧
      mapFlow f w (f.edgeEquiv e) = w e) ∨
    (H.endAt (f.edgeEquiv e) 0 = f.vertexEquiv (G.endAt e 1) ∧
      H.endAt (f.edgeEquiv e) 1 = f.vertexEquiv (G.endAt e 0) ∧
      mapFlow f w (f.edgeEquiv e) = -w e) := by
  have key : ∀ s : Fin 2 ≃ Fin 2, (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) := by decide
  rw [f.map_endAt, f.map_endAt]
  unfold mapFlow
  simp only [Equiv.symm_apply_apply]
  rcases key (f.endEquiv e) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    simp [h0, h1]
  · right
    simp [h0, h1]

theorem div_mapFlow [DecidableEq V] [DecidableEq V'] {A : Type*} [AddCommGroup A]
    (f : EndpointIso G H) (w : E → A) (v : V) :
    div H (mapFlow f w) (f.vertexEquiv v) = div G w v := by
  unfold div
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Equiv.sum_comp f.edgeEquiv]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases mapFlow_cases f w e with ⟨h0, h1, hw⟩ | ⟨h0, h1, hw⟩
  · rw [h0, h1, hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · rw [h0, h1, hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    split_ifs <;> simp

theorem isFlow_mapFlow [DecidableEq V] [DecidableEq V'] {A : Type*} [AddCommGroup A]
    (f : EndpointIso G H) {w : E → A} (h : IsFlow G w) : IsFlow H (mapFlow f w) := by
  intro v'
  obtain ⟨v, rfl⟩ := f.vertexEquiv.surjective v'
  rw [div_mapFlow, h v]

/-- The set of the vertices of `G` corresponding to the vertices of `X`. -/
def pull (f : EndpointIso G H) (X : Finset V') : Finset V := X.map f.vertexEquiv.symm.toEmbedding

theorem mem_pull (f : EndpointIso G H) (X : Finset V') (v : V) :
    v ∈ pull f X ↔ f.vertexEquiv v ∈ X := by
  simp [pull, Finset.mem_map_equiv]

theorem pull_compl [DecidableEq V] [DecidableEq V'] (f : EndpointIso G H) (X : Finset V') :
    pull f Xᶜ = (pull f X)ᶜ := by
  ext v
  simp only [mem_pull, Finset.mem_compl]

theorem cutCard_pull [DecidableEq V] [DecidableEq V'] (f : EndpointIso G H) (X : Finset V') :
    cutCard G (pull f X) = cutCard H X := by
  unfold cutCard
  refine Finset.card_equiv f.edgeEquiv fun e ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Crosses
  rcases FrankPermutation.FBridge.edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
  · rw [h0, h1]
    simp only [mem_pull]
  · rw [h0, h1]
    simp only [mem_pull]
    tauto

theorem hasCycle_pull [DecidableEq V] [DecidableEq V'] [DecidableEq E] [DecidableEq E']
    (f : EndpointIso G H) {X : Finset V'} (h : HasCycle H X) : HasCycle G (pull f X) := by
  obtain ⟨C, hne, -, hev, hin⟩ := h
  refine ⟨f.symm.mapEdges C, hne.map, Finset.subset_univ _,
    (f.symm.isEvenEdgeSet_mapEdges C).mpr hev, fun e he ↦ ?_⟩
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
  have h2 := hin e' he'
  obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
  have h3 : f.symm.edgeEquiv.toEmbedding (f.edgeEquiv e) = e := f.edgeEquiv.symm_apply_apply e
  rw [h3]
  unfold Inside at h2 ⊢
  simp only [mem_pull]
  rcases FrankPermutation.FBridge.edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
    (rw [h0, h1] at h2; tauto)

end S13Iso
end NineHalves
end GraphPuzzles
