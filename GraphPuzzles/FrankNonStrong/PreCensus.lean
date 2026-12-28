module

public import GraphPuzzles.FrankNonStrong.PreBasic
public import GraphPuzzles.FrankPermutation.FBridgeMain
public import GraphPuzzles.Matching.MatchingIso

@[expose] public section

/-!
# The transfer of the census

`isSnark_map`: an isomorphism carries snarks to snarks. `censusTransfer`: the census for arbitrary
finite types. `order`: a counterexample to Theorem 5.1 has at least 38 vertices.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v u' v'

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {V' : Type u'} {E' : Type v'} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

/-- The vertices of `G` whose images lie in `X`. -/
def pull (f : EndpointIso G H) (X : Finset V') : Finset V :=
  Finset.univ.filter fun v ↦ f.vertexEquiv v ∈ X

theorem pull_compl (f : EndpointIso G H) (X : Finset V') : pull f Xᶜ = (pull f X)ᶜ := by
  ext v
  simp [pull]

theorem crosses_map (f : EndpointIso G H) (X : Finset V') (e : E) :
    Crosses H X (f.edgeEquiv e) ↔ Crosses G (pull f X) e := by
  unfold Crosses pull
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases FBridge.edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1]
  tauto

theorem inside_map (f : EndpointIso G H) (X : Finset V') (e : E) :
    Inside H X (f.edgeEquiv e) ↔ Inside G (pull f X) e := by
  unfold Inside pull
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases FBridge.edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1]
  exact and_comm

theorem cutCard_map (f : EndpointIso G H) (X : Finset V') :
    cutCard H X = cutCard G (pull f X) := by
  unfold cutCard
  rw [← Finset.card_map f.edgeEquiv.toEmbedding]
  congr 1
  ext e'
  obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
  simp [crosses_map f X e]

theorem hasCycle_map (f : EndpointIso G H) {X : Finset V'} (h : HasCycle H X) :
    HasCycle G (pull f X) := by
  obtain ⟨C, hne, -, hev, hin⟩ := h
  have hC : f.mapEdges (f.symm.mapEdges C) = C := by
    ext e'
    obtain ⟨e, rfl⟩ := f.edgeEquiv.surjective e'
    rw [f.mem_mapEdges]
    simp [EndpointIso.mapEdges, EndpointIso.symm]
  refine ⟨f.symm.mapEdges C, hne.map, Finset.subset_univ _, ?_, fun e he ↦ ?_⟩
  · rw [← f.isEvenEdgeSet_mapEdges, hC]
    exact hev
  · rw [← inside_map f X e]
    refine hin _ ?_
    rw [← hC, f.mem_mapEdges]
    exact he

theorem degree_map (f : EndpointIso G H) (v : V) : H.degree (f.vertexEquiv v) = G.degree v :=
  (Fintype.card_congr (f.halfEdgeEquiv.subtypeEquiv fun h ↦ by
    rw [f.vertex_halfEdgeEquiv, f.vertexEquiv.apply_eq_iff_eq])).symm

/-- An isomorphism carries snarks to snarks. -/
theorem isSnark_map (f : EndpointIso G H) (hG : IsSnark G) : IsSnark H := by
  refine ⟨fun c hc a b ↦ ?_, FBridge.isSimple_map f hG.simple, fun v' ↦ ?_, fun C ↦ ?_,
    fun X hX ↦ ?_, fun hcol ↦ hG.uncolourable ?_⟩
  · obtain ⟨a, rfl⟩ := f.vertexEquiv.surjective a
    obtain ⟨b, rfl⟩ := f.vertexEquiv.surjective b
    refine hG.connected (fun v ↦ c (f.vertexEquiv v)) (fun e ↦ ?_) a b
    have := hc (f.edgeEquiv e)
    rcases FBridge.edge_cases f e with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1] at this
    · exact this
    · exact this.symm
  · obtain ⟨v, rfl⟩ := f.vertexEquiv.surjective v'
    rw [degree_map, hG.cubic]
  · have h := hG.girth (f.symm.ordinaryCircuit C)
    change 5 ≤ (C.edges.map _).card at h
    rwa [Finset.card_map] at h
  · rw [cutCard_map f]
    refine hG.cyclic _ ⟨hasCycle_map f hX.1, ?_⟩
    rw [← pull_compl]
    exact hasCycle_map f hX.2
  · exact FBridge.colourIsoStatement V' E' V E H G f.symm hcol

theorem frankNumberEq_map (f : EndpointIso G H) {k : ℕ} (h : FrankNumberEq H k) :
    FrankNumberEq G k :=
  ⟨(FBridge.pairIsoStatement V' E' V E H G f.symm).2 k h.1, fun j hj hG ↦
    h.2 j hj ((FBridge.pairIsoStatement V E V' E' G H f).2 j hG)⟩

/-- A copy of `G` on `Fin n` and `Fin m`. -/
noncomputable def model (G : LoopMultigraph V E) :
    LoopMultigraph (Fin (Fintype.card V)) (Fin (Fintype.card E)) :=
  ⟨fun e i ↦ Fintype.equivFin V (G.endAt ((Fintype.equivFin E).symm e) i)⟩

noncomputable def modelIso (G : LoopMultigraph V E) : EndpointIso G (model G) where
  vertexEquiv := Fintype.equivFin V
  edgeEquiv := Fintype.equivFin E
  endEquiv _ := Equiv.refl _
  map_endAt e i := by simp [model]

theorem censusTransfer : CensusTransferStatement.{u, v} := by
  intro census V E _ _ _ _ G hG hV hP
  refine frankNumberEq_map (modelIso G) (census _ _ (model G) (isSnark_map (modelIso G) hG) hV ?_)
  rintro ⟨g⟩
  exact hP ⟨(modelIso G).trans g⟩

theorem order (census : GMRCensus) : OrderStatement.{u, v} := by
  intro V E _ _ _ _ G hG
  by_contra hlt
  have hev := Nat.even_iff.1 (even_order hG.snark.cubic)
  obtain ⟨⟨o, hs, hd⟩, -⟩ := censusTransfer census V E G hG.snark (by omega) hG.notPetersen
  refine hG.noPair ⟨o 0, o 1, hs 0, hs 1, fun e ↦ ?_⟩
  obtain ⟨i, hi⟩ := hd e
  have key : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases key i with rfl | rfl
  · exact .inl hi
  · exact .inr hi

end Pre
end FrankNonStrong
end GraphPuzzles
