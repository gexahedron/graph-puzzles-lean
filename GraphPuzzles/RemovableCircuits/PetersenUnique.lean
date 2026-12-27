module

public import GraphPuzzles.RemovableCircuits.PetersenPair

@[expose] public section

/-!
# Every display of the Petersen graph is the standard one

A display of the Petersen graph is a model display with two rims of length five. The Petersen graph
has no 4-circuit, so no two spokes join consecutive positions on both rims.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Petersen

open LoopMultigraph

universe u v

section Transfer

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] [DecidableEq V]
  [DecidableEq V'] {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}

/-- Isomorphisms preserve degrees. -/
theorem degree_iso (f : EndpointIso G G') (v : V) : G.degree v = G'.degree (f.vertexEquiv v) :=
  Fintype.card_congr (f.halfEdgeEquiv.subtypeEquiv fun h ↦ by
    rw [f.vertex_halfEdgeEquiv, f.vertexEquiv.injective.eq_iff])

omit [DecidableEq V] [DecidableEq V'] in
/-- Isomorphisms preserve looplessness. -/
theorem loopless_iso (f : EndpointIso G G') (h : ∀ e, G'.endAt e 0 ≠ G'.endAt e 1) (e : E) :
    G.endAt e 0 ≠ G.endAt e 1 := by
  intro he
  have hj := Bridge.joins_of_iso f e
  rw [he] at hj
  rcases hj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> exact h _ (h0.trans h1.symm)

/-- Two vertices are adjacent. -/
def Adj (G : LoopMultigraph V E) (x y : V) : Prop := ∃ e, Bridge.Joins G e x y

instance (G : LoopMultigraph V E) (x y : V) : Decidable (Adj G x y) := by
  unfold Adj
  infer_instance

omit [DecidableEq V] [DecidableEq V'] in
theorem Adj.symm {x y : V} (h : Adj G x y) : Adj G y x := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, Or.symm he⟩

omit [DecidableEq V] [DecidableEq V'] in
theorem Adj.map (f : EndpointIso G G') {x y : V} (h : Adj G x y) :
    Adj G' (f.vertexEquiv x) (f.vertexEquiv y) := by
  obtain ⟨e, he⟩ := h
  refine ⟨f.edgeEquiv e, ?_⟩
  have hj := Bridge.joins_of_iso f e
  rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hj
  · exact hj
  · exact Or.symm hj

end Transfer

/-- The Petersen graph has no 4-circuit. -/
theorem no_four_circuit : ∀ a b, Adj petersen a b → ∀ c, c ≠ a → Adj petersen b c →
    ∀ d, d ≠ b → Adj petersen c d → ¬ Adj petersen d a := by
  decide +kernel

/-- A model display isomorphic to the Petersen graph has no common adjacency. -/
theorem noCommonAdjacency {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : EndpointIso (permGraph π) petersen) : NoCommonAdjacency π := by
  have hr : ∀ b i, Adj (permGraph π) (b, i) (b, finRotate n i) :=
    fun b i ↦ ⟨.inl (b, i), Or.inl ⟨rfl, rfl⟩⟩
  have hs : ∀ i, Adj (permGraph π) (false, i) (true, π i) :=
    fun i ↦ ⟨.inr i, Or.inl ⟨rfl, rfl⟩⟩
  have key : ∀ i, ¬ Adj (permGraph π) (true, π (finRotate n i)) (true, π i) := fun i hc ↦
    no_four_circuit _ _ ((hr false i).map h) _ (fun hh ↦ by simpa using h.vertexEquiv.injective hh)
      ((hs (finRotate n i)).map h) _ (fun hh ↦ by simpa using h.vertexEquiv.injective hh)
      (hc.map h) ((hs i).symm.map h)
  intro i
  constructor
  · intro hi
    apply key i
    rw [hi]
    exact (hr true (π i)).symm
  · intro hi
    apply key i
    have := hr true (π (finRotate n i))
    rwa [hi] at this

/-- Every display of the Petersen graph is the standard one. -/
theorem petersenUniqueDisplayStatement : PetersenUniqueDisplayStatement.{u, v} := by
  rintro V E _ _ _ _ G D ⟨f⟩
  obtain ⟨n, π, g, -, hg⟩ := Bridge.bridgeStatement G D
    (fun v ↦ (degree_iso f v).trans (degree_eq _)) (loopless_iso f loopless)
  let h := Bridge.isoTrans g.symm f
  obtain rfl : n = 5 := by
    have := Fintype.card_congr h.vertexEquiv
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
    omega
  obtain ⟨k, hk⟩ := Bridge.exists_petersen_iso π (noCommonAdjacency h)
  exact ⟨Bridge.isoTrans g k, fun e ↦ (hg e).trans (hk _)⟩

end Petersen
end RemovableCircuits
end GraphPuzzles
