module

public import GraphPuzzles.RemovableCircuits.BridgePentagon
public import GraphPuzzles.RemovableCircuits.BridgeTwoConnected
public import GraphPuzzles.RemovableCircuits.BridgePrism

@[expose] public section

/-!
# From the model displays to all displays

The contract theorems of the lane `Bridge`. In the other modules: `Bridge.bridgeStatement`
(`BridgeModel`), `Bridge.isTwoConnected_iff` (`BridgeTwoConnected`), `Bridge.prismStatement`
(`BridgePrism`). Here: `Bridge.displayStatement`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Bridge

open LoopMultigraph

universe u v

/-- A removable circuit of a model display is removable in every isomorphic display. -/
theorem removable_of_iso {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} (D : Display G) {n : ℕ} {π : Equiv.Perm (Fin n)}
    (f : EndpointIso G (permGraph π)) (hf : ∀ e, e ∈ D.rim ↔ f.edgeEquiv e ∈ permRim n)
    (h : PermRemovable π) : ∃ C : G.OrdinaryCircuit, D.Removable C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨f.symm.ordinaryCircuit C, isTwoConnected_of_joins f.vertexEquiv.symm (fun x ↦ ?_) hC⟩
  have hx : f.symm.edgeEquiv x.1 ∉ (f.symm.ordinaryCircuit C).edges ∩ D.rim := by
    intro hh
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hh
    refine x.2 (Finset.mem_inter.mpr ⟨(f.symm.mem_mapEdges C.edges x.1).mp h1, ?_⟩)
    rw [hf] at h2
    rwa [show f.edgeEquiv (f.symm.edgeEquiv x.1) = x.1 from f.edgeEquiv.apply_symm_apply x.1] at h2
  refine ⟨⟨_, hx⟩, ?_⟩
  exact joins_of_iso f.symm x.1

/-- The theorem for model displays gives the theorem for all displays. -/
theorem displayStatement (h : ModelStatement) : DisplayStatement.{u, v} := by
  intro V E _ _ _ _ G D hCubic hl
  obtain ⟨n, π, f, hn, hf⟩ := bridgeStatement G D hCubic hl
  rcases h n π hn with hR | ⟨rfl, hN⟩
  · exact Or.inr (removable_of_iso D f hf hR)
  · obtain ⟨g, hg⟩ := exists_petersen_iso π hN
    exact Or.inl ⟨isoTrans f g, fun e ↦ (hf e).trans (hg _)⟩

end Bridge
end RemovableCircuits
end GraphPuzzles
