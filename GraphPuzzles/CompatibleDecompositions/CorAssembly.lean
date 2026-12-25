module

public import GraphPuzzles.CompatibleDecompositions.Corollaries
public import GraphPuzzles.CompatibleDecompositions.Loops

@[expose] public section

/-!
# Corollaries 1.2 and 1.3 from Theorem 1.1

The derivations at the end of Section 6, for one graph, from the conclusion of Theorem 1.1 for
that graph (Corollary 1.2) or for its loopless part (Corollary 1.3).  Also: deleting the loops
keeps every edge cut, so a `k`-edge-connected multigraph with loops has a `k`-edge-connected
loopless part (`nonLoopPart_edgeConnected`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- Two circuit decompositions without a common transition. -/
def MutuallyCompatible (S S' : G.OrdinaryCircuitDecomposition) : Prop :=
  ∀ v, Disjoint ((decompTransitions S).trans v) ((decompTransitions S').trans v)

/-- Corollary 1.2 from Theorem 1.1 for `G`. -/
theorem corollary_1_2_of_theorem (hloop : Loopless G) (hEul : Eulerian G)
    (hthm : ∀ T : TransitionSystem G, ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c) :
    (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
      ∃ S S' : G.OrdinaryCircuitDecomposition, MutuallyCompatible S S' ∧
        CompatibleWith S' (decompTransitions S) ∧ (Nonempty E → S ≠ S') := by
  have hdec : ∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition,
      CompatibleWith S T := fun T ↦
    let ⟨_, hc⟩ := hthm T
    exists_compatible_decomposition_of_colouring hc
  refine ⟨hdec, ?_⟩
  obtain ⟨S⟩ := exists_ordinaryCircuitDecomposition hEul
  obtain ⟨S', hS'⟩ := hdec (decompTransitions S)
  obtain ⟨hdisj, hcirc⟩ := mutuallyCompatible_of_compatible hloop S S' hS'
  refine ⟨S, S', hdisj, hS', fun ⟨e⟩ hSS ↦ ?_⟩
  obtain ⟨C, hC, -, hne⟩ := hcirc e
  rw [← hSS] at hne
  exact hne C hC rfl

/-- Without vertices there are no edges, and every circuit decomposition is compatible with
every transition system. -/
theorem corollary_1_2_of_isEmpty [IsEmpty V] (hEul : Eulerian G) :
    (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
      ∃ S S' : G.OrdinaryCircuitDecomposition, MutuallyCompatible S S' ∧
        CompatibleWith S' (decompTransitions S) ∧ (Nonempty E → S ≠ S') := by
  obtain ⟨S⟩ := exists_ordinaryCircuitDecomposition hEul
  refine ⟨fun T ↦ ⟨S, fun _ _ v ↦ isEmptyElim v⟩, S, S, fun v ↦ isEmptyElim v,
    fun _ _ v ↦ isEmptyElim v, fun ⟨e⟩ ↦ isEmptyElim (G.endAt e 0)⟩

/-- Corollary 1.3 from Theorem 1.1 for the loopless part. -/
theorem corollary_1_3_of_theorem (T : LoopTransitionSystem G)
    (hthm : ∀ T' : TransitionSystem (nonLoopPart G),
      ∃ c : NonLoop G → Fin 4, IsCompatibleEvenColouring (nonLoopPart G) T' c) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T := by
  obtain ⟨c', hc'⟩ := hthm (restrictTransitions T)
  obtain ⟨c, hc⟩ := extend_colouring T hc'
  exact ⟨⟨c, hc⟩, exists_loopCompatible_decomposition hc⟩

theorem card_edgeCut_nonLoopPart (X : Finset V) :
    (edgeCut (nonLoopPart G) X).card = (edgeCut G X).card := by
  classical
  have hmap : (edgeCut (nonLoopPart G) X).map (Function.Embedding.subtype _) = edgeCut G X := by
    ext e
    unfold edgeCut
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e', he', rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩
    · intro he
      have hcut := (Finset.mem_filter.mp he).2
      refine ⟨⟨e, fun h ↦ hcut (by rw [h])⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩
  rw [← hmap, Finset.card_map]

/-- Deleting the loops keeps the edge cuts. -/
theorem nonLoopPart_edgeConnected {k : ℕ} (h : IsKEdgeConnected G k) :
    IsKEdgeConnected (nonLoopPart G) k := fun X hX hXu ↦ by
  rw [card_edgeCut_nonLoopPart]; exact h X hX hXu

end CompatibleDecompositions
end GraphPuzzles
