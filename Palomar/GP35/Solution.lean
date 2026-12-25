module

public import GraphPuzzles.CompatibleDecompositions.Main

/-!
# Proofs of the main results of Graph Puzzles III.5

The proof of Corollary 1.2 applies the decomposition theorem to the transitions
of an arbitrary initial decomposition. This also establishes the assertion about
every initial decomposition in the abstract of the paper.
-/

@[expose] public section

namespace GraphPuzzles.CompatibleDecompositions.GP35

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A transition of a decomposition at `v` is the pair of edges of one circuit at `v`. -/
def IsTransitionAt (S : G.OrdinaryCircuitDecomposition) (v : V) (t : Finset E) : Prop :=
  (∃ C ∈ S.circuits, C.edges.filter (Incident G v) = t) ∧ t.card = 2

/-- Every partial system has a compatible circuit decomposition. A decomposition exists,
and every decomposition has a partner sharing no transition. For each edge, the circuit
through it in the first decomposition is absent from the second. This distinguishes the
decompositions whenever there is an edge, independently of the ordering of their lists. -/
def CircuitConclusion (G : LoopMultigraph V E) : Prop :=
  (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
  Nonempty G.OrdinaryCircuitDecomposition ∧
  ∀ S : G.OrdinaryCircuitDecomposition, ∃ S' : G.OrdinaryCircuitDecomposition,
    (∀ v t, IsTransitionAt S v t → ¬ IsTransitionAt S' v t) ∧
    ∀ e : E, ∃ C ∈ S.circuits, e ∈ C.edges ∧ ∀ C' ∈ S'.circuits, C'.edges ≠ C.edges

private theorem circuitConclusion_of_compatible (hloop : Loopless G) (hEul : Eulerian G)
    (h : ∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) :
    CircuitConclusion G := by
  refine ⟨h, exists_ordinaryCircuitDecomposition hEul, fun S ↦ ?_⟩
  obtain ⟨S', hc⟩ := h (decompTransitions S)
  obtain ⟨hd, hdifferent⟩ := mutuallyCompatible_of_compatible hloop S S' hc
  refine ⟨S', ?_, hdifferent⟩
  intro v t ht ht'
  exact Finset.disjoint_left.mp (hd v) ((mem_decompTransitions S).mpr ht)
    ((mem_decompTransitions S').mpr ht')

/-- **Theorem 1.1.** The four even colour classes separate every prescribed pair. -/
theorem theorem_1_1 (hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) (T : TransitionSystem G) :
    ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  CompatibleDecompositions.theorem_1_1 hloop hEul hT6 T

/-- **Corollary 1.2.** Six edge-disjoint spanning trees suffice for compatible circuit
decompositions and for a mutually compatible pair. -/
theorem corollary_1_2 (hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) : CircuitConclusion G :=
  circuitConclusion_of_compatible hloop hEul
    (CompatibleDecompositions.corollary_1_2 hloop hEul hT6).1

/-- **Corollary 1.2.** The same conclusions hold under 11-edge-connectivity. -/
theorem corollary_1_2_edgeConnected (hloop : Loopless G) (hEul : Eulerian G)
    (h11 : IsKEdgeConnected G 11) : CircuitConclusion G :=
  circuitConclusion_of_compatible hloop hEul
    (CompatibleDecompositions.corollary_1_2_edgeConnected hloop hEul h11).1

/-- **Corollary 1.2.** The thresholds 11 and 12 agree for Eulerian graphs. -/
theorem corollary_1_2_eleven_iff_twelve (hEul : Eulerian G) :
    IsKEdgeConnected G 11 ↔ IsKEdgeConnected G 12 :=
  edgeConnected_eleven_iff hEul

/-- **Corollary 1.3.** With loops, six edge-disjoint spanning trees give both a
compatible partition into at most four even parts and a compatible circuit decomposition. -/
theorem corollary_1_3 (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T :=
  CompatibleDecompositions.corollary_1_3 hEul hT6 T

/-- **Corollary 1.3.** The same conclusions hold under 12-edge-connectivity. -/
theorem corollary_1_3_edgeConnected (hEul : Eulerian G) (h12 : IsKEdgeConnected G 12)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T :=
  CompatibleDecompositions.corollary_1_3_edgeConnected hEul h12 T

end GraphPuzzles.CompatibleDecompositions.GP35
