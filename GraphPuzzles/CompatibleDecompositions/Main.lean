module

public import GraphPuzzles.CompatibleDecompositions.AssembleOdd
public import GraphPuzzles.CompatibleDecompositions.CorAssembly
public import GraphPuzzles.CompatibleDecompositions.TrdegForm
public import GraphPuzzles.CompatibleDecompositions.OddLocal

@[expose] public section

/-!
# Theorem 1.1 and Corollaries 1.2, 1.3

`prop_odd_local` (Proposition 4.1) and `lem_odd_rep` (Lemma 4.2) discharge the odd-cycle input
of Lemma 6.2 (`oddLocal_components`); Theorem 1.1 follows from the extraction of a basis face
and Proposition 2.5 (`theorem_1_1`), and the corollaries from `CorAssembly.lean`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

namespace TransitionSystem

variable (T : TransitionSystem G)

/-- The odd-cycle input of Lemma 6.2 holds for every specialisation (Proposition 4.1,
Lemma 4.2, Propositions 5.2 and 5.3). -/
theorem oddLocal_components {F : Type*} [Field F] [Algebra F₂ F] (a : Fin (rk G T) → F) :
    ∀ e, T.IsCycleComp e → Odd (T.comp e).card → 5 ≤ (T.comp e).card →
      OddLocal (chiA G T a) (T.comp e) ((T.comp e).card / 2) (T.faceSp F (T.comp e)) := by
  intro e hcyc hodd h5
  have := charP_two_of_algebra F
  obtain ⟨m, hm⟩ := hodd
  have hm' : (T.comp e).card / 2 = m := by omega
  rw [hm', faceSp_eq_oddSp F hcyc hm (by omega)]
  have hC := isCyc_comp e hcyc (by omega)
  exact oddLocal_of_hyps _ hC hm (by omega)
    (fun j hj ↦ prop_odd_local _ hC hm (by omega) j hj)
    (repHyp_of_odd_rep _ hC hm (by omega))

theorem oddInput : T.OddInput := fun _ _ _ a ↦ T.oddLocal_components a

end TransitionSystem

/-- **Lemma 6.2** (`lem:trdeg`). -/
theorem lemma_6_2 (T : TransitionSystem G) (hT6 : HasDisjointSpanningTrees G 6)
    {F : Type*} [Field F] [Algebra F₂ F] (a : Fin (rk G T) → F) (j : ℕ)
    (hj : (j : Cardinal) < Algebra.trdeg F₂ (IntermediateField.adjoin F₂ (Set.range a))) :
    ExactRel (chiA G T a) (T.faceSp F univ) ⊥ j :=
  lemma_6_2_trdeg G T hT6 a (T.oddLocal_components a) j hj

/-- **(6.4)** (`eq:exact`): `H^j(ℰ) = 0` for all `j < r`. -/
theorem eq_exact (T : TransitionSystem G) (hT6 : HasDisjointSpanningTrees G 6) :
    ∀ j < rk G T, T.Ecx.ExactAt j :=
  T.Ecx_exactAt hT6 T.oddInput

/-- **Theorem 1.1**, for every Eulerian multigraph (loops are not used). -/
theorem theorem_1_1_general (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (T : TransitionSystem G) : ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  T.main_of_oddInput hEul hT6 T.oddInput

/-- **Theorem 1.1** (`thm:main`).  A finite loopless Eulerian multigraph with six pairwise
edge-disjoint spanning trees: for every partial `2`-transition system `T`, `E(G)` has a
partition into at most four even subgraphs (the colour classes of `c`) such that the two edges
of every transition of `T` lie in different parts. -/
theorem theorem_1_1 (_hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) (T : TransitionSystem G) :
    ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  theorem_1_1_general hEul hT6 T

theorem IsKEdgeConnected.mono {k k' : ℕ} (hk : k ≤ k') (h : IsKEdgeConnected G k') :
    IsKEdgeConnected G k := fun X hX hXu ↦ hk.trans (h X hX hXu)

/-- In an Eulerian multigraph `11`-edge-connectivity is `12`-edge-connectivity (every edge cut
is even). -/
theorem edgeConnected_eleven_iff (hEul : Eulerian G) :
    IsKEdgeConnected G 11 ↔ IsKEdgeConnected G 12 := by
  refine ⟨fun h X hX hXu ↦ ?_, IsKEdgeConnected.mono (by norm_num)⟩
  have h11 := h X hX hXu
  obtain ⟨k, hk⟩ := even_card_edgeCut hEul X
  omega

/-- **Corollary 1.2** (`cor:12ec`).  For a finite loopless Eulerian multigraph with six pairwise
edge-disjoint spanning trees, every partial `2`-transition system admits a compatible circuit
decomposition; `G` has a pair of mutually compatible circuit decompositions, which are distinct
if `G` has an edge. -/
theorem corollary_1_2 (hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) :
    (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
      ∃ S S' : G.OrdinaryCircuitDecomposition, MutuallyCompatible S S' ∧
        CompatibleWith S' (decompTransitions S) ∧ (Nonempty E → S ≠ S') :=
  corollary_1_2_of_theorem hloop hEul (theorem_1_1_general hEul hT6)

/-- **Corollary 1.2**, for `11`-edge-connected (equivalently `12`-edge-connected) loopless
Eulerian multigraphs. -/
theorem corollary_1_2_edgeConnected (hloop : Loopless G) (hEul : Eulerian G)
    (h11 : IsKEdgeConnected G 11) :
    (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
      ∃ S S' : G.OrdinaryCircuitDecomposition, MutuallyCompatible S S' ∧
        CompatibleWith S' (decompTransitions S) ∧ (Nonempty E → S ≠ S') := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact corollary_1_2_of_isEmpty hEul
  · exact corollary_1_2 hloop hEul (hasDisjointSpanningTrees_six hloop hEul h11)

/-- **Corollary 1.3** (`cor:loops`).  A finite Eulerian multigraph, possibly with loops, with six
pairwise edge-disjoint spanning trees: for every partial `2`-transition system `T` (pairs of
incidences of distinct edges), `E(G)` has a partition into at most four even subgraphs compatible
with `T`, and `G` has a circuit decomposition compatible with `T`. -/
theorem corollary_1_3 (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T :=
  corollary_1_3_of_theorem T
    (theorem_1_1_general (nonLoopPart_eulerian hEul) (nonLoopPart_trees hT6))

/-- **Corollary 1.3**, for `12`-edge-connected Eulerian multigraphs with loops. -/
theorem corollary_1_3_edgeConnected (hEul : Eulerian G) (h12 : IsKEdgeConnected G 12)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T := by
  apply corollary_1_3_of_theorem T
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun _ ↦ ⟨fun _ ↦ 0, fun _ v ↦ isEmptyElim v, fun v ↦ isEmptyElim v⟩
  · exact theorem_1_1_general (nonLoopPart_eulerian hEul)
      (hasDisjointSpanningTrees_six nonLoopPart_loopless (nonLoopPart_eulerian hEul)
        ((nonLoopPart_edgeConnected h12).mono (by norm_num)))

end CompatibleDecompositions
end GraphPuzzles
