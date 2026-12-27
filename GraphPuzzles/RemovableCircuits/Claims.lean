module

public import GraphPuzzles.RemovableCircuits.Main

@[expose] public section

/-!
# Removable circuits and minimal contra pairs: the results of the paper

*Graph Puzzles IV.7-preview: Removable circuits in cycle permutation graphs and minimal contra
pairs*. The definitions are in `Defs.lean` and `RootedDefs.lean`; the proofs are assembled in
`Rooted.lean` and `Main.lean`. The theorems of the paper are restated here, in the namespace
`GraphPuzzles.RemovableCircuits.Claims`.

* Theorem 1.1 — `Claims.theorem_1_1`;
* Corollary 1.2 — `Claims.corollary_1_2_prism`, `Claims.corollary_1_2_displays`;
* Theorem 1.3 — `Claims.theorem_1_3`, `Claims.theorem_1_3_eulerian`,
  `Claims.theorem_1_3_petersen`;
* Theorem 2.1 — `Claims.theorem_2_1`;
* Corollary 3.4 — `Claims.corollary_3_4`.

All of them are unconditional.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Claims

open LoopMultigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.1.** A display of a loopless cubic graph has a removable circuit if and only if
it is not the standard Petersen display. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : G.OrdinaryCircuit, D.Removable C) ↔ ¬ D.IsPetersen :=
  ⟨fun h hP ↦ petersenDisplayStatement G D hP h,
    fun h ↦ (displayStatement G D h3 hl).resolve_left h⟩

/-- **Corollary 1.2, the prism conjecture.** The prism of a display of a loopless cubic graph has
a circuit of length at least three whose deletion leaves a 2-connected graph if and only if the
display is not the standard Petersen display. -/
theorem corollary_1_2_prism (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : (prism G D).OrdinaryCircuit,
        3 ≤ C.edges.card ∧ IsTwoConnected (deleteEdges (prism G D) C.edges)) ↔ ¬ D.IsPetersen :=
  ⟨fun h hP ↦ petersenPrismStatement G D hP h,
    fun h ↦ (prismStatement G D h3 hl).resolve_left h⟩

/-- **Corollary 1.2, displays.** A display of a loopless cubic graph has a removable circuit if
and only if the graph is not the Petersen graph. -/
theorem corollary_1_2_displays (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : G.OrdinaryCircuit, D.Removable C) ↔ ¬ Nonempty (EndpointIso G petersen) := by
  rw [theorem_1_1 G D h3 hl]
  exact ⟨fun h hP ↦ h (petersenUniqueDisplayStatement G D hP),
    fun h ⟨f, _⟩ ↦ h ⟨f⟩⟩

/-- **Theorem 1.3, the conjecture of Fleischner and Jackson.** A minimal contra pair on a
bridgeless cubic graph with weights one and two is the standard weighted Petersen pair. -/
theorem theorem_1_3 (G : LoopMultigraph V E) (w : E → ℕ) (h3 : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) :
    IsStandardPetersenPair G w :=
  weightedStatement G w h3 hb hw hM

/-- On a bridgeless graph an Eulerian weight with values one and two is admissible. -/
theorem admissible_of_eulerian (G : LoopMultigraph V E) (w : E → ℕ) (hb : G.IsBridgeless)
    (hw : ∀ e, w e = 1 ∨ w e = 2) (hE : IsEulerianWeight G w) : IsAdmissibleWeight G w := by
  refine ⟨hE, fun X e he ↦ ?_⟩
  have hmem : ∀ g, g ∈ cutEdges G X ↔
      ((G.endAt g 0 ∈ X ∧ G.endAt g 1 ∉ X) ∨ (G.endAt g 0 ∉ X ∧ G.endAt g 1 ∈ X)) := by
    intro g
    simp [cutEdges]
  have hex : ∃ f ∈ cutEdges G X, f ≠ e := by
    by_contra hcon
    have hc := hb e (fun v ↦ decide (v ∈ X)) (fun f hf ↦ by
      by_contra hne
      refine hcon ⟨f, (hmem f).2 ?_, hf⟩
      by_cases h0 : G.endAt f 0 ∈ X <;> by_cases h1 : G.endAt f 1 ∈ X <;> simp_all)
    rcases (hmem e).1 he with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp_all
  obtain ⟨f, hf, hfe⟩ := hex
  have hsum : w e + w f ≤ ∑ g ∈ cutEdges G X, w g := by
    have hsub : ({e, f} : Finset E) ⊆ cutEdges G X := by
      intro g hg
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact he
      · rw [Finset.mem_singleton.1 hg]
        exact hf
    calc w e + w f = ∑ g ∈ ({e, f} : Finset E), w g := (Finset.sum_pair (Ne.symm hfe)).symm
      _ ≤ ∑ g ∈ cutEdges G X, w g := Finset.sum_le_sum_of_subset hsub
  obtain ⟨k, hk⟩ := hE X
  rcases hw e with h1 | h2 <;> rcases hw f with h | h <;> omega

/-- **Theorem 1.3** with the conditions listed separately: an Eulerian weight with values one and
two on a bridgeless cubic graph, without a faithful cover and without a removable circuit, such
that the deletion of each edge of weight two leaves a faithfully coverable pair, is the standard
weighted Petersen pair. -/
theorem theorem_1_3_eulerian (G : LoopMultigraph V E) (w : E → ℕ) (h3 : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hw : ∀ e, w e = 1 ∨ w e = 2) (hE : IsEulerianWeight G w)
    (hC : ¬ ∃ L, IsFaithfulCover G w L) (hR : ¬ HasWeightedRemovableCircuit G w)
    (hD : ∀ s, w s = 2 → ∃ L, IsFaithfulCover G (Function.update w s 0) L) :
    IsStandardPetersenPair G w :=
  theorem_1_3 G w h3 hb hw ⟨admissible_of_eulerian G w hb hw hE, hC, hR, hD⟩

/-- **Theorem 1.3, the exception.** The standard weighted Petersen pair is a minimal contra pair
on a bridgeless cubic graph. -/
theorem theorem_1_3_petersen :
    (∀ v, petersen.degree v = 3) ∧ petersen.IsBridgeless ∧
      IsMinimalContraPair petersen petersenWeight :=
  petersenPairStatement

/-- **Theorem 2.1, rooted reduction.** A valid marked pair without a success is reducible. -/
theorem theorem_2_1 (S : Type) [Fintype S] [DecidableEq S] (M : MarkedPair S)
    (hV : M.IsValid) (hS : ¬ M.Success) : Reducible M :=
  rootedStatement S M hV hS

/-- **Corollary 3.4.** For a Hamilton circuit of light edges with a perfect matching of chords
and a distinguished chord, if no success avoids that chord then the intersection graph of the
chords is a tree, and the diagram reduces to a single chord by contractions of triangles. -/
theorem corollary_3_4 (k : ℕ) (c : Chords k) (root : Fin k)
    (hS : ¬ (c.toMarkedPair root).Success) :
    c.IsTree ∧ TriangleReducible (c.toMarkedPair root) :=
  chordStatement k c root hS

end Claims
end RemovableCircuits
end GraphPuzzles
