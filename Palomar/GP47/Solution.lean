module

public import GraphPuzzles.RemovableCircuits.Claims

/-!
# Graph Puzzles IV.7 — Proofs of the main results

The display and prism equivalences include the Petersen obstruction.
The weighted classification includes the verification that the standard
weighted Petersen pair satisfies all the minimality conditions.
-/

@[expose] public section

namespace GraphPuzzles.RemovableCircuits.GP47

open LoopMultigraph

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem theorem_1_1 (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : G.OrdinaryCircuit, D.Removable C) ↔ ¬ D.IsPetersen :=
  Claims.theorem_1_1 G D h3 hl

theorem corollary_1_2_prism (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : (prism G D).OrdinaryCircuit,
        3 ≤ C.edges.card ∧ IsTwoConnected (deleteEdges (prism G D) C.edges)) ↔ ¬ D.IsPetersen :=
  Claims.corollary_1_2_prism G D h3 hl

theorem corollary_1_2_displays (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    (∃ C : G.OrdinaryCircuit, D.Removable C) ↔ ¬ Nonempty (EndpointIso G petersen) :=
  Claims.corollary_1_2_displays G D h3 hl

theorem theorem_1_3 (G : LoopMultigraph V E) (w : E → ℕ) (h3 : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hw : ∀ e, w e = 1 ∨ w e = 2) (hM : IsMinimalContraPair G w) :
    IsStandardPetersenPair G w :=
  Claims.theorem_1_3 G w h3 hb hw hM

theorem theorem_1_3_eulerian (G : LoopMultigraph V E) (w : E → ℕ) (h3 : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hw : ∀ e, w e = 1 ∨ w e = 2) (hE : IsEulerianWeight G w)
    (hC : ¬ ∃ L, IsFaithfulCover G w L) (hR : ¬ HasWeightedRemovableCircuit G w)
    (hD : ∀ s, w s = 2 → ∃ L, IsFaithfulCover G (Function.update w s 0) L) :
    IsStandardPetersenPair G w :=
  Claims.theorem_1_3_eulerian G w h3 hb hw hE hC hR hD

theorem theorem_1_3_petersen :
    (∀ v, petersen.degree v = 3) ∧ petersen.IsBridgeless ∧
      IsMinimalContraPair petersen petersenWeight :=
  Claims.theorem_1_3_petersen

end GraphPuzzles.RemovableCircuits.GP47
