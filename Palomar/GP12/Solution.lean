module

public import GraphPuzzles.BergeFulkersonPermutation.Claims

/-!
# Graph Puzzles I.2 — Proofs of the cover and spoke theorems

The two results apply to the given graph and display. The proof of the spoke
theorem transports the cover to the chosen rim using the display isomorphism.
-/

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.GP12

open LoopMultigraph RemovableCircuits

universe u v

theorem theorem_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      ∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2 :=
  Claims.theorem_1 G D h3 hl

theorem theorem_2 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (D : Display G) (h3 : ∀ v, G.degree v = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hodd : D.A.edges.card % 2 = 1)
    (U : G.OrdinaryCircuit) (hU : U = D.A ∨ U = D.B) :
    ∃ M : Fin 6 → Finset E, (∀ k v, G.degreeIn (M k) v = 1) ∧
      (∀ e, (Finset.univ.filter fun k ↦ e ∈ M k).card = 2) ∧ SpokeFormOn G D U (M 0) (M 1) :=
  Claims.theorem_2 G D h3 hl hodd U hU

end GraphPuzzles.BergeFulkersonPermutation.GP12
