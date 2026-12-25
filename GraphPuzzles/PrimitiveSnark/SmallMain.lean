module

public import GraphPuzzles.PrimitiveSnark.SmallPetersen
public import GraphPuzzles.PrimitiveSnark.SmallBridges
public import GraphPuzzles.PrimitiveSnark.SmallBlanusaOne
public import GraphPuzzles.PrimitiveSnark.SmallBlanusaTwo
public import GraphPuzzles.PrimitiveSnark.SmallDumbbell

@[expose] public section

/-!
# Small lane: contract theorems

The concrete graphs of *Graph Puzzles IV.5*: the Petersen graph `P`, the dumbbell graph `Db`,
the graph `Q` of Proposition 1.3, the two Blanuša snarks, Proposition 1.3 (a proper
`7`-decomposition of `P` into two copies of `Q`), the decomposition data of a Blanuša snark into
two copies of `P` (proof of Theorem 1.1, fewer than `20` vertices), and the two facts of the
proof of Corollary 1.2 about snarks that are not `2`-connected.

The facts about explicit graphs are kernel computations (`decide +kernel`) with explicit
certificates: a verified backtracking search for uncolourability (`Small.noCol`), coded
colourings of all poles `G - {x, y}` for bicriticality, breadth-first reachability for
connectivity, explicit tables for the bijections of free ends and the isomorphisms.
-/

namespace GraphPuzzles.PrimitiveSnark
open Finset FinGraph

theorem petersen_isSnark : IsSnark petersen :=
  ⟨Small.petersen_isCubicGraph, Small.petersen_not_colourable⟩
theorem petersen_isBicritical : petersen.IsBicritical := Small.petersen_isBicritical'
theorem petersen_twoConnected : TwoConnected petersen := Small.petersen_twoConnected'
theorem petersen_girth5 : petersen.Girth5 := Small.petersen_girth5'
theorem dumbbell_isSnark : IsSnark dumbbell :=
  ⟨Small.dumbbell_isCubicGraph, Small.dumbbell_not_colourable⟩
theorem dumbbell_isBicritical : dumbbell.IsBicritical := Small.dumbbell_isBicritical'
theorem dumbbell_not_twoConnected : ¬ TwoConnected dumbbell := Small.dumbbell_not_twoConnected'
theorem graphQ_isSnark : IsSnark graphQ := ⟨Small.graphQ_isCubicGraph, Small.graphQ_not_colourable⟩
theorem petersen_isSimple : IsSimple petersen := Small.petersen_isSimple'
/-- Proposition 1.3 in the explicit form (the orchestrator turns it into `BridgesStatement`). -/
theorem bridges_data :
    ∃ X ⊆ petersen.Vs, (petersen.bd X).card = 7 ∧ (petersen.pole X).Colourable ∧
      (petersen.pole (petersen.Vs \ X)).Colourable ∧
      ∃ (M' N' : FinGraph) (σ₁ : freeEnds (petersen.pole X) ≃ freeEnds M')
        (σ₂ : freeEnds (petersen.pole (petersen.Vs \ X)) ≃ freeEnds N'),
        IsKPole M' 7 ∧ IsKPole N' 7 ∧ M'.Colourable ∧ N'.Colourable ∧
        X.card + M'.Vs.card < 10 ∧ (petersen.Vs \ X).card + N'.Vs.card < 10 ∧
        Nonempty (Iso (attachPole (petersen.pole X) M' σ₁) graphQ) ∧
        Nonempty (Iso (attachPole (petersen.pole (petersen.Vs \ X)) N' σ₂) graphQ) :=
  Small.bridges_data'
theorem blanusa₁_isSnark : IsSnark blanusa₁ :=
  ⟨Small.blanusa₁_isCubicGraph, Small.blanusa₁_not_colourable⟩
theorem blanusa₂_isSnark : IsSnark blanusa₂ :=
  ⟨Small.blanusa₂_isCubicGraph, Small.blanusa₂_not_colourable⟩
theorem blanusa₁_isBicritical : blanusa₁.IsBicritical := Small.blanusa₁_isBicritical'
theorem blanusa₂_isBicritical : blanusa₂.IsBicritical := Small.blanusa₂_isBicritical'
theorem blanusa₁_twoConnected : TwoConnected blanusa₁ := Small.blanusa₁_twoConnected'
theorem blanusa₂_twoConnected : TwoConnected blanusa₂ := Small.blanusa₂_twoConnected'
/-- The data of the decomposition of a Blanuša snark into two copies of `P` at the `4`-cut of
the dot product (the case of fewer than 20 vertices in the proof of Theorem 1.1). -/
theorem blanusa_data {G : FinGraph} (hG : G = blanusa₁ ∨ G = blanusa₂) :
    ∃ X ⊆ G.Vs, InducedConnected G X ∧ G.HasCycle X ∧
      InducedConnected G (G.Vs \ X) ∧ G.HasCycle (G.Vs \ X) ∧
      (G.pole X).Colourable ∧ (G.pole (G.Vs \ X)).Colourable ∧
      ∃ (M' N' : FinGraph) (σ₁ : freeEnds (G.pole X) ≃ freeEnds M')
        (σ₂ : freeEnds (G.pole (G.Vs \ X)) ≃ freeEnds N'),
        IsKPole M' (G.bd X).card ∧ IsKPole N' (G.bd X).card ∧ M'.Colourable ∧ N'.Colourable ∧
        M'.Vs.card ≤ 9 ∧ N'.Vs.card ≤ 9 ∧
        X.card + M'.Vs.card < G.Vs.card ∧ (G.Vs \ X).card + N'.Vs.card < G.Vs.card ∧
        Nonempty (Iso (attachPole (G.pole X) M' σ₁) petersen) ∧
        Nonempty (Iso (attachPole (G.pole (G.Vs \ X)) N' σ₂) petersen) := by
  rcases hG with rfl | rfl
  · exact Small.blanusa₁_data
  · exact Small.blanusa₂_data
theorem colourable_of_card_le_one {G : FinGraph} (hG : IsCubicGraph G) (h : G.Vs.card ≤ 1) :
    G.Colourable := Small.colourable_of_card_le_one' hG h
theorem iso_dumbbell_of_bicritical {G : FinGraph} (hG : IsSnark G) (hb : G.IsBicritical)
    (h2 : ¬ TwoConnected G) : Nonempty (Iso G dumbbell) := by
  obtain ⟨hGc, hnc⟩ := hG
  rcases Nat.lt_or_ge G.Vs.card 2 with h | h
  · exact absurd (Small.colourable_of_card_le_one' hGc (by omega)) hnc
  rcases Nat.lt_or_ge G.Vs.card 3 with h' | h'
  · exact Small.iso_dumbbell_of_card_two hGc hnc (by omega)
  · exact absurd (Small.twoConnected_of_bicritical hGc.1 hGc.2 hnc hb h') h2

end GraphPuzzles.PrimitiveSnark
