module

public import GraphPuzzles.FiveFlowOddness.ConnMain
public import GraphPuzzles.FiveFlowOddness.D23Main
public import GraphPuzzles.FiveFlowOddness.D4Main
public import GraphPuzzles.FiveFlowOddness.D5Main
public import GraphPuzzles.FiveFlowOddness.EndgameMain

@[expose] public section

/-!
# Nowhere-zero 5-flows on cubic graphs of weak oddness at most four: assembly

A counterexample with the fewest vertices (`MinCounter`) has no cyclic cut of fewer than six
edges (`Conn.baseStatement`, `D23.cut2Statement`, `D23.cut3Statement`, `D4.cut4Statement`,
`D5.cut5Statement`), and a graph of this kind does not exist (`Endgame.endgameStatement`).
Strong induction on the number of vertices gives a nowhere-zero `ℤ₅`-flow, and
`ShoreFlow.integerStatement` an integer flow.
-/

namespace GraphPuzzles
namespace FiveFlowOddness

open LoopMultigraph SixFlow

universe u v

/-- A minimum counterexample has no cyclic cut of fewer than six edges. -/
theorem noCyclicCutBelow_six {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (h : MinCounter G) : NoCyclicCutBelow G 6 :=
  D5.cut5Statement V E G h
    (D4.cut4Statement V E G h
      (D23.cut3Statement CountB.linearFormStatement V E G h
        (D23.cut2Statement CountB.linearFormStatement V E G h (Conn.baseStatement V E G h))))

/-- There is no minimum counterexample. -/
theorem not_minCounter {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) : ¬ MinCounter G :=
  fun h ↦ Endgame.endgameStatement V E G h (noCyclicCutBelow_six G h)

/-- Every bridgeless cubic graph with an even edge set having at most four components of odd
order has a nowhere-zero `ℤ₅`-flow. -/
theorem hasFiveFlow_of_admissible (n : ℕ) :
    ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), Fintype.card V = n → Admissible G → HasFiveFlow G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V E _ _ _ _ G hn hG
    by_contra hno
    exact not_minCounter G ⟨hG, hno, fun V' E' _ _ _ _ G' hlt hG' ↦
      ih (Fintype.card V') (hn ▸ hlt) V' E' G' rfl hG'⟩

/-- **The theorem.** A bridgeless cubic graph with an even edge set `F` such that the spanning
subgraph with edge set `F` has at most four components of odd order (isolated vertices are
components) has a nowhere-zero integer 5-flow. -/
theorem five_flow_of_even_factor {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (hb : G.IsBridgeless)
    (h3 : ∀ v, G.degree v = 3) (F : Finset E) (hF : G.IsEvenEdgeSet F)
    (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 :=
  ShoreFlow.integerStatement V E G
    (hasFiveFlow_of_admissible _ V E G rfl ⟨hb, h3, F, hF, hodd⟩)

/-- **Oddness at most four.** A bridgeless cubic graph with a 2-factor `F` having at most four
circuits of odd length has a nowhere-zero integer 5-flow. -/
theorem five_flow_of_two_factor {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (hb : G.IsBridgeless)
    (h3 : ∀ v, G.degree v = 3) (F : Finset E) (hF : ∀ v, G.degreeIn F v = 2)
    (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 :=
  five_flow_of_even_factor G hb h3 F
    ((Frame.even_iff (G := G) F).2 fun v ↦ by rw [hF v]; exact even_two) hodd

end FiveFlowOddness
end GraphPuzzles
