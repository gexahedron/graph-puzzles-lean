module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Signed permutation snarks: the proof of Proposition 11.1

If some test succeeds, it gives a flow. Otherwise there is a state, the display is forced, and
either `n = 5` (the exceptional display) or `n ≥ 7` and there is an explicit flow.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Fin

/-- **Proposition 11.1.** -/
theorem fiveStatement (hBase : S11BaseStatement) (hState : S11StateStatement)
    (hMove : S11MoveStatement) (hForced : S11ForcedStatement) (hFlow : S11FlowStatement)
    (hTest : S9TestFlowStatement) : FiveStatement := by
  intro ι _ T h1 h2 h3 h4 h5
  by_cases hF : T.S11AllFail
  · have hB := hBase ι T h1 h2 h3 h4 h5 hF
    have hD := hForced ι T hB.toS11Geo (hMove ι T hB) (hState ι T hB)
    have hodd := h1.odd
    have hfive := h1.five
    by_cases hn : T.len = 5
    · exact Or.inr ⟨hn, hD.breaks.trans hn, hB.simple⟩
    · obtain ⟨k, hk⟩ := hodd
      exact Or.inl (hFlow ι T h1.odd (by omega) hD)
  · unfold Strip.S11AllFail at hF
    push Not at hF
    obtain ⟨Θ, hΘ, hs⟩ := hF
    exact Or.inl (hTest ι T Θ h1 h3 h4 hΘ hs)

end S11Fin
end SignedPermutationSnarks
end GraphPuzzles
