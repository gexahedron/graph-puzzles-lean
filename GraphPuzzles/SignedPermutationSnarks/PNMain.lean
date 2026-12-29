module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Proposition 2.6: the induction for opposite rim signs
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace PN

variable {ι : Type} [DecidableEq ι]

/-- `D ≤ n`. -/
theorem breaks_le_len (T : Strip ι) : T.breaks ≤ T.len := by
  classical
  unfold Strip.breaks
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- **Proposition 2.6**, from the lemmas and propositions of Sections 7–11. -/
theorem pnStatement (hBase : BaseStatement) (hRed : ReduceStatement) (hBlk : BlocksStatement)
    (hThree : ThreeStatement) (hFive : FiveStatement) (hBr : BreaksSymStatement) :
    PNStatement := by
  intro ι _ T
  induction hn : T.len using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    subst hn
    intro hodd h3 hD
    change T.PNAt
    have hDodd : Odd T.breaks := (hBr ι T (by omega)).2.2.2.2.2
    have hle := breaks_le_len T
    by_cases hn3 : T.len = 3
    · exact Or.inl (hBase ι T hn3 (by omega))
    have h5 : 5 ≤ T.len := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have H1 : T.H1 := ⟨hodd, h5, hD⟩
    have H2 : T.H2 := fun U hU hU3 hlt hUD ↦ ih U.len hlt U rfl hU hU3 hUD
    by_cases H3 : T.H3
    · by_cases H4 : T.H4
      · by_cases hD3 : T.breaks = 3
        · exact Or.inl (hThree ι T H1 H2 H3 H4 hD3)
        · refine hFive ι T H1 H2 H3 H4 ?_
          obtain ⟨k, hk⟩ := hDodd
          omega
      · exact Or.inl (hBlk ι T H1 H2 H3 H4)
    · exact Or.inl (hRed ι T H1 H2 H3)

end PN
end SignedPermutationSnarks
end GraphPuzzles
