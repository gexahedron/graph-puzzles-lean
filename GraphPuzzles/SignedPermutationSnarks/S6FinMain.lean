module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Two positive rims: conclusion

There is no minimal counterexample, and Proposition 2.5 follows.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Fin

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

theorem ratioClass_S6rot (a b : ℕ) (τ : ℤˣ) :
    (T.S6rot a b).ratioClass τ = T.ratioClass τ := by
  ext i
  simp [Strip.mem_ratioClass, Strip.S6rot]

theorem isCommonInterval_S6rot (a b : ℕ) (J : Finset ι) :
    (T.S6rot a b).IsCommonInterval J ↔ T.IsCommonInterval J :=
  and_congr (Strip.isCycArc_rotate a) (Strip.isCycArc_rotate b)

/-- Thin intervals do not depend on the cut form. -/
theorem s6Thin_S6rot (a b : ℕ) (I : Finset ι) : (T.S6rot a b).S6Thin I ↔ T.S6Thin I := by
  simp only [Strip.S6Thin, isCommonInterval_S6rot, ratioClass_S6rot]

/-- There is no minimal counterexample. -/
theorem s6NoCexStatement (hSym : S6CexSymStatement) (hThin : S6ThinStatement)
    (hCore : S6CoreStatement) (hExp : S6ExpandStatement) : S6NoCexStatement := by
  intro ι _ T hT
  obtain ⟨𝒥, h𝒥, hdis, hcl⟩ := hCore ι T hT
  refine hT.1.notClosed (hExp ι T 𝒥 h𝒥 hdis (fun I hI a b hb ↦ ?_) hcl)
  exact hThin ι (T.S6rot a b) I ((hSym ι T hT).1 a b) ((s6Thin_S6rot T a b I).mpr (h𝒥 I hI))
    ⟨0, 0, hb⟩

/-- If there is no minimal counterexample, there is no counterexample. -/
theorem not_s6Bad (hNo : S6NoCexStatement) (n : ℕ) :
    ∀ T : Strip ι, T.len = n → ¬ T.S6Bad := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hT
    exact hNo ι T ⟨hT, fun U hU ↦ ih U.len (hn ▸ hU) U rfl⟩

/-- Proposition 2.5 for a display whose odd class has ratio `1`. -/
theorem closed_of_odd (hNo : S6NoCexStatement) (hCI : S6NoCIStatement)
    (hodd : Odd T.len) (h5 : 5 ≤ T.len) (hO : Odd (T.ratioClass 1).card)
    (h3 : 3 ≤ (T.ratioClass 1).card)
    (h : ¬ T.Colourable ∨ ¬ ∃ J, T.IsNontrivialCI J) : T.Closed 1 1 := by
  rcases h with h | h
  · by_contra hc
    exact not_s6Bad hNo T.len T rfl ⟨hodd, h5, hO, h3, h, hc⟩
  · exact hCI ι T hodd h5 hO h3 h

/-- **Proposition 2.5** (both rims positive). -/
theorem ppStatement (hSym : S6CexSymStatement) (hThin : S6ThinStatement)
    (hCore : S6CoreStatement) (hExp : S6ExpandStatement) (hCI : S6NoCIStatement)
    (hClosed : ClosedSymStatement) : PPStatement := by
  intro ι _ T hodd h5 hcl h
  have hNo := s6NoCexStatement hSym hThin hCore hExp
  by_cases hO : Odd (T.ratioClass 1).card
  · exact closed_of_odd T hNo hCI hodd h5 hO (hcl 1 hO) h
  · have hO' : Odd (T.ratioClass (-1)).card :=
      (T.odd_card_ratioClass_neg_iff 1 hodd).mpr (Nat.not_odd_iff_even.mp hO)
    refine (hClosed ι T 1 1).2.2.2.2.1.mp (closed_of_odd T.negRho hNo hCI ?_ ?_ ?_ ?_ ?_)
    · simpa using hodd
    · simpa using h5
    · rwa [Strip.ratioClass_negRho]
    · rw [Strip.ratioClass_negRho]
      exact hcl (-1) hO'
    · simpa using h

end S6Fin
end SignedPermutationSnarks
end GraphPuzzles
