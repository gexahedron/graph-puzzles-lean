module

public import GraphPuzzles.FrankPermutation.MatchingStatementsPath
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# Bipartizing matchings of cycle permutation graphs: the proof of the theorem from its lemmas

The proof of Theorem 1.4 (existence) of *Graph Puzzles IV.9*, Section 12, for the model
`permGraph π`. The lemmas of Sections 7 to 12 enter as hypotheses.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace MatchingAssemble

open LoopMultigraph RemovableCircuits Frank

variable {n : ℕ} {π α β : Equiv.Perm (Fin n)}

/-- The two forms of the condition on common adjacencies. -/
theorem noCommon (h : NoCommonAdjacency π) : NoCommon (rimA n) (rimB π) := by
  intro x
  refine ⟨fun e ↦ (h x).1 ?_, fun e ↦ (h x).2 ?_⟩
  · have e' := congrArg π e
    simpa [rimA, rimB] using e'
  · have e' := congrArg π e
    simpa [rimA, rimB] using e'

/-- The condition does not depend on the direction of the second rim. -/
theorem noCommon_inv (h : NoCommon α β) : NoCommon α β⁻¹ := by
  intro x
  refine ⟨fun e ↦ (h x).2 ?_, fun e ↦ (h x).1 ?_⟩
  · rw [e]; simp
  · exact (Equiv.Perm.inv_eq_iff_eq.mp e)

/-- A quarter-turn of a frame of the two rims is a frame of the two rims. -/
theorem rims_turn (h : Rims π α β) : Rims π β α⁻¹ := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · right
    refine ⟨?_, h₂⟩
    rcases h₁ with rfl | rfl <;> simp
  · left
    refine ⟨h₁, ?_⟩
    rcases h₂ with rfl | rfl <;> simp

/-- A matching from a normal form: the grid is uniform, or one of its four frames has a usable
step. -/
theorem hasMatching_of_normal (hCyc : CycStatement) (hGrid : GridStatement)
    (hTurn : TurnGridStatement) (hGlobal : GlobalStatement) (hLocal : LocalStatement)
    (hUniform : UniformStatement) (hn : 3 ≤ n) (hodd : n % 2 = 1) (hc : NoCommonAdjacency π)
    (hP : NotPetersen π) (hβ : β = rimB π ∨ β = (rimB π)⁻¹) (hN : NormalForm (rimA n) β) :
    HasMatching π := by
  have hR : Rims π (rimA n) β := Or.inl ⟨Or.inl rfl, hβ⟩
  have hNC : NoCommon (rimA n) β := by
    rcases hβ with rfl | rfl
    · exact noCommon hc
    · exact noCommon_inv (noCommon hc)
  obtain ⟨cA, cB⟩ := hCyc n π _ _ (by omega) hR
  obtain ⟨D, hDA, hDB, hD⟩ := hGrid n _ _ hodd hn cA cB hNC hN
  by_cases hU : D.Uniform
  · obtain ⟨h₁, h₂⟩ := hUniform n π D hn hc hDA (by rwa [hDB]) hD hU
    have hq := hD.valid.one_le_q
    refine h₂ ?_
    by_contra hlt
    exact h₁ (by omega) hP
  · have r₀ : Rims π D.α D.β := by rwa [hDA, hDB]
    have r₁ : Rims π D.turn.α D.turn.β := rims_turn r₀
    have r₂ : Rims π D.turn.turn.α D.turn.turn.β := rims_turn r₁
    have r₃ : Rims π D.turn.turn.turn.α D.turn.turn.turn.β := rims_turn r₂
    have g₁ := hTurn n D hD
    have g₂ := hTurn n _ g₁
    have g₃ := hTurn n _ g₂
    rcases hGlobal n D hD hU with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
    · exact hLocal n π _ hn r₀ hD x hx
    · exact hLocal n π _ hn r₁ g₁ x hx
    · exact hLocal n π _ hn r₂ g₂ x hx
    · exact hLocal n π _ hn r₃ g₃ x hx

/-- The model has a matching of size `n - 1` whose complement is bipartite, unless it is the
Petersen graph. -/
theorem hasMatching (hElem : ElementaryStatement) (hCyc : CycStatement) (hThree : ThreeStatement)
    (hNormal : NormalStatement) (hGrid : GridStatement) (hTurn : TurnGridStatement)
    (hGlobal : GlobalStatement) (hLocal : LocalStatement) (hUniform : UniformStatement)
    (hn : 3 ≤ n) (hP : NotPetersen π) : HasMatching π := by
  by_cases hodd : n % 2 = 0
  · exact hElem n π hn (Or.inl hodd)
  replace hodd : n % 2 = 1 := by omega
  by_cases hc : NoCommonAdjacency π
  swap
  · exact hElem n π hn (Or.inr hc)
  by_cases ht : ∃ α β, Directed π α β ∧ ∃ x, OddDist α x (β x) ∧ OddDist β x (α x)
  · obtain ⟨α, β, hd, x, h₁, h₂⟩ := ht
    exact hThree n π α β hodd hn hc hd x h₁ h₂
  · rcases hNormal n π hodd hn hc fun α β hd x hx ↦ ht ⟨α, β, hd, x, hx⟩ with hN | hN
    · exact hasMatching_of_normal hCyc hGrid hTurn hGlobal hLocal hUniform hn hodd hc hP
        (Or.inl rfl) hN
    · exact hasMatching_of_normal hCyc hGrid hTurn hGlobal hLocal hUniform hn hodd hc hP
        (Or.inr rfl) hN

/-- **Theorem 1.4**, existence, for the model. -/
theorem modelMatchingStatement (hSecond : SecondStatement.{0, 0}) (hElem : ElementaryStatement)
    (hCyc : CycStatement) (hThree : ThreeStatement) (hNormal : NormalStatement)
    (hGrid : GridStatement) (hTurn : TurnGridStatement) (hGlobal : GlobalStatement)
    (hLocal : LocalStatement) (hUniform : UniformStatement) : ModelMatchingStatement := by
  intro n π hn hP
  obtain ⟨M, c, hM, hcard, hB⟩ :=
    hasMatching hElem hCyc hThree hNormal hGrid hTurn hGlobal hLocal hUniform hn hP
  obtain ⟨-, -, L, hML, hL⟩ := hSecond (permGraph π) Path.degree_perm M c hM
    (by simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega) hB
  exact ⟨M, L, c, hM, hcard, hB, hML, hL⟩

end MatchingAssemble
end FrankPermutation
end GraphPuzzles
