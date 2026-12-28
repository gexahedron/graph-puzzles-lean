module

public import GraphPuzzles.FrankPermutation.FrankStatementsBridge
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# A signed pair for permutation snarks: the proof of the theorem

The induction at the end of Section 13 of *Graph Puzzles IV.9*, from the lemmas of that section.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JEnd

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow BergeFulkersonPermutation

/-- The case without a cyclic cut of four edges. -/
theorem admissible_of_no_cut (hMatch : ModelMatchingStatement)
    (hPair : SignedPairStatement.{0, 0}) (hCuts : JointCutsStatement.{0, 0})
    {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n) (hP : NotPetersen π)
    (h4 : NoCyclicCutBelow (permGraph π) 4)
    (hno : ¬ ∃ X, IsCyclicCut (permGraph π) X ∧ cutCard (permGraph π) X = 4) :
    HasAdmissible (permGraph π) := by
  have hdeg : ∀ v, (permGraph π).degree v = 3 := fun v ↦ Path.degree_perm v
  obtain ⟨M, L, c, hM, hcard, hc, hML, hL⟩ := hMatch n π hn hP
  have hcard' : 2 * M.card + 2 = Fintype.card (Bool × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨F, U, hFU⟩ := hPair _ _ (permGraph π) hdeg M L c hM hcard' hc hML hL
  refine ⟨M, L, c, F, U, hFU, ?_⟩
  by_contra hbad
  obtain ⟨X, hX, hX4, -⟩ := hCuts _ _ (permGraph π) hdeg h4 M L c F U hFU hbad
  exact hno ⟨X, hX, hX4⟩

/-- The choice of the smallest even common interval, if there is a cyclic cut of four edges. -/
theorem exists_minEven {n : ℕ} (π : Equiv.Perm (Fin n)) (hodd : n % 2 = 1)
    (hcompl : ∀ I, CommonInterval π I → CommonInterval π Iᶜ)
    (hex : ∃ I, CommonInterval π I ∧ 4 ≤ I.card ∧ I.card + 4 ≤ n) : ∃ m, MinEven π m := by
  classical
  have hne : ∃ m, ∃ I, CommonInterval π I ∧ I.card = m ∧ m % 2 = 0 ∧ 4 ≤ m ∧ m + 4 ≤ n := by
    obtain ⟨I, hI, h4, hn⟩ := hex
    rcases Nat.mod_two_eq_zero_or_one I.card with h | h
    · exact ⟨_, I, hI, rfl, h, h4, hn⟩
    · have hc : Iᶜ.card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]
      exact ⟨_, Iᶜ, hcompl I hI, rfl, by omega, by omega, by omega⟩
  obtain ⟨D, hD, hDm, hev, h4, hn⟩ := Nat.find_spec hne
  refine ⟨Nat.find hne, h4, hev, by omega, ⟨D, hD, hDm⟩, fun I hI he h h' ↦ ?_⟩
  exact Nat.find_min' hne ⟨I, hI, rfl, he, h, h'⟩

/-- A model isomorphic to the Petersen graph has rims of length five. -/
theorem eq_five {k : ℕ} (ρ : Equiv.Perm (Fin k))
    (h : Nonempty (EndpointIso (permGraph ρ) petersen)) : k = 5 := by
  obtain ⟨f⟩ := h
  have := Fintype.card_congr f.vertexEquiv
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-- The case of a normalized block. The hypothesis `ih` is the theorem for the reduced graph. -/
theorem admissible_of_block (hSnark : SnarkModelStatement) (hRed : ReducedSnarkStatement)
    (hExt : ExtendStatement) (hThree : ThreePathsStatement) (hApart : PetersenApartStatement)
    (hCommon : PetersenCommonStatement) {k m : ℕ} (π : Equiv.Perm (Fin (k + m)))
    (ρ : Equiv.Perm (Fin k)) (hB : IsBlockSnark π m) (hR : Reduces π ρ)
    (ih : ¬ IsColourable (permGraph ρ) → NotPetersen ρ → HasAdmissible (permGraph ρ)) :
    HasAdmissible (permGraph π) := by
  have hρ := hRed k m π ρ hB hR
  by_cases hP : NotPetersen ρ
  · exact hExt k m π ρ hB hR (ih hρ hP)
  · obtain rfl := eq_five ρ (not_not.mp hP)
    have hadj := (hSnark 5 ρ (by omega) hρ).2.1
    refine hThree (5 + m) m π hB rfl ?_
    by_cases hE : EndsApart ρ
    · exact hApart m π ρ hB.min.1 hB.min.2.1 hR hadj hE
    · exact hCommon m π ρ hB hR hadj hE

/-- Theorem 1.7 for the model, in the form of an admissible signed pair. -/
theorem admissible (hMatch : ModelMatchingStatement) (hSnark : SnarkModelStatement)
    (hInt : IntervalsStatement) (hNorm : BlockNormalStatement) (hRed : ReducedSnarkStatement)
    (hPair : SignedPairStatement.{0, 0}) (hCuts : JointCutsStatement.{0, 0})
    (hExt : ExtendStatement) (hThree : ThreePathsStatement) (hApart : PetersenApartStatement)
    (hCommon : PetersenCommonStatement) (hCol : ColourIsoStatement.{0, 0, 0, 0})
    (hIso : SignedIsoStatement.{0, 0, 0, 0}) (n : ℕ) :
    ∀ π : Equiv.Perm (Fin n), 3 ≤ n → ¬ IsColourable (permGraph π) → NotPetersen π →
      HasAdmissible (permGraph π) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hn hπ hP
    obtain ⟨hodd, hadj, h7⟩ := hSnark n π hn hπ
    have h7 : 7 ≤ n := h7.resolve_right (not_not.mpr hP)
    obtain ⟨hcompl, -, h4, hiff, -⟩ := hInt n π (by omega) hadj
    by_cases hcut : ∃ X, IsCyclicCut (permGraph π) X ∧ cutCard (permGraph π) X = 4
    · obtain ⟨X, hX⟩ := hcut
      obtain ⟨I, hI, hI4, hIn, -⟩ := (hiff X).mp hX
      obtain ⟨m, hm⟩ := exists_minEven π hodd (fun I hI ↦ (hcompl I hI).1) ⟨I, hI, hI4, hIn⟩
      have hm4 := hm.1
      have hmn := hm.2.2.1
      obtain ⟨k, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by omega⟩
      obtain ⟨π', ρ, ⟨f⟩, hR, hadj', hmin'⟩ :=
        hNorm k m π (by omega) (by omega) hm.2.2.2.1
      have hB : IsBlockSnark π' m :=
        ⟨fun h ↦ hπ (hCol _ _ _ _ _ _ f.symm h), hodd, hadj' hadj, hmin' hm⟩
      refine (hIso _ _ _ _ _ _ f.symm).1 ?_
      exact admissible_of_block hSnark hRed hExt hThree hApart hCommon π' ρ hB hR
        (ih k (by omega) ρ (by omega))
    · exact admissible_of_no_cut hMatch hPair hCuts π hn hP h4 hcut

/-- **Theorem 1.7** for the model. -/
theorem modelJointStatement (hMatch : ModelMatchingStatement) (hSnark : SnarkModelStatement)
    (hInt : IntervalsStatement) (hNorm : BlockNormalStatement) (hRed : ReducedSnarkStatement)
    (hPair : SignedPairStatement.{0, 0}) (hCuts : JointCutsStatement.{0, 0})
    (hExt : ExtendStatement) (hThree : ThreePathsStatement) (hApart : PetersenApartStatement)
    (hCommon : PetersenCommonStatement) (hCol : ColourIsoStatement.{0, 0, 0, 0})
    (hIso : SignedIsoStatement.{0, 0, 0, 0}) : ModelJointStatement :=
  fun n π hn hπ hP ↦ admissible hMatch hSnark hInt hNorm hRed hPair hCuts hExt hThree hApart
    hCommon hCol hIso n π hn hπ hP

end JEnd
end FrankPermutation
end GraphPuzzles
