module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S8Statements

@[expose] public section

/-!
# Signed permutation snarks: Lemma 8.6 and Proposition 8.1

The case distinctions that combine the lemmas of Section 8: `s8ConfigStatement` (Lemma 8.6,
`lem:config`) and `blocksStatement` (Proposition 8.1, `prop:blocks`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Fin

/-- **Lemma 8.6** (`lem:config`). The display of `T|K` has an odd number of breaks. -/
theorem s8ConfigStatement (hBreaks : BreaksSymStatement) (hOne : S8CaseOneStatement)
    (hTwo : S8CaseTwoStatement) (hThree : S8CaseThreeStatement) : S8ConfigStatement := by
  intro ι _ T E R K 𝓛 h1 h2 h3 hE hC
  have hK : (T.erase R).IsBlock K := hC.regular.part.block K hC.mem
  have hsub : K ⊆ T.labels := by
    refine hK.subset.trans ?_
    rw [Strip.labels_erase]
    exact Finset.sdiff_subset
  have hlen : 1 ≤ (T.restrict K).len := by
    rw [Strip.len_restrict_of_subset T hsub]
    exact hC.K3.1.pos
  have hodd : Odd (T.restrict K).breaks := (hBreaks ι (T.restrict K) hlen).2.2.2.2.2
  by_cases hb : (T.restrict K).breaks = 1
  · exact hTwo ι T E R K 𝓛 h1 h3 hE hC hb
  by_cases hx : (T.restrict K).IsExceptional
  · exact hThree ι T E R K 𝓛 h1 h3 hE hC hx
  · refine hOne ι T E R K 𝓛 h1 h2 hE hC ?_ hx
    obtain ⟨k, hk⟩ := hodd
    omega

/-- If there is a doubly odd interval, there is one of largest size. -/
theorem exists_maxDoublyOdd {ι : Type} [DecidableEq ι] {T : Strip ι}
    (h : ∃ I, T.DoublyOdd I) : ∃ E, T.MaxDoublyOdd E := by
  classical
  have hb : ∀ m, (∃ J, T.DoublyOdd J ∧ J.card = m) → m ≤ T.len := by
    rintro m ⟨J, hJ, rfl⟩
    have := hJ.1.2.2
    omega
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, hE, hcard⟩ := Nat.findGreatest_spec (P := fun m ↦ ∃ J, T.DoublyOdd J ∧ J.card = m)
    (hb _ ⟨I, hI, rfl⟩) ⟨I, hI, rfl⟩
  refine ⟨E, hE, fun J hJ ↦ ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (hb _ ⟨J, hJ, rfl⟩) ⟨J, hJ, rfl⟩

/-- **Proposition 8.1** (`prop:blocks`). -/
theorem blocksStatement (hBreaks : BreaksSymStatement) (hSame : S7SameStatement)
    (hHyp : S7HypStatement) (hMax : S8MaxStatement) (hAda : S8AdaptedStatement)
    (hFirst : S8FirstStatement) (hFirstEx : S8FirstExistsStatement)
    (hOne : S8CaseOneStatement) (hTwo : S8CaseTwoStatement) (hThree : S8CaseThreeStatement)
    (hFind : S8FindOneStatement) (hLast : S8LastTwoStatement) (hHat : S8HatAdaptedStatement)
    (hSecond : S8SecondStatement) (hSecTest : S8SecondTestStatement) : BlocksStatement := by
  intro ι _ T₀ h1₀ h2₀ h3₀ h4₀
  by_contra hcl₀
  obtain ⟨E, hE₀⟩ := exists_maxDoublyOdd (not_not.mp h4₀)
  -- the working strip `T`, adapted to `E`
  obtain ⟨T, hT, hTE⟩ := (hAda ι T₀ E h1₀.odd hE₀.1).1
  obtain ⟨t1, t2, t3, -, -⟩ := hHyp ι T₀ T hT
  have h1 := t1 h1₀
  have h2 := t2 h2₀
  have h3 := t3 h3₀
  have hE : T.MaxDoublyOdd E := (hMax ι T₀ E hE₀).1 T hT
  have hcl : ¬ T.Closed 1 (-1) := fun h ↦ hcl₀ ((hSame ι T₀ T hT).2.2.2.2.1.mp h)
  -- a cut form of the display with a configuration has a flow
  have key : ∀ (U : Strip ι) (R K : Finset ι) (𝓛 : Finset (Finset ι)), T.SameDisplay U →
      ¬ U.IsConfig E R 𝓛 K := by
    intro U R K 𝓛 hU hC
    obtain ⟨u1, u2, u3, -, -⟩ := hHyp ι T U hU
    exact hcl ((hSame ι T U hU).2.2.2.2.1.mp
      (s8ConfigStatement hBreaks hOne hTwo hThree ι U E R K 𝓛 (u1 h1) (u2 h2) (u3 h3)
        ((hMax ι T E hE).1 U hU) hC))
  obtain ⟨𝓛, h𝓛⟩ := hFirstEx ι T E h1.odd hE.1 hTE hcl
  by_cases hcase : ∀ L ∈ 𝓛, Odd L.card → ¬ T.ConstOn L →
      (∃ M ∈ 𝓛, Even M.card ∧ (T.erase E).posA 𝓛 M < (T.erase E).posA 𝓛 L) ∧
      (∃ M ∈ 𝓛, Even M.card ∧ (T.erase E).posA 𝓛 L < (T.erase E).posA 𝓛 M)
  · -- Case 2
    obtain ⟨F, hF, Z, hZ, hFe, hZe, hFZ, hFp, hafter⟩ :=
      hLast ι T E 𝓛 h1 h3 hE hTE h𝓛 hcase
    obtain ⟨p, q, hpq⟩ := h𝓛.1.part.block F hF
    obtain ⟨hFd, hF1, -⟩ := (hFirst ι T E 𝓛 h1.odd hE hTE h𝓛).1 F hF hFe
    obtain ⟨hU, -, -⟩ := hHat ι T E F p q h1.odd hE.1 hTE hpq hFe hF1
    have hS := hSecond ι T E F Z 𝓛 p q h1.odd hE hTE h𝓛 hF hZ hFe hZe hFZ hpq (hFp p q hpq)
      hafter
    obtain ⟨u1, -, -, -, uD⟩ := hHyp ι T _ hU
    have hdisj : Disjoint F E := by
      have hsub := hpq.subset
      rw [Strip.labels_erase] at hsub
      exact Finset.disjoint_of_subset_left hsub Finset.sdiff_disjoint
    obtain ⟨𝓛', K, hC⟩ := hSecTest ι _ E F Z _ (u1 h1).odd ((hMax ι T E hE).1 _ hU) (uD F hFd)
      hdisj hS (fun h ↦ hcl ((hSame ι T _ hU).2.2.2.2.1.mp h))
    exact key _ F K 𝓛' hU hC
  · -- Case 1
    push Not at hcase
    obtain ⟨L, hL, hLo, hLc, hno⟩ := hcase
    obtain ⟨U, K, hU, hC⟩ := hFind ι T E L 𝓛 h1.odd hE hTE h𝓛 hL hLo hLc (by
      by_cases hb : ∃ M ∈ 𝓛, Even M.card ∧ (T.erase E).posA 𝓛 M < (T.erase E).posA 𝓛 L
      · exact .inr fun M hM hMe ↦ not_lt.mpr (hno hb M hM hMe)
      · exact .inl fun M hM hMe hlt ↦ hb ⟨M, hM, hMe, hlt⟩)
    exact key U E K 𝓛 hU hC

end S8Fin
end SignedPermutationSnarks
end GraphPuzzles
