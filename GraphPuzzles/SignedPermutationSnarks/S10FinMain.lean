module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Lemma 10.5 and Lemma 10.6

`s10SetsStatement` is Lemma 10.5, `s10ShoreStatement` is Lemma 10.6; both are assembled from the
cases of Section 10.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Fin

variable {ι : Type} [DecidableEq ι]

/-- Lemma 9.2 for `D ≥ 5`. -/
theorem simple (hNo : S9NoIntervalStatement) {T : Strip ι} (h1 : T.H1) (h3 : T.H3) (h4 : T.H4)
    (hD : 5 ≤ T.breaks) : T.S10Simple :=
  ⟨h1.odd, h1.five, (hNo ι T h1 h3 h4 hD).1, (hNo ι T h1 h3 h4 hD).2⟩

/-- **Lemma 10.5.** -/
theorem s10SetsStatement (hNo : S9NoIntervalStatement) (hTight : S10TightStatement) :
    S10SetsStatement := fun ι _ T h1 h3 h4 hD ↦ hTight ι T (simple hNo h1 h3 h4 hD)

/-- **Lemma 10.6.** -/
theorem s10ShoreStatement (hNo : S9NoIntervalStatement) (hGood : S9TestGoodStatement)
    (hOpen : S10OpenStatement) (hC1 : S10Case1Statement) (hC2 : S10Case2Statement)
    (hC3 : S10Case3Statement) (hC3II : S10Case3IIStatement) (hC3III : S10Case3IIIStatement)
    (hC4 : S10Case4Statement) (hC4C : S10Case4CStatement) : S10ShoreStatement := by
  intro ι _ T h1 h3 h4 hD
  have hs := simple hNo h1 h3 h4 hD
  refine ⟨fun d r hr hR hfail ↦ ?_, fun x hx hfail ↦ ?_⟩
  · have hnc := ((hGood ι T h1.odd h1.five).1 d r hr hR).2
    obtain ⟨S, K, hF, -, hK⟩ := hOpen ι T (T.testR d r) h1 h3 h4
      (Or.inl ⟨d, r, ⟨hr, hR, Or.inl hD⟩, rfl⟩) hnc fun h ↦ hfail ⟨hnc, h⟩
    have hz : TV.z ∉ K := fun h ↦ by
      have := hF.bar.comp.2.1 h
      simp [TestGraph.verts, Strip.testR] at this
    rcases hK hz with h | h
    · by_cases hsub : (T.testR d r).S10LA K ⊆ (T.testR d r).S10LB K
      · exact ⟨_, (hC4 ι T _ S K hs hD hF h).1 d r hr rfl hsub⟩
      · exact ⟨_, hC4C ι T d r S K hs hD hr hF h hsub⟩
    · exact ⟨_, (hC3 ι T _ S K hF h).2.1 d r hr rfl, hC3II ι T _ S K hD hF h,
        hC3III ι T d r S K hr hR hF h⟩
  · by_cases hc : (T.testE x).Conflict
    · exact ⟨_, hC1 ι T x hs hx hc⟩
    obtain ⟨S, K, hF, hZ, hK⟩ := hOpen ι T (T.testE x) h1 h3 h4
      (Or.inr ⟨x, hx, hD, rfl⟩) hc fun h ↦ hfail ⟨hc, h⟩
    by_cases hz : TV.z ∈ K
    · exact ⟨_, hC2 ι T x S K hx hF (hZ hz)⟩
    rcases hK hz with h | h
    · exact ⟨_, (hC4 ι T _ S K hs hD hF h).2 x hx rfl⟩
    · obtain ⟨hb, -, hxy⟩ := hC3 ι T _ S K hF h
      exact ⟨_, hb, (hxy x hx rfl).1, (hxy x hx rfl).2,
        fun κ hκ ↦ (hC3II ι T _ S K hD hF h ⟨κ, hκ⟩).elim⟩

end S10Fin
end SignedPermutationSnarks
end GraphPuzzles
