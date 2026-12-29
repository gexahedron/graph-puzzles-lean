module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Odd common intervals with one label of `𝒪`

Lemma 6.7 of *Graph Puzzles V.8*: in a minimal counterexample no common interval of odd size at
least `3` contains exactly one label of `𝒪`. The two tests are assumed in the form of
`S6OddFirstStatement` and `S6OddSecondStatement`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Odb

variable {ι : Type} [DecidableEq ι]

/-- The context of Lemma 6.7 is kept when the direction of the first row changes. -/
theorem oddCtx_revA {T : Strip ι} {s : ι} (h : T.S6OddCtx s) : T.revA.S6OddCtx s where
  isOne := ⟨(Strip.mem_revA_α _).mpr h.isOne.mem, h.isOne.one,
    fun i hi ↦ h.isOne.neg i ((Strip.mem_revA_α _).mp hi)⟩
  odd := by simpa using h.odd
  five := by simpa using h.five
  noneg J hJ := h.noneg J ((Strip.isBlock_revA_iff _).mp hJ)
  least J hJ hs ho h3 := by simpa using h.least J ((Strip.isBlock_revA_iff _).mp hJ) hs ho h3

/-- The context of Lemma 6.7 is kept when the direction of the second row changes. -/
theorem oddCtx_revB {T : Strip ι} {s : ι} (h : T.S6OddCtx s) : T.revB.S6OddCtx s where
  isOne := ⟨h.isOne.mem, h.isOne.one, h.isOne.neg⟩
  odd := by simpa using h.odd
  five := by simpa using h.five
  noneg J hJ := h.noneg J ((Strip.isBlock_revB_iff _).mp hJ)
  least J hJ hs ho h3 := by simpa using h.least J ((Strip.isBlock_revB_iff _).mp hJ) hs ho h3

/-- Both tests together: every quadruple whose rows are of type N or C extends. -/
theorem ext_of_oddCtx (hFirst : S6OddFirstStatement) (hSecond : S6OddSecondStatement)
    (hSym : SymmetryStatement) {T : Strip ι} {s : ι} (h : T.S6OddCtx s) (nA nB : Bool) :
    T.S6Ext nA nB := by
  rcases hFirst ι T s nA nB h with h1 | ⟨rfl, rfl, t, hts, hA, hB⟩
  · exact h1
  have h5 : 0 < T.len := by have := h.five; omega
  have h5' : 0 < T.β.length := by rw [← T.perm.length_eq]; exact h5
  have hA' : T.revA.revB.α[T.revA.revB.len - 1]? = some t := by
    simp only [Strip.revB_α, Strip.revA_α, Strip.revB_len, Strip.revA_len]
    rw [List.getElem?_reverse (by unfold Strip.len at *; omega), ← hA]
    congr 1
    unfold Strip.len at *
    omega
  have hB' : T.revA.revB.β[T.revA.revB.len - 1]? = some t := by
    simp only [Strip.revB_β, Strip.revA_β, Strip.revB_len, Strip.revA_len]
    have hl : T.len = T.β.length := T.perm.length_eq
    rw [List.getElem?_reverse (by omega), ← hB]
    congr 1
    omega
  have h34 := hSecond ι _ s t (oddCtx_revB (oddCtx_revA h)) hts hA' hB'
  have h1 := (hSym ι _ _ _ _ _ h34).2.2.1
  rw [Strip.revB_revB] at h1
  have h2 := (hSym ι _ _ _ _ _ h1).2.1
  rw [Strip.revA_revA] at h2
  exact h2

/-- Every jump of ratio `1` extends over a strip with the context of Lemma 6.7. -/
theorem jumps_of_oddCtx (hNormal : S6NormalStatement) (hFirst : S6OddFirstStatement)
    (hSecond : S6OddSecondStatement) (hSym : SymmetryStatement) {T : Strip ι} {s : ι}
    (h : T.S6OddCtx s) : T.S6Jumps :=
  hNormal ι T fun nA nB ↦
    ⟨ext_of_oddCtx hFirst hSecond hSym h nA nB,
      ext_of_oddCtx hFirst hSecond hSym (oddCtx_revA h) nA nB,
      ext_of_oddCtx hFirst hSecond hSym (oddCtx_revB h) nA nB,
      ext_of_oddCtx hFirst hSecond hSym (oddCtx_revB (oddCtx_revA h)) nA nB⟩

/-- The strip of a least odd common interval with one label of `𝒪` in a minimal
counterexample. -/
theorem oddCtx_of_least (hInt : S6IntervalStatement) (hBasic : S6BasicStatement) {V : Strip ι}
    {I : Finset ι} {s : ι} (hV : V.S6MinCex) (hb : V.IsBlockAt I 0 0) (hlt : I.card < V.len)
    (ho : Odd I.card) (h3 : 3 ≤ I.card) (hs : I ∩ V.ratioClass 1 = {s})
    (hmin : ∀ J, V.IsCommonInterval J → Odd J.card → 3 ≤ J.card →
      (J ∩ V.ratioClass 1).card = 1 → I.card ≤ J.card) :
    (V.restrict I).S6OddCtx s := by
  obtain ⟨hCI, hSub, -⟩ := hInt ι V
  have hmem : ∀ i, i ∈ I ∧ V.ρ i = 1 ↔ i = s := by
    intro i
    have := Finset.ext_iff.mp hs i
    simp only [Finset.mem_inter, Finset.mem_singleton, Strip.ratioClass, Finset.mem_filter] at this
    rw [← this]
    exact ⟨fun h ↦ ⟨h.1, hb.subset h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hsI := (hmem s).mpr rfl
  have hneg : ∀ i ∈ I, i ≠ s → V.ρ i = -1 := fun i hi his ↦
    (Int.units_eq_one_or (V.ρ i)).resolve_left fun h ↦ his ((hmem i).mp ⟨hi, h⟩)
  have hblock : ∀ J, (V.restrict I).IsBlock J → J ⊆ I ∧ V.IsCommonInterval J := by
    intro J hJ
    obtain ⟨hJV, hJI⟩ := (hSub I J hb.isBlock).mp hJ
    exact ⟨hJI, hCI J hJV ((Finset.card_le_card hJI).trans_lt hlt)⟩
  have hne3 := (hBasic ι V I hV (hCI I hb.isBlock hlt)).1.2
  refine ⟨⟨hb.mem_restrict.mpr hsI.1, hsI.2, fun i hi ↦ hneg i (hb.mem_restrict.mp hi)⟩,
    ?_, ?_, ?_, ?_⟩
  · rwa [hb.len_restrict]
  · rw [hb.len_restrict]
    obtain ⟨k, hk⟩ := ho
    omega
  · intro J hJ h2
    obtain ⟨hJI, hJC⟩ := hblock J hJ
    by_contra hsJ
    refine (hBasic ι V J hV hJC).2 h2 fun i hi ↦ ?_
    simp only [Strip.ratioClass, Finset.mem_filter]
    exact ⟨hb.subset (hJI hi), hneg i (hJI hi) fun h ↦ hsJ (h ▸ hi)⟩
  · intro J hJ hsJ hJo hJ3
    obtain ⟨hJI, hJC⟩ := hblock J hJ
    have hJs : J ∩ V.ratioClass 1 = {s} := by
      refine Finset.Subset.antisymm ?_ ?_
      · rw [← hs]
        exact Finset.inter_subset_inter_right hJI
      · rw [Finset.singleton_subset_iff, Finset.mem_inter]
        refine ⟨hsJ, ?_⟩
        simp only [Strip.ratioClass, Finset.mem_filter]
        exact ⟨hb.subset hsI.1, hsI.2⟩
    rw [hb.len_restrict]
    exact le_antisymm (Finset.card_le_card hJI)
      (hmin J hJC hJo hJ3 (by rw [hJs, Finset.card_singleton]))

/-- **Lemma 6.7.** In a minimal counterexample no common interval of odd size at least `3`
contains exactly one label of `𝒪`. -/
theorem s6OddStatement (hRot : S6RotStatement) (hCex : S6CexSymStatement)
    (hInt : S6IntervalStatement) (hRep : S6ReplaceStatement) (hBasic : S6BasicStatement)
    (hNormal : S6NormalStatement) (hFirst : S6OddFirstStatement)
    (hSecond : S6OddSecondStatement) (hSym : SymmetryStatement) : S6OddStatement := by
  intro ι _ T I hT
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    subst hn
    intro hI ho h3 h1
    obtain ⟨hab, -, -, -, -, -, -, hfront, -⟩ := hRot ι T
    obtain ⟨a, b, hb⟩ := hfront I hI
    obtain ⟨-, -, hlab, hCI⟩ := hab a b
    have hR : (T.S6rot a b).ratioClass 1 = T.ratioClass 1 := by
      unfold Strip.ratioClass
      rw [hlab]
      rfl
    have hlt : I.card < (T.S6rot a b).len := by
      have := hI.1.2.1
      simpa [Strip.len, Strip.S6rot] using this
    have hV := (hCex ι T hT).1 a b
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
    have hctx := oddCtx_of_least hInt hBasic hV hb hlt ho h3 (by rw [hR, hs]) (by
      intro J hJ hJo hJ3 hJ1
      by_contra hc
      rw [hR] at hJ1
      exact ih J.card (not_le.mp hc) J rfl ((hCI J).mp hJ) hJo hJ3 hJ1)
    exact hRep ι _ I 1 hV hb ho h3 (by rw [hR, h1]; rfl)
      (jumps_of_oddCtx hNormal hFirst hSecond hSym hctx)

end S6Odb
end SignedPermutationSnarks
end GraphPuzzles
