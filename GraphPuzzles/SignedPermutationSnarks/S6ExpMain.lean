module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Putting the thin intervals back

The last step of the proof of Proposition 2.5: the replaced thin intervals are put back one after
another. One step is Lemma 2.9 (a) in a cut form in which the interval is a block.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Exp

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- A block at the first places of both rows stays there after a restriction to a larger set. -/
theorem isBlockAt_restrict_zero {I K : Finset ι} (h : T.IsBlockAt I 0 0) (hIK : I ⊆ K) :
    (T.restrict K).IsBlockAt I 0 0 := by
  obtain ⟨hne, hsub, hA, hB⟩ := Strip.isBlockAt_iff_bounds.mp h
  refine Strip.isBlockAt_of_bounds hne ?_ ?_ ?_
  · rw [Strip.labels_restrict]
    exact Finset.subset_inter hsub hIK
  · intro i hi
    have hiT := T.mem_labels.mp (hsub hi)
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Strip.rkA_restrict hiT (hIK hi), Nat.zero_add]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, hi, by simp⟩)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_inter, Strip.mem_labels] at ha
    have := (hA i hi).2
    exact (h.mem_iff_A).mpr ⟨ha.1.1, Nat.zero_le _, by omega⟩
  · intro i hi
    have hiT := T.mem_labels.mp (hsub hi)
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Strip.rkB_restrict hiT (hIK hi), Nat.zero_add]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨i, hi, by simp⟩)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_inter, Strip.mem_labels] at ha
    have := (hB i hi).2
    exact (h.mem_iff_B).mpr ⟨ha.1.1, Nat.zero_le _, by omega⟩

/-- If the new label has the ratio `τ` already, the contraction of `I` in `T|K` is a
restriction of `T`. -/
theorem contract_restrict {I K : Finset ι} {s : ι} (hK : K ⊆ T.labels) (hs : s ∈ K) :
    (T.restrict K).contract I s (T.ρ s) = T.restrict (insert s (K \ I)) := by
  have hsub : insert s (K \ I) ⊆ K := Finset.insert_subset hs Finset.sdiff_subset
  unfold Strip.contract
  rw [T.labels_restrict_of_subset hK, T.restrict_restrict_of_subset hsub]
  simp [Strip.setRatio, Strip.restrict]

/-- One step: the label `s` of ratio `1` is replaced by the labels of the common interval `I`. -/
theorem closed_step (hRot : S6RotStatement) (hGlue : GlueStatement) {I K : Finset ι} {s : ι}
    (hI : T.IsCommonInterval I) (hK : K ⊆ T.labels) (hIK : I ⊆ K) (hs : s ∈ I) (h1 : T.ρ s = 1)
    (hJ : ∀ a b, (T.S6rot a b).IsBlockAt I 0 0 → ((T.S6rot a b).restrict I).S6Jumps)
    (hcl : (T.restrict (insert s (K \ I))).Closed 1 1) : (T.restrict K).Closed 1 1 := by
  obtain ⟨hT, -, -, -, -, -, -, hBl, hRes⟩ := hRot ι T
  obtain ⟨a, b, hb⟩ := hBl I hI
  have hJ' := hJ a b hb
  have hKU : K ⊆ (T.S6rot a b).labels := by rw [(hT a b).2.2.1]; exact hK
  have hW := isBlockAt_restrict_zero hb hIK
  have hc : ((T.S6rot a b).restrict K).contract I s 1 =
      (T.S6rot a b).restrict (insert s (K \ I)) := by
    have := contract_restrict (T := T.S6rot a b) (I := I) hKU (hIK hs)
    rwa [show (T.S6rot a b).ρ s = 1 from h1] at this
  -- the closed current system of the smaller display, in the new cut form
  obtain ⟨a', b', e'⟩ := hRes (insert s (K \ I)) a b
  have hcl' : (((T.S6rot a b).restrict K).contract I s 1).Closed 1 1 := by
    rw [hc, e']
    exact ((hRot ι (T.restrict (insert s (K \ I)))).1 a' b').1.mpr hcl
  obtain ⟨x, y, hxy, hx, hy⟩ := hcl'
  -- the currents next to `s` form a jump of ratio `1`
  have hsc : s ∈ (((T.S6rot a b).restrict K).contract I s 1).α :=
    (hW.mem_contract hs 1).mpr (Or.inl rfl)
  have hj := hxy.isJump hsc
  rw [hW.rkA_contract_self hs, hW.rkB_contract_self hs, Strip.contract_ρ_self] at hj
  have hext := hJ' _ _ _ _ hj
  rw [← Strip.restrict_restrict_of_subset (T := T.S6rot a b) hIK] at hext
  obtain ⟨x', y', hcs, h1, h2, h3, h4⟩ := (hGlue ι _ I 0 0 hW).1 s 1 x y hs hxy hext
  have hWcl : ((T.S6rot a b).restrict K).Closed 1 1 :=
    ⟨x', y', hcs, by rw [h1, h2, hx], by rw [h3, h4, hy]⟩
  obtain ⟨a'', b'', e''⟩ := hRes K a b
  rw [e''] at hWcl
  exact ((hRot ι (T.restrict K)).1 a'' b'').1.mp hWcl

/-- The thin intervals are put back one after another. -/
theorem s6ExpandStatement (hRot : S6RotStatement) (hGlue : GlueStatement) :
    S6ExpandStatement := by
  intro ι _ T 𝒥
  induction 𝒥 using Finset.induction_on with
  | empty =>
    intro _ _ _ hcl
    have : T.S6core ∅ = T.labels := by simp [Strip.S6core]
    rwa [this, Strip.restrict_labels] at hcl
  | insert I 𝒥 hI𝒥 ih =>
    intro hthin hdis hJ hcl
    refine ih (fun J h ↦ hthin J (Finset.mem_insert_of_mem h))
      (fun J h J' h' ↦ hdis J (Finset.mem_insert_of_mem h) J' (Finset.mem_insert_of_mem h'))
      (fun J h ↦ hJ J (Finset.mem_insert_of_mem h)) ?_
    have hIm := Finset.mem_insert_self I 𝒥
    obtain ⟨hci, -, hone⟩ := hthin I hIm
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
    have hs' : ∀ i, i ∈ I ∧ i ∈ T.α ∧ T.ρ i = 1 ↔ i = s := by
      intro i
      rw [← Finset.mem_singleton (a := s), ← hs, Finset.mem_inter, Strip.mem_ratioClass]
    obtain ⟨hsI, hsT, hs1⟩ := (hs' s).mpr rfl
    have hdj : ∀ i ∈ I, ∀ J ∈ 𝒥, i ∉ J := by
      intro i hi J hJ𝒥 hiJ
      have hne : I ≠ J := by rintro rfl; exact hI𝒥 hJ𝒥
      exact Finset.disjoint_left.mp (hdis I hIm J (Finset.mem_insert_of_mem hJ𝒥) hne) hi hiJ
    refine closed_step hRot hGlue hci (Finset.filter_subset _ _) ?_ hsI hs1 (hJ I hIm) ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hci.subset hi, Or.inr (hdj i hi)⟩
    · have : T.S6core (insert I 𝒥) = insert s (T.S6core 𝒥 \ I) := by
        ext i
        have h := hs' i
        simp only [Strip.S6core, Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff,
          Strip.mem_labels, forall_eq_or_imp]
        constructor
        · rintro ⟨hi, h1 | ⟨h2, h3⟩⟩
          · by_cases hiI : i ∈ I
            · exact Or.inl (h.mp ⟨hiI, hi, h1⟩)
            · exact Or.inr ⟨⟨hi, Or.inl h1⟩, hiI⟩
          · exact Or.inr ⟨⟨hi, Or.inr h3⟩, h2⟩
        · rintro (rfl | ⟨⟨hi, h1 | h2⟩, hiI⟩)
          · exact ⟨hsT, Or.inl hs1⟩
          · exact ⟨hi, Or.inl h1⟩
          · exact ⟨hi, Or.inr ⟨hiI, h2⟩⟩
      rwa [this] at hcl

end S6Exp
end SignedPermutationSnarks
end GraphPuzzles
