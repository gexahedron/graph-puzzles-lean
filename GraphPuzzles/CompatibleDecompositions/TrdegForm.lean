module

public import GraphPuzzles.CompatibleDecompositions.SwitchFnl

@[expose] public section

/-!
# Lemma 6.2 in the form of the paper

`exists_indep_subfamily`: the transcendence degree of `𝔽₂(a)` is attained by an algebraically
independent subfamily of `a` (a transcendence basis inside the generators).  With
`lemma_6_2_bound` this gives `H_j(U_F, ∂(a)) = 0` for all `j < trdeg_{𝔽₂} 𝔽₂(a)`
(`lemma_6_2_trdeg`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Cardinal

universe u

section Subfamily

variable {K : Type*} [Field K] {F : Type u} [Field F] [Algebra K F]

/-- A transcendence basis of `K(a)` can be chosen among the `a_k`. -/
theorem exists_indep_subfamily {σ : Type*} [Finite σ] (a : σ → F) :
    ∃ (ι : Type u) (_ : Fintype ι) (f : ι → σ), AlgebraicIndependent K (a ∘ f) ∧
      (Fintype.card ι : Cardinal) = Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) := by
  set A := IntermediateField.adjoin K (Set.range a)
  let a' : σ → A := fun k ↦ ⟨a k, IntermediateField.subset_adjoin K _ ⟨k, rfl⟩⟩
  set B := Algebra.adjoin K (Set.range a')
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr Subtype.val_injective
  have himg : Set.range a = (IntermediateField.val A) '' Set.range a' := by
    ext x; simp [a']
  have : IsFractionRing B A := IsFractionRing.of_field B A fun z ↦ by
    obtain ⟨r, hr, s, hs, hz⟩ := IntermediateField.mem_adjoin_iff_div.mp z.2
    rw [himg, Algebra.adjoin_image] at hr hs
    obtain ⟨r', hr', rfl⟩ := hr
    obtain ⟨s', hs', rfl⟩ := hs
    refine ⟨⟨r', hr'⟩, ⟨s', hs'⟩, Subtype.val_injective ?_⟩
    rw [hz, IntermediateField.coe_div]
    rfl
  have : Algebra.IsAlgebraic B A := IsLocalization.isAlgebraic _ (nonZeroDivisors B)
  have : FaithfulSMul K A :=
    (faithfulSMul_iff_algebraMap_injective K A).mpr (algebraMap K A).injective
  obtain ⟨t, hts, htb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range a')
  have hfin : t.Finite := (Set.finite_range a').subset hts
  let : Fintype t := hfin.fintype
  have hpre : ∀ x : t, ∃ k, a' k = x := fun x ↦ hts x.2
  choose g hg using hpre
  refine ⟨t, inferInstance, g, ?_, ?_⟩
  · have hcomp : a ∘ g = (IntermediateField.val A) ∘ ((↑) : t → A) := by
      funext x
      simp only [Function.comp_apply, IntermediateField.coe_val]
      rw [← hg x]
    rw [hcomp]
    exact htb.1.map' (IntermediateField.val A).injective
  · rw [← htb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]

end Subfamily

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E) (T : TransitionSystem G)
variable {F : Type u} [Field F] [Algebra F₂ F]

/-- **Lemma 6.2** (`lem:trdeg`), as stated in the paper: `H_j(U_F, ∂(a)) = 0` for all
`j < trdeg_{𝔽₂} 𝔽₂(a)`, given the odd-cycle input for `a`. -/
theorem lemma_6_2_trdeg (hT6 : HasDisjointSpanningTrees G 6) (a : Fin (rk G T) → F)
    (hodd : ∀ e, T.IsCycleComp e → Odd (T.comp e).card → 5 ≤ (T.comp e).card →
      OddLocal (chiA G T a) (T.comp e) ((T.comp e).card / 2) (T.faceSp F (T.comp e)))
    (j : ℕ) (hj : (j : Cardinal) < Algebra.trdeg F₂ (IntermediateField.adjoin F₂ (Set.range a))) :
    ExactRel (chiA G T a) (T.faceSp F univ) ⊥ j := by
  obtain ⟨ι, _, f, hf, hcard⟩ := exists_indep_subfamily (K := F₂) a
  rw [← hcard] at hj
  have hj' : j < Fintype.card ι := by exact_mod_cast hj
  exact lemma_6_2_bound G T hT6 a hodd f hf j (by omega)

end CompatibleDecompositions
end GraphPuzzles
