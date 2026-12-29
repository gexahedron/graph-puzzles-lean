module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Signed permutation snarks: Lemma 10.6, Case 3, property (ii)

`K` has two `A`-runs and `I = L_A = L_B`. If a switching put all negative edges inside `V ∖ I`, it
would give bits for `I`; by the parity count these bits are constant and the `A`-runs are odd. Then
no break lies inside `I` or inside `V ∖ I`, so there are at most two breaks.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Ctb

/-- An arc is a non-empty proper subset of the labels of the cyclic order. -/
theorem isCycArc_subset {ι : Type} [DecidableEq ι] {l : List ι} {X : Finset ι}
    (hX : Strip.IsCycArc l X) : X ⊆ l.toFinset := by
  obtain ⟨-, -, r, hr⟩ := hX
  intro i hi
  rw [← hr, List.mem_toFinset] at hi
  exact List.mem_toFinset.2 (List.mem_rotate.1 (List.mem_of_mem_take hi))

theorem isCycArc_ne {ι : Type} [DecidableEq ι] {l : List ι} {X : Finset ι} (hl : l.Nodup)
    (hX : Strip.IsCycArc l X) : X ≠ l.toFinset := by
  intro h
  have h2 := hX.2.1
  rw [h, List.toFinset_card_of_nodup hl] at h2
  exact lt_irrefl _ h2

/-- **Lemma 10.6, Case 3 (ii).** -/
theorem s10Case3IIStatement (hShift : S10ShiftStatement) (hBGeo : S10BGeoStatement)
    (hParity : S10ParityStatement) (hBound : S10BreakBoundStatement)
    (hCross : S10CrossStatement) : S10Case3IIStatement := by
  rintro ι _ T Θ S K hD hF ⟨hz, p, ℓ, p', ℓ', k, m, hAA⟩ ⟨κ, hκ⟩
  have hbits : T.S10IsBits (Θ.S10LB K) κ := fun i hi j _ ↦
    hκ i j fun h ↦ (Finset.mem_sdiff.1 h.1).2 hi
  obtain ⟨hodd, hconst⟩ := hParity ι T Θ S K κ p ℓ p' ℓ' k m hF hz hAA hbits
  obtain ⟨hA, hpar, hE, -, hNF, hfull⟩ := hAA
  have hodd' : Odd ℓ' := by
    rw [← Nat.not_even_iff_odd] at hodd ⊢
    exact fun h ↦ hodd (hpar.2 h)
  have harc := ((hBGeo ι T Θ S K hF).1 k m hE hNF).1
  have hβ : T.β.Nodup := T.perm.nodup_iff.1 T.nodup
  have hsub := isCycArc_subset harc
  have hrun : S10runs T.β (Θ.S10LB K) = 1 :=
    ((hCross ι T.β _ hβ hsub).2.2 harc.1 (isCycArc_ne hβ harc)).2.1.2 harc
  have hLA : ∀ i, i ∉ Θ.S10LB K → i ∉ Θ.S10LA K := by
    intro i hi h
    simp only [TestGraph.S10LA, TestGraph.S10LB, Finset.mem_filter, List.mem_toFinset] at hi h
    exact hi ⟨h.1, (hfull i h.1).1.1 h.2⟩
  obtain ⟨hbreak, -, hzero, -⟩ := hShift ι T Θ S K hF
  have hshift : ∀ i ∈ T.β, i ∉ Θ.S10LB K → T.S10shift Θ S i = false := fun i hi hn ↦
    (hzero hz i (T.perm.mem_iff.2 hi) (hLA i hn) hn).2.1 p ℓ p' ℓ' hA hodd hodd'
  have h2 := hBound ι T (Θ.S10LB K) ∅ hF.odd hF.five
    (fun i hi ↦ List.mem_toFinset.2 (T.perm.mem_iff.2 (List.mem_toFinset.1 (hsub hi)))) (by
      intro i j hij hR
      refine Or.inl fun hiff ↦ ?_
      by_cases hi : i ∈ Θ.S10LB K
      · exact ((hbits i hi j (hiff.1 hi)).2 hij).1 hR (hconst i hi j (hiff.1 hi))
      · have hj : j ∉ Θ.S10LB K := fun h ↦ hi (hiff.2 h)
        exact (hbreak i j hij hi hj).1 hR
          ((hshift i hij.1 hi).trans (hshift j hij.2.1 hj).symm))
  rw [hrun, Finset.card_empty] at h2
  omega

end S10Ctb
end SignedPermutationSnarks
end GraphPuzzles
