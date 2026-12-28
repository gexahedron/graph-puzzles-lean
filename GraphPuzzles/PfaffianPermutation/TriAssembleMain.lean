module

public import GraphPuzzles.PfaffianPermutation.StatementsTri
public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: Lemma 3.1 from its steps

The agreement graph is preserved by the variants of an arrangement (`agreeVariantStatement`), and
Lemma 3.1 of *Graph Puzzles IV.8* follows from the steps stated in `StatementsTri.lean`
(`triangleStatement`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriAssemble

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-- The forward distance between two reversed slots, for distinct slots. -/
theorem off_rev {a b : Fin n} (h : a ≠ b) :
    off (Fin.revPerm a) (Fin.revPerm b) + off a b = n := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h' ↦ h (Fin.ext h')
  rw [Basic.off_eq, Basic.off_eq]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  split_ifs <;> omega

/-- Reversing both rows preserves the agreement graph. -/
theorem agree_rev (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    Agree (Fin.revPerm * π * Fin.revPerm) (Fin.revPerm x) (Fin.revPerm y) ↔ Agree π x y := by
  unfold Agree
  refine and_congr Fin.revPerm.injective.ne_iff ?_
  by_cases h : x = y
  · subst h
    simp [Basic.off_eq]
  · have h1 := off_rev h
    have h2 := off_rev (π.injective.ne h)
    have e : ∀ z : Fin n, (Fin.revPerm * π * Fin.revPerm : Equiv.Perm (Fin n)) (Fin.revPerm z) =
        Fin.revPerm (π z) := fun z ↦ by simp
    rw [e, e]
    omega

/-- Exchanging the rows preserves the agreement graph. -/
theorem agree_inv (π : Equiv.Perm (Fin n)) (x y : Fin n) :
    Agree π⁻¹ (π x) (π y) ↔ Agree π x y := by
  unfold Agree
  have e : ∀ z : Fin n, π⁻¹ (π z) = z := π.symm_apply_apply
  rw [e, e]
  exact and_congr π.injective.ne_iff eq_comm

/-- Reversing both rows or exchanging them preserves the agreement graph. -/
theorem agreeVariantStatement : AgreeVariantStatement := by
  rintro n π π' σ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x y
  · exact Iff.rfl
  · exact agree_rev π x y
  · exact agree_inv σ x y
  · exact (agree_rev π⁻¹ (π x) (π y)).trans (agree_inv π x y)

/-- Agreement in a variant, read in the original arrangement. -/
theorem agree_symm {π π' σ : Equiv.Perm (Fin n)} (hv : IsVariant π π' σ) {x y : Fin n}
    (h : Agree π' x y) : Agree π (σ.symm x) (σ.symm y) := by
  rw [← agreeVariantStatement n π π' σ hv]
  simpa using h

/-- A triangle of a variant gives a triangle of the arrangement. -/
theorem triangle_of_variant {π π' σ : Equiv.Perm (Fin n)} (hv : IsVariant π π' σ)
    (h : HasTriangleIn π' Finset.univ) : HasTriangleIn π Finset.univ := by
  obtain ⟨x, -, y, -, z, -, h1, h2, h3⟩ := h
  exact ⟨σ.symm x, Finset.mem_univ _, σ.symm y, Finset.mem_univ _, σ.symm z, Finset.mem_univ _,
    agree_symm hv h1, agree_symm hv h2, agree_symm hv h3⟩

/-- A cycle of the agreement graph of a variant gives one of the arrangement. -/
theorem cycle_of_variant {π π' σ : Equiv.Perm (Fin n)} (hv : IsVariant π π' σ) {k : ℕ}
    {d : ℕ → Fin n} (h : IsAgreeCycle π' k d) : IsAgreeCycle π k fun i ↦ σ.symm (d i) :=
  ⟨fun i hi j hj e ↦ h.1 i hi j hj (σ.symm.injective e), fun i hi ↦ agree_symm hv (h.2.1 i hi),
    agree_symm hv h.2.2⟩

/-- **Lemma 3.1** from the steps of its proof. -/
theorem triangleStatement (h1 : OddCycleStatement) (h2 : LongCycleStatement)
    (h3 : CycleOrdersStatement) (h4 : SevenStatement) (h5 : FiveStatement) :
    TriangleStatement := by
  intro n π hn hn5 hc hs
  by_contra ht
  obtain ⟨m, d, hm, hm5, hd, hmin⟩ := h1 n π hn hn5 hc ht
  have hm7 := h2 n π hn m d hm hd
  obtain rfl | rfl : m = 5 ∨ m = 7 := by omega
  · obtain ⟨π', σ, hv, f, hf, ha⟩ := (h3 n π hn d).1 hd
    obtain ⟨-, hc', hs', -⟩ := variant n π π' σ hn (by omega) hv
    exact hs (hs' (h5 n π' hn (hc' hc) (fun h ↦ ht (triangle_of_variant hv h)) f hf ha))
  · obtain ⟨π', σ, hv, f, hf, ha⟩ := (h3 n π hn d).2 hd
    obtain ⟨-, hc', hs', -⟩ := variant n π π' σ hn (by omega) hv
    refine hs (hs' (h4 n π' hn (hc' hc) (fun h ↦ ht (triangle_of_variant hv h)) ?_ f hf ha))
    rintro ⟨d', hd'⟩
    exact hmin 5 (by decide) (by decide) ⟨_, cycle_of_variant hv hd'⟩

end TriAssemble
end PfaffianPermutation
end GraphPuzzles
