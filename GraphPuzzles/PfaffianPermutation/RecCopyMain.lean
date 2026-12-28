module

public import GraphPuzzles.PfaffianPermutation.RecCopyRow
public import GraphPuzzles.PfaffianPermutation.WinGraphMain
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# The choice of the least copy, and the naming of copies

Section 6 of *Graph Puzzles IV.8*: some copy of `H_{9b}` in the variants of an arrangement has a
lexicographically least vector of lengths (`minimalStatement`), and a naming that passes the test
`isCopy` gives labels of a variant that read as the arrangement tested (`namingStatement`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecCopy

open BergeFulkersonPermutation WinSpec
open Win (Anchored Describes bits rowList)

variable {n : ℕ}

theorem variantSupportStatement : Rec.VariantSupportStatement :=
  fun _ _ _ _ _ hv _ hS ↦ WinGraph.support_variant hv hS

/-! ### The least copy -/

theorem rev_rev : (Fin.revPerm * Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by
  ext x
  simp

theorem rev_mul_rev (a : Equiv.Perm (Fin n)) : Fin.revPerm * (Fin.revPerm * a) = a := by
  rw [← mul_assoc, rev_rev, one_mul]

theorem rev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
  inv_eq_of_mul_eq_one_right rev_rev

/-- A variant of a variant is a variant. -/
theorem variant_trans {π π' π'' σ τ : Equiv.Perm (Fin n)} (h : IsVariant π π' σ)
    (h' : IsVariant π' π'' τ) : IsVariant π π'' (τ * σ) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [IsVariant, mul_assoc, rev_mul_rev, rev_rev, rev_inv]

theorem minimalStatement : Rec.MinimalStatement := by
  intro n π π₀ σ₀ f₀ h₀ hf₀
  let T := {x : Equiv.Perm (Fin n) × (Fin 9 → Fin n) //
    (∃ σ, IsVariant π x.1 σ) ∧ Anchored x.1 x.2 rowB9b}
  have : Nonempty T := ⟨⟨(π₀, f₀), ⟨σ₀, h₀⟩, hf₀⟩⟩
  obtain ⟨⟨⟨π', f⟩, ⟨σ, hσ⟩, hf⟩, hmin⟩ :=
    Finite.exists_min fun x : T ↦ Rec.gapVec x.1.1 x.1.2
  exact ⟨π', σ, f, hσ, hf, fun π'' τ g hτ hg ↦
    not_lt.2 (hmin ⟨(π'', g), ⟨τ * σ, variant_trans hσ hτ⟩, hg⟩)⟩

/-! ### The naming of copies -/

/-- The slot of the label `x` on the first row of the variant. -/
theorem varName_apply (π : Equiv.Perm (Fin n)) (swap rev : Bool) (x : Fin n) :
    Rec.varName π swap rev x =
      if rev then (if swap then π x else x).rev else if swap then π x else x := by
  cases swap <;> cases rev <;> rfl

/-- The slot of the label `x` on the second row of the variant. -/
theorem varPerm_varName (π : Equiv.Perm (Fin n)) (swap rev : Bool) (x : Fin n) :
    Rec.varPerm π swap rev (Rec.varName π swap rev x) =
      if rev then (if swap then x else π x).rev else if swap then x else π x := by
  cases swap <;> cases rev <;> simp [Rec.varPerm, Rec.varName]

theorem namingStatement : Rec.NamingStatement := by
  intro n m π a b s K R hA hB q S swap rev k names hnames hcopy
  -- the two rows of the variant
  have hX : ∃ r, Cut r ((Rec.orientedRow R S swap rev false).map fun p ↦
      Rec.varName π swap rev (s p)) := by
    simp only [varName_apply]
    cases swap
    · exact cut_orient rev (cut_pointsIn hA S)
    · exact cut_orient rev (cut_pointsIn hB S)
  have hY : ∃ r, Cut r ((Rec.orientedRow R S swap rev true).map fun p ↦
      Rec.varPerm π swap rev (Rec.varName π swap rev (s p))) := by
    simp only [varPerm_varName]
    cases swap
    · exact cut_orient rev (cut_pointsIn hB S)
    · exact cut_orient rev (cut_pointsIn hA S)
  have hmem : ∀ p, p ∈ names ↔ p ∈ bits K S := by
    intro p
    rw [hnames, mem_rotate, Rec.orientedRow, mem_orient]
    cases swap
    · exact mem_pointsIn hA S p
    · exact mem_pointsIn hB S p
  have hnodup : names.Nodup := by
    rw [hnames]
    refine nodup_rotate (nodup_orient ?_)
    cases swap
    · exact nodup_pointsIn hA S
    · exact nodup_pointsIn hB S
  obtain ⟨r, hX⟩ := hX
  obtain ⟨r', hY⟩ := hY
  rw [isCopy, Bool.and_eq_true, beq_iff_eq] at hcopy
  obtain ⟨hlen, hread⟩ := hcopy
  rw [rowList, List.length_ofFn] at hlen
  have hM := readsAs_eq _ _ _ hread
  rw [rowList, List.map_ofFn] at hM
  refine ⟨hlen, hnodup, fun p hp ↦ (WinSupp.mem_bits.1 ((hmem p).1 hp)).1, ⟨?_, ?_⟩, ?_⟩
  · exact strictMono_of_rotate hX (fun j : Fin (m + 1) ↦ names.getD j.val 0)
      (hnames.symm.trans (eq_ofFn names hlen))
  · exact strictMono_of_rotate hY (fun j : Fin (m + 1) ↦ names.getD (q j).val 0) hM
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_and_eq_and, ← hmem]
    constructor
    · rintro ⟨j, rfl⟩
      have hj : j.val < names.length := by rw [hlen]; exact j.isLt
      exact ⟨names.getD j.val 0, by simp [hj], rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨i, by rwa [← hlen]⟩, by simp [Rec.copyMap, hi]⟩

end RecCopy
end PfaffianPermutation
end GraphPuzzles
