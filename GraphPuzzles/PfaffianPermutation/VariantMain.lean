module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.RemovableCircuits.TaitMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Reversing both rows and exchanging the rows

The two generators `Fin.revPerm * π * Fin.revPerm` and `π⁻¹` of the variants of an arrangement
preserve the sign rule, the absence of common links and of alternating squares, and
colourability (`variantStatement`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Variant

open RemovableCircuits

variable {n : ℕ}

/-- The arrangement with both rows reversed. -/
def rv (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := Fin.revPerm * π * Fin.revPerm

theorem rv_apply (π : Equiv.Perm (Fin n)) (x : Fin n) : rv π x = (π x.rev).rev := rfl

theorem app_inv (π : Equiv.Perm (Fin n)) (x : Fin n) : π (π⁻¹ x) = x := π.apply_symm_apply x

/-! ### The sign rule -/

theorem altRow_rev {T : Finset (Fin n)} (h : AltRow T) : AltRow (T.image Fin.rev) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hba : b < a := Fin.rev_lt_rev.mp hxy
  have hc : ((T.image Fin.rev).filter fun z ↦ a.rev < z ∧ z < b.rev) =
      (T.filter fun z ↦ b < z ∧ z < a).image Fin.rev := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, h1, h2⟩
      exact ⟨c, ⟨hc, Fin.rev_lt_rev.mp h2, Fin.rev_lt_rev.mp h1⟩, rfl⟩
    · rintro ⟨c, ⟨hc, h1, h2⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩, Fin.rev_lt_rev.mpr h2, Fin.rev_lt_rev.mpr h1⟩
  rw [hc, Finset.card_image_of_injective _ Fin.rev_injective]
  have := h b hb a ha hba
  have e : b.rev.val - a.rev.val = a.val - b.val := by
    have := a.isLt
    have := b.isLt
    simp only [Fin.val_rev]
    omega
  rwa [e]

theorem signRule_rev {π : Equiv.Perm (Fin n)} (h : SignRule π) : SignRule (rv π) := by
  intro S hS
  have hcard : (S.image Fin.rev).card = S.card :=
    Finset.card_image_of_injective _ Fin.rev_injective
  have himg : (S.image Fin.rev).image π = (S.image (rv π)).image Fin.rev := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    simp [rv_apply]
  have hS' : IsSupport π (S.image Fin.rev) :=
    ⟨by rw [hcard]; exact hS.1, altRow_rev hS.2.1, by rw [himg]; exact altRow_rev hS.2.2⟩
  have hinv : inv (rv π) S = inv π (S.image Fin.rev) := by
    refine Finset.card_nbij' (fun p ↦ (p.2.rev, p.1.rev)) (fun p ↦ (p.2.rev, p.1.rev))
      ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, rv_apply,
        Fin.rev_lt_rev] at hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, Fin.rev_lt_rev]
      exact ⟨⟨Finset.mem_image_of_mem _ hp.1.2, Finset.mem_image_of_mem _ hp.1.1⟩, hp.2⟩
    · rintro ⟨x, y⟩ hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp
      obtain ⟨⟨hx, hy⟩, h1, h2⟩ := hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, rv_apply,
        Fin.rev_lt_rev, Fin.rev_rev]
      exact ⟨⟨hb, ha⟩, Fin.rev_lt_rev.mp h1, h2⟩
    · rintro ⟨x, y⟩ _
      simp
    · rintro ⟨x, y⟩ _
      simp
  rw [hinv, h _ hS', hcard]

theorem signRule_inv {π : Equiv.Perm (Fin n)} (h : SignRule π) : SignRule π⁻¹ := by
  intro S hS
  have hcard : (S.image (π⁻¹ : Equiv.Perm (Fin n))).card = S.card := Finset.card_image_of_injective _ π⁻¹.injective
  have himg : (S.image (π⁻¹ : Equiv.Perm (Fin n))).image π = S := by
    ext x
    simp only [Finset.mem_image, exists_exists_and_eq_and, app_inv, exists_eq_right]
  have hS' : IsSupport π (S.image (π⁻¹ : Equiv.Perm (Fin n))) :=
    ⟨by rw [hcard]; exact hS.1, hS.2.2, by rw [himg]; exact hS.2.1⟩
  have hinv : inv π⁻¹ S = inv π (S.image (π⁻¹ : Equiv.Perm (Fin n))) := by
    refine Finset.card_nbij' (fun p ↦ (π⁻¹ p.2, π⁻¹ p.1)) (fun p ↦ (π p.2, π p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
        app_inv]
      exact ⟨⟨Finset.mem_image_of_mem _ hp.1.2, Finset.mem_image_of_mem _ hp.1.1⟩,
        hp.2.2, hp.2.1⟩
    · rintro ⟨x, y⟩ hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp
      obtain ⟨⟨hx, hy⟩, h1, h2⟩ := hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      simp only [app_inv] at h2
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
        app_inv]
      exact ⟨⟨hb, ha⟩, h2, h1⟩
    · rintro ⟨x, y⟩ _
      simp
    · rintro ⟨x, y⟩ _
      simp
  rw [hinv, h _ hS', hcard]

/-! ### Links -/

/-- The slot before the reversed slot. -/
theorem rot_rev_rot (x : Fin n) : finRotate n (finRotate n x).rev = x.rev := by
  have := x.isLt
  apply Fin.ext
  simp only [Tait.rotate_val, Fin.val_rev]
  split_ifs <;> omega

theorem rot_rev {a b : Fin n} (h : finRotate n a.rev = b.rev) : finRotate n b = a := by
  have := rot_rev_rot a.rev
  rwa [h, Fin.rev_rev, Fin.rev_rev] at this

theorem noCommon_rev {π : Equiv.Perm (Fin n)} (h : NoCommonAdjacency π) :
    NoCommonAdjacency (rv π) := by
  intro i
  have hj := h (finRotate n i).rev
  rw [rot_rev_rot] at hj
  simp only [rv_apply]
  exact ⟨fun e ↦ hj.1 (rot_rev e.symm).symm, fun e ↦ hj.2 (rot_rev e)⟩

theorem noCommon_inv {π : Equiv.Perm (Fin n)} (h : NoCommonAdjacency π) :
    NoCommonAdjacency π⁻¹ := by
  intro i
  constructor
  · intro e
    apply (h (π⁻¹ i)).1
    rw [← e, app_inv, app_inv]
  · intro e
    apply (h (π⁻¹ (finRotate n i))).2
    rw [e, app_inv, app_inv]

theorem link_rev {a b : Fin n} (h : Link a b) : Link a.rev b.rev := by
  rcases h with h | h
  · exact .inr (by rw [← h, rot_rev_rot])
  · exact .inl (by rw [← h, rot_rev_rot])

theorem altSquare_rev {π : Equiv.Perm (Fin n)} (h : AltSquare (rv π)) : AltSquare π := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, l1, l2, l3, l4⟩ := h
  have k {x y : Fin n} (h : x ≠ y) : x.rev ≠ y.rev := fun e ↦ h (Fin.rev_injective e)
  refine ⟨a.rev, b.rev, c.rev, d.rev, k h1, k h2, k h3, k h4, k h5, k h6,
    link_rev l1, link_rev l2, ?_, ?_⟩
  · simpa only [rv_apply, Fin.rev_rev] using link_rev l3
  · simpa only [rv_apply, Fin.rev_rev] using link_rev l4

theorem altSquare_inv {π : Equiv.Perm (Fin n)} (h : AltSquare π⁻¹) : AltSquare π := by
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, l1, l2, l3, l4⟩ := h
  have k {x y : Fin n} (h : x ≠ y) : π⁻¹ x ≠ π⁻¹ y := fun e ↦ h (π⁻¹.injective e)
  refine ⟨π⁻¹ b, π⁻¹ c, π⁻¹ d, π⁻¹ a, k h4, k h5, k h1.symm, k h6, k h2.symm, k h3.symm,
    l3, l4, ?_, ?_⟩
  · simpa only [app_inv] using l2
  · simpa only [app_inv] using l1

/-! ### Colourings -/

theorem lab_rev (π : Equiv.Perm (Fin n)) (b : Bool) (i : Fin n) :
    lab (rv π) (b, i.rev) = (lab π (b, i)).rev := by
  cases b
  · rfl
  · change (rv π).symm i.rev = (π.symm i).rev
    rw [Equiv.symm_apply_eq, rv_apply, Fin.rev_rev, Equiv.apply_symm_apply]

theorem lab_inv (π : Equiv.Perm (Fin n)) (b : Bool) (i : Fin n) :
    lab π⁻¹ (!b, i) = π (lab π (b, i)) := by
  cases b
  · rfl
  · exact (π.apply_symm_apply i).symm

theorem colourable_rev {π : Equiv.Perm (Fin n)} (h : Colourable (rv π)) : Colourable π := by
  obtain ⟨col, hc⟩ := h
  refine ⟨Sum.elim (fun x ↦ col (.inl (x.1, (finRotate n x.2).rev))) fun i ↦ col (.inr i.rev),
    Tait.isColouring_of ?_⟩
  rintro ⟨b, i⟩
  have hs (j : Fin n) : (finRotate n).symm j.rev = (finRotate n j).rev := by
    rw [Equiv.symm_apply_eq, rot_rev_rot]
  have h1 := hc.rim (b, (finRotate n i).rev)
  have h2 := hc.into (b, i.rev)
  have h3 := hc.out (b, (finRotate n i).rev)
  simp only [hs, lab_rev] at h1 h2 h3
  exact ⟨h1.symm, h2, h3⟩

theorem colourable_inv {π : Equiv.Perm (Fin n)} (h : Colourable π⁻¹) : Colourable π := by
  obtain ⟨col, hc⟩ := h
  refine ⟨Sum.elim (fun x ↦ col (.inl (!x.1, x.2))) fun i ↦ col (.inr (π i)), ?_, ?_, ?_⟩
  · rintro ⟨b, i⟩
    exact hc.rim (!b, i)
  · rintro ⟨b, i⟩
    have := hc.out (!b, i)
    rwa [lab_inv] at this
  · rintro ⟨b, i⟩
    have := hc.into (!b, i)
    rwa [lab_inv] at this

/-- Reversing both rows or exchanging them preserves the sign rule, the absence of common links
and of alternating squares, and colourability. -/
theorem variantStatement : VariantStatement := by
  rintro n π π' σ - - (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)
  · exact ⟨id, id, id, id⟩
  · exact ⟨signRule_rev, noCommon_rev, altSquare_rev, colourable_rev⟩
  · exact ⟨signRule_inv, noCommon_inv, altSquare_inv, colourable_inv⟩
  · exact ⟨fun h ↦ signRule_rev (signRule_inv h), fun h ↦ noCommon_rev (noCommon_inv h),
      fun h ↦ altSquare_inv (altSquare_rev h), fun h ↦ colourable_inv (colourable_rev h)⟩

end Variant
end PfaffianPermutation
end GraphPuzzles
