module

public import GraphPuzzles.PfaffianPermutation.MissingRow

@[expose] public section

/-!
# Lemma 5.1: extending a colouring through the gaps
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Missing

open RemovableCircuits BergeFulkersonPermutation

/-- **Lemma 5.1.** A Tait colouring of the graph of the anchors extends through the gaps. -/
theorem missingStatement : MissingStatement := by
  intro n m π f q hn hm hR hS cs cA cB d hP hdA hdB hgA hgB
  obtain ⟨HA, HB⟩ := hR
  obtain ⟨hc, hAA, hAB⟩ := hS
  have hfi : Function.Injective f := fun a b hab ↦ HA.injective (by simp only [hab])
  have hqi : Function.Injective q := fun a b hab ↦ HB.injective (by simp only [hab])
  have hqs : Function.Surjective q := Finite.injective_iff_surjective.mp hqi
  have himg : Finset.univ.image (fun j ↦ π (f (q j))) = (Finset.univ.image f).image π := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨q j, hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := hqs j
      exact ⟨k, hj⟩
  classical
  obtain ⟨sp, hsf, hsd⟩ : ∃ sp : Fin n → Fin 3, (∀ j, sp (f j) = cs j) ∧
      ∀ x, (∀ j, f j ≠ x) → sp x = d x := by
    refine ⟨Function.extend f cs d, fun j ↦ hfi.extend_apply _ _ _, fun x hx ↦ ?_⟩
    exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ hx j hj
  have hspA : ∀ j x, InGapA f j x → sp x = d x := by
    rintro j x hx
    refine hsd x ?_
    rintro k rfl
    exact gap_ne hm HA hx.1 hx.2
  have hspB : ∀ j x, InGapB π f q j x → sp x = d x := by
    rintro j x hx
    refine hsd x ?_
    rintro k rfl
    obtain ⟨k, rfl⟩ := hqs k
    exact gap_ne (h := fun j ↦ π (f (q j))) hm HB hx.1 hx.2
  obtain ⟨rA, hrA⟩ := row_colouring hm HA hn hc hAA cA sp
    (fun j ↦ by rw [hsf]; exact (hP.1 j).1) (fun j ↦ by rw [hsf]; exact (hP.1 j).2.1)
    (fun j ↦ (hP.1 j).2.2)
    (fun j x y h0 hy ho he ↦ by
      have hy' : off (f j) y < off (f j) (f (j + 1)) := hy
      have hgx : InGapA f j x := ⟨h0, by omega⟩
      have hgy : InGapA f j y := ⟨by omega, hy⟩
      rw [hspA j x hgx, hspA j y hgy]
      exact hdA x y ⟨j, hgx, hgy, ho, he⟩)
    (fun j x h0 hx ↦ by
      rw [hspA j x ⟨h0, hx⟩]
      exact hgA j x ⟨h0, hx⟩)
  obtain ⟨rB, hrB⟩ := row_colouring (h := fun j ↦ π (f (q j))) hm HB hn
    (by rw [himg, Finset.card_image_of_injective _ π.injective]; exact hc)
    (by rw [himg]; exact hAB) cB (fun i ↦ sp (π.symm i))
    (fun j ↦ by simp only [Equiv.symm_apply_apply, hsf]; exact (hP.2 j).1)
    (fun j ↦ by simp only [Equiv.symm_apply_apply, hsf]; exact (hP.2 j).2.1)
    (fun j ↦ (hP.2 j).2.2)
    (fun j x y h0 hy ho he ↦ by
      obtain ⟨x, rfl⟩ := π.surjective x
      obtain ⟨y, rfl⟩ := π.surjective y
      have hy' : off (π (f (q j))) (π y) < off (π (f (q j))) (π (f (q (j + 1)))) := hy
      have he' : off (π (f (q j))) (π y) = off (π (f (q j))) (π x) + 1 := he
      have hgx : InGapB π f q j x := ⟨h0, by omega⟩
      have hgy : InGapB π f q j y := ⟨by omega, hy⟩
      simp only [Equiv.symm_apply_apply]
      rw [hspB j x hgx, hspB j y hgy]
      exact hdB x y ⟨j, hgx, hgy, ho, he⟩)
    (fun j x h0 hx ↦ by
      obtain ⟨x, rfl⟩ := π.surjective x
      simp only [Equiv.symm_apply_apply]
      rw [hspB j x ⟨h0, hx⟩]
      exact hgB j x ⟨h0, hx⟩)
  refine ⟨Sum.elim (fun p ↦ cond p.1 (rB p.2) (rA p.2)) sp, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, i⟩
    · have := (hrA ((finRotate n).symm i)).2.2
      rwa [Equiv.apply_symm_apply] at this
    · have := (hrB ((finRotate n).symm i)).2.2
      rwa [Equiv.apply_symm_apply] at this
  · rintro ⟨_ | _, i⟩
    · exact (hrA i).1
    · exact (hrB i).1
  · rintro ⟨_ | _, i⟩
    · have := (hrA ((finRotate n).symm i)).2.1
      rwa [Equiv.apply_symm_apply] at this
    · have := (hrB ((finRotate n).symm i)).2.1
      rwa [Equiv.apply_symm_apply] at this

end Missing
end PfaffianPermutation
end GraphPuzzles
