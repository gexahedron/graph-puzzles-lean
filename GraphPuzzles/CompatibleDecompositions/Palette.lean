module

public import GraphPuzzles.Core.Color
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Colours and palettes

The four colours are `Fin 4`.  A *palette* is a set of two colours; it is identified with its
indicator vector in `F₂⁴` (Section 2 of the paper).  The complementary palette `p⋆` satisfies
`p + p⋆ = u = (1,1,1,1)`.  We prove the dimer identity `(2.2)`, `∑ₚ p ⊗ p⋆ = 0`, in the form
`∑ₚ β p p⋆ = 0` for every bilinear map `β`, and the spanning property of palettes used in the
proof of Lemma 2.3.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open scoped BigOperators

/-- A palette: a set of two of the four colours. -/
abbrev Palette := {p : Finset (Fin 4) // p.card = 2}

namespace Palette

/-- The indicator vector of a palette. -/
def vec (p : Palette) : Fin 4 → F₂ := fun a ↦ if a ∈ p.1 then 1 else 0

/-- The complementary palette. -/
def compl (p : Palette) : Palette :=
  ⟨Finset.univ \ p.1, by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), p.2]; rfl⟩

@[simp] theorem compl_val (p : Palette) : (compl p).1 = Finset.univ \ p.1 := rfl

@[simp] theorem compl_compl (p : Palette) : compl (compl p) = p := by
  apply Subtype.ext
  simp

theorem compl_ne (p : Palette) : compl p ≠ p := by
  revert p; decide

theorem mem_compl {p : Palette} {a : Fin 4} : a ∈ (compl p).1 ↔ a ∉ p.1 := by simp

/-- The all-ones vector `u`. -/
def u : Fin 4 → F₂ := fun _ ↦ 1

theorem vec_add_vec_compl (p : Palette) : vec p + vec (compl p) = u := by
  funext a
  by_cases h : a ∈ p.1 <;> simp [vec, u, h]

theorem vec_compl (p : Palette) : vec (compl p) = vec p + u := by
  rw [← vec_add_vec_compl p]
  funext a
  simp only [Pi.add_apply]
  rw [← add_assoc, F₂_add_self, zero_add]

theorem sum_vec (p : Palette) : ∑ a, vec p a = 0 := by
  revert p; decide

/-- The palette vectors are the vectors of `D` with exactly two nonzero entries; the
coordinates at the colours of the palette equal `1`. -/
theorem vec_apply (p : Palette) (a : Fin 4) : vec p a = if a ∈ p.1 then 1 else 0 := rfl

/-- The coordinate identity behind `(2.2)`: for all colours `a, b`,
`∑ₚ pₐ (p⋆)_b = 0` in `F₂`. -/
theorem sum_vec_mul_vec_compl (a b : Fin 4) :
    ∑ p : Palette, vec p a * vec (compl p) b = 0 := by
  revert a b; decide

/-- Every vector of `F₂⁴` is the sum of its coordinates times the standard basis vectors. -/
theorem eq_sum_single (x : Fin 4 → F₂) : x = ∑ a, x a • (Pi.single a 1 : Fin 4 → F₂) := by
  funext b
  simp [Finset.sum_apply, Pi.single_apply]

/-- Linear maps on `F₂⁴` are given by their values on the standard basis. -/
theorem linearMap_apply_eq {M : Type*} [AddCommGroup M] [Module F₂ M]
    (f : (Fin 4 → F₂) →ₗ[F₂] M) (y : Fin 4 → F₂) :
    f y = ∑ a, y a • f (Pi.single a 1) := by
  conv_lhs => rw [eq_sum_single y]
  simp [map_sum, map_smul]

/-- **Identity (2.2).** `∑ₚ p ⊗ p⋆ = 0`, for every bilinear map `β` on `F₂⁴`. -/
theorem sum_bilin_compl {M : Type*} [AddCommGroup M] [Module F₂ M]
    (β : (Fin 4 → F₂) →ₗ[F₂] (Fin 4 → F₂) →ₗ[F₂] M) :
    ∑ p : Palette, β (vec p) (vec (compl p)) = 0 := by
  have hexp : ∀ x y : Fin 4 → F₂, β x y = ∑ a, ∑ b, (x a * y b) • β (Pi.single a 1)
      (Pi.single b 1) := by
    intro x y
    rw [linearMap_apply_eq β x, LinearMap.sum_apply]
    apply Finset.sum_congr rfl; intro a _
    rw [LinearMap.smul_apply, linearMap_apply_eq (β (Pi.single a 1)) y, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [smul_smul]
  rw [Finset.sum_congr rfl (fun p _ ↦ hexp (vec p) (vec (compl p))), Finset.sum_comm]
  apply Finset.sum_eq_zero; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro b _
  rw [← Finset.sum_smul, sum_vec_mul_vec_compl, zero_smul]

/-- The finite check behind the spanning claim of Lemma 2.3: if a linear form is nonzero on
some palette, it is nonzero on one of any four palettes. -/
theorem exists_mem_ne_zero_of_four_aux :
    ∀ c : Fin 4 → F₂, ∀ P : Finset Palette, 4 ≤ P.card → ∀ p₀ : Palette,
      ∑ a, vec p₀ a * c a ≠ 0 → ∃ p ∈ P, ∑ a, vec p a * c a ≠ 0 := by
  decide

/-- Any four palettes span `D`: a linear form that is nonzero on some palette is nonzero on
one of any four palettes. -/
theorem exists_mem_ne_zero_of_four (f : (Fin 4 → F₂) →ₗ[F₂] F₂) {P : Finset Palette}
    (hP : 4 ≤ P.card) {p₀ : Palette} (h₀ : f (vec p₀) ≠ 0) : ∃ p ∈ P, f (vec p) ≠ 0 := by
  have := exists_mem_ne_zero_of_four_aux (fun a ↦ f (Pi.single a 1)) P hP p₀
    (by rw [linearMap_apply_eq f] at h₀; simpa [mul_comm] using h₀)
  obtain ⟨p, hp, hne⟩ := this
  exact ⟨p, hp, by rw [linearMap_apply_eq f]; simpa [mul_comm] using hne⟩

/-- The palette `{a, 4}` (colour `3 : Fin 4` plays the role of colour `4`). -/
def withLast (a : Fin 4) (ha : a ≠ 3) : Palette :=
  ⟨{a, 3}, Finset.card_pair ha⟩

theorem vec_withLast (a : Fin 4) (ha : a ≠ 3) :
    vec (withLast a ha) = Pi.single a 1 + Pi.single 3 1 := by
  funext b
  by_cases hb : b = a
  · subst hb
    simp [vec, withLast, ha]
  · by_cases hb3 : b = 3
    · subst hb3
      simp [vec, withLast, Ne.symm ha]
    · simp [vec, withLast, hb, hb3]

end Palette

end CompatibleDecompositions
end GraphPuzzles
