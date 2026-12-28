module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# Rainbow words on four groups: the finite count

The rainbow words of a loopless pairing are described by the permutations of the colours which
preserve the *type* `h x`, the group joined to the terminal `x` of the group `A`
(`RainMain.lean`). This file contains the resulting count over the permutations of four colours.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Rain

/-- The number of inversions of `f` is even. -/
def invEven (f : Fin 4 → Fin 4) : Bool :=
  (((decide (f 1 < f 0) ^^ decide (f 2 < f 0)) ^^ (decide (f 3 < f 0) ^^ decide (f 2 < f 1))) ^^
    (decide (f 3 < f 1) ^^ decide (f 3 < f 2))) == false

/-- The condition at `C` in `rain4`. -/
theorem card_inversions (f : Fin 4 → Fin 4) :
    Nat.card {q : Fin 4 × Fin 4 // q.1 < q.2 ∧ f q.2 < f q.1} % 2 = 0 ↔ invEven f = true := by
  have h : Nat.card {q : Fin 4 × Fin 4 // q.1 < q.2 ∧ f q.2 < f q.1} =
      (if f 1 < f 0 then 1 else 0) + (if f 2 < f 0 then 1 else 0) +
      (if f 3 < f 0 then 1 else 0) + (if f 2 < f 1 then 1 else 0) +
      (if f 3 < f 1 then 1 else 0) + (if f 3 < f 2 then 1 else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four]
    simp
    ring
  rw [h, invEven]
  by_cases h1 : f 1 < f 0 <;> by_cases h2 : f 2 < f 0 <;> by_cases h3 : f 3 < f 0 <;>
    by_cases h4 : f 2 < f 1 <;> by_cases h5 : f 3 < f 1 <;> by_cases h6 : f 3 < f 2 <;>
    simp only [h1, h2, h3, h4, h5, h6] <;> decide

theorem invEven_perm : ∀ p : Equiv.Perm (Fin 4),
    invEven p = decide (Equiv.Perm.sign p = 1) := by
  decide +kernel

theorem invEven_comp {f p : Fin 4 → Fin 4} (hf : Function.Injective f)
    (hp : Function.Injective p) : invEven (f ∘ p) = (invEven f == invEven p) := by
  have h1 := invEven_perm (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf))
  have h2 := invEven_perm (Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp))
  have h3 := invEven_perm (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf) *
    Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp))
  rw [Equiv.Perm.sign_mul] at h3
  change invEven f = _ at h1
  change invEven p = _ at h2
  change invEven (f ∘ p) = _ at h3
  rw [h1, h2, h3]
  rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf))) with a | a <;>
    rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp))) with b | b <;>
    rw [a, b] <;> decide

/-- The colour change in the group `g`: the colours joined to `A` are fixed. -/
def shift (h : Fin 4 → Fin 4) (ρ : Fin 4 → Fin 4) (g x : Fin 4) : Fin 4 :=
  if g = 0 ∨ h x = g then x else ρ x

/-- The finite count: `a! b! c!`, halved by the parity at `C`, for all types `h` and both
parities `ε`. -/
theorem count_types : ∀ (h : Fin 4 → Fin 4) (ε : Bool), (∀ x, h x ≠ 0) →
    ((Finset.univ.filter fun ρ : Equiv.Perm (Fin 4) ↦
      (∀ x, h (ρ x) = h x) ∧ (invEven (shift h ρ 2) == ε) = true).card % 2 = 1 ↔
    ((Finset.univ.filter fun x ↦ h x = 2).card = 1 ∨
      ((Finset.univ.filter fun x ↦ h x = 2).card = 0 ∧
        (Finset.univ.filter fun x ↦ h x = 1).card % 2 = 1))) := by
  decide +kernel

end Rain
end BergeFulkersonPermutation
end GraphPuzzles
