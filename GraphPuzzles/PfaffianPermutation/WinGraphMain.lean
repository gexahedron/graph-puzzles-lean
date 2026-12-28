module

public import GraphPuzzles.PfaffianPermutation.WinGraphClasses
public import GraphPuzzles.PfaffianPermutation.WinGraphColour
public import GraphPuzzles.PfaffianPermutation.CircuitRow
public import GraphPuzzles.PfaffianPermutation.VariantMain

@[expose] public section

/-!
# The window graph and the passage to Lemma 5.1

`classesStatement` and `classGapsStatement` are in `WinGraphClasses.lean`, `colouringStatement` is
in `WinGraphColour.lean`. This file chooses one colour for every outside circuit
(`chooseStatement`) and passes to a variant of the arrangement (`variantAnchorsStatement`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace WinGraph

open RemovableCircuits BergeFulkersonPermutation Win

variable {n m : ℕ}

/-! ### One colour for every outside circuit -/

open Classical in
/-- A colour with the property `P`, if there is one. -/
noncomputable def pick (P : Fin 3 → Prop) : Fin 3 := if h : ∃ v, P v then h.choose else 0

theorem pick_spec {P : Fin 3 → Prop} (h : ∃ v, P v) : P (pick P) := by
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The colour `v` is avoided by the whole outside circuit of `x`. -/
def Good (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n) (q : Fin (m + 1) → Fin (m + 1))
    (cA cB : Fin (m + 1) → Fin 3) (x : Fin n) (v : Fin 3) : Prop :=
  ∀ y, SameCircuit π f q x y → Avoids π f q cA cB v y

theorem good_eq {π : Equiv.Perm (Fin n)} {f : Fin (m + 1) → Fin n}
    {q : Fin (m + 1) → Fin (m + 1)} {cA cB : Fin (m + 1) → Fin 3} {x y : Fin n}
    (h : MatesA f x y ∨ MatesB π f q x y) : Good π f q cA cB x = Good π f q cA cB y := by
  have h' : MatesA f y x ∨ MatesB π f q y x := h.imp Or.symm Or.symm
  funext v
  exact propext ⟨fun H z hz ↦ H z (.head h hz), fun H z hz ↦ H z (.head h' hz)⟩

theorem chooseStatement : Win.ChooseStatement := by
  intro n m π f q hA cA cB h
  have key : ∀ x, x ∉ Set.range f →
      Avoids π f q cA cB (pick (Good π f q cA cB x)) x := fun x hx ↦
    pick_spec (h x hx) x .refl
  refine ⟨fun x ↦ pick (Good π f q cA cB x), fun x y hxy ↦ ?_, fun x y hxy ↦ ?_,
    fun j x hx ↦ ?_, fun j x hx ↦ ?_⟩
  · exact congrArg pick (good_eq (.inl (.inl hxy)))
  · exact congrArg pick (good_eq (.inr (.inl hxy)))
  · exact (key x (Circuit.not_range hA.two_le hA.reads.1 hx)).1 j hx
  · refine (key x ?_).2 j hx
    rintro ⟨k, rfl⟩
    have hqi : Function.Injective q := fun a b hab ↦ hA.reads.2.injective (by simp only [hab])
    obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.mp hqi k
    exact Circuit.not_range (h := rowB π f q) hA.two_le hA.reads.2 hx ⟨i, rfl⟩

/-! ### Passing to a variant -/

theorem support_rev {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (h : IsSupport π S) :
    IsSupport (Variant.rv π) (S.image Fin.rev) := by
  refine ⟨?_, Variant.altRow_rev h.2.1, ?_⟩
  · rw [Finset.card_image_of_injective _ Fin.rev_injective]
    exact h.1
  · have e : (S.image Fin.rev).image (Variant.rv π) = (S.image π).image Fin.rev := by
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun x _ ↦ ?_
      simp [Variant.rv_apply]
    rw [e]
    exact Variant.altRow_rev h.2.2

theorem support_inv {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)} (h : IsSupport π S) :
    IsSupport π⁻¹ (S.image π) := by
  refine ⟨?_, h.2.2, ?_⟩
  · rw [Finset.card_image_of_injective _ π.injective]
    exact h.1
  · have e : (S.image π).image (π⁻¹ : Equiv.Perm (Fin n)) = S := by
      have e' : (π⁻¹ : Equiv.Perm (Fin n)) ∘ π = id := funext fun x ↦ π.symm_apply_apply x
      rw [Finset.image_image, e', Finset.image_id]
    rw [e]
    exact h.2.1

/-- A variant carries supports to supports. -/
theorem support_variant {π π' σ : Equiv.Perm (Fin n)} (hv : IsVariant π π' σ)
    {S : Finset (Fin n)} (h : IsSupport π S) : IsSupport π' (S.image σ) := by
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using h
  · exact support_rev h
  · exact support_inv h
  · have h1 := support_rev (support_inv h)
    rw [Finset.image_image] at h1
    exact h1

theorem variantAnchorsStatement : Win.VariantAnchorsStatement := by
  rintro n m π S q hn hm hS ⟨π', σ, hv, f, hR, himg⟩
  exact ⟨π', σ, f, hv, hn, hm, hR, himg ▸ support_variant hv hS⟩

end WinGraph
end PfaffianPermutation
end GraphPuzzles
