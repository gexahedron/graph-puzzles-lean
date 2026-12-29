module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Lemma 5.3: flows with prescribed demands

The max-flow min-cut theorem in the form used in the proof of Lemma 5.3: either a flow with
prescribed excesses exists, or a vertex set violates the cut condition.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Net

/-- The network with a source `inr false` and a sink `inr true`. -/
def capST {V : Type} (c : V → V → ℕ) (d : V → ℤ) : V ⊕ Bool → V ⊕ Bool → ℕ
  | .inl a, .inl b => c a b
  | .inr false, .inl b => (-d b).toNat
  | .inl a, .inr true => (d a).toNat
  | _, _ => 0

/-- A flow with the excess `d v` at every vertex `v`, or a violated cut. -/
theorem demand (hM : MaxFlowMinCutStatement) {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℕ) (d : V → ℤ) (hd : ∑ v, d v = 0) :
    (∃ f : V → V → ℕ, (∀ a b, f a b ≤ c a b) ∧
      ∀ v, (∑ a, (f a v : ℤ)) - ∑ b, (f v b : ℤ) = d v) ∨
    ∃ W : Finset V, (∑ a, ∑ b, if a ∈ W ∧ b ∉ W then (c a b : ℤ) else 0) +
      (∑ v, if v ∈ W then d v else 0) ≤ -1 := by
  obtain ⟨f, W, hcap, hcons, hs, ht, hval⟩ :=
    hM (V ⊕ Bool) (capST c d) (.inr false) (.inr true) (by simp)
  have hz : ∀ a b, capST c d a b = 0 → f a b = 0 := fun a b h ↦ by
    have := hcap a b; omega
  have hsplit : ∀ v, ((-d v).toNat : ℤ) = (d v).toNat - d v := fun v ↦ by omega
  have hsum : ∑ v, ((-d v).toNat : ℤ) = ∑ v, ((d v).toNat : ℤ) := by
    simp only [hsplit, Finset.sum_sub_distrib, hd, sub_zero]
  have h1 : ∀ x, f x (.inr false) = 0 := fun x ↦ hz _ _ (by rcases x with a | (_ | _) <;> rfl)
  have h2 : ∀ x, f (.inr true) x = 0 := fun x ↦ hz _ _ (by rcases x with a | (_ | _) <;> rfl)
  have h3 : f (.inr false) (.inr true) = 0 := hz _ _ rfl
  have hc : ∀ v : V, (∑ a, (f (.inl a) (.inl v) : ℤ)) + f (.inr false) (.inl v) =
      (∑ b, (f (.inl v) (.inl b) : ℤ)) + f (.inl v) (.inr true) := fun v ↦ by
    have h := hcons (.inl v) (by simp) (by simp)
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, h1, h2] at h
    zify at h
    linarith
  have hs' : ∀ v, f (.inr false) (.inl v) ≤ (-d v).toNat := fun v ↦ hcap _ _
  have ht' : ∀ v, f (.inl v) (.inr true) ≤ (d v).toNat := fun v ↦ hcap _ _
  have hst : ∑ v, (f (.inr false) (.inl v) : ℤ) = ∑ v, (f (.inl v) (.inr true) : ℤ) := by
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ) fun v _ ↦ hc v
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm] at h
    linarith
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, h1, h3] at hval
  by_cases hfull : ∑ v, ((-d v).toNat : ℤ) ≤ ∑ v, (f (.inr false) (.inl v) : ℤ)
  · left
    have hS : ∀ v, f (.inr false) (.inl v) = (-d v).toNat := by
      have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun v ↦ (f (.inr false) (.inl v) : ℤ)) (g := fun v ↦ ((-d v).toNat : ℤ))
        (fun v _ ↦ by exact_mod_cast hs' v)).1
        (le_antisymm (Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hs' v) hfull)
      intro v; exact_mod_cast this v (Finset.mem_univ v)
    have hT : ∀ v, f (.inl v) (.inr true) = (d v).toNat := by
      have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun v ↦ (f (.inl v) (.inr true) : ℤ)) (g := fun v ↦ ((d v).toNat : ℤ))
        (fun v _ ↦ by exact_mod_cast ht' v)).1
        (le_antisymm (Finset.sum_le_sum fun v _ ↦ by exact_mod_cast ht' v)
          (by rw [← hst, ← hsum]; exact hfull))
      intro v; exact_mod_cast this v (Finset.mem_univ v)
    refine ⟨fun a b ↦ f (.inl a) (.inl b), fun a b ↦ hcap _ _, fun v ↦ ?_⟩
    have := hc v
    rw [hS, hT, hsplit] at this
    linarith
  · right
    refine ⟨Finset.univ.filter fun v ↦ Sum.inl v ∈ W, ?_⟩
    have hcut : ∑ a ∈ W, ∑ b ∈ Wᶜ, (capST c d a b : ℤ) =
        (∑ a, ∑ b, if Sum.inl a ∈ W ∧ Sum.inl b ∉ W then (c a b : ℤ) else 0) +
        (∑ a, if Sum.inl a ∈ W then ((d a).toNat : ℤ) else 0) +
        ∑ b, if Sum.inl b ∈ W then 0 else ((-d b).toNat : ℤ) := by
      have e1 : ∑ a ∈ W, ∑ b ∈ Wᶜ, (capST c d a b : ℤ) =
          ∑ a, ∑ b, if a ∈ W ∧ b ∉ W then (capST c d a b : ℤ) else 0 := by
        have e0 : ∀ (S : Finset (V ⊕ Bool)) (F : V ⊕ Bool → ℤ),
            ∑ a ∈ S, F a = ∑ a, if a ∈ S then F a else 0 := fun S F ↦ by
          rw [← Finset.sum_filter]; simp
        rw [e0]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ W
        · simp only [ha, ↓reduceIte, true_and]
          rw [e0]
          simp
        · simp [ha]
      rw [e1]
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, hs, ht, capST, Finset.sum_add_distrib]
      simp
      ring
    have hd' : ∀ v, (if Sum.inl v ∈ W then d v else 0) =
        (if Sum.inl v ∈ W then ((d v).toNat : ℤ) else 0) +
        (if Sum.inl v ∈ W then 0 else ((-d v).toNat : ℤ)) - ((-d v).toNat : ℤ) := fun v ↦ by
      split_ifs <;> omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd', Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_const_zero, Nat.cast_zero, add_zero, sub_zero] at hval
    linarith

end Net
end SignedPermutationSnarks
end GraphPuzzles
