module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.RemovableCircuits.PetersenUnique

@[expose] public section

/-! # The spoke permutations of both Petersen closures. -/

namespace GraphPuzzles
namespace NineHalves
namespace S13Per

open LoopMultigraph RemovableCircuits

/-- The rims of a model display of the Petersen graph have length `5`. -/
theorem length_eq_five {n : ℕ} {π : Equiv.Perm (Fin n)}
    (f : EndpointIso (permGraph π) petersen) : n = 5 := by
  have h := Fintype.card_congr f.vertexEquiv
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- The permutations of five positions without a common adjacency are the maps `i ↦ k ± 2i`. -/
theorem odd_check : ∀ σ : Equiv.Perm (Fin 5), NoCommonAdjacency σ →
    ∃ k < 5, (∀ i, (σ i).val = (k + 2 * i.val) % 5) ∨
      ∀ i, (σ i).val = (k + 3 * i.val) % 5 := by
  decide +kernel

/-- The permutations `ρ` of four positions for which `capPerm ρ` has no common adjacency. -/
theorem even_check : ∀ ρ : Equiv.Perm (Fin 4), NoCommonAdjacency (capPerm ρ) →
    (∀ i, (ρ i).val = [1, 3, 0, 2].getD i.val 0) ∨
      ∀ i, (ρ i).val = [2, 0, 3, 1].getD i.val 0 := by
  decide +kernel

/-- **Perms**. -/
theorem fcPermsStatement : FcPermsStatement := by
  intro p q σ ρ _
  constructor
  · rintro ⟨f⟩
    obtain rfl := length_eq_five f
    exact ⟨rfl, odd_check σ (Petersen.noCommonAdjacency f)⟩
  · rintro ⟨f⟩
    obtain rfl : q = 4 := by have := length_eq_five f; omega
    exact ⟨rfl, even_check ρ (Petersen.noCommonAdjacency f)⟩

end S13Per
end NineHalves
end GraphPuzzles
