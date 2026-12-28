module

public import GraphPuzzles.FrankPermutation.Statements

@[expose] public section

/-!
# Frank number and bipartizing matchings: the statements for the model

The results of *Graph Puzzles IV.9* for the model `permGraph π` of a cycle permutation graph with
rims of length `n`, and the statements that carry them to an arbitrary graph with a display.
These are the interfaces between the parts of the formalization.
-/

namespace GraphPuzzles
namespace FrankPermutation

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

/-- The model is not the Petersen graph. -/
def NotPetersen {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ Nonempty (EndpointIso (permGraph π) petersen)

/-- Lemma 2.3: in a strong orientation of a cubic graph some edge is not deletable. -/
def LowerStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → Nonempty V →
    ∀ o : Orientation E, IsStrong G o → ∃ e, ¬ IsDeletable G o e

/-- Lemma 2.9: a model without a proper colouring of its edges by three colours has rims of odd
length and no common adjacency, and it has rims of length at least seven or is the Petersen
graph. -/
def SnarkModelStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → ¬ IsColourable (permGraph π) →
    n % 2 = 1 ∧ NoCommonAdjacency π ∧ (7 ≤ n ∨ ¬ NotPetersen π)

/-- Theorem 1.2 for the model: a Frank pair. -/
def ModelFrankStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → NotPetersen π →
    ∃ o₁ o₂ : Orientation (((Bool × Fin n) ⊕ Fin n)), IsFrankPair (permGraph π) o₁ o₂

/-- Theorem 1.4 for the model. -/
def ModelMatchingStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → NotPetersen π →
    ∃ (M L : Finset (((Bool × Fin n) ⊕ Fin n))) (c : Bool × Fin n → Bool), IsMatching (permGraph π) M ∧
      M.card + 1 = n ∧ IsBipartition (permGraph π) M c ∧ Disjoint M L ∧
      (permGraph π).IsPerfectMatching L

/-- Theorem 1.7 for the model. -/
def ModelJointStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → ¬ IsColourable (permGraph π) → NotPetersen π →
    ∃ (M L : Finset (((Bool × Fin n) ⊕ Fin n))) (c : Bool × Fin n → Bool) (F U : ((Bool × Fin n) ⊕ Fin n) → ℤ),
      IsSignedPair (permGraph π) M L c F U ∧
      CutCondition (permGraph π) (fun e ↦ F e + 2 * U e) ∧
      CutCondition (permGraph π) (fun e ↦ 2 * F e - U e)

end FrankPermutation
end GraphPuzzles
