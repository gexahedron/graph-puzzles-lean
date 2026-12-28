module

public import GraphPuzzles.FrankPermutation.ModelStatements
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Bipartizing matchings of cycle permutation graphs: statements, part 1

Section 7 of *Graph Puzzles IV.9*, the uniform grids and the corollary on oddness, for the model
`permGraph π`. The grid (Sections 8 and 9) is in `MatchingStatementsGrid.lean`, the path of a
usable step (Sections 10 and 11) in `MatchingStatementsPath.lean`.

Encoding. A label is a position `x : Fin n` on the first rim of the model, so the paper's vertex
`A_x` is `(false, x)` and `B_x` is `(true, π x)`. The successor permutations of the labels are
`rimA n = finRotate n` and `rimB π : x ↦ π⁻¹ (π x + 1)`. A direction of a rim is the choice of
the permutation or of its inverse. Signs are elements of `ℤˣ`.
-/

namespace GraphPuzzles
namespace FrankPermutation

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

/-! ### The two rims as permutations of the labels -/

/-- The successor of a label on the rim `A`. -/
def rimA (n : ℕ) : Equiv.Perm (Fin n) := finRotate n

/-- The successor of a label on the rim `B`. -/
def rimB {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (π.trans (finRotate n)).trans π.symm

/-- `α` is a direction of the rim `A` and `β` a direction of the rim `B`. -/
def Directed {n : ℕ} (π α β : Equiv.Perm (Fin n)) : Prop :=
  (α = rimA n ∨ α = (rimA n)⁻¹) ∧ (β = rimB π ∨ β = (rimB π)⁻¹)

/-- One of `α`, `β` is a direction of the rim `A` and the other a direction of the rim `B`. The
pairs of Definition 8.1 (`bm:def:grid`) are of this form, also after a reversal of `B`. -/
def Rims {n : ℕ} (π α β : Equiv.Perm (Fin n)) : Prop := Directed π α β ∨ Directed π β α

/-- The permutation is a single cycle through all `n` labels. -/
def IsCyc {n : ℕ} (α : Equiv.Perm (Fin n)) : Prop :=
  ∀ (o : Fin n) (i j : ℤ), (α ^ i) o = (α ^ j) o ↔ (n : ℤ) ∣ i - j

/-- Structural lemma: the successor permutations of the rims are single cycles. -/
def CycStatement : Prop :=
  ∀ (n : ℕ) (π α β : Equiv.Perm (Fin n)), 1 ≤ n → Rims π α β → IsCyc α ∧ IsCyc β

/-- No two labels are adjacent on both rims, in terms of the successor permutations. -/
def NoCommon {n : ℕ} (α β : Equiv.Perm (Fin n)) : Prop := ∀ x, α x ≠ β x ∧ β (α x) ≠ x

/-! ### The property to be proved, and the second matching -/

/-- There is a matching `M` of size `n - 1` such that the graph without `M` is bipartite. -/
def HasMatching {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ (M : Finset ((Bool × Fin n) ⊕ Fin n)) (c : Bool × Fin n → Bool),
    IsMatching (permGraph π) M ∧ M.card + 1 = n ∧ IsBipartition (permGraph π) M c

/-- **Lemma 7.1** (`bm:lem:second`), for an arbitrary cubic graph. If the matching `M` misses two
vertices and `c` is a bipartition of `G - M`, then the classes have the same size, the two missed
vertices lie in different classes, and `G - M` has a perfect matching. -/
def SecondStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → ∀ (M : Finset E) (c : V → Bool),
    IsMatching G M → 2 * M.card + 2 = Fintype.card V → IsBipartition G M c →
    (Finset.univ.filter fun v ↦ c v = true).card = (Finset.univ.filter fun v ↦ c v = false).card ∧
      (∃ v w, c v = true ∧ c w = false ∧ missed G M = {v, w}) ∧
      ∃ L : Finset E, Disjoint M L ∧ G.IsPerfectMatching L

/-- **Lemma 7.3** (`bm:lem:elementary`): even rims and common adjacencies. -/
def ElementaryStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → (n % 2 = 0 ∨ ¬ NoCommonAdjacency π) → HasMatching π

/-! ### The path rule -/

/-- The condition of Lemma 7.4 for the retained arcs of one rim with successor `γ`. The labels of
the sequence are `lb x`, `x ∈ X`; `Pr x y` says that the edge from `lb x` to `lb y = γ (lb x)`
is selected; `s x` is the sign. An arc of length `l` from a label of the sequence to the next one
in the direction of `γ`, which is not a selected edge, joins different signs for odd `l` and equal
signs for even `l`. -/
def ArcRule {n : ℕ} {κ : Type} (γ : Equiv.Perm (Fin n)) (X : Finset κ) (lb : κ → Fin n)
    (Pr : κ → κ → Bool) (s : κ → ℤˣ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ l : ℕ, 1 ≤ l → (γ ^ l) (lb x) = lb y →
    (∀ k, 1 ≤ k → k < l → ∀ z ∈ X, (γ ^ k) (lb x) ≠ lb z) → ¬ (l = 1 ∧ Pr x y = true) →
      s y = (-1) ^ l * s x

/-- The number of selected edges of one rim. -/
def pairCount {κ : Type} (X : Finset κ) (Pr : κ → κ → Bool) : ℕ :=
  ((X ×ˢ X).filter fun e ↦ Pr e.1 e.2 = true).card

/-- **Lemma 7.4** (`bm:lem:rule`), the path rule. The labels `lb x`, `x ∈ X`, are distinct; the
selected edges are the edges from `x` to `y` on the first rim with `HP x y` and on the second rim
with `VP x y`; no label is on two selected edges of one rim, and the number of selected edges is
one less than the number of labels. An alternating sequence has these properties, and the proof
uses nothing else. If both rims satisfy the condition on the retained arcs, then the selected
edges and the spokes at the other labels form a matching as required. The vertex with label `x` on
the second rim gets the sign `- s x`, so the condition is the same on both rims. -/
def RuleStatement : Prop :=
  ∀ (κ : Type) [DecidableEq κ] (n : ℕ) (π α β : Equiv.Perm (Fin n)), 3 ≤ n → Rims π α β →
    ∀ (X : Finset κ) (lb : κ → Fin n) (HP VP : κ → κ → Bool) (s : κ → ℤˣ),
      Set.InjOn lb X →
      (∀ x ∈ X, ∀ y ∈ X, HP x y = true → lb y = α (lb x)) →
      (∀ x ∈ X, ∀ y ∈ X, VP x y = true → lb y = β (lb x)) →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ¬ (HP x y = true ∧ HP y z = true)) →
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ¬ (VP x y = true ∧ VP y z = true)) →
      pairCount X HP + pairCount X VP + 1 = X.card →
      ArcRule α X lb HP s → ArcRule β X lb VP s → HasMatching π

/-! ### Sequences of three labels and the normal form -/

/-- The distance from `x` to `y` in the direction of `γ` is odd: the paper's `par_γ(x, y) = 1`.
For a rim of odd length and `x ≠ y`, the value is `-1` exactly if the distance in the direction of
`γ⁻¹` is odd. -/
def OddDist {n : ℕ} (γ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  ∃ l : ℕ, l < n ∧ l % 2 = 1 ∧ (γ ^ l) x = y

/-- **Lemma 7.5** (`bm:lem:three`). With `α = A^κ` and `β = B^λ` the two equations
`κ = par_A(x, B^λ x)` and `λ = par_B(x, A^κ x)` say that the distance from `x` to `β x` in the
direction of `α` and the distance from `x` to `α x` in the direction of `β` are odd. -/
def ThreeStatement : Prop :=
  ∀ (n : ℕ) (π α β : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → NoCommonAdjacency π →
    Directed π α β → ∀ x, OddDist α x (β x) → OddDist β x (α x) → HasMatching π

/-- The normal form (`bm:eq:normal`): `par_β(x, α x) = 1` and `par_α(x, β x) = -1` for every
label `x`. -/
def NormalForm {n : ℕ} (α β : Equiv.Perm (Fin n)) : Prop :=
  ∀ x, OddDist β x (α x) ∧ OddDist α⁻¹ x (β x)

/-- **Lemma 7.6** (`bm:lem:normal`). If the test of Lemma 7.5 always fails, then the normal form
holds for the rim `A` and one of the two directions of `B`. -/
def NormalStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → NoCommonAdjacency π →
    (∀ α β, Directed π α β → ∀ x, ¬ (OddDist α x (β x) ∧ OddDist β x (α x))) →
    NormalForm (rimA n) (rimB π) ∨ NormalForm (rimA n) (rimB π)⁻¹

/-! ### Oddness -/

/-- **Corollary 1.5** (`cor:oddness`) for the model. -/
def ModelOddnessStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n → ¬ IsColourable (permGraph π) → NotPetersen π →
    (∃ L : Finset ((Bool × Fin n) ⊕ Fin n), (permGraph π).IsPerfectMatching L ∧
      (oddComponents (permGraph π) Lᶜ).card = 2) ∧
    (∀ L : Finset ((Bool × Fin n) ⊕ Fin n), (permGraph π).IsPerfectMatching L →
      2 ≤ (oddComponents (permGraph π) Lᶜ).card) ∧
    ∀ (M L : Finset ((Bool × Fin n) ⊕ Fin n)) (c : Bool × Fin n → Bool),
      IsMatching (permGraph π) M → 2 * M.card + 2 = Fintype.card (Bool × Fin n) →
      IsBipartition (permGraph π) M c → Disjoint M L → (permGraph π).IsPerfectMatching L →
      (missed (permGraph π) M).card = 2 ∧ (oddComponents (permGraph π) Lᶜ).card = 2 ∧
        ∀ K ∈ oddComponents (permGraph π) Lᶜ, (K ∩ missed (permGraph π) M).card = 1

end FrankPermutation
end GraphPuzzles
