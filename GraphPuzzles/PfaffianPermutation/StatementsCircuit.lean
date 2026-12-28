module

public import GraphPuzzles.PfaffianPermutation.StatementsGap

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: outside circuits

Section 5 of *Graph Puzzles IV.8*: the outside labels of a support fall into outside circuits,
along which the mates on `A` and on `B` alternate, and every outside circuit has at least six
labels. Notation as in `StatementsGap.lean`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n m : ℕ}

/-- `x` and `y` are mates on the row `A`, in either order. -/
def MatesA (f : Fin (m + 1) → Fin n) (x y : Fin n) : Prop := MateA f x y ∨ MateA f y x

/-- `x` and `y` are mates on the row `B`, in either order. -/
def MatesB (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n) (q : Fin (m + 1) → Fin (m + 1))
    (x y : Fin n) : Prop := MateB π f q x y ∨ MateB π f q y x

/-- `z 0, z 1, …` are successive labels of an outside circuit. For `r = false` the labels `z i`
and `z (i + 1)` are mates on `A` for even `i` and on `B` for odd `i`; for `r = true` the rows
are exchanged. -/
def IsTraversal (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) (r : Bool) (z : ℕ → Fin n) : Prop :=
  ∀ i, if (i + r.toNat) % 2 = 0 then MatesA f (z i) (z (i + 1))
    else MatesB π f q (z i) (z (i + 1))

/-- Every outside label has exactly one mate on each row, and mates are outside labels. -/
def MatesStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), n % 2 = 1 → 2 ≤ m → Reads π f q →
    IsSupport π (Finset.univ.image f) →
    (∀ x, x ∉ Set.range f → (∃ y, MatesA f x y) ∧ ∃ y, MatesB π f q x y) ∧
    (∀ x y y', MatesA f x y → MatesA f x y' → y = y') ∧
    (∀ x y y', MatesB π f q x y → MatesB π f q x y' → y = y') ∧
    (∀ x y, MatesA f x y → x ∉ Set.range f ∧ y ∉ Set.range f ∧ x ≠ y) ∧
    (∀ x y, MatesB π f q x y → x ∉ Set.range f ∧ y ∉ Set.range f ∧ x ≠ y)

/-- **Outside circuits.** Without a common link and without an alternating square, every outside
label `x` and every row `r` give a traversal `z` of the outside circuit of `x` that starts at `x`
along the row `r`: it is periodic with a period `p ≥ 6`, its first `p` labels are distinct, and
they are closed under taking mates. -/
def CircuitStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), n % 2 = 1 → 2 ≤ m → Reads π f q →
    IsSupport π (Finset.univ.image f) → NoCommonAdjacency π → ¬ AltSquare π →
    ∀ x : Fin n, x ∉ Set.range f → ∀ r : Bool,
      ∃ (z : ℕ → Fin n) (p : ℕ), z 0 = x ∧ IsTraversal π f q r z ∧
        (∀ i, z i ∉ Set.range f) ∧ 6 ≤ p ∧ p % 2 = 0 ∧ (∀ i, z (i + p) = z i) ∧
        (∀ i < p, ∀ j < p, z i = z j → i = j) ∧
        (∀ i y, MatesA f (z i) y ∨ MatesB π f q (z i) y → ∃ j < p, z j = y)

end PfaffianPermutation
end GraphPuzzles
