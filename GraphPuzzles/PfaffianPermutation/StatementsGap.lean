module

public import GraphPuzzles.PfaffianPermutation.Statements

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: gaps of a support and Lemma 5.1

Section 5 of *Graph Puzzles IV.8*. The anchors are `f 0, …, f m`, in this order on the row `A`,
and `f (q 0), …, f (q m)` in this order on the row `B` (`Reads π f q`). The gap `A(j+1)` of the
paper lies between `f j` and `f (j + 1)`, the gap `B(j+1)` between `f (q j)` and `f (q (j + 1))`;
the index `j : Fin (m + 1)` is the number of the gap minus one and `j + 1` is taken modulo `m + 1`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n m : ℕ}

/-- The label `x` has its slot of the row `A` in the gap `A(j+1)`. -/
def InGapA (f : Fin (m + 1) → Fin n) (j : Fin (m + 1)) (x : Fin n) : Prop :=
  0 < off (f j) x ∧ off (f j) x < off (f j) (f (j + 1))

/-- The label `x` has its slot of the row `B` in the gap `B(j+1)`. -/
def InGapB (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n) (q : Fin (m + 1) → Fin (m + 1))
    (j : Fin (m + 1)) (x : Fin n) : Prop :=
  0 < off (π (f (q j))) (π x) ∧
    off (π (f (q j))) (π x) < off (π (f (q j))) (π (f (q (j + 1))))

/-- `x` and `y` are mates on `A`: their slots form a domino of a gap, `x` in its first slot. -/
def MateA (f : Fin (m + 1) → Fin n) (x y : Fin n) : Prop :=
  ∃ j : Fin (m + 1), InGapA f j x ∧ InGapA f j y ∧ off (f j) x % 2 = 1 ∧
    off (f j) y = off (f j) x + 1

/-- `x` and `y` are mates on `B`: their slots form a domino of a gap, `x` in its first slot. -/
def MateB (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n) (q : Fin (m + 1) → Fin (m + 1))
    (x y : Fin n) : Prop :=
  ∃ j : Fin (m + 1), InGapB π f q j x ∧ InGapB π f q j y ∧
    off (π (f (q j))) (π x) % 2 = 1 ∧
    off (π (f (q j))) (π y) = off (π (f (q j))) (π x) + 1

/-- A Tait colouring of the cubic graph of the restriction to the anchors: `cs j` is the colour
of the spoke of the anchor `f j`, `cA j` the colour of the link `A(j+1)` and `cB j` the colour of
the link `B(j+1)`. -/
def ProperAnchors (q : Fin (m + 1) → Fin (m + 1)) (cs cA cB : Fin (m + 1) → Fin 3) : Prop :=
  (∀ j, cs j ≠ cA j ∧ cs (j + 1) ≠ cA j ∧ cA j ≠ cA (j + 1)) ∧
    (∀ j, cs (q j) ≠ cB j ∧ cs (q (j + 1)) ≠ cB j ∧ cB j ≠ cB (j + 1))

/-- **Lemma 5.1.** Let the anchors form a support with at least three labels, and let the cubic
graph of the restriction have a Tait colouring. Suppose that the outside labels are coloured so
that mates have the same colour (the colouring is constant on every outside circuit) and the
colour of a label differs from the colours of the two links whose gaps contain its slots. Then
the cubic graph of the arrangement has a Tait colouring. -/
def MissingStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), n % 2 = 1 → 2 ≤ m → Reads π f q →
    IsSupport π (Finset.univ.image f) →
    ∀ (cs cA cB : Fin (m + 1) → Fin 3) (d : Fin n → Fin 3), ProperAnchors q cs cA cB →
      (∀ x y, MateA f x y → d x = d y) → (∀ x y, MateB π f q x y → d x = d y) →
      (∀ j x, InGapA f j x → d x ≠ cA j) → (∀ j x, InGapB π f q j x → d x ≠ cB j) →
      Colourable π

end PfaffianPermutation
end GraphPuzzles
