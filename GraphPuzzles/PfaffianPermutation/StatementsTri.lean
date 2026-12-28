module

public import GraphPuzzles.PfaffianPermutation.Statements

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: the steps of Lemma 3.1

The proof of Lemma 3.1 of *Graph Puzzles IV.8* (Section 3) is divided into the statements of
this file. `TriangleStatement` of `Statements.lean` follows from them.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-- `d 0, …, d (k - 1)` is a cycle of the agreement graph: distinct labels, each adjacent to the
next and the last to the first. Only the values `d i` with `i < k` matter. -/
def IsAgreeCycle (π : Equiv.Perm (Fin n)) (k : ℕ) (d : ℕ → Fin n) : Prop :=
  (∀ i < k, ∀ j < k, d i = d j → i = j) ∧ (∀ i, i + 1 < k → Agree π (d i) (d (i + 1))) ∧
    Agree π (d (k - 1)) (d 0)

/-- `d 0, …, d (k - 1)` is an induced cycle of the agreement graph: distinct labels, and `d i`,
`d j` are adjacent exactly when `j = i ± 1` modulo `k`. -/
def IsInducedAgreeCycle (π : Equiv.Perm (Fin n)) (k : ℕ) (d : ℕ → Fin n) : Prop :=
  (∀ i < k, ∀ j < k, d i = d j → i = j) ∧
    ∀ i < k, ∀ j < k, (Agree π (d i) (d j) ↔ (j = (i + 1) % k ∨ i = (j + 1) % k))

/-- Row `B` of the normal form of an induced cycle of length five: `σ₂` against `σ₁`. -/
def rowB5 : Fin 5 → Fin 5 := ![0, 2, 4, 1, 3]

/-- Row `B` of the normal form of an induced cycle of length seven: `σ₄` against `σ₂`, the labels
being named in the order of the row `A`. -/
def rowB7 : Fin 7 → Fin 7 := ![0, 2, 4, 6, 1, 3, 5]

/-- **Section 3, "Independent sets".** Without a common link and without a triangle, the
agreement graph has an induced odd cycle of length `m ≥ 5` and no odd cycle shorter than `m`. -/
def OddCycleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 5 ≤ n → NoCommonAdjacency π →
    ¬ HasTriangleIn π Finset.univ →
    ∃ (m : ℕ) (d : ℕ → Fin n), m % 2 = 1 ∧ 5 ≤ m ∧ IsInducedAgreeCycle π m d ∧
      ∀ k, k % 2 = 1 → k < m → ¬ ∃ d' : ℕ → Fin n, IsAgreeCycle π k d'

/-- **Section 3, "The length of `C`".** An induced odd cycle of the agreement graph has length at
most seven. -/
def LongCycleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ (m : ℕ) (d : ℕ → Fin n), m % 2 = 1 →
    IsInducedAgreeCycle π m d → m ≤ 7

/-- **Section 3, "The two orders on `C`"**, first enumeration. After reversing both rows or
exchanging them, the labels of an induced cycle of length five can be named `f 0, …, f 4` in the
order of the row `A` so that `f i` is adjacent to `f (i ± 1)` and the row `B` reads
`f 0, f 2, f 4, f 1, f 3`. For length seven: `f i` is adjacent to `f (i ± 4)` and the row `B` reads
`f 0, f 2, f 4, f 6, f 1, f 3, f 5` (the orders `σ₂` and `σ₄` of the paper, the labels being
renamed in the order of `A`). -/
def CycleOrdersStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ d : ℕ → Fin n,
    (IsInducedAgreeCycle π 5 d → ∃ π' σ : Equiv.Perm (Fin n), IsVariant π π' σ ∧
      ∃ f : Fin 5 → Fin n, Reads π' f rowB5 ∧
        ∀ i j : Fin 5, Agree π' (f i) (f j) ↔ (j = i + 1 ∨ i = j + 1)) ∧
    (IsInducedAgreeCycle π 7 d → ∃ π' σ : Equiv.Perm (Fin n), IsVariant π π' σ ∧
      ∃ f : Fin 7 → Fin n, Reads π' f rowB7 ∧
        ∀ i j : Fin 7, Agree π' (f i) (f j) ↔ (j = i + 4 ∨ i = j + 4))

/-- **Section 3, "The case `m = 7`".** -/
def SevenStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → NoCommonAdjacency π →
    ¬ HasTriangleIn π Finset.univ → (¬ ∃ d : ℕ → Fin n, IsAgreeCycle π 5 d) →
    ∀ f : Fin 7 → Fin n, Reads π f rowB7 →
      (∀ i j : Fin 7, Agree π (f i) (f j) ↔ (j = i + 4 ∨ i = j + 4)) → AltSquare π

/-- **Section 3, "The case `m = 5`".** -/
def FiveStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → NoCommonAdjacency π →
    ¬ HasTriangleIn π Finset.univ →
    ∀ f : Fin 5 → Fin n, Reads π f rowB5 →
      (∀ i j : Fin 5, Agree π (f i) (f j) ↔ (j = i + 1 ∨ i = j + 1)) → AltSquare π

/-- Reversing both rows or exchanging them preserves the agreement graph. -/
def AgreeVariantStatement : Prop :=
  ∀ (n : ℕ) (π π' σ : Equiv.Perm (Fin n)), IsVariant π π' σ →
    ∀ x y : Fin n, Agree π' (σ x) (σ y) ↔ Agree π x y

end PfaffianPermutation
end GraphPuzzles
