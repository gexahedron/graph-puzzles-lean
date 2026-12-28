module

public import GraphPuzzles.BergeFulkersonPermutation.Defs
public import GraphPuzzles.RemovableCircuits.TaitColour
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: definitions

The definitions of *Graph Puzzles IV.8* in the endpoint-multigraph model.

* `IsPfaffian G`: some orientation gives all perfect matchings the same sign.
* The model `permGraph π` of `GraphPuzzles.RemovableCircuits` for rims of length `n`: the label
  `i` has the slot `i` on the row `A` and the slot `π i` on the row `B`. The forward distance on a
  row is `BergeFulkersonPermutation.off`.
* `IsSupport`, `inv`, `SignRule`; `Arrow`, `Agree`, `HasTriangleIn`; `Link`, `AltSquare`.
* `Reads π f q`: the labels `f 0, f 1, …` stand in this order on `A` and the labels
  `f (q 0), f (q 1), …` in this order on `B`; `IsVariant`, `EquivTo`; the rows `rowB9a`, `rowB9b`,
  `rowB13` of the three arrangements.
* For a copy `f` of the arrangement `rowB9b`: occupied gaps, slot codes, the fifteen types.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

universe u v

/-! ### Pfaffian orientations -/

section Pfaffian

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The tail of the edge `e` in the orientation `o`: the edge is directed from `endAt e 0` to
`endAt e 1` if `o e = false`, and the other way if `o e = true`. -/
def tail (G : LoopMultigraph V E) (o : E → Bool) (e : E) : V := G.endAt e (if o e then 1 else 0)

/-- The head of the edge `e` in the orientation `o`. -/
def head (G : LoopMultigraph V E) (o : E → Bool) (e : E) : V := G.endAt e (if o e then 0 else 1)

/-- The bijection `τ` lists the vertices of the perfect matching `M` edge by edge, each edge tail
first: `u₁, v₁, …, u_N, v_N`. -/
def IsMatchingListing (G : LoopMultigraph V E) (o : E → Bool) (M : Finset E) {N : ℕ}
    (τ : Fin (2 * N) ≃ V) : Prop :=
  ∀ k : Fin N, ∃ e ∈ M, τ ⟨2 * k.val, by omega⟩ = tail G o e ∧
    τ ⟨2 * k.val + 1, by omega⟩ = head G o e

/-- A Pfaffian orientation: for a numbering `ν` of the vertices, the sign of the permutation
that takes the vertex order to the list `u₁, v₁, …, u_N, v_N` is the same for all perfect
matchings (and all ways of listing their edges). -/
def IsPfaffianOrientation (G : LoopMultigraph V E) (o : E → Bool) : Prop :=
  ∃ (N : ℕ) (ν : V ≃ Fin (2 * N)), ∀ (M M' : Finset E) (τ τ' : Fin (2 * N) ≃ V),
    G.IsPerfectMatching M → G.IsPerfectMatching M' →
    IsMatchingListing G o M τ → IsMatchingListing G o M' τ' →
    Equiv.Perm.sign (τ.trans ν) = Equiv.Perm.sign (τ'.trans ν)

/-- A Pfaffian graph. -/
def IsPfaffian (G : LoopMultigraph V E) : Prop := ∃ o : E → Bool, IsPfaffianOrientation G o

/-- A Tait colouring: two distinct edges with a common end have different colours. -/
def IsTait (G : LoopMultigraph V E) (c : E → Fin 3) : Prop :=
  ∀ e e' : E, e ≠ e' → ∀ i j : Fin 2, G.endAt e i = G.endAt e' j → c e ≠ c e'

end Pfaffian

/-! ### Arrangements -/

variable {n : ℕ}

/-- The model has a proper colouring by three colours. -/
def Colourable (π : Equiv.Perm (Fin n)) : Prop := ∃ col, Tait.IsColouring π col

/-- The slots of `T` alternate in parity along the row cut at the slot `0`: between two slots of
`T` the difference of the positions and the number of slots of `T` strictly between them have
different parities. -/
def AltRow (T : Finset (Fin n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → (y.val - x.val + (T.filter fun z ↦ x < z ∧ z < y).card) % 2 = 1

/-- A support (for `n` odd): a set of labels of odd size such that on each row the distance from
every member forwards to the next member is odd. -/
def IsSupport (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  S.card % 2 = 1 ∧ AltRow S ∧ AltRow (S.image π)

/-- The number of pairs of labels of `S` that stand in opposite orders on the two rows, both rows
being cut at the slot `0`. -/
def inv (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ π p.2 < π p.1).card

/-- The sign rule: for every support `S` the permutation relating the two orders of `S` has the
sign `(-1) ^ ((|S| - 1) / 2)`. -/
def SignRule (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), IsSupport π S → inv π S % 2 = (S.card - 1) / 2 % 2

/-- The arrow `x → y`: both forward distances from `x` to `y` are odd. -/
def Arrow (π : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  off x y % 2 = 1 ∧ off (π x) (π y) % 2 = 1

/-- Adjacency in the agreement graph: the two forward distances have the same parity. -/
def Agree (π : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  x ≠ y ∧ off x y % 2 = off (π x) (π y) % 2

instance (π : Equiv.Perm (Fin n)) (x y : Fin n) : Decidable (Arrow π x y) := by
  unfold Arrow; infer_instance

instance (π : Equiv.Perm (Fin n)) (x y : Fin n) : Decidable (Agree π x y) := by
  unfold Agree; infer_instance

/-- The agreement graph has a triangle with its three labels in `S`. -/
def HasTriangleIn (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, Agree π x y ∧ Agree π y z ∧ Agree π x z

/-- Two slots are consecutive on a row. -/
def Link (a b : Fin n) : Prop := finRotate n a = b ∨ finRotate n b = a

instance (a b : Fin n) : Decidable (Link a b) := by
  unfold Link; infer_instance

/-- An alternating square: `w₀w₁` and `w₂w₃` are links of the row `A`, and `w₁w₂` and `w₃w₀` are
links of the row `B`. (With the roles of the rows exchanged, rename the four labels cyclically.) -/
def AltSquare (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ w₀ w₁ w₂ w₃ : Fin n, w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₀ ≠ w₃ ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
    Link w₀ w₁ ∧ Link w₂ w₃ ∧ Link (π w₁) (π w₂) ∧ Link (π w₃) (π w₀)

/-! ### Reading a set of labels as a fixed arrangement -/

/-- The labels `f 0, f 1, …, f m` stand in this cyclic order on the row `A`, and the labels
`f (q 0), f (q 1), …, f (q m)` stand in this cyclic order on the row `B`. -/
def Reads {m : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) : Prop :=
  StrictMono (fun j : Fin (m + 1) ↦ off (f 0) (f j)) ∧
    StrictMono (fun j : Fin (m + 1) ↦ off (π (f (q 0))) (π (f (q j))))

/-- The arrangements obtained from `π` by reversing both rows, by exchanging the rows, or both,
with the renaming of the labels: the label `x` of `π` is the label `σ x` of `π'`. -/
def IsVariant (π π' σ : Equiv.Perm (Fin n)) : Prop :=
  (π' = π ∧ σ = 1) ∨ (π' = Fin.revPerm * π * Fin.revPerm ∧ σ = Fin.revPerm) ∨
    (π' = π⁻¹ ∧ σ = π) ∨ (π' = Fin.revPerm * π⁻¹ * Fin.revPerm ∧ σ = Fin.revPerm * π)

/-- The restriction of the arrangement to the set `S` is equivalent to the arrangement with the
row `B` equal to `q`: after reversing both rows, exchanging them, or both, the labels of `S` can
be named `0, …, m` so that they read `0, 1, …, m` on `A` and `q 0, …, q m` on `B`. -/
def EquivTo {m : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (q : Fin (m + 1) → Fin (m + 1)) : Prop :=
  ∃ π' σ : Equiv.Perm (Fin n), IsVariant π π' σ ∧
    ∃ f : Fin (m + 1) → Fin n, Reads π' f q ∧ Finset.univ.image f = S.image σ

/-- The row `B` of the arrangement `H_{9a}` with position vector `(0,2,4,6,1,8,5,3,7)`. -/
def rowB9a : Fin 9 → Fin 9 := ![0, 4, 1, 7, 2, 6, 3, 8, 5]

/-- The row `B` of the arrangement `H_{9b}` with position vector `(0,2,7,4,8,6,1,5,3)`. -/
def rowB9b : Fin 9 → Fin 9 := ![0, 6, 1, 8, 3, 7, 5, 2, 4]

/-- The row `B` of the arrangement `H_{13}` with position vector
`(0,2,11,4,9,6,10,8,12,7,1,5,3)`. -/
def rowB13 : Fin 13 → Fin 13 := ![0, 10, 1, 12, 3, 11, 5, 9, 7, 4, 6, 2, 8]

/-! ### A copy of `H_{9b}`: gaps and types

In this part `f : Fin 9 → Fin n` names the nine anchors, with `Reads π f rowB9b`. The gap
`A(j+1)` of the paper lies between the anchors `f j` and `f (j + 1)` on `A`; the gap `B(j+1)`
lies between the anchors `f (rowB9b j)` and `f (rowB9b (j + 1))` on `B`. The index `j : Fin 9`
is the number of the gap minus one, and `j + 1` is taken modulo `9`. -/

/-- The gap `A(j+1)` is occupied. -/
def OccA (f : Fin 9 → Fin n) (j : Fin 9) : Prop := off (f j) (f (j + 1)) ≠ 1

/-- The gap `B(j+1)` is occupied. -/
def OccB (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (j : Fin 9) : Prop :=
  off (π (f (rowB9b j))) (π (f (rowB9b (j + 1)))) ≠ 1

/-- The set of gap indices given by a list of gap numbers `1, …, 9` of the paper. -/
def gapNums (l : List ℕ) : Finset (Fin 9) :=
  (l.map fun k ↦ (⟨(k + 8) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9)).toFinset

/-- The statement `I/J`: every occupied gap of `A` has its number in `I`, and every occupied gap
of `B` has its number in `J`. -/
def GapStmt (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (I J : List ℕ) : Prop :=
  (∀ j : Fin 9, OccA f j → j ∈ gapNums I) ∧ (∀ j : Fin 9, OccB π f j → j ∈ gapNums J)

/-- The label `x` has the slot code `c` on `A`: it lies in the gap `A(j+1)`, and
`c = 2 * j` for a first slot of a domino, `c = 2 * j + 1` for a second slot. -/
def HasCodeA (f : Fin 9 → Fin n) (x : Fin n) (c : ℕ) : Prop :=
  ∃ j : Fin 9, 0 < off (f j) x ∧ off (f j) x < off (f j) (f (j + 1)) ∧
    c = 2 * j.val + (off (f j) x + 1) % 2

/-- The label `x` has the slot code `c` on `B`. -/
def HasCodeB (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) (x : Fin n) (c : ℕ) : Prop :=
  ∃ j : Fin 9, 0 < off (π (f (rowB9b j))) (π x) ∧
    off (π (f (rowB9b j))) (π x) < off (π (f (rowB9b j))) (π (f (rowB9b (j + 1)))) ∧
    c = 2 * j.val + (off (π (f (rowB9b j))) (π x) + 1) % 2

/-- The fifteen types `p, P, d, q, e, Q, f, r, j, R, k, s, z, S, y` of Table 1, as pairs of slot
codes on `A` and on `B`. -/
def fifteenTypes : List (ℕ × ℕ) :=
  [(6, 12), (7, 13), (12, 8), (12, 10), (12, 11), (13, 11), (13, 13), (14, 8), (15, 8), (15, 9),
    (15, 11), (16, 2), (16, 12), (17, 3), (17, 9)]

/-- Every outside label has one of the fifteen types. -/
def AllFifteen (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) : Prop :=
  ∀ x : Fin n, x ∉ Set.range f → ∃ t ∈ fifteenTypes, HasCodeA f x t.1 ∧ HasCodeB π f x t.2

end PfaffianPermutation
end GraphPuzzles
