module

public import GraphPuzzles.PfaffianPermutation.StatementsCircuit
public import GraphPuzzles.PfaffianPermutation.WinSpecEasy

@[expose] public section

/-!
# Windows: configurations that occur in an arrangement, and the chain of statements for Lemma 5.2

The specification `WinSpec*` computes with configurations `c : WinSpec.Conf` and windows
`w : WinSpec.Win`. This file says what it means that they *occur* in an arrangement `π` with the
anchors `f`, `q` (`Occurs`, `WinOccurs`), and states the facts that lead from the closed
computations `WinSpec.easy9a` and `WinSpec.easy13` to `EasyStatement`. The definitions serve
Sections 5, 6 and 9 of *Graph Puzzles IV.8*. The proofs are assembled in `WinMain.lean`.

A row is given by the slots `h 0, …, h m` of the anchors and by the slots `s 0, s 1, …` of some
labels: `h = f`, `s = y` for `A`, and `h = rowB π f q`, `s = fun i ↦ π (y i)` for `B`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Win

open RemovableCircuits BergeFulkersonPermutation WinSpec

variable {n m : ℕ}

/-! ### Anchors -/

/-- The setting of Section 5: `n` is odd, and the anchors `f 0, …, f m`, at least three, form a
support and read `0, …, m` on `A` and `q 0, …, q m` on `B`. -/
structure Anchored (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) : Prop where
  odd : n % 2 = 1
  two_le : 2 ≤ m
  reads : Reads π f q
  support : IsSupport π (Finset.univ.image f)

/-- The slots of the anchors on `B`, in the order of this row. -/
def rowB (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n) (q : Fin (m + 1) → Fin (m + 1))
    (j : Fin (m + 1)) : Fin n := π (f (q j))

/-- The row `B` of the anchors as a list of numbers: the argument `H` of the specification. -/
def rowList (q : Fin (m + 1) → Fin (m + 1)) : List ℕ := List.ofFn fun j ↦ (q j).val

/-! ### Configurations and windows that occur -/

/-- The slot `x` has the slot code `c` on the row whose anchors have the slots `h`: it lies in the
gap with index `j`, and `c = 2 * j` for a first, `c = 2 * j + 1` for a second slot of a domino. -/
def CodeAt (h : Fin (m + 1) → Fin n) (x : Fin n) (c : ℕ) : Prop :=
  ∃ j : Fin (m + 1), InGapA h j x ∧ c = 2 * j.val + (off (h j) x + 1) % 2

/-- One row of a configuration: the slots `s 0, …, s (k - 1)` have the slot codes `codes`, of
length `k`, and `ord` lists the numbers `0, …, k - 1` in the order of these slots, read from the
first anchor `h 0`. -/
structure RowOccurs (h : Fin (m + 1) → Fin n) (s : ℕ → Fin n) (codes ord : List ℕ) : Prop where
  code : ∀ i < codes.length, CodeAt h (s i) (codes.getD i 0)
  perm : ord.Perm (List.range codes.length)
  sorted : ord.Pairwise fun i j ↦ off (h 0) (s i) < off (h 0) (s j)

/-- The configuration `c` *occurs*: it is read from the distinct outside labels
`y 0, …, y (k - 1)`, where `k` is the number of its types. The values `y i` for `k ≤ i` are
irrelevant. -/
structure Occurs (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) (y : ℕ → Fin n) (c : Conf) : Prop where
  out : ∀ i < c.types.length, y i ∉ Set.range f
  inj : ∀ i < c.types.length, ∀ j < c.types.length, y i = y j → i = j
  onA : RowOccurs f y (c.codes 0) c.ordA
  onB : RowOccurs (rowB π f q) (fun i ↦ π (y i)) (c.codes 1) c.ordB

/-- `x` and `y` are mates on the row `r`: `0` is `A`, every other number is `B`. -/
def MatesOn (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n) (q : Fin (m + 1) → Fin (m + 1))
    (r : ℕ) (x y : Fin n) : Prop := if r = 0 then MatesA f x y else MatesB π f q x y

/-- The window `w` *occurs*: its configuration is read from `y 0, …, y (k - 1)`, and `y i`,
`y (i + 1)` are mates on the row `(w.row + i) % 2`. -/
structure WinOccurs (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) (y : ℕ → Fin n) (w : Win) : Prop where
  row_lt : w.row < 2
  conf : Occurs π f q y w.conf
  mates : ∀ i, i + 1 < w.len → MatesOn π f q ((w.row + i) % 2) (y i) (y (i + 1))

/-! ### Reading: existence, uniqueness, parts -/

/-- Any `k` distinct outside labels are read as exactly one configuration. -/
def ReadStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), Anchored π f q → ∀ (k : ℕ) (y : ℕ → Fin n),
    (∀ i < k, y i ∉ Set.range f) → (∀ i < k, ∀ j < k, y i = y j → i = j) →
    ∃ c : Conf, Occurs π f q y c ∧ c.types.length = k ∧
      ∀ c' : Conf, Occurs π f q y c' → c'.types.length = k → c' = c

/-- A part of a configuration that occurs is read from the corresponding labels. -/
def PickStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) (y : ℕ → Fin n) (c : Conf) (ls : List ℕ),
    Occurs π f q y c → ls.Nodup → (∀ x ∈ ls, x < c.types.length) →
    Occurs π f q (fun i ↦ y (ls.getD i 0)) (c.pick ls)

/-- The window of all labels but the last and the window of all labels but the first occur. -/
def WindowPartsStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) (y : ℕ → Fin n) (w : Win), WinOccurs π f q y w →
    WinOccurs π f q y w.front ∧ WinOccurs π f q (fun i ↦ y (i + 1)) w.back

/-- The successive windows of length `k` along a traversal `z` with the period `p ≥ k`: the window
`w i` is read from `z i, …, z (i + k - 1)`, the sequence is periodic, and each window overlaps the
next one in `k - 1` labels. -/
def WindowWalkStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), Anchored π f q → ∀ (r : Bool) (z : ℕ → Fin n) (p k : ℕ),
    IsTraversal π f q r z → (∀ i, z i ∉ Set.range f) → p % 2 = 0 → (∀ i, z (i + p) = z i) →
    (∀ i < p, ∀ j < p, z i = z j → i = j) → k ≤ p →
    ∃ w : ℕ → Win, ∀ i, WinOccurs π f q (fun j ↦ z (i + j)) (w i) ∧ (w i).len = k ∧
      (w i).row = (i + r.toNat) % 2 ∧ w (i + p) = w i ∧ (w i).back = (w (i + 1)).front

/-! ### The rows of a configuration, supports, the sign rule -/

/-- The label of a point: the point `a ≤ m` is the anchor `f a`, the point `m + 1 + x` is the
outside label `y x`. -/
def point (f : Fin (m + 1) → Fin n) (y : ℕ → Fin n) (p : ℕ) : Fin n :=
  if h : p < m + 1 then f ⟨p, h⟩ else y (p - (m + 1))

/-- The list `L` describes the slots `s 0, …, s (N - 1)` of a row: it contains each point below
`N` once, in the order of the slots read from the slot `r`, together with the parity of the
distance from `r`. -/
structure Describes (r : Fin n) (s : ℕ → Fin n) (N : ℕ) (L : List Slot) : Prop where
  perm : (L.map Slot.pt).Perm (List.range N)
  sorted : L.Pairwise fun a b ↦ off r (s a.pt) < off r (s b.pt)
  parity : ∀ a ∈ L, a.par = off r (s a.pt) % 2

/-- The rows that the specification builds from a configuration that occurs describe the slots of
the anchors and of the labels on both rows. -/
def RowsStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), Anchored π f q → ∀ (y : ℕ → Fin n) (c : Conf),
    Occurs π f q y c →
    Describes (f 0) (point f y) (m + 1 + c.types.length) (rowsOf (rowList q) c).A ∧
      Describes (rowB π f q 0) (fun p ↦ π (point f y p)) (m + 1 + c.types.length)
        (rowsOf (rowList q) c).B

/-- The members below `N` of the set of points coded by the number `S`. -/
def bits (N S : ℕ) : Finset ℕ := (Finset.range N).filter fun p ↦ S.testBit p

/-- If the lists describe the same labels `s 0, …, s (N - 1)` on the two rows, the sets that
`allSupports` tests are supports of `π`: a test that holds for all supports among these labels
passes. -/
def SupportsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) (s : ℕ → Fin n) (N : ℕ) (R : Rows),
    n % 2 = 1 → Describes a s N R.A → Describes b (fun p ↦ π (s p)) N R.B →
    ∀ test : ℕ → ℕ → Bool,
      (∀ S, S < 2 ^ N → IsSupport π ((bits N S).image s) → test S (bits N S).card = true) →
      allSupports R test = true

/-- With the sign rule, the test `signRule` holds for every support among the labels described. -/
def SupportSignStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (a b : Fin n) (s : ℕ → Fin n) (N : ℕ) (R : Rows),
    SignRule π → Describes a s N R.A → Describes b (fun p ↦ π (s p)) N R.B →
    ∀ S, IsSupport π ((bits N S).image s) → signRule R S (bits N S).card = true

/-! ### Completeness of the generation of windows -/

/-- A window with at least two labels that occurs is one of the extensions of its front. -/
def ExtendStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), Anchored π f q → ∀ (y : ℕ → Fin n) (w : Win),
    WinOccurs π f q y w → 2 ≤ w.len → w ∈ extensions (rowList q) w.front

/-! ### Graphs and colourings: no arrangement -/

/-- The states of a closed walk inside `alive` lie in one member of `classes G alive`. -/
def ClassesStatement : Prop :=
  ∀ (G : Graph) (alive : Array Bool) (p : ℕ) (s : ℕ → ℕ), 1 ≤ p → (∀ i, s (i + p) = s i) →
    (∀ i, s i < G.states.size) → (∀ i, alive.getD (s i) false = true) →
    (∀ i, s (i + 1) ∈ G.succ.getD (s i) []) → ∃ cls ∈ classes G alive, ∀ i, s i ∈ cls

/-- The set `classGaps` contains the gaps of all labels of the states of the class. -/
def ClassGapsStatement : Prop :=
  ∀ (M : ℕ) (G : Graph) (cls : List ℕ) (i : ℕ) (w : Win) (t : ℕ × ℕ), i ∈ cls →
    G.states[i]? = some w → t ∈ w.conf.types →
    (classGaps M G cls).testBit (t.1 / 2) = true ∧
      (classGaps M G cls).testBit (M + t.2 / 2) = true

/-- The colours `1, 2, 3` of the specification as elements of `Fin 3`. -/
def colour (k : ℕ) : Fin 3 := if k = 1 then 0 else if k = 2 then 1 else 2

/-- A colouring that passes the test `proper` is a Tait colouring of the graph of the anchors, and
a set of gaps that passes the test `misses` leaves a colour that is absent from its links. -/
def ColouringStatement : Prop :=
  ∀ (m : ℕ) (q : Fin (m + 1) → Fin (m + 1)) (c : Colouring), c.proper (rowList q) = true →
    ProperAnchors q (fun j ↦ colour (c.spokes.getD j.val 0))
      (fun j ↦ colour (c.linksA.getD j.val 0)) (fun j ↦ colour (c.linksB.getD j.val 0)) ∧
    ∀ gaps : ℕ, c.misses (m + 1) gaps = true → ∃ v : Fin 3, ∀ j : Fin (m + 1),
      (gaps.testBit j.val = true → v ≠ colour (c.linksA.getD j.val 0)) ∧
        (gaps.testBit (m + 1 + j.val) = true → v ≠ colour (c.linksB.getD j.val 0))

/-! ### One colour for every outside circuit -/

/-- `x` and `y` lie on the same outside circuit: a chain of mates leads from `x` to `y`. -/
def SameCircuit (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen fun x y ↦ MatesA f x y ∨ MatesB π f q x y

/-- The colour `v` differs from the colours of the two links whose gaps contain the label `x`. -/
def Avoids (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n) (q : Fin (m + 1) → Fin (m + 1))
    (cA cB : Fin (m + 1) → Fin 3) (v : Fin 3) (x : Fin n) : Prop :=
  (∀ j, InGapA f j x → v ≠ cA j) ∧ ∀ j, InGapB π f q j x → v ≠ cB j

/-- If for every outside label some colour is avoided by its whole outside circuit, the outside
labels can be coloured as Lemma 5.1 requires. -/
def ChooseStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n)
    (q : Fin (m + 1) → Fin (m + 1)), Anchored π f q → ∀ cA cB : Fin (m + 1) → Fin 3,
    (∀ x, x ∉ Set.range f → ∃ v, ∀ y, SameCircuit π f q x y → Avoids π f q cA cB v y) →
    ∃ d : Fin n → Fin 3, (∀ x y, MateA f x y → d x = d y) ∧
      (∀ x y, MateB π f q x y → d x = d y) ∧ (∀ j x, InGapA f j x → d x ≠ cA j) ∧
      ∀ j x, InGapB π f q j x → d x ≠ cB j

/-! ### Passing to a variant -/

/-- A support whose restriction is equivalent to `q` gives anchors that read as `q` in a variant
of the arrangement. -/
def VariantAnchorsStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (q : Fin (m + 1) → Fin (m + 1)),
    n % 2 = 1 → 2 ≤ m → IsSupport π S → EquivTo π S q →
    ∃ (π' σ : Equiv.Perm (Fin n)) (f : Fin (m + 1) → Fin n), IsVariant π π' σ ∧ Anchored π' f q

end Win
end PfaffianPermutation
end GraphPuzzles
