module

public import GraphPuzzles.PfaffianPermutation.StatementsTri

@[expose] public section

/-!
# The case `m = 5` of Lemma 3.1: definitions and the chain of statements

The labels of the induced cycle are `lab f k`, `k : ℕ` taken modulo `5`. The interval of `A`
numbered `k` goes from `lab f k` to `lab f (k + 1)`; its label at the distance `h` from the start is
`sh (lab f k) h`, `h ≤ len f k`. The interval of `B` numbered `j` goes from `lab f j` to
`lab f (j + 2)`; `InB π f j` is the set of its labels.

A label of the interval `k` of `A` gets the letter `l`, one of `1, 2, 3`, where `k + l` is the number
of its interval of `B`. The letters `b, c, a` of the paper are `1, 2, 3`. The first letter of every
word is `3` and the last one is `1`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriFive

open BergeFulkersonPermutation RemovableCircuits

variable {n : ℕ}

/-- The hypotheses of the case `m = 5`. -/
structure Frame (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) : Prop where
  odd : n % 2 = 1
  noLink : NoCommonAdjacency π
  noTri : ¬ HasTriangleIn π Finset.univ
  reads : Reads π f rowB5
  adj : ∀ i j : Fin 5, Agree π (f i) (f j) ↔ (j = i + 1 ∨ i = j + 1)

/-- The label `k` of the cycle, `k` modulo `5`. -/
def lab (f : Fin 5 → Fin n) (k : ℕ) : Fin n := f (Fin.ofNat 5 k)

/-- The length of the interval `k` of `A`. -/
def len (f : Fin 5 → Fin n) (k : ℕ) : ℕ := off (lab f k) (lab f (k + 1))

/-- The label `x` lies in the closed interval `j` of `B`, from `lab f j` to `lab f (j + 2)`. -/
def InB (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) (j : ℕ) (x : Fin n) : Prop :=
  off (π (lab f j)) (π x) ≤ off (π (lab f j)) (π (lab f (j + 2)))

instance (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) (j : ℕ) (x : Fin n) :
    Decidable (InB π f j x) := by
  unfold InB; infer_instance

/-- The letter at the place `h` of the word of the interval `k` of `A`. -/
def letter (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) (k h : ℕ) : ℕ :=
  if InB π f (k + 1) (sh (lab f k) h) then 1 else if InB π f (k + 2) (sh (lab f k) h) then 2 else 3

/-- The word of the interval `k` of `A`. -/
def word (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) (k : ℕ) : List ℕ :=
  (List.range (len f k + 1)).map (letter π f k)

/-! ### The computations on words -/

/-- The letter at the place `h` of the word number `r`, and `0` if there is none. -/
def get (W : List (List ℕ)) (r h : ℕ) : ℕ := (W.getD r []).getD h 0

/-- The places `(r, h)` and `(r', h')` belong to the same interval of `B`, the first comes before
the second, and no place between them belongs to this interval. -/
def next (W : List (List ℕ)) (r h r' h' : ℕ) : Bool :=
  get W r h != 0 && get W r' h' != 0 && r + get W r h == r' + get W r' h' &&
    (decide (r < r') || (r == r' && decide (h < h'))) &&
    (List.range (r' + 1)).all fun s ↦ (List.range (W.getD s []).length).all fun t ↦
      !(s + get W s t == r + get W r h && (decide (r < s) || (r == s && decide (h < t))) &&
        (decide (s < r') || (s == r' && decide (t < h'))))

/-- The places of the label at the place `(r, h)`: the last letter of a word and the first letter of
the next word stand for the same label. -/
def places (W : List (List ℕ)) (r h : ℕ) : List (ℕ × ℕ) :=
  (r, h) :: ((if get W r (h + 1) == 0 && decide (r + 1 < W.length) then [(r + 1, 0)] else []) ++
    if h == 0 && decide (0 < r) then [(r - 1, (W.getD (r - 1) []).length - 1)] else [])

/-- The labels at the two places are consecutive on `B`: `next` holds in one of the two directions
for some places of these labels. -/
def near (W : List (List ℕ)) (r h r' h' : ℕ) : Bool :=
  (places W r h).any fun p ↦ (places W r' h').any fun q ↦
    next W p.1 p.2 q.1 q.2 || next W q.1 q.2 p.1 p.2

/-- The links from the places `h`, `h'` of the words `r`, `r'` to the next places lie in an
alternating square. -/
def sq (W : List (List ℕ)) (r h r' h' : ℕ) : Bool :=
  get W r (h + 1) != 0 && get W r' (h' + 1) != 0 &&
    ((near W r h r' h' && near W r (h + 1) r' (h' + 1)) ||
      (near W r (h + 1) r' h' && near W r h r' (h' + 1)))

/-- Some two links of the words `W` lie in an alternating square. -/
def anySq (W : List (List ℕ)) : Bool :=
  (List.range W.length).any fun r ↦ (List.range (W.getD r []).length).any fun h ↦
    (List.range W.length).any fun r' ↦ (List.range (W.getD r' []).length).any fun h' ↦
      sq W r h r' h'

/-- Two neighbouring letters of the word `u` are equal. -/
def anyEq (u : List ℕ) : Bool := (List.range u.length).any fun h ↦ next [u] 0 h 0 (h + 1)

/-- The words with `m + 1` letters that begin with `3` and have the properties (i) and (ii). -/
def level : ℕ → List (List ℕ)
  | 0 => [[3]]
  | m + 1 => ((level m).flatMap fun u ↦ [u ++ [1], u ++ [2], u ++ [3]]).filter
      fun u ↦ !anyEq u && !anySq [u]

/-- The seven words `ab, acb, abcb, acab, abacb, acbab, acabcb`. -/
def seven : List (List ℕ) :=
  [[3, 1], [3, 2, 1], [3, 1, 2, 1], [3, 2, 3, 1], [3, 1, 3, 2, 1], [3, 2, 1, 3, 1],
    [3, 2, 3, 1, 2, 1]]

/-- The words `W` stand at the intervals `k, k + 1, …` of `A`; the last one may be incomplete. -/
def Fits (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n) (k : ℕ) (W : List (List ℕ)) : Prop :=
  (∀ r h, get W r h ≠ 0 → h ≤ len f (k + r) ∧ get W r h = letter π f (k + r) h ∧
    ∀ t < h, get W r t ≠ 0) ∧
  ∀ r h, r + 1 < W.length → h ≤ len f (k + r) → get W r h ≠ 0

/-! ### The chain -/

/-- **The places of an outside label**, and the content of the intervals. -/
def PlaceStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n), Frame π f →
    (∀ k h, h ≤ len f k → InB π f (k + letter π f k h) (sh (lab f k) h)) ∧
    (∀ k z, InB π f (k + 3) z → ∃ r h, r ≤ 2 ∧ h ≤ len f (k + r) ∧ z = sh (lab f (k + r)) h ∧
      letter π f (k + r) h + r = 3) ∧
    (∀ j z, InB π f j z → Agree π z (lab f (j + 1))) ∧
    ∀ k, letter π f k 0 = 3 ∧ letter π f k (len f k) = 1

/-- **The order of an interval of `B`** is opposite to the order of its labels on `A`; so two
labels of the interval with none of its labels between them on `A` are consecutive on `B`. -/
def OrderStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n), Frame π f → ∀ (k : ℕ) (x y : Fin n),
    InB π f (k + 3) x → InB π f (k + 3) y → off (lab f k) x < off (lab f k) y →
    (∀ z, InB π f (k + 3) z → off (lab f k) x < off (lab f k) z →
      ¬ off (lab f k) z < off (lab f k) y) → Link (π x) (π y)

/-- **The computation on words applies to the arrangement.** -/
def SoundStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n), Frame π f → ∀ (k : ℕ), 3 ≤ k →
    ∀ W, Fits π f k W → ∀ r h r' h', next W r h r' h' = true →
      Link (π (sh (lab f (k + r)) h)) (π (sh (lab f (k + r')) h'))

/-- **The seven words.** -/
def WordStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (f : Fin 5 → Fin n), Frame π f → ¬ AltSquare π →
    ∀ k, 3 ≤ k → word π f k ∈ seven

/-- **The five words** give an alternating square; four consecutive ones suffice. -/
def TupleStatement : Prop :=
  ∀ a ∈ seven, ∀ b ∈ seven, anySq [a, b] = true ∨ ∀ c ∈ seven, anySq [a, b, c] = true ∨
    ∀ d ∈ seven, anySq [a, b, c, d] = true

end TriFive
end PfaffianPermutation
end GraphPuzzles
