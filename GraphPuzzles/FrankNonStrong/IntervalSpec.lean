module

@[expose] public section

/-!
# The finite interval lemma: the computation

Import-free (core Lean only).

The closed computation of Lemma 5.12 (`nh:finite`): `check : Bool`.

Positions are numbered from 0, so the paper's position `i` is `i - 1` here, the marks are the even
positions, and the block `j` (`1 ≤ j ≤ k`) is the pair `2j - 1, 2j`. For every `3 ≤ k ≤ 11` and
every order of the `k` blocks, `matchingOf` builds the holed matching of Lemma 5.11. For each of
its pairs the conditions (C1), (C2), (C3) are tested. For each candidate the states of the
colourings found by `states` are collected, and `coreFree` tests that the graph of the other pairs
of terminals has no circuit.

What the soundness proof needs:
* `matchingOf` gives every matching that passes the path test (Lemma 5.11);
* a rejected pair violates (C1), (C2) or (C3);
* every pair in `states` is a state. It need not be shown that all states are found.
-/
namespace GraphPuzzles.FrankNonStrong.IntervalSpec

/-- The move past block `j`: the blocks before `j` are met in the reverse order and each is
reversed. A slot is a block with the parity of the number of its reversals. Returns the parity of
block `j` before the move, and the new order. -/
def move (j : Nat) : List (Nat × Bool) → List (Nat × Bool) → Bool × List (Nat × Bool)
  | acc, [] => (false, acc)
  | acc, (b, f) :: t => if b = j then (f, acc ++ (b, f) :: t) else move j ((b, !f) :: acc) t

/-- The initial directions of the blocks `j, j+1, …`: `true` means from `2j - 1` to `2j`. -/
def directions : Nat → Nat → List (Nat × Bool) → List Bool
  | 0, _, _ => []
  | c + 1, j, s => let r := move j [] s; r.1 :: directions c (j + 1) r.2

/-- Join the consecutive blocks; the last end is the hole, marked by its own position. -/
def link (dir : Array Bool) : Nat → List Nat → Array Nat → Array Nat
  | last, [], mu => mu.setIfInBounds last last
  | last, j :: t, mu =>
    let a := if dir.getD (j - 1) false then 2 * j - 1 else 2 * j
    let b := if dir.getD (j - 1) false then 2 * j else 2 * j - 1
    link dir b t ((mu.setIfInBounds last a).setIfInBounds a last)

/-- The holed matching on `0, …, 2k` of a given order of the blocks. -/
def matchingOf (k : Nat) (ord : List Nat) : Array Nat :=
  link (directions k 1 (ord.map fun j => (j, false))).toArray 0 ord
    (Array.replicate (2 * k + 1) 0)

/-- The partner of `x` in the matching with mark `j` on an interval beginning at `0`. -/
def partner (j x : Nat) : Nat :=
  if x < j then (if x % 2 = 0 then x + 1 else x - 1)
  else if j < x then (if x % 2 = 1 then x + 1 else x - 1) else x

/-- Follow the path from the mark; `c` counts the steps. The result is the number of pairs of `mu`
used if the hole is reached and `j - 1`, `j + 1` are not entered by a pair of `mu`. -/
def walk (mu : Array Nat) (j : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | c + 1, x, d =>
    let y := mu.getD x x
    if y = x then some d
    else if y + 1 = j || y = j + 1 then none
    else walk mu j c (partner j y) (d + 1)

/-- The path test on `0, …, 2k`. -/
def passes (k : Nat) (mu : Array Nat) : Bool :=
  (List.range (k + 1)).all fun i => walk mu (2 * i) (k + 1) (2 * i) 0 == some k

def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- (C2) for a list of chords: every chord has length at least five, and two chords do not lie in a
circuit of length at most five. -/
def girthOK : List (Nat × Nat) → Bool
  | [] => true
  | (a, b) :: t => decide (5 ≤ dist a b) &&
      (t.all fun p => decide (4 ≤ dist a p.1 + dist b p.2) && decide (4 ≤ dist a p.2 + dist b p.1))
        && girthOK t

/-- The enlarged matching: `mu` shifted by one, with the five free positions paired as given. -/
def enlarge (k : Nat) (mu : Array Nat) (z a b c d : Nat) : Array Nat :=
  let nu := (#[0] ++ mu.map (· + 1)).push (2 * k + 2)
  ((((nu.setIfInBounds z z).setIfInBounds a b).setIfInBounds b a).setIfInBounds c d).setIfInBounds
    d c

/-- (C3): one of the fifteen completions passes the path test. -/
def enlargedOK (k : Nat) (mu : Array Nat) (l s h : Nat) : Bool :=
  let t := fun z a b c d =>
    passes (k + 1) (enlarge k mu z a b c d) || passes (k + 1) (enlarge k mu z a c b d) ||
      passes (k + 1) (enlarge k mu z a d b c)
  let p := 0; let q := l + 1; let r := s + 1; let u := h + 1; let w := 2 * k + 2
  t p q r u w || t q p r u w || t r p q u w || t u p q r w || t w p q r u

/-- The two terminals whose colours occur once, as a bit of the 25 ordered pairs. -/
def stateBit (T : List Nat) : Nat :=
  let once := (List.range 5).filter fun i => (T.filter (· == T.getD i 9)).length == 1
  match once with
  | [a, b] => 1 <<< (5 * a + b)
  | _ => 0

/-- Run through the vertices `x, x+1, …` with the colour `c` of the edge before `x`; `q` holds the
colours of the chords and terminals of the earlier vertices. The result has the bits of the
states of all colourings found. -/
def states (k : Nat) (mu : Array Nat) (l s h c0 : Nat) : Nat → Nat → Nat → Array Nat → Nat
  | 0, _, c, q => stateBit [c0, q.getD l 9, q.getD s 9, q.getD h 9, c]
  | m + 1, x, c, q =>
    let try1 := fun d =>
      let e := 3 - c - d
      let y := mu.getD x x
      if y < x && x != l && x != s && x != h && q.getD y 9 != e then 0
      else states k mu l s h c0 m (x + 1) d (q.setIfInBounds x e)
    try1 ((c + 1) % 3) ||| try1 ((c + 2) % 3)

/-- No nonempty set of terminals in which each has two others joined to it by missing pairs. -/
def coreFree (st : Nat) : Bool :=
  let miss := fun a b => a != b && !(st.testBit (5 * min a b + max a b))
  (List.range 32).all fun X => X == 0 ||
    (List.range 5).any fun a => X.testBit a &&
      decide (((List.range 5).filter fun b => X.testBit b && miss a b).length < 2)

/-- The test of one pair `l, s` of the matching `mu` with hole `h`. -/
def pairOK (k : Nat) (mu : Array Nat) (chords : List (Nat × Nat)) (h : Nat) (p : Nat × Nat) :
    Bool :=
  let l := p.1; let s := p.2
  l == 0 || s == 2 * k || h == 0 || h == 2 * k ||
    !(girthOK (chords.filter (· != p))) || !(enlargedOK k mu l s h) ||
    coreFree (states k mu l s h 0 (2 * k + 1) 0 0 (Array.replicate (2 * k + 1) 9))

/-- All pairs of the matching of one order. If two pairs are short, every choice of `l, s` leaves a
short chord. -/
def orderOK (k : Nat) (ord : List Nat) : Bool :=
  let mu := matchingOf k ord
  let R := List.range (2 * k + 1)
  let chords := (R.filter fun x => decide (x < mu.getD x x)).map fun x => (x, mu.getD x x)
  let short := chords.filter fun p => decide (dist p.1 p.2 < 5)
  match short with
  | [] => (chords.all (pairOK k mu chords ((R.find? fun x => mu.getD x x == x).getD 0)))
  | [p] => pairOK k mu chords ((R.find? fun x => mu.getD x x == x).getD 0) p
  | _ => true

/-- `test` holds for every order that begins with the reverse of `done` and continues with the
elements of `left` (`c` of them). -/
def allOrders (test : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0, done, _ => test done.reverse
  | c + 1, done, left => left.all fun j => allOrders test c (j :: done) (left.erase j)

def checkOrder (k : Nat) : Bool := allOrders (orderOK k) k [] (List.range' 1 k)

/-- **The computation of Lemma 5.12.** -/
def check : Bool := (List.range' 3 9).all checkOrder

end GraphPuzzles.FrankNonStrong.IntervalSpec
