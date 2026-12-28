module

public import GraphPuzzles.PfaffianPermutation.WinSpecEasy

@[expose] public section

/-!
# Executable specification, part 3: the comparison of lengths of Section 6

The elementary interval between the slot with the index `i` of the row `r` and the next slot of
this row (cyclically) has the number `2 * i + r`; the slots are those of the anchors and of the
given labels.
-/

namespace GraphPuzzles.PfaffianPermutation.WinSpec

/-- The row `B` of `H_{9b}`. -/
def H9b : List Nat := [0, 6, 1, 8, 3, 7, 5, 2, 4]

/-- The eight gaps (6.2) in their order, as pairs (row, index of the gap). -/
def lexGaps : List (Nat × Nat) :=
  [(0, 1), (0, 5), (0, 3), (0, 8), (1, 1), (1, 6), (1, 3), (1, 8)]

/-- The points of the two rows in their order. -/
structure Points where
  A : List Nat
  B : List Nat

/-- The points of the rows. -/
def Rows.points (R : Rows) : Points := ⟨R.A.map Slot.pt, R.B.map Slot.pt⟩

/-- The points of the row `r`. -/
def Points.on (P : Points) (r : Nat) : List Nat := if r == 0 then P.A else P.B

/-- The indices `p, p + 1, …, q - 1` modulo `n`, for `p ≠ q`. -/
def arc (n p q : Nat) : List Nat :=
  if p < q then List.range' p (q - p) else List.range' p (n - p) ++ List.range q

/-- A way of naming a set of nine labels as a copy: the rows are exchanged if `swap`, both are
reversed if `rev`, and then the label named `j` is `names[j]`. -/
structure Naming where
  swap : Bool
  rev : Bool
  names : List Nat

/-- The chosen copy: the anchors with their own names. -/
def chosen : Naming := ⟨false, false, List.range 9⟩

/-- The names of the two anchors of the gap with the index `j` of the row `r` of `H_{9b}`. -/
def gapEnds (r j : Nat) : Nat × Nat :=
  if r == 0 then (j, (j + 1) % 9) else (H9b.getD j 0, H9b.getD ((j + 1) % 9) 0)

/-- The elementary intervals that make up the gap `(r, j)` of the copy named by `N`. -/
def gapIntervals (P : Points) (N : Naming) (g : Nat × Nat) : List Nat :=
  let r := if N.swap then 1 - g.1 else g.1
  let row := P.on r
  let e := gapEnds g.1 g.2
  let p := row.idxOf (N.names.getD e.1 0)
  let q := row.idxOf (N.names.getD e.2 0)
  (if N.rev then arc row.length q p else arc row.length p q).map fun i ↦ 2 * i + r

/-- One interval that is known to be a unit. -/
def isUnit (units new : List Nat) : Bool :=
  match new with
  | [i] => units.contains i
  | _ => false

/-- First rule: the two lengths are equal. -/
def sameLength (units new old : List Nat) : Bool :=
  new == old || (isUnit units new && isUnit units old)

/-- Second rule: the proposed length is smaller. -/
def shorter (units new old : List Nat) : Bool :=
  (new.all old.contains && new.length < old.length) || (isUnit units new && 2 ≤ old.length)

/-- The proposed copy `N` has a lexicographically smaller vector of lengths, by the three rules
applied to the gaps of the list in turn. -/
def lexSmaller (P : Points) (units : List Nat) (N : Naming) : List (Nat × Nat) → Bool
  | [] => false
  | g :: gs =>
    let new := gapIntervals P N g
    let old := gapIntervals P chosen g
    if sameLength units new old then lexSmaller P units N gs else shorter units new old

/-- The list read cyclically from its member with the index `s`. -/
def rotate (s : Nat) (l : List Nat) : List Nat := l.drop s ++ l.take s

/-- The list `M` is `q` with the name `j` replaced by `names[j]`. -/
def readsAs (names : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | j :: q, y :: M => names.getD j 0 == y && readsAs names q M
  | _, _ => false

/-- The labels named by `names` on the first row read as `q` on the second row `Y`, cyclically. -/
def isCopy (q names Y : List Nat) : Bool :=
  names.length == q.length && readsAs names q (rotate (Y.idxOf (names.headD 0)) Y)

/-- The rejection caused by one naming of the labels of a support: `Y` is the second row of the
support after the exchange and the reversal of `N`. -/
def namingRejects (P : Points) (units : List Nat) (N : Naming) (Y : List Nat) : Bool :=
  isCopy H9a N.names Y || isCopy H13 N.names Y ||
    (isCopy H9b N.names Y && lexSmaller P units N lexGaps)

/-- The list, reversed if `rev`. -/
def orient (rev : Bool) (l : List Nat) : List Nat := if rev then l.reverse else l

/-- The rejection caused by one support, which reads `a` on `A` and `b` on `B`: all exchanges,
reversals and first labels are tried. -/
def supportRejects (P : Points) (units a b : List Nat) : Bool :=
  [false, true].any fun swap ↦ [false, true].any fun rev ↦
    let X := orient rev (if swap then b else a)
    let Y := orient rev (if swap then a else b)
    (List.range X.length).any fun s ↦ namingRejects P units ⟨swap, rev, rotate s X⟩ Y

/-- The comparison of lengths: no support with nine or thirteen labels leads to a rejection. -/
def lengthsOK (R : Rows) (units : List Nat) : Bool :=
  let P := R.points
  allSupports R fun S k ↦
    !(k == 9 || k == 13) || !supportRejects P units (pointsIn S R.A) (pointsIn S R.B)

/-- The elementary interval between the outside labels `x` and `y`, which stand next to each other
on the row `r`. -/
def dominoUnit (P : Points) (r x y : Nat) : Nat :=
  2 * min ((P.on r).idxOf (9 + x)) ((P.on r).idxOf (9 + y)) + r

/-- The elementary intervals inside the dominoes of a window. -/
def windowUnits (P : Points) (w : Win) : List Nat :=
  (List.range (w.len - 1)).map fun i ↦ dominoUnit P ((w.row + i) % 2) i (i + 1)

/-- The elementary intervals after the first anchors of the gaps in the list; they are used for
gaps that contain no slot. -/
def emptyUnits (P : Points) (gaps : List (Nat × Nat)) : List Nat :=
  gaps.map fun g ↦ 2 * (P.on g.1).idxOf (gapEnds g.1 g.2).1 + g.1

/-- The comparison of lengths for a window, the gaps of the list `empty` being unoccupied. -/
def windowOK (empty : List (Nat × Nat)) (w : Win) : Bool :=
  let R := rowsOf H9b w.conf
  lengthsOK R (windowUnits R.points w ++ emptyUnits R.points empty)

end GraphPuzzles.PfaffianPermutation.WinSpec
