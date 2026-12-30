module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.PathDefs
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.TerminalOrder

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

def neB (k r i j a b e f : ℕ) (ps qs : List ℕ) : Bool :=
  decide (a < 4 ∧ b < 4 ∧ a ≠ b) &&
  pathB k r i j (startTok i j a) (2*(k+e)) ps &&
  pathB k r i j (startTok i j b) (2*(k+f)) qs &&
  markB k r i j (2*(k+e)) && markB k r i j (2*(k+f))

/-- The paths from the four starts, and the order of the marks where needed.
In an order list, index `a` is the start and `a + 4` is its second mark. -/
inductive Win where
  | zero (mates : List ℕ) (paths : List (List ℕ))
  | two (a b c d ma mb : ℕ) (pa pb pcd : List ℕ) (o : List ℕ)
  | four (marks : List ℕ) (paths : List (List ℕ)) (o : List ℕ)

namespace Win

def idx (a : ℕ) : Fin 4 := ⟨a % 4, Nat.mod_lt _ (by decide)⟩

def distinctB (a b c d : Fin 4) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d

def chainB (lt : ℕ → ℕ → Bool) (x y z w : ℕ) : Bool :=
  lt x y && (lt y z && lt z w)

/-- The eight linear readings of two alternating pairs. -/
def alternatingB (lt : ℕ → ℕ → Bool) (a b sa sb ma mb : ℕ) (o : List ℕ) : Bool :=
  (o == [a,b,a+4,b+4] && chainB lt sa sb ma mb) ||
  ((o == [a,b+4,a+4,b] && chainB lt sa mb ma sb) ||
  ((o == [a+4,b,a,b+4] && chainB lt ma sb sa mb) ||
  ((o == [a+4,b+4,a,b] && chainB lt ma mb sa sb) ||
  ((o == [b,a,b+4,a+4] && chainB lt sb sa mb ma) ||
  ((o == [b,a+4,b+4,a] && chainB lt sb ma mb sa) ||
  ((o == [b+4,a,b,a+4] && chainB lt mb sa sb ma) ||
   (o == [b+4,a+4,b,a] && chainB lt mb ma sb sa)))))))

def order (o : List ℕ) (a : Fin 8) : Fin 8 :=
  ⟨(o.getD a.val 0) % 8, Nat.mod_lt _ (by decide)⟩

def markTok (i j : ℕ) (marks : List ℕ) (a : Fin 8) : ℕ :=
  if a.val < 4 then startTok i j a.val else marks.getD (a.val - 4) 0

def zeroB (k r i j : ℕ) (mates : List ℕ) (paths : List (List ℕ)) : Bool :=
  (List.finRange 4).all fun a =>
    let b := idx (mates.getD a.val 0)
    b != a && pathB k r i j (startTok i j a.val) (startTok i j b.val) (paths.getD a.val [])

def twoB (k r i j : ℕ) (R : List (ℕ × ℕ)) (a b c d : Fin 4) (ma mb : ℕ)
    (pa pb pcd : List ℕ) (o : List ℕ) : Bool :=
  distinctB a b c d &&
  pathB k r i j (startTok i j c.val) (startTok i j d.val) pcd &&
  pathB k r i j (startTok i j a.val) ma pa &&
  pathB k r i j (startTok i j b.val) mb pb &&
  markB k r i j ma && markB k r i j mb &&
  alternatingB (beforeB k r i j R) a.val b.val (startTok i j a.val) (startTok i j b.val) ma mb o

def fourB (k r i j : ℕ) (R : List (ℕ × ℕ))
    (marks : List ℕ) (paths : List (List ℕ)) (o : List ℕ) : Bool :=
  ((List.finRange 4).all fun a =>
    let t := marks.getD a.val 0
    pathB k r i j (startTok i j a.val) t (paths.getD a.val []) && markB k r i j t) &&
  ((List.finRange 7).all fun a =>
    beforeB k r i j R (markTok i j marks (order o a.castSucc))
      (markTok i j marks (order o a.succ))) &&
  goodWord (List.ofFn fun a => idx (order o a).val)

end Win

def winB (k r i j : ℕ) (R : List (ℕ × ℕ)) (c : Win) : Bool :=
  match c with
  | .zero mates paths => Win.zeroB k r i j mates paths
  | .two a b c d ma mb pa pb pcd o =>
    Win.twoB k r i j R (Win.idx a) (Win.idx b) (Win.idx c) (Win.idx d) ma mb pa pb pcd o
  | .four marks paths o => Win.fourB k r i j R marks paths o

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
