module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Win

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-- A proof by cases on the order of exterior marks. Each split records the
two paths in one trial that certify distinctness. -/
inductive Branch where
  | win (i j : ℕ) (c : Win)
  | split (i j a b e f : ℕ) (ps qs : List ℕ) (left right : Branch)

abbrev OrderList := List (ℕ × ℕ)

/-- Insert a comparison and every consequence obtained by using it once
between earlier comparisons. -/
def insertOrder (R : OrderList) (e f : ℕ) : OrderList :=
  let xs := e :: ((R.filter fun p => p.2 == e).map Prod.fst)
  let ys := f :: ((R.filter fun p => p.1 == f).map Prod.snd)
  (xs.flatMap fun x => ys.map fun y => (x,y)) ++ R

def trialB (k i j : ℕ) : Bool :=
  decide (i < j ∧ j < k ∧ (j-i = 1 ∨ j-i = 3 ∨ j-i = 5 ∨ j-i = 7))

def branchB (k r : ℕ) (R : OrderList) : Branch → Bool
  | .win i j c => trialB k i j && winB k r i j R c
  | .split i j a b e f ps qs left right =>
    trialB k i j && neB k r i j a b e f ps qs &&
      branchB k r (insertOrder R e f) left && branchB k r (insertOrder R f e) right

def blockB (k : ℕ) : List ℕ → List Branch → Bool
  | [], [] => true
  | r :: rs, c :: cs => branchB k r [] c && blockB k rs cs
  | _, _ => false

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
