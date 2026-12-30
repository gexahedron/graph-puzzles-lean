module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Trial

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-- An inactive spoke, possibly indexed by a neighbour slot outside the window. -/
def pathInactive (k r i j a : ℕ) : Bool :=
  if a < k then decide (a ≠ i ∧ a ≠ j)
  else
    let e := a - k
    decide (e / 2 < k ∧ edge r (e/2) i ≠ 3 - e % 2 ∧ edge r (e/2) j ≠ 3 - e % 2)

/-- The direction on V for the doubled edge from a known label. -/
def pathDir (r i j a : ℕ) : Bool :=
  if a = i then decide (edge r i j % 2 = 1) else decide (edge r i a % 2 = 0)

/-- Test the selected arc and the neighbour, using either a label or its slot. -/
def pathV (k r i j a b : ℕ) : Bool :=
  let d := if pathDir r i j a then 0 else 1
  decide (i ≤ a ∧ a ≤ j ∧
    (a = i ∨ a = j ∨ betweenB r i a j = decide (edge r i j % 2 = 1)) ∧
    ((b < k ∧ a ≠ b ∧ edge r a b = 3 - d) ∨ b = k + (2*a + d)))

/-- Test the doubled edge in the selected arc on U. -/
def pathU (i j a b : ℕ) : Bool :=
  decide (i ≤ a ∧ a < j ∧ (a - i) % 2 = 0 ∧ b = a + 1)

def pathStep (k r i j s t : ℕ) : Bool :=
  let a := s / 2
  let b := t / 2
  if s % 2 = 0 then
    if t % 2 = 0 then pathU i j a b
    else decide (a = b) && pathInactive k r i j a
  else if t % 2 = 0 then false
  else pathV k r i j a b

def pathTail (k r i j t s : ℕ) : List ℕ → Bool
  | [] => decide (s = t)
  | u :: us =>
    (pathStep k r i j s u || pathStep k r i j u s) && pathTail k r i j t u us

/-- Read the whole vertex list, including its initial and final tokens. -/
def pathB (k r i j s t : ℕ) : List ℕ → Bool
  | [] => false
  | u :: us => decide (s = u) && pathTail k r i j t u us

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
