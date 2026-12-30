module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Hyp
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Pack

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-- A list at width k contains every actual window of a putative counterexample.
In particular, no such counterexample has rim length below k. -/
def Good (k : ℕ) (S : List ℕ) : Prop :=
  ∀ n (F : Frame n), TwoHyp F → k ≤ n ∧ record F k ∈ S

/-- An excluded window. -/
def Rejected (k r : ℕ) : Prop :=
  ∀ n (F : Frame n), TwoHyp F → k ≤ n → record F k = r → False

/-- Every label has a forward neighbour within the window. -/
def fullB (k r : ℕ) : Bool :=
  (List.range k).all fun i => (List.range k).any fun j => edge r i j == 3

/-- Delete records without an incoming or outgoing overlap. -/
def prune (k : ℕ) (S : List ℕ) : List ℕ :=
  S.filter fun r => (S.map (pref k)).contains (suff k r) &&
    (S.map (suff k)).contains (pref k r)

def trim (k : ℕ) (S : List ℕ) : ℕ → List ℕ
  | 0 => S
  | t+1 => prune k (trim k S t)

/-- The four-label subwindows beginning at 0 and 1 of an eleven-label record. -/
def first4 (r : ℕ) : ℕ := r % 4096

def second4 (r : ℕ) : ℕ := (suff 11 r) % 4096

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
