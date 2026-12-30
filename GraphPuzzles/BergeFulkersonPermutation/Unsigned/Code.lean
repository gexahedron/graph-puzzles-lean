module

public import GraphPuzzles.BergeFulkersonPermutation.FrameMain

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-- Two bits per unordered pair, read in the requested direction. -/
def edge (r a b : ℕ) : ℕ :=
  if a < b then (r >>> (b * (b - 1) + 2 * a)) % 4
  else if b < a then ((r >>> (a * (a - 1) + 2 * b)) % 4) ^^^ 1 else 0

/-- The low bit records parity and the high bit adjacency. -/
def tag (n d : ℕ) : ℕ :=
  d % 2 + (if d = 1 ∨ d = n - 1 then 2 else 0)

/-- Oriented distance along the second rim between two local labels. -/
def dis {n : ℕ} (F : Frame n) (a b : ℕ) : ℕ := rel n (F.fdn a) (F.fdn b)

/-- A code agrees with every ordered pair in the window. -/
def Models {n : ℕ} (F : Frame n) (k r : ℕ) : Prop :=
  ∀ a b, a < k → b < k → a ≠ b → edge r a b = tag n (dis F a b)

/-- The cyclic order test on three distinct labels. -/
def betweenB (r a b c : ℕ) : Bool :=
  decide ((edge r a b + edge r b c + edge r a c) % 2 = 0)

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
