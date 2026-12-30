module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteData
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteLists
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteSound

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

set_option maxRecDepth 8000
set_option maxHeartbeats 24000000

open FiniteCheck

namespace Width3

def passing : Index :=
  .fork 16 (.leaf [0, 1, 4, 5, 12])
    (.leaf [16, 17, 20, 21, 25])

def rejected : Index :=
  .leaf [8, 29]

def buckets : Index :=
  .leaf [0, 1]

theorem local_eq : (passing.values == finiteLocal3) = true := by decide +kernel
theorem bad_eq : (rejected.values == finiteBad3) = true := by decide +kernel
theorem covered : covers 2 finiteKept2 buckets = true := by decide +kernel

def p0 : List ℕ :=
  [0, 1]

def w0 : List ℕ :=
  [0x21020122000000000000000100000000, 0x10000000000002102012200000000]

theorem rows0 : Rows 2 passing rejected buckets p0 :=
  Rows.of_check (ws := w0) (by decide +kernel)

theorem joined : Rows 2 passing rejected buckets finiteKept2 :=
  rows0

theorem small : 2 % 2 = 0 ∨ (finiteKept2.all fun r => !fullB 2 r) = true := by
  left
  decide +kernel

theorem result (g : Good 2 finiteKept2) (h : ∀ t ∈ finiteBad3, Rejected 3 t) :
    Good 3 finiteKept3 := by
  exact FiniteCheck.step g (by decide) small h local_eq bad_eq covered joined

end Width3

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
