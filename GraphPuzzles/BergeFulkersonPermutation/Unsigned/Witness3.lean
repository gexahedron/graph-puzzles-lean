module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Block
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteData

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

set_option maxHeartbeats 32000000
set_option maxRecDepth 18000

private theorem part3_0 : Certified 3 [8,29] :=
  block_certified [
    (.win 0 1 (.two 1 2 0 3 4 10 [1,5,4] [3,11,10] [0,2] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 4 12 [1,5,4] [3,13,12] [0,2] [1,2,5,6]))] (by decide +kernel)

theorem certified3 : Certified 3 finiteBad3 :=
  part3_0

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
