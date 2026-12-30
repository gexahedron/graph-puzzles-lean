module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Block
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteData

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

set_option maxHeartbeats 32000000
set_option maxRecDepth 18000

private theorem part5_0 : Certified 5 [9488,25873,29969,29977,58369,73988,90117,94213,95621,221189,270544,271696,275792,291921,335940,335948,340036,356421,373076,406864] :=
  block_certified [
    (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 24 0 [7,25,24] [9,1,0] [6,8] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 16 [1,9,8] [3,17,16] [0,2] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 16 [1,9,8] [3,17,16] [0,2] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 24 0 [7,25,24] [9,1,0] [6,8] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 24 0 [7,25,24] [9,1,0] [6,8] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 16 [1,9,8] [3,17,16] [0,2] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 16 [1,9,8] [3,17,16] [0,2] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 24 0 [7,25,24] [9,1,0] [6,8] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 22 0 [7,23,22] [9,1,0] [6,8] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 16 [1,9,8] [3,17,16] [0,2] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 14 [1,9,8] [3,15,14] [0,2] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 22 0 [7,23,22] [9,1,0] [6,8] [1,2,5,6])),
    (.win 0 1 (.two 1 2 0 3 8 16 [1,9,8] [3,17,16] [0,2] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 22 0 [7,23,22] [9,1,0] [6,8] [1,2,5,6])),
    (.win 3 4 (.two 1 2 0 3 22 0 [7,23,22] [9,1,0] [6,8] [1,2,5,6]))] (by decide +kernel)

theorem certified5 : Certified 5 finiteBad5 :=
  part5_0

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
