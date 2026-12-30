module
public import GraphPuzzles.BergeFulkersonPermutation.BinMain
public import GraphPuzzles.BergeFulkersonPermutation.BinaryMain
public import GraphPuzzles.BergeFulkersonPermutation.ExtMain
public import GraphPuzzles.BergeFulkersonPermutation.FrameMain
public import GraphPuzzles.BergeFulkersonPermutation.GenMain
public import GraphPuzzles.BergeFulkersonPermutation.ParityMain
public import GraphPuzzles.BergeFulkersonPermutation.RainMain
public import GraphPuzzles.BergeFulkersonPermutation.TransferMain
public import GraphPuzzles.BergeFulkersonPermutation.TravMain

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

/-! ### Sections 2 and 3: the parity test and the extension of a colouring to a trial -/

/-- The boundary expansion: agreement for every pairing of the terminals gives equal parities. -/
theorem transfer : TransferStatement :=
  Transfer.transferStatement

/-- The binary evaluation: binary terminal words are counted by the gap equations. -/
theorem binary : BinaryStatement :=
  Binary.binaryStatement

/-- Four groups, the sum over rainbow words has parity `f(J)`. -/
theorem rainFour : Rain4Statement :=
  Rain.rain4Statement

/-- Four groups, the sum over binary words with prescribed differences has parity `f(J)`. -/
theorem binFour : Bin4Statement :=
  Bin.bin4Statement

/-- Two groups: the rainbow and binary sums agree, and the binary sum is odd across the groups. -/
theorem twoGroup : TwoGroupStatement :=
  Parity.twoGroupStatement

/-- Four groups: the rainbow and binary sums agree, and the binary sum is odd when `m_{AC} = 1`. -/
theorem fourGroup : FourGroupStatement :=
  Parity.fourGroupStatement rainFour binFour

/-- **Lemma 3.1 (parity test).** A mark system passing one of the three tests has a colouring. -/
theorem parity : ParityStatement :=
  Parity.parityStatement transfer binary rainFour binFour

/-- Multiplicities whose mark system passes the parity test form a successful trial. -/
theorem genReal : GenRealStatement :=
  Ext.genRealStatement parity

/-! ### Section 4: frames, the traversal of `H`, and the trials in a frame -/

/-- The calculus of frames holds for rims of odd length. -/
theorem frame : FrameStatement :=
  Frame.frameStatement

/-- The standing conditions, the active vertices and the traversal of `H` for a two-label trial. -/
theorem trav : TravStatement :=
  Trav.travStatement frame

/-- The doubled edges of a two-label trial. -/
theorem dAdj : DAdjStatement :=
  Trav.dAdjStatement frame

/-- Lemma 3.1(a) for a two-label trial: no even path. -/
theorem genZero : GenZeroStatement :=
  Gen.genZeroStatement trav genReal frame

/-- Lemma 3.1(b) for a two-label trial: two even paths with alternating ends. -/
theorem genTwo : GenTwoStatement :=
  Gen.genTwoStatement trav genReal frame

/-- Lemma 3.1(c) for a two-label trial: four even paths whose word passes the test. -/
theorem genFour : GenFourStatement :=
  Gen.genFourStatement trav genReal

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
