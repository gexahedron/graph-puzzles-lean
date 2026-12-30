module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteData
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteLists
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.FiniteSound

@[expose] public section

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

set_option maxRecDepth 8000
set_option maxHeartbeats 24000000

open FiniteCheck

namespace Width4

def passing : Index :=
  .fork 1024 (.fork 260 (.fork 69 (.leaf [1, 5, 21, 68])
    (.leaf [69, 76, 85, 208]))
    (.fork 340 (.leaf [260, 320, 324, 332])
    (.leaf [340, 341, 832, 836])))
    (.fork 1297 (.fork 1049 (.leaf [1024, 1025, 1041, 1045])
    (.leaf [1049, 1105, 1280, 1296]))
    (.fork 1364 (.leaf [1297, 1305, 1344, 1360])
    (.leaf [1364, 1413, 1553, 1557])))

def rejected : Index :=
  .fork 1028 (.fork 273 (.fork 89 (.leaf [0, 16, 20, 64, 80, 81])
    (.fork 192 (.leaf [89, 128, 144])
    (.leaf [192, 257, 261, 272])))
    (.fork 449 (.fork 337 (.leaf [273, 276, 321])
    (.leaf [337, 345, 385, 401]))
    (.fork 769 (.leaf [449, 465, 473])
    (.leaf [769, 773, 844, 897]))))
    (.fork 1284 (.fork 1104 (.leaf [1028, 1036, 1044, 1089, 1092, 1093])
    (.fork 1164 (.leaf [1104, 1108, 1156])
    (.leaf [1164, 1172, 1220, 1236])))
    (.fork 1429 (.fork 1301 (.leaf [1284, 1285, 1292])
    (.leaf [1301, 1345, 1349, 1365]))
    (.fork 1561 (.leaf [1429, 1477, 1493])
    (.leaf [1561, 1616, 1620, 1748]))))

def buckets : Index :=
  .fork 1 (.leaf [0, 4, 12, 16, 20])
    (.leaf [1, 5, 17, 21, 25])

theorem local_eq : (passing.values == finiteLocal4) = true := by decide +kernel
theorem bad_eq : (rejected.values == finiteBad4) = true := by decide +kernel
theorem covered : covers 3 finiteKept3 buckets = true := by decide +kernel

def p0 : List ℕ :=
  [0, 1, 4, 5, 12, 16, 17, 20,
   21, 25]

def w0 : List ℕ :=
  [0x31020132000000003202023232130000310230120000301231020132000032130001000100010001, 0x32020232000123133102013200010000301200013012000100010001000100013102013223130000,
   0x31020132231300010001000100010001310230120000301231020132000000003202023200002313, 0x10000000100013102013200013213301202323012000132020232321300013102013200000000,
   0x31020132230200012302000123020001310230120001301231020132000023023202230200002302, 0x32021032000110323102013200000000320202320001231331020132231300010000000100010001,
   0x31020132103200003202023232130000310201320000000000010001000100013102013200013213, 0x11032000110323102013200003213000100010001000131020132000000013202023232130001,
   0x31020132103200000001000100010001310201322313000032020232000023133102013200000000, 0x31020132103200013202023203220000310201320322000000010322000103223102013200010322]

theorem rows0 : Rows 3 passing rejected buckets p0 :=
  Rows.of_check (ws := w0) (by decide +kernel)

theorem joined : Rows 3 passing rejected buckets finiteKept3 :=
  rows0

theorem small : 3 % 2 = 0 ∨ (finiteKept3.all fun r => !fullB 3 r) = true := by
  right
  decide +kernel

theorem result (g : Good 3 finiteKept3) (h : ∀ t ∈ finiteBad4, Rejected 4 t) :
    Good 4 finiteKept4 := by
  exact FiniteCheck.step g (by decide) small h local_eq bad_eq covered joined

end Width4

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
