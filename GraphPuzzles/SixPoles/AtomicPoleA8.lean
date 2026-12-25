module

public import GraphPuzzles.SixPoles.ConcretePole
public import GraphPuzzles.SixPoles.Table

@[expose] public section

/-!
# An explicit pole realising `𝒜₈`

Companion of `AtomicPoles.lean`, split off to keep each kernel check within the memory budget.
-/

namespace GraphPuzzles
namespace SixPoles
namespace AtomicPoles

open PoleSpec

/-! ## `𝒜₈` -/

/-- The pole for `𝒜₈`: the Petersen graph, with edges
`07, 08, 09, 12, 15, 17, 26, 28, 34, 35, 38, 46, 47, 59, 69`, cut at the three independent
edges `07`, `12` and `69`; its colour set is `𝒜₈` for the order of free ends used here. -/
abbrev spec8 : PoleSpec where
  nI := 10
  m := 18
  ends := ![![0, 10], ![7, 11], ![0, 8], ![0, 9], ![1, 14], ![2, 12], ![1, 5], ![1, 7],
    ![2, 6], ![2, 8], ![3, 4], ![3, 5], ![3, 8], ![4, 6], ![4, 7], ![5, 9],
    ![6, 13], ![9, 15]]

/-- The colouring certificate for `spec8`. -/
def cert8 : ColCert spec8 where
  k := 8
  free := [3, 7, 8, 9, 10, 11, 13, 15]
  mask := ![[true, false, false, true, true, true, false, false],
    [false, true, false, false, true, false, true, false],
    [false, false, false, true, true, true, false, false],
    [true, false, false, false, false, false, false, false],
    [false, true, false, false, false, true, false, true],
    [false, false, true, true, false, false, false, false],
    [false, false, false, false, false, true, false, true],
    [false, true, false, false, false, false, false, false],
    [false, false, true, false, false, false, false, false],
    [false, false, false, true, false, false, false, false],
    [false, false, false, false, true, false, false, false],
    [false, false, false, false, false, true, false, false],
    [false, false, false, false, true, true, false, false],
    [false, false, false, false, false, false, true, false],
    [false, false, false, false, true, false, true, false],
    [false, false, false, false, false, false, false, true],
    [false, false, true, false, false, false, true, false],
    [true, false, false, false, false, false, false, true]]
  steps := [((12, 0), (10, 0), (11, 0)),
    ((6, 1), (11, 1), (15, 0)),
    ((14, 0), (10, 1), (13, 0)),
    ((2, 1), (9, 1), (12, 1)),
    ((17, 0), (3, 1), (15, 1)),
    ((16, 0), (8, 1), (13, 1)),
    ((5, 0), (8, 0), (9, 0)),
    ((4, 0), (6, 0), (7, 0)),
    ((1, 0), (7, 1), (14, 1)),
    ((0, 0), (2, 0), (3, 0))]
  tE := ![(0, 1), (1, 1), (5, 1), (16, 1), (4, 1), (17, 1)]

/-- One witness colouring for each type. -/
def wits8 : List (List Color) := [
  [c₃, c₁, c₂, c₁, c₁, c₂, c₃, c₂, c₃, c₁, c₂, c₁, c₃, c₁, c₃, c₂, c₂, c₃],
  [c₃, c₁, c₂, c₁, c₃, c₂, c₁, c₂, c₃, c₁, c₁, c₂, c₃, c₂, c₃, c₃, c₁, c₂],
  [c₂, c₁, c₃, c₁, c₃, c₁, c₁, c₂, c₃, c₂, c₂, c₃, c₁, c₁, c₃, c₂, c₂, c₃],
  [c₂, c₃, c₃, c₁, c₁, c₂, c₃, c₂, c₃, c₁, c₃, c₁, c₂, c₂, c₁, c₂, c₁, c₃],
  [c₂, c₁, c₃, c₁, c₃, c₂, c₁, c₂, c₃, c₁, c₁, c₃, c₂, c₂, c₃, c₂, c₁, c₃],
  [c₃, c₃, c₂, c₁, c₁, c₃, c₃, c₂, c₂, c₁, c₂, c₁, c₃, c₃, c₁, c₂, c₁, c₃],
  [c₃, c₃, c₂, c₁, c₃, c₂, c₁, c₂, c₁, c₃, c₃, c₂, c₁, c₂, c₁, c₃, c₃, c₂],
  [c₃, c₃, c₂, c₁, c₃, c₂, c₁, c₂, c₁, c₃, c₂, c₃, c₁, c₃, c₁, c₂, c₂, c₃],
  [c₃, c₂, c₂, c₁, c₃, c₃, c₂, c₁, c₂, c₁, c₂, c₁, c₃, c₁, c₃, c₃, c₃, c₂],
  [c₃, c₂, c₂, c₁, c₂, c₃, c₃, c₁, c₂, c₁, c₂, c₁, c₃, c₁, c₃, c₂, c₃, c₃],
  [c₃, c₁, c₂, c₁, c₃, c₁, c₁, c₂, c₂, c₃, c₂, c₃, c₁, c₁, c₃, c₂, c₃, c₃],
  [c₂, c₃, c₃, c₁, c₃, c₃, c₂, c₁, c₂, c₁, c₃, c₁, c₂, c₁, c₂, c₃, c₃, c₂],
  [c₂, c₃, c₃, c₁, c₂, c₃, c₃, c₁, c₂, c₁, c₃, c₁, c₂, c₁, c₂, c₂, c₃, c₃],
  [c₂, c₃, c₃, c₁, c₃, c₃, c₁, c₂, c₁, c₂, c₂, c₃, c₁, c₃, c₁, c₂, c₂, c₃]]

theorem deg8 : spec8.degB = true := by decide +kernel

theorem wf8 : cert8.wfB = true := by decide +kernel

/-! The enumeration of the `3 ^ 8` free colourings, split by the first two colours. -/

theorem sub8_11 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₁ :: c₁ :: cs)) = true := by
  decide +kernel

theorem sub8_12 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₁ :: c₂ :: cs)) = true := by
  decide +kernel

theorem sub8_13 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₁ :: c₃ :: cs)) = true := by
  decide +kernel

theorem sub8_21 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₂ :: c₁ :: cs)) = true := by
  decide +kernel

theorem sub8_22 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₂ :: c₂ :: cs)) = true := by
  decide +kernel

theorem sub8_23 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₂ :: c₃ :: cs)) = true := by
  decide +kernel

theorem sub8_31 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₃ :: c₁ :: cs)) = true := by
  decide +kernel

theorem sub8_32 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₃ :: c₂ :: cs)) = true := by
  decide +kernel

theorem sub8_33 :
    ColCert.gridAll 6 (fun cs ↦ cert8.subQ (Aset 8) (c₃ :: c₃ :: cs)) = true := by
  decide +kernel

theorem sub8 : cert8.subB (Aset 8) = true := by
  show ColCert.gridAll (6 + 2) (cert8.subQ (Aset 8)) = true
  refine ColCert.gridAll_two _ _ fun c hc d hd ↦ ?_
  simp only [cols, List.mem_cons, List.mem_nil_iff, or_false] at hc hd
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  exacts [sub8_11, sub8_12, sub8_13, sub8_21, sub8_22, sub8_23, sub8_31, sub8_32,
    sub8_33]

theorem sup8 : spec8.supB cert8.tE wits8 (Aset 8) = true := by decide +kernel

theorem realisable_A8 : Realisable (Aset 8) := spec8.realisable deg8 wf8 sub8 sup8

end AtomicPoles
end SixPoles
end GraphPuzzles
