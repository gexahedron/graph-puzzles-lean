module

public import GraphPuzzles.SixPoles.ConcretePole
public import GraphPuzzles.SixPoles.Table

@[expose] public section

/-!
# Explicit poles realising `𝒜₁, 𝒜₂, 𝒜₃, 𝒜₅` (and `𝒜₈` in `AtomicPoleA8.lean`)

The colour sets `𝒜ⱼ` of Karabáš–Máčajová–Nedela, Table 2, used in part (ii) of Theorem
catalogue-reduction are realisable.  For each of them an explicit ordered cubic `6`-pole is given
and its colour set is computed by `PoleSpec.realisable` (kernel-checked enumeration of the
colourings by their free-edge colours, and one witness colouring per type).

Vertex numbering: ordinary vertices `0, …, nI - 1`, the terminal of free end `t` (from `0`) is
`nI + t`.  The poles were found by a computer search; only the checks below matter.
-/

namespace GraphPuzzles
namespace SixPoles
namespace AtomicPoles

open PoleSpec

/-! ## `𝒜₁` -/

/-- The pole for `𝒜₁`: three free edges `16`, `25`, `34`. -/
abbrev spec1 : PoleSpec where
  nI := 0
  m := 3
  ends := ![![0, 5], ![1, 4], ![2, 3]]

/-- The colouring certificate for `spec1`. -/
def cert1 : ColCert spec1 where
  k := 3
  free := [0, 1, 2]
  mask := ![[true, false, false],
    [false, true, false],
    [false, false, true]]
  steps := []
  tE := ![(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1)]

/-- One witness colouring for each type. -/
def wits1 : List (List Color) := [
  [c₁, c₂, c₃],
  [c₁, c₁, c₂],
  [c₁, c₂, c₁],
  [c₁, c₂, c₂],
  [c₁, c₁, c₁]]

theorem deg1 : spec1.degB = true := by decide +kernel

theorem wf1 : cert1.wfB = true := by decide +kernel

theorem sub1 : cert1.subB (Aset 1) = true := by decide +kernel

theorem sup1 : spec1.supB cert1.tE wits1 (Aset 1) = true := by decide +kernel

theorem realisable_A1 : Realisable (Aset 1) := spec1.realisable deg1 wf1 sub1 sup1

/-! ## `𝒜₂` -/

/-- The pole for `𝒜₂`: two claws, on the free ends `1, 2, 3` and `4, 5, 6`. -/
abbrev spec2 : PoleSpec where
  nI := 2
  m := 6
  ends := ![![2, 0], ![3, 0], ![4, 0], ![5, 1], ![6, 1], ![7, 1]]

/-- The colouring certificate for `spec2`. -/
def cert2 : ColCert spec2 where
  k := 4
  free := [1, 2, 4, 5]
  mask := ![[true, true, false, false],
    [true, false, false, false],
    [false, true, false, false],
    [false, false, true, true],
    [false, false, true, false],
    [false, false, false, true]]
  steps := [((3, 1), (4, 1), (5, 1)),
    ((0, 1), (1, 1), (2, 1))]
  tE := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)]

/-- One witness colouring for each type. -/
def wits2 : List (List Color) := [
  [c₃, c₁, c₂, c₂, c₁, c₃],
  [c₃, c₁, c₂, c₁, c₂, c₃],
  [c₃, c₁, c₂, c₂, c₃, c₁],
  [c₃, c₁, c₂, c₁, c₃, c₂],
  [c₃, c₁, c₂, c₃, c₂, c₁],
  [c₃, c₁, c₂, c₃, c₁, c₂]]

theorem deg2 : spec2.degB = true := by decide +kernel

theorem wf2 : cert2.wfB = true := by decide +kernel

theorem sub2 : cert2.subB (Aset 2) = true := by decide +kernel

theorem sup2 : spec2.supB cert2.tE wits2 (Aset 2) = true := by decide +kernel

theorem realisable_A2 : Realisable (Aset 2) := spec2.realisable deg2 wf2 sub2 sup2

/-! ## `𝒜₃` -/

/-- The pole for `𝒜₃`: the free edge `12` and two adjacent vertices `u`, `v`, with the free
ends `3, 4` at `u` and `5, 6` at `v`. -/
abbrev spec3 : PoleSpec where
  nI := 2
  m := 6
  ends := ![![2, 3], ![4, 0], ![5, 0], ![0, 1], ![6, 1], ![7, 1]]

/-- The colouring certificate for `spec3`. -/
def cert3 : ColCert spec3 where
  k := 4
  free := [0, 2, 3, 5]
  mask := ![[true, false, false, false],
    [false, true, true, false],
    [false, true, false, false],
    [false, false, true, false],
    [false, false, true, true],
    [false, false, false, true]]
  steps := [((4, 1), (3, 1), (5, 1)),
    ((1, 1), (2, 1), (3, 0))]
  tE := ![(0, 0), (0, 1), (1, 0), (2, 0), (4, 0), (5, 0)]

/-- One witness colouring for each type. -/
def wits3 : List (List Color) := [
  [c₁, c₃, c₂, c₁, c₂, c₃],
  [c₁, c₃, c₂, c₁, c₃, c₂],
  [c₁, c₁, c₂, c₃, c₁, c₂],
  [c₁, c₁, c₂, c₃, c₂, c₁],
  [c₁, c₃, c₁, c₂, c₁, c₃],
  [c₁, c₃, c₁, c₂, c₃, c₁]]

theorem deg3 : spec3.degB = true := by decide +kernel

theorem wf3 : cert3.wfB = true := by decide +kernel

theorem sub3 : cert3.subB (Aset 3) = true := by decide +kernel

theorem sup3 : spec3.supB cert3.tE wits3 (Aset 3) = true := by decide +kernel

theorem realisable_A3 : Realisable (Aset 3) := spec3.realisable deg3 wf3 sub3 sup3

/-! ## `𝒜₅` -/

/-- The pole for `𝒜₅`: the path `u v w z` with the free ends `3, 4` at `u`, `2` at `v`, `1` at
`w` and `5, 6` at `z`. -/
abbrev spec5 : PoleSpec where
  nI := 4
  m := 9
  ends := ![![6, 0], ![7, 0], ![0, 1], ![5, 1], ![1, 2], ![4, 2], ![2, 3], ![8, 3],
    ![9, 3]]

/-- The colouring certificate for `spec5`. -/
def cert5 : ColCert spec5 where
  k := 5
  free := [1, 2, 4, 6, 8]
  mask := ![[true, true, false, false, false],
    [true, false, false, false, false],
    [false, true, false, false, false],
    [false, true, true, false, false],
    [false, false, true, false, false],
    [false, false, true, true, false],
    [false, false, false, true, false],
    [false, false, false, true, true],
    [false, false, false, false, true]]
  steps := [((7, 1), (6, 1), (8, 1)),
    ((5, 1), (4, 1), (6, 0)),
    ((3, 1), (2, 1), (4, 0)),
    ((0, 1), (1, 1), (2, 0))]
  tE := ![(5, 0), (3, 0), (0, 0), (1, 0), (7, 0), (8, 0)]

/-- One witness colouring for each type. -/
def wits5 : List (List Color) := [
  [c₃, c₁, c₂, c₁, c₃, c₂, c₁, c₃, c₂],
  [c₃, c₁, c₂, c₃, c₁, c₂, c₃, c₁, c₂],
  [c₃, c₁, c₂, c₁, c₃, c₂, c₁, c₂, c₃],
  [c₃, c₁, c₂, c₃, c₁, c₂, c₃, c₂, c₁],
  [c₃, c₁, c₂, c₃, c₁, c₃, c₂, c₃, c₁],
  [c₃, c₁, c₂, c₃, c₁, c₃, c₂, c₁, c₃],
  [c₃, c₁, c₂, c₁, c₃, c₁, c₂, c₁, c₃],
  [c₃, c₁, c₂, c₁, c₃, c₁, c₂, c₃, c₁]]

theorem deg5 : spec5.degB = true := by decide +kernel

theorem wf5 : cert5.wfB = true := by decide +kernel

theorem sub5 : cert5.subB (Aset 5) = true := by decide +kernel

theorem sup5 : spec5.supB cert5.tE wits5 (Aset 5) = true := by decide +kernel

theorem realisable_A5 : Realisable (Aset 5) := spec5.realisable deg5 wf5 sub5 sup5

end AtomicPoles
end SixPoles
end GraphPuzzles
