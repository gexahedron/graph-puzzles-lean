module

public import GraphPuzzles.SixPoles.LinearSystem

@[expose] public section

/-!
# Remark 3.1: the Gordan certificates

Integer weights `w` on colour vectors for `E₁₃, E₁₄, E₁₅, E₁₆, E₂₈`: the weights of each type sum
to `0`, and the weights of every set `Q_{1,2}(x, M) ⊆ S₃ · 𝓔ᵢ` have positive sum.  Found by
integer linear programming and checked here by the kernel, in ranges of types.
-/

namespace GraphPuzzles
namespace SixPoles

/-- Gordan certificate for `E_{13}`. -/
def gLE13 : List (Word 6 × ℤ) := [
  (wd 2 1 1 1 1 2, 7),
  (wd 2 1 1 1 2 1, -2),
  (wd 2 1 1 2 1 1, -11),
  (wd 2 1 1 2 2 2, -11),
  (wd 2 1 2 2 1 2, 7),
  (wd 2 1 2 2 2 1, -11),
  (wd 2 1 3 3 2 1, 9),
  (wd 2 2 1 1 2 2, 7),
  (wd 2 2 1 2 2 1, -2),
  (wd 2 2 2 1 1 2, -2),
  (wd 2 2 2 3 3 2, 1),
  (wd 2 2 3 2 2 3, 1),
  (wd 2 2 3 3 2 2, -8),
  (wd 2 3 1 1 2 3, -9),
  (wd 2 3 1 2 3 1, 9),
  (wd 2 3 2 2 2 3, 10),
  (wd 2 3 2 2 3 2, -8),
  (wd 2 3 3 1 1 2, -9),
  (wd 2 3 3 2 2 2, 10),
  (wd 2 3 3 2 3 3, 1),
  (wd 2 3 3 3 2 3, 1),
  (wd 2 3 3 3 3 2, 1),
  (wd 3 2 1 3 2 1, -9),
  (wd 3 2 2 1 1 3, 9),
  (wd 3 2 2 2 2 3, -8),
  (wd 3 2 2 2 3 2, 1),
  (wd 3 2 2 3 2 2, 10),
  (wd 3 2 2 3 3 3, 1),
  (wd 3 2 3 3 2 3, 1),
  (wd 3 2 3 3 3 2, 1),
  (wd 3 3 2 2 3 3, 1),
  (wd 3 3 2 3 3 2, 1),
  (wd 3 3 3 2 2 3, 1)]

theorem gorbE13 : gorbB gLE13 = true := by decide +kernel

theorem gposE13_0 : gposR (eMask 13) gLE13 0 8 = true := by decide +kernel
theorem gposE13_1 : gposR (eMask 13) gLE13 8 16 = true := by decide +kernel
theorem gposE13_2 : gposR (eMask 13) gLE13 16 24 = true := by decide +kernel
theorem gposE13_3 : gposR (eMask 13) gLE13 24 31 = true := by decide +kernel

theorem gposE13 : ((List.finRange 31).all fun t ↦ gposB (eMask 13) gLE13 t) = true :=
  gpos_of_ranges gposE13_0 gposE13_1 gposE13_2 gposE13_3

/-- Gordan certificate for `E_{14}`. -/
def gLE14 : List (Word 6 × ℤ) := [
  (wd 2 1 1 1 1 2, 8),
  (wd 2 1 1 1 2 1, -16),
  (wd 2 1 1 2 1 1, -2),
  (wd 2 1 1 2 2 2, -4),
  (wd 2 1 1 2 3 3, 1),
  (wd 2 1 2 2 1 2, 11),
  (wd 2 1 2 2 2 1, -2),
  (wd 2 1 2 3 3 1, -14),
  (wd 2 1 3 1 3 2, 1),
  (wd 2 1 3 2 1 3, -14),
  (wd 2 1 3 3 2 1, 13),
  (wd 2 2 1 1 2 2, 11),
  (wd 2 2 1 2 2 1, -16),
  (wd 2 2 2 1 1 2, -16),
  (wd 2 2 2 3 3 2, 15),
  (wd 2 2 3 2 2 3, 15),
  (wd 2 2 3 3 2 2, -12),
  (wd 2 3 1 1 2 3, 1),
  (wd 2 3 1 2 3 1, 13),
  (wd 2 3 1 3 1 2, -11),
  (wd 2 3 2 1 1 3, 1),
  (wd 2 3 2 2 2 3, 1),
  (wd 2 3 2 2 3 2, -12),
  (wd 2 3 2 3 1 1, 12),
  (wd 2 3 3 2 1 1, -2),
  (wd 2 3 3 2 2 2, 3),
  (wd 2 3 3 2 3 3, 1),
  (wd 2 3 3 3 2 3, 1),
  (wd 2 3 3 3 3 2, 1),
  (wd 3 2 1 1 3 2, -14),
  (wd 3 2 1 2 1 3, 10),
  (wd 3 2 1 3 2 1, 1),
  (wd 3 2 2 2 2 3, -9),
  (wd 3 2 2 2 3 2, 15),
  (wd 3 2 2 3 1 1, 1),
  (wd 3 2 2 3 2 2, 1),
  (wd 3 2 2 3 3 3, 1),
  (wd 3 2 3 1 1 2, 13),
  (wd 3 2 3 2 1 1, -12),
  (wd 3 2 3 3 2 3, 1),
  (wd 3 2 3 3 3 2, 1),
  (wd 3 3 2 2 3 3, 1),
  (wd 3 3 2 3 3 2, 1),
  (wd 3 3 3 2 2 3, 1)]

theorem gorbE14 : gorbB gLE14 = true := by decide +kernel

theorem gposE14_0 : gposR (eMask 14) gLE14 0 8 = true := by decide +kernel
theorem gposE14_1 : gposR (eMask 14) gLE14 8 16 = true := by decide +kernel
theorem gposE14_2 : gposR (eMask 14) gLE14 16 24 = true := by decide +kernel
theorem gposE14_3 : gposR (eMask 14) gLE14 24 31 = true := by decide +kernel

theorem gposE14 : ((List.finRange 31).all fun t ↦ gposB (eMask 14) gLE14 t) = true :=
  gpos_of_ranges gposE14_0 gposE14_1 gposE14_2 gposE14_3

/-- Gordan certificate for `E_{15}`. -/
def gLE15 : List (Word 6 × ℤ) := [
  (wd 2 1 1 1 2 1, -2),
  (wd 2 1 1 2 1 1, -7),
  (wd 2 1 1 2 2 2, -19),
  (wd 2 1 1 2 3 3, 22),
  (wd 2 1 2 1 3 3, -21),
  (wd 2 1 2 2 1 2, 17),
  (wd 2 1 2 2 2 1, -14),
  (wd 2 1 3 1 3 2, -2),
  (wd 2 1 3 3 2 1, 12),
  (wd 2 2 1 1 2 2, 10),
  (wd 2 2 1 2 2 1, -2),
  (wd 2 2 1 3 1 3, 1),
  (wd 2 2 1 3 3 1, -5),
  (wd 2 2 2 1 1 2, -7),
  (wd 2 2 2 3 3 2, 6),
  (wd 2 2 3 1 3 1, 3),
  (wd 2 2 3 2 2 3, 1),
  (wd 2 2 3 3 2 2, -11),
  (wd 2 3 1 1 2 3, -12),
  (wd 2 3 2 1 3 1, 19),
  (wd 2 3 2 2 2 3, 13),
  (wd 2 3 2 2 3 2, -18),
  (wd 2 3 2 3 1 1, 1),
  (wd 2 3 3 2 1 1, -17),
  (wd 2 3 3 2 2 2, 18),
  (wd 2 3 3 2 3 3, 1),
  (wd 2 3 3 3 2 3, 1),
  (wd 2 3 3 3 3 2, 1),
  (wd 3 2 1 2 1 3, 2),
  (wd 3 2 2 2 2 3, -1),
  (wd 3 2 2 2 3 2, 1),
  (wd 3 2 2 3 1 1, -5),
  (wd 3 2 2 3 2 2, 6),
  (wd 3 2 2 3 3 3, 1),
  (wd 3 2 3 1 2 1, -19),
  (wd 3 2 3 2 1 1, 20),
  (wd 3 2 3 3 2 3, 1),
  (wd 3 2 3 3 3 2, 1),
  (wd 3 3 2 1 1 2, 5),
  (wd 3 3 2 1 2 1, -4),
  (wd 3 3 2 2 3 3, 1),
  (wd 3 3 2 3 3 2, 1),
  (wd 3 3 3 2 2 3, 1)]

theorem gorbE15 : gorbB gLE15 = true := by decide +kernel

theorem gposE15_0 : gposR (eMask 15) gLE15 0 8 = true := by decide +kernel
theorem gposE15_1 : gposR (eMask 15) gLE15 8 16 = true := by decide +kernel
theorem gposE15_2 : gposR (eMask 15) gLE15 16 24 = true := by decide +kernel
theorem gposE15_3 : gposR (eMask 15) gLE15 24 31 = true := by decide +kernel

theorem gposE15 : ((List.finRange 31).all fun t ↦ gposB (eMask 15) gLE15 t) = true :=
  gpos_of_ranges gposE15_0 gposE15_1 gposE15_2 gposE15_3

/-- Gordan certificate for `E_{16}`. -/
def gLE16 : List (Word 6 × ℤ) := [
  (wd 2 1 1 1 1 2, 18),
  (wd 2 1 1 1 2 1, -2),
  (wd 2 1 1 2 1 1, -11),
  (wd 2 1 1 2 2 2, -6),
  (wd 2 1 1 3 2 3, 4),
  (wd 2 1 2 2 2 1, -15),
  (wd 2 1 2 3 1 3, -3),
  (wd 2 1 3 1 3 2, -21),
  (wd 2 1 3 2 3 1, 22),
  (wd 2 2 1 1 2 2, 9),
  (wd 2 2 1 1 3 3, 1),
  (wd 2 2 1 2 2 1, -15),
  (wd 2 2 2 1 1 2, -2),
  (wd 2 2 2 3 3 2, 1),
  (wd 2 2 3 1 1 3, -13),
  (wd 2 2 3 2 2 3, 14),
  (wd 2 2 3 3 1 1, 11),
  (wd 2 2 3 3 2 2, -10),
  (wd 2 3 1 2 1 3, -13),
  (wd 2 3 1 3 1 2, 1),
  (wd 2 3 2 1 3 1, 2),
  (wd 2 3 2 2 2 3, 14),
  (wd 2 3 2 2 3 2, -1),
  (wd 2 3 3 1 2 1, -4),
  (wd 2 3 3 2 2 2, 5),
  (wd 2 3 3 2 3 3, 1),
  (wd 2 3 3 3 2 3, 1),
  (wd 2 3 3 3 3 2, 1),
  (wd 3 2 1 2 1 3, 20),
  (wd 3 2 1 3 1 2, -9),
  (wd 3 2 2 2 2 3, -19),
  (wd 3 2 2 2 3 2, 1),
  (wd 3 2 2 3 2 2, 10),
  (wd 3 2 2 3 3 3, 1),
  (wd 3 2 3 1 2 1, 1),
  (wd 3 2 3 3 2 3, 1),
  (wd 3 2 3 3 3 2, 1),
  (wd 3 3 2 1 1 2, 13),
  (wd 3 3 2 2 1 1, -12),
  (wd 3 3 2 2 3 3, 1),
  (wd 3 3 2 3 3 2, 1),
  (wd 3 3 3 2 2 3, 1)]

theorem gorbE16 : gorbB gLE16 = true := by decide +kernel

theorem gposE16_0 : gposR (eMask 16) gLE16 0 8 = true := by decide +kernel
theorem gposE16_1 : gposR (eMask 16) gLE16 8 16 = true := by decide +kernel
theorem gposE16_2 : gposR (eMask 16) gLE16 16 24 = true := by decide +kernel
theorem gposE16_3 : gposR (eMask 16) gLE16 24 31 = true := by decide +kernel

theorem gposE16 : ((List.finRange 31).all fun t ↦ gposB (eMask 16) gLE16 t) = true :=
  gpos_of_ranges gposE16_0 gposE16_1 gposE16_2 gposE16_3

/-- Gordan certificate for `E_{28}`. -/
def gLE28 : List (Word 6 × ℤ) := [
  (wd 2 1 1 1 1 2, -2),
  (wd 2 1 1 1 2 1, -13),
  (wd 2 1 1 2 2 2, -13),
  (wd 2 1 1 3 3 2, 11),
  (wd 2 1 2 1 2 2, -2),
  (wd 2 1 2 1 3 3, -11),
  (wd 2 1 2 3 1 3, 9),
  (wd 2 1 3 1 2 3, 11),
  (wd 2 1 3 3 1 2, -2),
  (wd 2 2 1 1 2 2, -4),
  (wd 2 2 1 2 2 1, 9),
  (wd 2 2 2 1 1 2, 9),
  (wd 2 2 2 1 2 1, 7),
  (wd 2 2 2 2 1 1, -13),
  (wd 2 2 2 2 3 3, 12),
  (wd 2 2 2 3 2 3, -8),
  (wd 2 2 2 3 3 2, -10),
  (wd 2 2 3 2 2 3, -10),
  (wd 2 2 3 3 2 2, 3),
  (wd 2 3 1 1 3 2, 1),
  (wd 2 3 2 3 1 1, 1),
  (wd 2 3 2 3 2 2, 1),
  (wd 2 3 3 1 1 2, -11),
  (wd 2 3 3 2 2 2, 12),
  (wd 2 3 3 3 2 3, 1),
  (wd 2 3 3 3 3 2, 1),
  (wd 3 2 1 1 2 3, 1),
  (wd 3 2 1 2 3 1, -11),
  (wd 3 2 2 2 2 3, 1),
  (wd 3 2 2 2 3 2, 12),
  (wd 3 2 2 3 3 3, 1),
  (wd 3 2 3 1 2 1, -9),
  (wd 3 2 3 2 1 1, 10),
  (wd 3 2 3 2 3 3, 1),
  (wd 3 3 2 2 3 3, 1),
  (wd 3 3 2 3 3 2, 1),
  (wd 3 3 3 2 2 3, 1),
  (wd 3 3 3 2 3 2, 1),
  (wd 3 3 3 3 2 2, 1)]

theorem gorbE28 : gorbB gLE28 = true := by decide +kernel

theorem gposE28_0 : gposR (eMask 28) gLE28 0 8 = true := by decide +kernel
theorem gposE28_1 : gposR (eMask 28) gLE28 8 16 = true := by decide +kernel
theorem gposE28_2 : gposR (eMask 28) gLE28 16 24 = true := by decide +kernel
theorem gposE28_3 : gposR (eMask 28) gLE28 24 31 = true := by decide +kernel

theorem gposE28 : ((List.finRange 31).all fun t ↦ gposB (eMask 28) gLE28 t) = true :=
  gpos_of_ranges gposE28_0 gposE28_1 gposE28_2 gposE28_3

end SixPoles
end GraphPuzzles
