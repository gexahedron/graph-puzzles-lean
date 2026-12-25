module

public import GraphPuzzles.SixPoles.LinearSystem

@[expose] public section

/-!
# Remark 3.1: nonzero solutions, part 2

Integer solutions of the linear system for E6, E7, E8, E9, E10, E11 (entries `(x, m, λ)`: the set `Q(x, m)` with
weight `λ`), found by integer linear programming and checked by the kernel.  The checks are split
over several files because the kernel's memory use grows within a file.
-/

namespace GraphPuzzles
namespace SixPoles
/-- A nonzero solution for `E_{6}`. -/
def nLE6 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 2 2, ![1, 0, 4, 5, 2, 3], 1),
  (wd 1 1 1 1 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 1 3 3 1, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 1 1 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 2 3 1 3 2, ![1, 0, 2, 5, 4, 3], 1),
  (wd 1 3 1 1 1 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 1 3 1, ![5, 1, 3, 2, 4, 0], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 1 2 2, ![4, 1, 2, 5, 0, 3], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 1 2 2 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 3 2 2, ![0, 4, 5, 3, 1, 2], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 3 1 1, ![0, 1, 2, 3, 5, 4], 1)]

theorem nsolE6_e : solEntB (eMask 6) nLE6 = true := by decide +kernel
theorem nsolE6_0 : solInvR (eMask 6) nLE6 0 8 = true := by decide +kernel
theorem nsolE6_1 : solInvR (eMask 6) nLE6 8 16 = true := by decide +kernel
theorem nsolE6_2 : solInvR (eMask 6) nLE6 16 24 = true := by decide +kernel
theorem nsolE6_3 : solInvR (eMask 6) nLE6 24 31 = true := by decide +kernel
theorem nsolE6_p : decide (0 < cntB nLE6 (wd 1 1 1 1 2 2)) = true := by decide +kernel

theorem nsolE6 : solB (eMask 6) nLE6 (wd 1 1 1 1 2 2) = true :=
  solB_of_parts nsolE6_e nsolE6_0 nsolE6_1 nsolE6_2 nsolE6_3 nsolE6_p

/-- A nonzero solution for `E_{7}`. -/
def nLE7 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 2 2, ![1, 0, 4, 5, 2, 3], 1),
  (wd 1 1 1 1 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 1 3 3 1, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 3 1 1 1 3, ![4, 1, 3, 2, 0, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 3 1 2 2, ![4, 1, 2, 5, 0, 3], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 5, 3, 2, 4, 1], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 3 1 1, ![0, 1, 2, 3, 5, 4], 1)]

theorem nsolE7_e : solEntB (eMask 7) nLE7 = true := by decide +kernel
theorem nsolE7_0 : solInvR (eMask 7) nLE7 0 8 = true := by decide +kernel
theorem nsolE7_1 : solInvR (eMask 7) nLE7 8 16 = true := by decide +kernel
theorem nsolE7_2 : solInvR (eMask 7) nLE7 16 24 = true := by decide +kernel
theorem nsolE7_3 : solInvR (eMask 7) nLE7 24 31 = true := by decide +kernel
theorem nsolE7_p : decide (0 < cntB nLE7 (wd 1 1 1 1 2 2)) = true := by decide +kernel

theorem nsolE7 : solB (eMask 7) nLE7 (wd 1 1 1 1 2 2) = true :=
  solB_of_parts nsolE7_e nsolE7_0 nsolE7_1 nsolE7_2 nsolE7_3 nsolE7_p

/-- A nonzero solution for `E_{8}`. -/
def nLE8 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 2 2, ![1, 0, 4, 5, 2, 3], 1),
  (wd 1 1 1 1 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 1 3 3 1, ![2, 5, 0, 3, 4, 1], 1),
  (wd 1 1 3 1 1 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 2 1 3 2 3, ![1, 0, 4, 3, 2, 5], 1),
  (wd 1 2 3 1 3 2, ![1, 0, 2, 5, 4, 3], 1),
  (wd 1 3 1 1 1 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 1 1 3 1, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 2 1 2 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 1 3 2 2, ![0, 4, 5, 3, 1, 2], 1),
  (wd 3 1 2 1 3 2, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 3 2 1 2, ![0, 3, 2, 1, 5, 4], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 3 1 1, ![0, 1, 2, 3, 5, 4], 1)]

theorem nsolE8_e : solEntB (eMask 8) nLE8 = true := by decide +kernel
theorem nsolE8_0 : solInvR (eMask 8) nLE8 0 8 = true := by decide +kernel
theorem nsolE8_1 : solInvR (eMask 8) nLE8 8 16 = true := by decide +kernel
theorem nsolE8_2 : solInvR (eMask 8) nLE8 16 24 = true := by decide +kernel
theorem nsolE8_3 : solInvR (eMask 8) nLE8 24 31 = true := by decide +kernel
theorem nsolE8_p : decide (0 < cntB nLE8 (wd 1 1 1 1 2 2)) = true := by decide +kernel

theorem nsolE8 : solB (eMask 8) nLE8 (wd 1 1 1 1 2 2) = true :=
  solB_of_parts nsolE8_e nsolE8_0 nsolE8_1 nsolE8_2 nsolE8_3 nsolE8_p

/-- A nonzero solution for `E_{9}`. -/
def nLE9 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 2 2, ![1, 0, 4, 5, 2, 3], 1),
  (wd 1 1 1 1 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 3 1 1 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 1 3 2 3 2, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 3 1 1 1 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 1 3 1, ![5, 1, 3, 2, 4, 0], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 1 3 2 2, ![0, 4, 5, 3, 1, 2], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 2 1 2, ![0, 1, 3, 2, 5, 4], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 3 1 1, ![0, 1, 2, 3, 5, 4], 1)]

theorem nsolE9_e : solEntB (eMask 9) nLE9 = true := by decide +kernel
theorem nsolE9_0 : solInvR (eMask 9) nLE9 0 8 = true := by decide +kernel
theorem nsolE9_1 : solInvR (eMask 9) nLE9 8 16 = true := by decide +kernel
theorem nsolE9_2 : solInvR (eMask 9) nLE9 16 24 = true := by decide +kernel
theorem nsolE9_3 : solInvR (eMask 9) nLE9 24 31 = true := by decide +kernel
theorem nsolE9_p : decide (0 < cntB nLE9 (wd 1 1 1 1 2 2)) = true := by decide +kernel

theorem nsolE9 : solB (eMask 9) nLE9 (wd 1 1 1 1 2 2) = true :=
  solB_of_parts nsolE9_e nsolE9_0 nsolE9_1 nsolE9_2 nsolE9_3 nsolE9_p

/-- A nonzero solution for `E_{10}`. -/
def nLE10 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 2 2, ![1, 0, 4, 5, 2, 3], 1),
  (wd 1 1 1 1 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 3 1 1 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 1 3 2 3 2, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 3 1 1 1 3, ![4, 1, 3, 2, 0, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 2 1 3 2, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 2 1 2, ![0, 1, 3, 2, 5, 4], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 3 1 1, ![0, 1, 2, 3, 5, 4], 1)]

theorem nsolE10_e : solEntB (eMask 10) nLE10 = true := by decide +kernel
theorem nsolE10_0 : solInvR (eMask 10) nLE10 0 8 = true := by decide +kernel
theorem nsolE10_1 : solInvR (eMask 10) nLE10 8 16 = true := by decide +kernel
theorem nsolE10_2 : solInvR (eMask 10) nLE10 16 24 = true := by decide +kernel
theorem nsolE10_3 : solInvR (eMask 10) nLE10 24 31 = true := by decide +kernel
theorem nsolE10_p : decide (0 < cntB nLE10 (wd 1 1 1 1 2 2)) = true := by decide +kernel

theorem nsolE10 : solB (eMask 10) nLE10 (wd 1 1 1 1 2 2) = true :=
  solB_of_parts nsolE10_e nsolE10_0 nsolE10_1 nsolE10_2 nsolE10_3 nsolE10_p

/-- A nonzero solution for `E_{11}`. -/
def nLE11 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 2 2, ![1, 0, 4, 5, 2, 3], 1),
  (wd 1 1 1 1 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 1 1 3 3 1, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 2 3 2, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 1 3 3 1 1, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 3 1 1 1 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 3 2 1 2, ![3, 1, 2, 0, 5, 4], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 5, 4, 3, 2], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 3 1 1, ![0, 1, 2, 3, 5, 4], 1)]

theorem nsolE11_e : solEntB (eMask 11) nLE11 = true := by decide +kernel
theorem nsolE11_0 : solInvR (eMask 11) nLE11 0 8 = true := by decide +kernel
theorem nsolE11_1 : solInvR (eMask 11) nLE11 8 16 = true := by decide +kernel
theorem nsolE11_2 : solInvR (eMask 11) nLE11 16 24 = true := by decide +kernel
theorem nsolE11_3 : solInvR (eMask 11) nLE11 24 31 = true := by decide +kernel
theorem nsolE11_p : decide (0 < cntB nLE11 (wd 1 1 1 1 2 2)) = true := by decide +kernel

theorem nsolE11 : solB (eMask 11) nLE11 (wd 1 1 1 1 2 2) = true :=
  solB_of_parts nsolE11_e nsolE11_0 nsolE11_1 nsolE11_2 nsolE11_3 nsolE11_p

end SixPoles
end GraphPuzzles
