module

public import GraphPuzzles.SixPoles.LinearSystem

@[expose] public section

/-!
# Remark 3.1: nonzero solutions, part 3

Integer solutions of the linear system for E12, E17, E18, E19, E20, E21 (entries `(x, m, λ)`: the set `Q(x, m)` with
weight `λ`), found by integer linear programming and checked by the kernel.  The checks are split
over several files because the kernel's memory use grows within a file.
-/

namespace GraphPuzzles
namespace SixPoles
/-- A nonzero solution for `E_{12}`. -/
def nLE12 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 2 2, ![1, 0, 4, 5, 2, 3], 1),
  (wd 1 1 1 1 3 3, ![2, 3, 0, 1, 4, 5], 1),
  (wd 1 1 1 3 3 1, ![2, 5, 0, 3, 4, 1], 1),
  (wd 1 1 2 2 3 3, ![2, 3, 0, 1, 4, 5], 1),
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 2 3 2, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 3 1 1 1 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 1 3 2 2, ![4, 1, 5, 3, 0, 2], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 5, 4, 3, 2], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 3 1 1, ![0, 1, 2, 3, 5, 4], 1)]

theorem nsolE12_e : solEntB (eMask 12) nLE12 = true := by decide +kernel
theorem nsolE12_0 : solInvR (eMask 12) nLE12 0 8 = true := by decide +kernel
theorem nsolE12_1 : solInvR (eMask 12) nLE12 8 16 = true := by decide +kernel
theorem nsolE12_2 : solInvR (eMask 12) nLE12 16 24 = true := by decide +kernel
theorem nsolE12_3 : solInvR (eMask 12) nLE12 24 31 = true := by decide +kernel
theorem nsolE12_p : decide (0 < cntB nLE12 (wd 1 1 1 1 2 2)) = true := by decide +kernel

theorem nsolE12 : solB (eMask 12) nLE12 (wd 1 1 1 1 2 2) = true :=
  solB_of_parts nsolE12_e nsolE12_0 nsolE12_1 nsolE12_2 nsolE12_3 nsolE12_p

/-- A nonzero solution for `E_{17}`. -/
def nLE17 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 2 3 1 3 2, ![1, 0, 2, 5, 4, 3], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 2 1 2 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 2 1 3 2, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE17_e : solEntB (eMask 17) nLE17 = true := by decide +kernel
theorem nsolE17_0 : solInvR (eMask 17) nLE17 0 8 = true := by decide +kernel
theorem nsolE17_1 : solInvR (eMask 17) nLE17 8 16 = true := by decide +kernel
theorem nsolE17_2 : solInvR (eMask 17) nLE17 16 24 = true := by decide +kernel
theorem nsolE17_3 : solInvR (eMask 17) nLE17 24 31 = true := by decide +kernel
theorem nsolE17_p : decide (0 < cntB nLE17 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE17 : solB (eMask 17) nLE17 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE17_e nsolE17_0 nsolE17_1 nsolE17_2 nsolE17_3 nsolE17_p

/-- A nonzero solution for `E_{18}`. -/
def nLE18 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 2 1 3 3 2, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 1 2 2 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 3 2 2, ![5, 1, 4, 3, 2, 0], 1),
  (wd 1 3 3 1 2 2, ![4, 1, 2, 5, 0, 3], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 2 1 3 2, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE18_e : solEntB (eMask 18) nLE18 = true := by decide +kernel
theorem nsolE18_0 : solInvR (eMask 18) nLE18 0 8 = true := by decide +kernel
theorem nsolE18_1 : solInvR (eMask 18) nLE18 8 16 = true := by decide +kernel
theorem nsolE18_2 : solInvR (eMask 18) nLE18 16 24 = true := by decide +kernel
theorem nsolE18_3 : solInvR (eMask 18) nLE18 24 31 = true := by decide +kernel
theorem nsolE18_p : decide (0 < cntB nLE18 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE18 : solB (eMask 18) nLE18 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE18_e nsolE18_0 nsolE18_1 nsolE18_2 nsolE18_3 nsolE18_p

/-- A nonzero solution for `E_{19}`. -/
def nLE19 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 2 3 3 2, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 2 2 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 2 3 2, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 1 2 2 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 3 2 2, ![4, 1, 5, 3, 0, 2], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 2 1 2, ![0, 1, 3, 2, 5, 4], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE19_e : solEntB (eMask 19) nLE19 = true := by decide +kernel
theorem nsolE19_0 : solInvR (eMask 19) nLE19 0 8 = true := by decide +kernel
theorem nsolE19_1 : solInvR (eMask 19) nLE19 8 16 = true := by decide +kernel
theorem nsolE19_2 : solInvR (eMask 19) nLE19 16 24 = true := by decide +kernel
theorem nsolE19_3 : solInvR (eMask 19) nLE19 24 31 = true := by decide +kernel
theorem nsolE19_p : decide (0 < cntB nLE19 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE19 : solB (eMask 19) nLE19 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE19_e nsolE19_0 nsolE19_1 nsolE19_2 nsolE19_3 nsolE19_p

/-- A nonzero solution for `E_{20}`. -/
def nLE20 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 2 1 2 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 3 2 1 2, ![3, 1, 2, 0, 5, 4], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE20_e : solEntB (eMask 20) nLE20 = true := by decide +kernel
theorem nsolE20_0 : solInvR (eMask 20) nLE20 0 8 = true := by decide +kernel
theorem nsolE20_1 : solInvR (eMask 20) nLE20 8 16 = true := by decide +kernel
theorem nsolE20_2 : solInvR (eMask 20) nLE20 16 24 = true := by decide +kernel
theorem nsolE20_3 : solInvR (eMask 20) nLE20 24 31 = true := by decide +kernel
theorem nsolE20_p : decide (0 < cntB nLE20 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE20 : solB (eMask 20) nLE20 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE20_e nsolE20_0 nsolE20_1 nsolE20_2 nsolE20_3 nsolE20_p

/-- A nonzero solution for `E_{21}`. -/
def nLE21 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![2, 5, 0, 3, 4, 1], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 1 3 3 1 1, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 1 2 2 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 3 2 2, ![4, 1, 5, 3, 0, 2], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE21_e : solEntB (eMask 21) nLE21 = true := by decide +kernel
theorem nsolE21_0 : solInvR (eMask 21) nLE21 0 8 = true := by decide +kernel
theorem nsolE21_1 : solInvR (eMask 21) nLE21 8 16 = true := by decide +kernel
theorem nsolE21_2 : solInvR (eMask 21) nLE21 16 24 = true := by decide +kernel
theorem nsolE21_3 : solInvR (eMask 21) nLE21 24 31 = true := by decide +kernel
theorem nsolE21_p : decide (0 < cntB nLE21 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE21 : solB (eMask 21) nLE21 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE21_e nsolE21_0 nsolE21_1 nsolE21_2 nsolE21_3 nsolE21_p

end SixPoles
end GraphPuzzles
