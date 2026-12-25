module

public import GraphPuzzles.SixPoles.LinearSystem

@[expose] public section

/-!
# Remark 3.1: nonzero solutions, part 1

Integer solutions of the linear system for E0, E1, E2, E3, E4, E5 (entries `(x, m, λ)`: the set `Q(x, m)` with
weight `λ`), found by integer linear programming and checked by the kernel.  The checks are split
over several files because the kernel's memory use grows within a file.
-/

namespace GraphPuzzles
namespace SixPoles
/-- A nonzero solution for `E_{0}`. -/
def nLE0 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 2 3 3 2, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 2 2 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 2 3 2, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 2 3 3 1 2, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 3 1 2 2 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 3 2 2, ![4, 1, 5, 3, 0, 2], 1),
  (wd 1 3 2 1 3 2, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 3 1 1 2 3 2, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 2 1 2 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 3 1 2 1 2, ![0, 1, 3, 2, 5, 4], 1)]

theorem nsolE0_e : solEntB (eMask 0) nLE0 = true := by decide +kernel
theorem nsolE0_0 : solInvR (eMask 0) nLE0 0 8 = true := by decide +kernel
theorem nsolE0_1 : solInvR (eMask 0) nLE0 8 16 = true := by decide +kernel
theorem nsolE0_2 : solInvR (eMask 0) nLE0 16 24 = true := by decide +kernel
theorem nsolE0_3 : solInvR (eMask 0) nLE0 24 31 = true := by decide +kernel
theorem nsolE0_p : decide (0 < cntB nLE0 (wd 1 1 2 3 2 3)) = true := by decide +kernel

theorem nsolE0 : solB (eMask 0) nLE0 (wd 1 1 2 3 2 3) = true :=
  solB_of_parts nsolE0_e nsolE0_0 nsolE0_1 nsolE0_2 nsolE0_3 nsolE0_p

/-- A nonzero solution for `E_{1}`. -/
def nLE1 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![2, 5, 0, 3, 4, 1], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 2 3 3 1 2, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 3 1 2 2 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 3 2 2, ![4, 1, 5, 3, 0, 2], 1),
  (wd 1 3 2 1 3 2, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 3 1 1 2 3 2, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 2 1 2 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolE1_e : solEntB (eMask 1) nLE1 = true := by decide +kernel
theorem nsolE1_0 : solInvR (eMask 1) nLE1 0 8 = true := by decide +kernel
theorem nsolE1_1 : solInvR (eMask 1) nLE1 8 16 = true := by decide +kernel
theorem nsolE1_2 : solInvR (eMask 1) nLE1 16 24 = true := by decide +kernel
theorem nsolE1_3 : solInvR (eMask 1) nLE1 24 31 = true := by decide +kernel
theorem nsolE1_p : decide (0 < cntB nLE1 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolE1 : solB (eMask 1) nLE1 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolE1_e nsolE1_0 nsolE1_1 nsolE1_2 nsolE1_3 nsolE1_p

/-- A nonzero solution for `E_{2}`. -/
def nLE2 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 2 3 3, ![2, 3, 0, 1, 4, 5], 1),
  (wd 1 1 3 1 1 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 1 3 1 3 1, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 2 2, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 3 2 1 2 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 3 1 1 2 3 2, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 1 3 2 2, ![0, 4, 5, 3, 1, 2], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 4, 5, 2, 3], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolE2_e : solEntB (eMask 2) nLE2 = true := by decide +kernel
theorem nsolE2_0 : solInvR (eMask 2) nLE2 0 8 = true := by decide +kernel
theorem nsolE2_1 : solInvR (eMask 2) nLE2 8 16 = true := by decide +kernel
theorem nsolE2_2 : solInvR (eMask 2) nLE2 16 24 = true := by decide +kernel
theorem nsolE2_3 : solInvR (eMask 2) nLE2 24 31 = true := by decide +kernel
theorem nsolE2_p : decide (0 < cntB nLE2 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolE2 : solB (eMask 2) nLE2 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolE2_e nsolE2_0 nsolE2_1 nsolE2_2 nsolE2_3 nsolE2_p

/-- A nonzero solution for `E_{3}`. -/
def nLE3 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 2 3 3, ![2, 3, 0, 1, 4, 5], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 1 3 2 2 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 3 2 2, ![4, 5, 2, 3, 0, 1], 1),
  (wd 1 3 2 1 3 2, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 3 1 1 2 3 2, ![0, 5, 3, 2, 4, 1], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 2 1 2 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 4, 5, 2, 3], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolE3_e : solEntB (eMask 3) nLE3 = true := by decide +kernel
theorem nsolE3_0 : solInvR (eMask 3) nLE3 0 8 = true := by decide +kernel
theorem nsolE3_1 : solInvR (eMask 3) nLE3 8 16 = true := by decide +kernel
theorem nsolE3_2 : solInvR (eMask 3) nLE3 16 24 = true := by decide +kernel
theorem nsolE3_3 : solInvR (eMask 3) nLE3 24 31 = true := by decide +kernel
theorem nsolE3_p : decide (0 < cntB nLE3 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolE3 : solB (eMask 3) nLE3 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolE3_e nsolE3_0 nsolE3_1 nsolE3_2 nsolE3_3 nsolE3_p

/-- A nonzero solution for `E_{4}`. -/
def nLE4 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 2 3 3, ![2, 3, 0, 1, 4, 5], 1),
  (wd 1 1 3 1 1 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 1 3 3 2 2, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 2 1 3 3 2, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 3 1 2 2 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 2 3 2, ![5, 1, 3, 2, 4, 0], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 1 2 2, ![4, 1, 2, 5, 0, 3], 1),
  (wd 3 1 1 2 2 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 2 1 3 2, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 3 2 1 2, ![0, 3, 2, 1, 5, 4], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 4, 5, 2, 3], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolE4_e : solEntB (eMask 4) nLE4 = true := by decide +kernel
theorem nsolE4_0 : solInvR (eMask 4) nLE4 0 8 = true := by decide +kernel
theorem nsolE4_1 : solInvR (eMask 4) nLE4 8 16 = true := by decide +kernel
theorem nsolE4_2 : solInvR (eMask 4) nLE4 16 24 = true := by decide +kernel
theorem nsolE4_3 : solInvR (eMask 4) nLE4 24 31 = true := by decide +kernel
theorem nsolE4_p : decide (0 < cntB nLE4 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolE4 : solB (eMask 4) nLE4 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolE4_e nsolE4_0 nsolE4_1 nsolE4_2 nsolE4_3 nsolE4_p

/-- A nonzero solution for `E_{5}`. -/
def nLE5 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![2, 5, 0, 3, 4, 1], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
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
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolE5_e : solEntB (eMask 5) nLE5 = true := by decide +kernel
theorem nsolE5_0 : solInvR (eMask 5) nLE5 0 8 = true := by decide +kernel
theorem nsolE5_1 : solInvR (eMask 5) nLE5 8 16 = true := by decide +kernel
theorem nsolE5_2 : solInvR (eMask 5) nLE5 16 24 = true := by decide +kernel
theorem nsolE5_3 : solInvR (eMask 5) nLE5 24 31 = true := by decide +kernel
theorem nsolE5_p : decide (0 < cntB nLE5 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolE5 : solB (eMask 5) nLE5 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolE5_e nsolE5_0 nsolE5_1 nsolE5_2 nsolE5_3 nsolE5_p

end SixPoles
end GraphPuzzles
