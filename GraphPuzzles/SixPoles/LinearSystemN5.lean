module

public import GraphPuzzles.SixPoles.LinearSystem

@[expose] public section

/-!
# Remark 3.1: nonzero solutions, part 5

Integer solutions of the linear system for A1, A2, A3, A4, A5 (entries `(x, m, λ)`: the set `Q(x, m)` with
weight `λ`), found by integer linear programming and checked by the kernel.  The checks are split
over several files because the kernel's memory use grows within a file.
-/

namespace GraphPuzzles
namespace SixPoles
/-- A nonzero solution for `A_{1}`. -/
def nLA1 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 3 1 1 3 1, ![5, 1, 3, 2, 4, 0], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolA1_e : solEntB (aMask 1) nLA1 = true := by decide +kernel
theorem nsolA1_0 : solInvR (aMask 1) nLA1 0 8 = true := by decide +kernel
theorem nsolA1_1 : solInvR (aMask 1) nLA1 8 16 = true := by decide +kernel
theorem nsolA1_2 : solInvR (aMask 1) nLA1 16 24 = true := by decide +kernel
theorem nsolA1_3 : solInvR (aMask 1) nLA1 24 31 = true := by decide +kernel
theorem nsolA1_p : decide (0 < cntB nLA1 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolA1 : solB (aMask 1) nLA1 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolA1_e nsolA1_0 nsolA1_1 nsolA1_2 nsolA1_3 nsolA1_p

/-- A nonzero solution for `A_{2}`. -/
def nLA2 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 2 3 1 3 2, ![1, 0, 2, 5, 4, 3], 1),
  (wd 1 2 3 3 1 2, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 3 2 1 2 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 2 1 3 2, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 3 1 2 1 2 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 2 1 3 2, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1)]

theorem nsolA2_e : solEntB (aMask 2) nLA2 = true := by decide +kernel
theorem nsolA2_0 : solInvR (aMask 2) nLA2 0 8 = true := by decide +kernel
theorem nsolA2_1 : solInvR (aMask 2) nLA2 8 16 = true := by decide +kernel
theorem nsolA2_2 : solInvR (aMask 2) nLA2 16 24 = true := by decide +kernel
theorem nsolA2_3 : solInvR (aMask 2) nLA2 24 31 = true := by decide +kernel
theorem nsolA2_p : decide (0 < cntB nLA2 (wd 1 2 3 1 2 3)) = true := by decide +kernel

theorem nsolA2 : solB (aMask 2) nLA2 (wd 1 2 3 1 2 3) = true :=
  solB_of_parts nsolA2_e nsolA2_0 nsolA2_1 nsolA2_2 nsolA2_3 nsolA2_p

/-- A nonzero solution for `A_{3}`. -/
def nLA3 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![1, 0, 4, 3, 2, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 3 1 1 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 1 3 1 3 1, ![1, 0, 2, 5, 4, 3], 1),
  (wd 3 3 1 2 1 2, ![0, 1, 3, 2, 5, 4], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolA3_e : solEntB (aMask 3) nLA3 = true := by decide +kernel
theorem nsolA3_0 : solInvR (aMask 3) nLA3 0 8 = true := by decide +kernel
theorem nsolA3_1 : solInvR (aMask 3) nLA3 8 16 = true := by decide +kernel
theorem nsolA3_2 : solInvR (aMask 3) nLA3 16 24 = true := by decide +kernel
theorem nsolA3_3 : solInvR (aMask 3) nLA3 24 31 = true := by decide +kernel
theorem nsolA3_p : decide (0 < cntB nLA3 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolA3 : solB (aMask 3) nLA3 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolA3_e nsolA3_0 nsolA3_1 nsolA3_2 nsolA3_3 nsolA3_p

/-- A nonzero solution for `A_{4}`. -/
def nLA4 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 2 1 3 2 3, ![1, 0, 4, 3, 2, 5], 1),
  (wd 1 2 1 3 3 2, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 2 3 1 3 2, ![1, 0, 2, 5, 4, 3], 1),
  (wd 1 3 1 2 2 3, ![4, 1, 3, 2, 0, 5], 1),
  (wd 1 3 1 2 3 2, ![5, 1, 3, 2, 4, 0], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 2 1 2, ![3, 1, 2, 0, 5, 4], 1),
  (wd 3 1 1 2 2 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 5, 3, 2, 4, 1], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 1 3 2 1 2, ![0, 3, 2, 1, 5, 4], 1)]

theorem nsolA4_e : solEntB (aMask 4) nLA4 = true := by decide +kernel
theorem nsolA4_0 : solInvR (aMask 4) nLA4 0 8 = true := by decide +kernel
theorem nsolA4_1 : solInvR (aMask 4) nLA4 8 16 = true := by decide +kernel
theorem nsolA4_2 : solInvR (aMask 4) nLA4 16 24 = true := by decide +kernel
theorem nsolA4_3 : solInvR (aMask 4) nLA4 24 31 = true := by decide +kernel
theorem nsolA4_p : decide (0 < cntB nLA4 (wd 1 2 1 3 2 3)) = true := by decide +kernel

theorem nsolA4 : solB (aMask 4) nLA4 (wd 1 2 1 3 2 3) = true :=
  solB_of_parts nsolA4_e nsolA4_0 nsolA4_1 nsolA4_2 nsolA4_3 nsolA4_p

/-- A nonzero solution for `A_{5}`. -/
def nLA5 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 1 1 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 2 1 2, ![3, 1, 2, 0, 5, 4], 1),
  (wd 3 1 1 2 2 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 5, 3, 2, 4, 1], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolA5_e : solEntB (aMask 5) nLA5 = true := by decide +kernel
theorem nsolA5_0 : solInvR (aMask 5) nLA5 0 8 = true := by decide +kernel
theorem nsolA5_1 : solInvR (aMask 5) nLA5 8 16 = true := by decide +kernel
theorem nsolA5_2 : solInvR (aMask 5) nLA5 16 24 = true := by decide +kernel
theorem nsolA5_3 : solInvR (aMask 5) nLA5 24 31 = true := by decide +kernel
theorem nsolA5_p : decide (0 < cntB nLA5 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolA5 : solB (aMask 5) nLA5 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolA5_e nsolA5_0 nsolA5_1 nsolA5_2 nsolA5_3 nsolA5_p

end SixPoles
end GraphPuzzles
