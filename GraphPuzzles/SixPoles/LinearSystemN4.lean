module

public import GraphPuzzles.SixPoles.LinearSystem

@[expose] public section

/-!
# Remark 3.1: nonzero solutions, part 4

Integer solutions of the linear system for E22, E23, E24, E25, E26, E27 (entries `(x, m, λ)`: the set `Q(x, m)` with
weight `λ`), found by integer linear programming and checked by the kernel.  The checks are split
over several files because the kernel's memory use grows within a file.
-/

namespace GraphPuzzles
namespace SixPoles
/-- A nonzero solution for `E_{22}`. -/
def nLE22 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 2 3 3, ![2, 3, 0, 1, 4, 5], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 1 3 2 2 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 3 1 1, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 2 3 1 2, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 5, 3, 2, 4, 1], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 4, 5, 2, 3], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE22_e : solEntB (eMask 22) nLE22 = true := by decide +kernel
theorem nsolE22_0 : solInvR (eMask 22) nLE22 0 8 = true := by decide +kernel
theorem nsolE22_1 : solInvR (eMask 22) nLE22 8 16 = true := by decide +kernel
theorem nsolE22_2 : solInvR (eMask 22) nLE22 16 24 = true := by decide +kernel
theorem nsolE22_3 : solInvR (eMask 22) nLE22 24 31 = true := by decide +kernel
theorem nsolE22_p : decide (0 < cntB nLE22 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE22 : solB (eMask 22) nLE22 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE22_e nsolE22_0 nsolE22_1 nsolE22_2 nsolE22_3 nsolE22_p

/-- A nonzero solution for `E_{23}`. -/
def nLE23 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 2 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 3 1 1 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 1 3 1 3 1, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 2 1 3 3 2, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 3 1 1 3 1, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 1 2 2 3, ![4, 1, 3, 2, 0, 5], 1),
  (wd 1 3 1 3 2 2, ![5, 1, 4, 3, 2, 0], 1),
  (wd 1 3 3 2 1 2, ![3, 1, 2, 0, 5, 4], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 5, 3, 2, 4, 1], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 4, 5, 2, 3], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE23_e : solEntB (eMask 23) nLE23 = true := by decide +kernel
theorem nsolE23_0 : solInvR (eMask 23) nLE23 0 8 = true := by decide +kernel
theorem nsolE23_1 : solInvR (eMask 23) nLE23 8 16 = true := by decide +kernel
theorem nsolE23_2 : solInvR (eMask 23) nLE23 16 24 = true := by decide +kernel
theorem nsolE23_3 : solInvR (eMask 23) nLE23 24 31 = true := by decide +kernel
theorem nsolE23_p : decide (0 < cntB nLE23 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE23 : solB (eMask 23) nLE23 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE23_e nsolE23_0 nsolE23_1 nsolE23_2 nsolE23_3 nsolE23_p

/-- A nonzero solution for `E_{24}`. -/
def nLE24 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![5, 4, 3, 2, 1, 0], 1),
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 1 3 3 1, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 1 2 2 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 3 1 1 3, ![1, 0, 2, 4, 3, 5], 1),
  (wd 1 1 3 1 3 1, ![5, 3, 2, 1, 4, 0], 1),
  (wd 1 1 3 3 1 1, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 3 1 1 3 1, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 1 3 2 2, ![4, 1, 5, 3, 0, 2], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 3 1 2 2, ![0, 5, 2, 4, 3, 1], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 4, 5, 2, 3], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 1)]

theorem nsolE24_e : solEntB (eMask 24) nLE24 = true := by decide +kernel
theorem nsolE24_0 : solInvR (eMask 24) nLE24 0 8 = true := by decide +kernel
theorem nsolE24_1 : solInvR (eMask 24) nLE24 8 16 = true := by decide +kernel
theorem nsolE24_2 : solInvR (eMask 24) nLE24 16 24 = true := by decide +kernel
theorem nsolE24_3 : solInvR (eMask 24) nLE24 24 31 = true := by decide +kernel
theorem nsolE24_p : decide (0 < cntB nLE24 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE24 : solB (eMask 24) nLE24 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE24_e nsolE24_0 nsolE24_1 nsolE24_2 nsolE24_3 nsolE24_p

/-- A nonzero solution for `E_{25}`. -/
def nLE25 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![4, 5, 3, 2, 0, 1], 1),
  (wd 1 1 1 1 1 1, ![5, 3, 4, 1, 2, 0], 1),
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 2 3 3 2, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 1 3 1, ![1, 0, 2, 5, 4, 3], 1),
  (wd 1 1 3 2 2 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 3 1 1 1 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 1 3 1 1, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 2 1 3 2, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 1 3 2 2, ![0, 5, 4, 3, 2, 1], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 1 3 3, ![0, 3, 2, 1, 4, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 2 1 2, ![0, 1, 3, 2, 5, 4], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 2)]

theorem nsolE25_e : solEntB (eMask 25) nLE25 = true := by decide +kernel
theorem nsolE25_0 : solInvR (eMask 25) nLE25 0 8 = true := by decide +kernel
theorem nsolE25_1 : solInvR (eMask 25) nLE25 8 16 = true := by decide +kernel
theorem nsolE25_2 : solInvR (eMask 25) nLE25 16 24 = true := by decide +kernel
theorem nsolE25_3 : solInvR (eMask 25) nLE25 24 31 = true := by decide +kernel
theorem nsolE25_p : decide (0 < cntB nLE25 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE25 : solB (eMask 25) nLE25 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE25_e nsolE25_0 nsolE25_1 nsolE25_2 nsolE25_3 nsolE25_p

/-- A nonzero solution for `E_{26}`. -/
def nLE26 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![4, 5, 3, 2, 0, 1], 1),
  (wd 1 1 1 1 1 1, ![5, 3, 4, 1, 2, 0], 1),
  (wd 1 1 2 2 3 3, ![3, 2, 1, 0, 4, 5], 1),
  (wd 1 1 2 3 2 3, ![2, 4, 0, 3, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![1, 0, 2, 5, 4, 3], 1),
  (wd 1 1 3 3 1 1, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 2 1 3 3 2, ![1, 0, 5, 3, 4, 2], 1),
  (wd 1 3 1 1 1 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 1 3 1 1, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 2 1 2, ![3, 1, 2, 0, 5, 4], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 2, 1, 4, 3, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 1 3 3, ![0, 3, 2, 1, 4, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 2 2, ![0, 1, 5, 4, 3, 2], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 2)]

theorem nsolE26_e : solEntB (eMask 26) nLE26 = true := by decide +kernel
theorem nsolE26_0 : solInvR (eMask 26) nLE26 0 8 = true := by decide +kernel
theorem nsolE26_1 : solInvR (eMask 26) nLE26 8 16 = true := by decide +kernel
theorem nsolE26_2 : solInvR (eMask 26) nLE26 16 24 = true := by decide +kernel
theorem nsolE26_3 : solInvR (eMask 26) nLE26 24 31 = true := by decide +kernel
theorem nsolE26_p : decide (0 < cntB nLE26 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolE26 : solB (eMask 26) nLE26 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolE26_e nsolE26_0 nsolE26_1 nsolE26_2 nsolE26_3 nsolE26_p

/-- A nonzero solution for `E_{27}`. -/
def nLE27 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 2 1 1 2, ![2, 3, 0, 1, 5, 4], 1),
  (wd 1 1 2 1 1 2, ![4, 2, 1, 5, 0, 3], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 1 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 1 3 1, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 3 1 1 1 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 3 1 1, ![4, 1, 5, 3, 0, 2], 1),
  (wd 1 3 2 1 3 2, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 1 3 1 3 3, ![0, 3, 2, 1, 4, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 2)]

theorem nsolE27_e : solEntB (eMask 27) nLE27 = true := by decide +kernel
theorem nsolE27_0 : solInvR (eMask 27) nLE27 0 8 = true := by decide +kernel
theorem nsolE27_1 : solInvR (eMask 27) nLE27 8 16 = true := by decide +kernel
theorem nsolE27_2 : solInvR (eMask 27) nLE27 16 24 = true := by decide +kernel
theorem nsolE27_3 : solInvR (eMask 27) nLE27 24 31 = true := by decide +kernel
theorem nsolE27_p : decide (0 < cntB nLE27 (wd 1 1 2 1 1 2)) = true := by decide +kernel

theorem nsolE27 : solB (eMask 27) nLE27 (wd 1 1 2 1 1 2) = true :=
  solB_of_parts nsolE27_e nsolE27_0 nsolE27_1 nsolE27_2 nsolE27_3 nsolE27_p

end SixPoles
end GraphPuzzles
