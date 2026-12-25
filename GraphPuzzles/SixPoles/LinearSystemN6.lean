module

public import GraphPuzzles.SixPoles.LinearSystem

@[expose] public section

/-!
# Remark 3.1: nonzero solutions, part 6

Integer solutions of the linear system for A6, A7, A8, A9 (entries `(x, m, λ)`: the set `Q(x, m)` with
weight `λ`), found by integer linear programming and checked by the kernel.  The checks are split
over several files because the kernel's memory use grows within a file.
-/

namespace GraphPuzzles
namespace SixPoles
/-- A nonzero solution for `A_{6}`. -/
def nLA6 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 1 1 3 1 3, ![4, 2, 1, 3, 0, 5], 1),
  (wd 1 1 1 3 3 1, ![5, 2, 1, 3, 4, 0], 1),
  (wd 1 1 3 1 1 3, ![3, 4, 2, 0, 1, 5], 1),
  (wd 1 1 3 1 3 1, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 2 3 3 1 2, ![1, 0, 2, 3, 5, 4], 1),
  (wd 1 3 2 1 2 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 2 1 3 2, ![2, 1, 0, 5, 4, 3], 1),
  (wd 1 3 3 2 1 2, ![3, 1, 2, 0, 5, 4], 1),
  (wd 3 1 1 2 2 3, ![0, 3, 4, 1, 2, 5], 1),
  (wd 3 1 1 2 3 2, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 2 3 1 2, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1),
  (wd 3 3 3 1 3 1, ![0, 1, 2, 5, 4, 3], 1)]

theorem nsolA6_e : solEntB (aMask 6) nLA6 = true := by decide +kernel
theorem nsolA6_0 : solInvR (aMask 6) nLA6 0 8 = true := by decide +kernel
theorem nsolA6_1 : solInvR (aMask 6) nLA6 8 16 = true := by decide +kernel
theorem nsolA6_2 : solInvR (aMask 6) nLA6 16 24 = true := by decide +kernel
theorem nsolA6_3 : solInvR (aMask 6) nLA6 24 31 = true := by decide +kernel
theorem nsolA6_p : decide (0 < cntB nLA6 (wd 1 1 1 2 1 2)) = true := by decide +kernel

theorem nsolA6 : solB (aMask 6) nLA6 (wd 1 1 1 2 1 2) = true :=
  solB_of_parts nsolA6_e nsolA6_0 nsolA6_1 nsolA6_2 nsolA6_3 nsolA6_p

/-- A nonzero solution for `A_{7}`. -/
def nLA7 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![4, 5, 3, 2, 0, 1], 1),
  (wd 1 1 1 1 1 1, ![5, 3, 4, 1, 2, 0], 1),
  (wd 1 1 3 1 3 1, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 2 3 1 2 3, ![1, 0, 2, 4, 3, 5], 1),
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
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 2)]

theorem nsolA7_e : solEntB (aMask 7) nLA7 = true := by decide +kernel
theorem nsolA7_0 : solInvR (aMask 7) nLA7 0 8 = true := by decide +kernel
theorem nsolA7_1 : solInvR (aMask 7) nLA7 8 16 = true := by decide +kernel
theorem nsolA7_2 : solInvR (aMask 7) nLA7 16 24 = true := by decide +kernel
theorem nsolA7_3 : solInvR (aMask 7) nLA7 24 31 = true := by decide +kernel
theorem nsolA7_p : decide (0 < cntB nLA7 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolA7 : solB (aMask 7) nLA7 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolA7_e nsolA7_0 nsolA7_1 nsolA7_2 nsolA7_3 nsolA7_p

/-- A nonzero solution for `A_{8}`. -/
def nLA8 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 2 2 1, ![5, 3, 4, 1, 2, 0], 1),
  (wd 1 1 1 3 3 1, ![2, 5, 0, 3, 4, 1], 1),
  (wd 1 1 2 1 1 2, ![2, 4, 0, 5, 1, 3], 1),
  (wd 1 1 3 1 1 3, ![4, 3, 2, 1, 0, 5], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 2),
  (wd 1 2 1 1 1 2, ![1, 0, 3, 2, 5, 4], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 3 1 1 1 3, ![2, 1, 0, 4, 3, 5], 1),
  (wd 1 3 1 1 3 1, ![5, 1, 3, 2, 4, 0], 2),
  (wd 1 3 1 3 2 2, ![5, 1, 4, 3, 2, 0], 1),
  (wd 1 3 3 1 1 1, ![3, 1, 2, 0, 5, 4], 1),
  (wd 1 3 3 1 3 3, ![3, 1, 2, 0, 4, 5], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 2),
  (wd 3 1 1 1 1 3, ![0, 4, 3, 2, 1, 5], 2),
  (wd 3 1 1 1 3 1, ![0, 3, 5, 1, 4, 2], 1),
  (wd 3 1 1 3 1 1, ![0, 2, 1, 3, 5, 4], 1),
  (wd 3 1 1 3 3 3, ![0, 2, 1, 3, 4, 5], 1),
  (wd 3 1 3 1 2 2, ![0, 4, 2, 5, 1, 3], 1),
  (wd 3 1 3 3 1 3, ![0, 4, 2, 3, 1, 5], 2),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 2),
  (wd 3 3 1 3 3 1, ![0, 1, 5, 3, 4, 2], 1),
  (wd 3 3 3 1 1 3, ![0, 1, 2, 4, 3, 5], 1)]

theorem nsolA8_e : solEntB (aMask 8) nLA8 = true := by decide +kernel
theorem nsolA8_0 : solInvR (aMask 8) nLA8 0 8 = true := by decide +kernel
theorem nsolA8_1 : solInvR (aMask 8) nLA8 8 16 = true := by decide +kernel
theorem nsolA8_2 : solInvR (aMask 8) nLA8 16 24 = true := by decide +kernel
theorem nsolA8_3 : solInvR (aMask 8) nLA8 24 31 = true := by decide +kernel
theorem nsolA8_p : decide (0 < cntB nLA8 (wd 1 1 1 2 2 1)) = true := by decide +kernel

theorem nsolA8 : solB (aMask 8) nLA8 (wd 1 1 1 2 2 1) = true :=
  solB_of_parts nsolA8_e nsolA8_0 nsolA8_1 nsolA8_2 nsolA8_3 nsolA8_p

/-- A nonzero solution for `A_{9}`. -/
def nLA9 : List (Word 6 × (Fin 6 → Fin 6) × ℕ) := [
  (wd 1 1 1 1 1 1, ![4, 5, 3, 2, 0, 1], 1),
  (wd 1 1 1 1 1 1, ![5, 3, 4, 1, 2, 0], 1),
  (wd 1 1 3 1 3 1, ![3, 5, 2, 0, 4, 1], 1),
  (wd 1 1 3 3 1 1, ![5, 4, 2, 3, 1, 0], 1),
  (wd 1 2 1 2 3 3, ![1, 0, 3, 2, 4, 5], 1),
  (wd 1 2 1 3 2 3, ![1, 0, 4, 3, 2, 5], 1),
  (wd 1 3 1 1 1 3, ![3, 1, 4, 0, 2, 5], 1),
  (wd 1 3 1 2 3 2, ![3, 1, 5, 0, 4, 2], 1),
  (wd 1 3 1 3 1 1, ![2, 1, 0, 3, 5, 4], 1),
  (wd 1 3 3 1 2 2, ![5, 1, 2, 4, 3, 0], 1),
  (wd 1 3 3 3 1 3, ![4, 1, 2, 3, 0, 5], 1),
  (wd 1 3 3 3 3 1, ![5, 1, 2, 3, 4, 0], 1),
  (wd 3 1 1 1 1 3, ![0, 4, 3, 2, 1, 5], 1),
  (wd 3 1 1 1 3 1, ![0, 2, 1, 5, 4, 3], 1),
  (wd 3 1 1 3 2 2, ![0, 4, 5, 3, 1, 2], 1),
  (wd 3 1 3 1 2 2, ![0, 5, 2, 4, 3, 1], 1),
  (wd 3 1 3 1 3 3, ![0, 3, 2, 1, 4, 5], 1),
  (wd 3 1 3 3 3 1, ![0, 5, 2, 3, 4, 1], 1),
  (wd 3 3 1 1 3 3, ![0, 1, 3, 2, 4, 5], 1),
  (wd 3 3 1 3 1 3, ![0, 1, 4, 3, 2, 5], 1),
  (wd 3 3 3 3 3 3, ![0, 1, 2, 3, 4, 5], 2)]

theorem nsolA9_e : solEntB (aMask 9) nLA9 = true := by decide +kernel
theorem nsolA9_0 : solInvR (aMask 9) nLA9 0 8 = true := by decide +kernel
theorem nsolA9_1 : solInvR (aMask 9) nLA9 8 16 = true := by decide +kernel
theorem nsolA9_2 : solInvR (aMask 9) nLA9 16 24 = true := by decide +kernel
theorem nsolA9_3 : solInvR (aMask 9) nLA9 24 31 = true := by decide +kernel
theorem nsolA9_p : decide (0 < cntB nLA9 (wd 1 1 1 1 1 1)) = true := by decide +kernel

theorem nsolA9 : solB (aMask 9) nLA9 (wd 1 1 1 1 1 1) = true :=
  solB_of_parts nsolA9_e nsolA9_0 nsolA9_1 nsolA9_2 nsolA9_3 nsolA9_p

end SixPoles
end GraphPuzzles
