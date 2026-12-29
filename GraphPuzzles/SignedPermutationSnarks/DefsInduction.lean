module

public import GraphPuzzles.SignedPermutationSnarks.Defs

@[expose] public section

/-!
# Signed permutation snarks: the induction for opposite rim signs

Definitions for Sections 7–11 of *Graph Puzzles V.8*. Throughout, a strip `T` of odd length `n`
stands for a signed display in cut form with `C_A` positive and `C_B` negative: the signs of
the closing edges are `ε_A = 1`, `ε_B = -1`, and a nowhere-zero `𝔽₅`-flow is `T.Closed 1 (-1)`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

namespace Strip

variable {ι : Type} [DecidableEq ι] (T : Strip ι)

/-- Another cut form of the signed display of `T`: the closing edge of `C_A` is moved by `a`
places and the closing edge of `C_B` by `b` places. -/
def shiftPN (a b : ℕ) : Strip ι :=
  ((fun U : Strip ι ↦ U.rotB (-1))^[b]) (((fun U : Strip ι ↦ U.rotA 1)^[a]) T)

/-- `U` is a cut form of the signed display of `T` in which the labels of `I` occupy the first
places of both rows. The ratio classes of a common interval `I`, and the properties
*primitive* and *constant* of `I`, are those of `U.restrict I` for such a `U`. -/
def FrontForm (I : Finset ι) (U : Strip ι) : Prop :=
  ∃ a b, U = T.shiftPN a b ∧ U.IsBlockAt I 0 0

/-- The conclusion of Proposition 2.6. -/
def PNAt : Prop := T.Closed 1 (-1) ∨ (T.len = 5 ∧ T.breaks = 5 ∧ T.NoCommonAdj)

/-- (H1): `n ≥ 5` is odd and `D ≥ 3`. -/
structure H1 : Prop where
  odd : Odd T.len
  five : 5 ≤ T.len
  breaks : 3 ≤ T.breaks

/-- (H2): Proposition 2.6 holds for every display of odd length less than `n`. -/
def H2 : Prop :=
  ∀ U : Strip ι, Odd U.len → 3 ≤ U.len → U.len < T.len → 3 ≤ U.breaks → U.PNAt

/-- `U'` is the strip of a standard replacement of a replaceable or erasable common interval
of the display of `T`. -/
def IsReplacement (U' : Strip ι) : Prop :=
  ∃ (I : Finset ι) (U : Strip ι), T.IsNontrivialCI I ∧ T.FrontForm I U ∧
    ((U.restrict I).IsPrimitive ∨ (U.restrict I).IsConstant) ∧
    ((Odd I.card ∧ ∃ r ∈ I, ∃ τ : ℤˣ, Odd ((U.restrict I).ratioClass τ).card ∧
        U' = U.contract I r τ) ∨
     (Even I.card ∧ Even ((U.restrict I).ratioClass 1).card ∧ U' = U.erase I))

/-- (H3): every standard replacement gives a display with exactly one break. -/
def H3 : Prop := ∀ U', T.IsReplacement U' → U'.breaks = 1

/-- A doubly odd interval: a nontrivial common interval both of whose ratio classes have odd
size. -/
def DoublyOdd (I : Finset ι) : Prop :=
  T.IsNontrivialCI I ∧ ∃ U, T.FrontForm I U ∧
    Odd ((U.restrict I).ratioClass 1).card ∧ Odd ((U.restrict I).ratioClass (-1)).card

/-- (H4): there is no doubly odd interval. -/
def H4 : Prop := ¬ ∃ I, T.DoublyOdd I

end Strip

end SignedPermutationSnarks
end GraphPuzzles
