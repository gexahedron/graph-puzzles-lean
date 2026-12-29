module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Signed permutation snarks: definitions for Section 7

Cut forms of one signed display (`Strip.SameDisplay`), the strip obtained by moving both closing
edges (`Strip.cutAt`), standard replacements read from an arbitrary cut form
(`Strip.IsReplaceable`, `Strip.IsErasable`, `Strip.StdRepl`), breaks as edges and the footprint,
and the arrays (7.1), (7.2).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks

namespace Strip

variable {ι : Type} [DecidableEq ι]

/-- `U` has the rows of `T` and the same ratios on the labels. (The ratios of elements that are
not labels are irrelevant.) -/
def Agree (T U : Strip ι) : Prop := U.α = T.α ∧ U.β = T.β ∧ ∀ i ∈ T.α, U.ρ i = T.ρ i

/-- `U` is a cut form of the signed display of `T` (`C_A` positive, `C_B` negative): it arises
from `T` by moving the closing edges, reversing the rims and switching at all vertices of `C_B`.
In Section 8 such a `U` is called a cut strip. -/
inductive SameDisplay (T : Strip ι) : Strip ι → Prop
  | refl : SameDisplay T T
  | rotA {U : Strip ι} : SameDisplay T U → SameDisplay T (U.rotA 1)
  | rotB {U : Strip ι} : SameDisplay T U → SameDisplay T (U.rotB (-1))
  | revA {U : Strip ι} : SameDisplay T U → SameDisplay T U.revA
  | revB {U : Strip ι} : SameDisplay T U → SameDisplay T U.revB
  | negRho {U : Strip ι} : SameDisplay T U → SameDisplay T U.negRho
  | agree {U U' : Strip ι} : SameDisplay T U → U.Agree U' → SameDisplay T U'

variable (T : Strip ι)

/-- The first `p` labels of the first row and the first `q` labels of the second row are moved
to the ends of their rows, and the ratios of the `q` labels moved in the second row change their
sign. For `q ≤ n` this is `T.shiftPN p q`. -/
def cutAt (p q : ℕ) : Strip ι where
  α := T.α.rotate p
  β := T.β.rotate q
  ρ := fun i ↦ if T.rkB i < q then -T.ρ i else T.ρ i
  nodup := List.nodup_rotate.mpr T.nodup
  perm := (List.rotate_perm T.α p).trans (T.perm.trans (List.rotate_perm T.β q).symm)

/-- The block `I` of the cut form `T` is replaceable (its size is not restricted here). -/
def IsReplaceable (I : Finset ι) : Prop :=
  Odd I.card ∧ ((T.restrict I).IsPrimitive ∨ (T.restrict I).IsConstant)

/-- The block `I` of the cut form `T` is erasable (its size is not restricted here). For even
`|I|` it suffices that one ratio class has even size. -/
def IsErasable (I : Finset ι) : Prop :=
  Even I.card ∧ Even ((T.restrict I).ratioClass 1).card ∧
    ((T.restrict I).IsPrimitive ∨ (T.restrict I).IsConstant)

/-- `T'` is the strip of the standard replacement of the block `I`, read from the cut form `T`,
in which `I` may occupy any places. -/
def StdRepl (I : Finset ι) (T' : Strip ι) : Prop :=
  (T.IsReplaceable I ∧ ∃ r ∈ I, ∃ τ : ℤˣ, Odd ((T.restrict I).ratioClass τ).card ∧
      T' = T.contract I r τ) ∨
    (T.IsErasable I ∧ T' = T.erase I)

/-- The exceptional display. By definition `T.PNAt` is `T.Closed 1 (-1) ∨ T.IsExceptional`. -/
def IsExceptional : Prop := T.len = 5 ∧ T.breaks = 5 ∧ T.NoCommonAdj

/-- The edge of `C_B` that joins the labels `i` and `i'` is a break. (For `n ≥ 3` two labels are
joined by at most one edge of `C_B`.) -/
def IsBreakEdge (i i' : ι) : Prop :=
  ∃ k, T.IsBreakAt k ∧
    ((T.β[k]? = some i ∧ T.β[(k + 1) % T.len]? = some i') ∨
     (T.β[k]? = some i' ∧ T.β[(k + 1) % T.len]? = some i))

/-- The edge of `C_B` from the label of `β`-rank `k` to the next label lies in the footprint of
`I`: one of its two labels belongs to `I`. -/
def InFootprint (I : Finset ι) (k : ℕ) : Prop :=
  ∃ i ∈ I, T.β[k]? = some i ∨ T.β[(k + 1) % T.len]? = some i

/-- The number of breaks outside the footprint of `I`. -/
noncomputable def breaksOutside (I : Finset ι) : ℕ :=
  open Classical in
  ((Finset.range T.len).filter fun k ↦ T.IsBreakAt k ∧ ¬ T.InFootprint I k).card

end Strip

/-! ## The arrays of Lemma 7.4

The equations (28) (`eq:pent-odd`) and (29) (`eq:pent-even`) of the paper are called (7.1) and
(7.2) here. -/

/-- The quadruples of (7.1), in the order of the rows. -/
def s7OddQ : Fin 3 → Fin 4 → ZMod 5 := ![![1, 1, 1, 1], ![4, 1, 1, 2], ![4, 1, 3, 4]]

/-- The entries `X₀, …, X₄` of (7.1). -/
def s7OddX : Fin 3 → Fin 5 → ZMod 5 := ![![1, 3, 2, 4, 1], ![1, 3, 4, 1, 4], ![1, 3, 1, 2, 4]]

/-- The entries `Y₀, …, Y₄` of (7.1). -/
def s7OddY : Fin 3 → Fin 5 → ZMod 5 := ![![1, 2, 4, 2, 4], ![2, 1, 4, 2, 4], ![4, 1, 3, 1, 2]]

/-- The quadruples `q⁺_j` of (7.2). -/
def s7QPlus : Fin 5 → Fin 4 → ZMod 5 :=
  ![![1, 2, 3, 4], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2]]

/-- The quadruples `q⁻_j` of (7.2). -/
def s7QMinus : Fin 5 → Fin 4 → ZMod 5 :=
  ![![1, 2, 4, 3], ![1, 2, 4, 3], ![1, 2, 2, 1], ![1, 2, 4, 3], ![1, 2, 4, 3]]

/-- The entries `X₀, …, X₄` of the rows `(j, +)` of (7.2). -/
def s7PlusX : Fin 5 → Fin 5 → ZMod 5 :=
  ![![1, 4, 3, 2, 1], ![1, 4, 3, 4, 1], ![1, 3, 4, 2, 1], ![1, 3, 2, 4, 1], ![1, 2, 4, 3, 1]]

/-- The entries `Y₀, …, Y₄` of the rows `(j, +)` of (7.2). -/
def s7PlusY : Fin 5 → Fin 5 → ZMod 5 :=
  ![![3, 4, 2, 3, 2], ![3, 4, 3, 1, 4], ![1, 4, 2, 3, 4], ![1, 2, 4, 2, 4], ![3, 4, 3, 1, 4]]

/-- The entries `X₀, …, X₄` of the rows `(j, -)` of (7.2). -/
def s7MinusX : Fin 5 → Fin 5 → ZMod 5 :=
  ![![1, 2, 3, 4, 1], ![1, 3, 4, 2, 1], ![1, 3, 2, 3, 1], ![1, 3, 4, 3, 1], ![1, 4, 3, 2, 1]]

/-- The entries `Y₀, …, Y₄` of the rows `(j, -)` of (7.2). -/
def s7MinusY : Fin 5 → Fin 5 → ZMod 5 :=
  ![![4, 2, 3, 2, 1], ![1, 2, 3, 4, 1], ![4, 2, 3, 4, 3], ![2, 1, 4, 2, 1], ![1, 2, 1, 2, 1]]

/-- The conditions on a row of (7.1) checked in the proof of Lemma 7.4 (a). -/
def S7OddRow (Q : Fin 4 → ZMod 5) (X Y : Fin 5 → ZMod 5) : Prop :=
  (∀ i, X i ≠ 0 ∧ Y i ≠ 0) ∧ Q 0 = X 4 ∧ Q 1 = X 0 ∧ Q 2 = -Y 4 ∧ Q 3 = Y 0 ∧
    Y 1 - Y 0 = -(X 2 - X 1) ∧ Y 2 - Y 1 = X 4 - X 3 ∧ Y 3 - Y 2 = -(X 1 - X 0) ∧
    Y 4 - Y 3 = X 3 - X 2 ∧ Y 1 ≠ Y 0 ∧ Y 2 ≠ Y 1 ∧ Y 3 ≠ Y 2 ∧ Y 4 ≠ Y 3

/-- The increments `δ₀ = X₀ - 2`, `δ_i = X_i - X_{i-1}` in the proof of Lemma 7.4 (b). -/
def s7Delta (X : Fin 5 → ZMod 5) (i : Fin 5) : ZMod 5 := if i = 0 then X 0 - 2 else X i - X (i - 1)

/-- The conditions on a row of (7.2) checked in the proof of Lemma 7.4 (b). -/
def S7EvenRow (j : Fin 5) (Q : Fin 4 → ZMod 5) (X Y : Fin 5 → ZMod 5) : Prop :=
  (∀ i, X i ≠ 0 ∧ Y i ≠ 0) ∧ Q 0 = 1 ∧ Q 1 = 2 ∧ X 4 = Q 0 ∧ Y 4 = -Q 2 ∧
    Y 0 - Q 3 = s7Delta X (j + 2) ∧ Y 1 - Y 0 = -s7Delta X (j + 4) ∧
    Y 2 - Y 1 = s7Delta X (j + 1) ∧ Y 3 - Y 2 = -s7Delta X (j + 3) ∧
    Y 4 - Y 3 = s7Delta X j ∧ ∀ i, s7Delta X i ≠ 0

end SignedPermutationSnarks
end GraphPuzzles
