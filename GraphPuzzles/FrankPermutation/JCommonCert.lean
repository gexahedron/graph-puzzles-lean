module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The table of the Petersen graph with a common end label

The sixteen arrangements with nine labels in the last part of the proof of Lemma 13.9 of
*Graph Puzzles IV.9*: the four rows of the table (48) and their images under the reversals and
rotations of the rims. For each of them the three paths of `G - M` are given by codes: the code of
an edge is `0` if it lies in `M`, and `1 + 2j` or `2 + 2j` if it is an edge with an even or an odd
number on the path `j`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JCommon

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

/-- The code of an edge, from the codes on the first rim, the second rim and the spokes. -/
def code (f t s : Fin 9 → Fin 7) : PEdge 9 → Fin 7
  | .inl (false, i) => f i
  | .inl (true, i) => t i
  | .inr i => s i

/-- The edges with the code `0`. -/
def codeM (k : PEdge 9 → Fin 7) : Finset (PEdge 9) := Finset.univ.filter fun e ↦ k e = 0

/-- The number of the path of an edge. -/
def codeIdx (k : PEdge 9 → Fin 7) (e : PEdge 9) : Fin 3 := ![0, 0, 0, 1, 1, 2, 2] (k e)

/-- Whether an edge has an odd number on its path. -/
def codeOdd (k : PEdge 9 → Fin 7) (e : PEdge 9) : Bool :=
  ![false, false, true, false, true, false, true] (k e)

/-- The colour of a vertex, from the colours on the two rims. -/
def colour (a b : Fin 9 → Bool) (v : Bool × Fin 9) : Bool := if v.1 then b v.2 else a v.2

/-- Codes that satisfy the conditions of `IsTheta` give the matching of Lemma 13.8. -/
theorem hasTheta_of_codes (π : Equiv.Perm (Fin 9)) (f t s : Fin 9 → Fin 7) (a b : Fin 9 → Bool)
    (z y : Fin 9)
    (h : (∀ v, (permGraph π).degreeIn (codeM (code f t s)) v ≤ 1) ∧
      2 * (codeM (code f t s)).card + 2 = Fintype.card (Bool × Fin 9) ∧
      (∀ e, e ∉ codeM (code f t s) → colour a b ((permGraph π).endAt e 0) ≠
        colour a b ((permGraph π).endAt e 1)) ∧
      (∀ v, v ≠ (false, z) → v ≠ (true, y) → ∃ i, ∀ j b, (permGraph π).degreeIn
        (pathClass (codeM (code f t s)) (codeIdx (code f t s)) (codeOdd (code f t s)) j b) v =
          if j = i then 1 else 0) ∧
      ∀ v, v = (false, z) ∨ v = (true, y) → ∀ j b, (permGraph π).degreeIn
        (pathClass (codeM (code f t s)) (codeIdx (code f t s)) (codeOdd (code f t s)) j b) v =
          if b then 1 else 0) : HasTheta (permGraph π) :=
  ⟨codeM (code f t s), (false, z), (true, y), codeIdx (code f t s), codeOdd (code f t s),
    colour a b, h.1, h.2.1, h.2.2.1, by simp, h.2.2.2.1, h.2.2.2.2⟩

/-- The order of the second rim is `0, 3, 1, 4, 2, 6, 8, 5, 7`; the list is `(1, 0, 7)`. -/
theorem row0 : HasTheta (permGraph (⟨![0, 2, 4, 1, 3, 7, 5, 8, 6],
    ![0, 3, 1, 4, 2, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![0, 1, 2, 1, 2, 1, 2, 4, 3]
    ![3, 4, 6, 5, 6, 5, 6, 5, 0] ![4, 2, 0, 0, 0, 0, 0, 6, 0]
    ![false, false, true, false, true, false, true, false, true]
    ![true, false, true, false, true, false, true, false, true] 7 2 (by decide +kernel)

/-- The order of the second rim is `0, 3, 1, 4, 2, 7, 5, 8, 6`; the list is `(4, 5, 7)`. -/
theorem row1 : HasTheta (permGraph (⟨![0, 2, 4, 1, 3, 6, 8, 5, 7],
    ![0, 3, 1, 4, 2, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![4, 3, 4, 3, 0, 1, 2, 4, 3]
    ![2, 1, 2, 6, 5, 0, 1, 2, 1] ![0, 0, 0, 0, 4, 2, 0, 6, 0]
    ![false, true, false, true, false, false, true, false, true]
    ![false, true, false, true, false, true, true, false, true] 7 3 (by decide +kernel)

/-- The order of the second rim is `0, 2, 4, 1, 3, 6, 8, 5, 7`; the list is `(4, 3, 6)`. -/
theorem row2 : HasTheta (permGraph (⟨![0, 3, 1, 4, 2, 7, 5, 8, 6],
    ![0, 2, 4, 1, 3, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![3, 4, 3, 0, 1, 2, 4, 3, 4]
    ![5, 6, 4, 3, 0, 5, 6, 5, 6] ![0, 0, 0, 4, 2, 0, 6, 0, 0]
    ![true, false, true, false, false, true, false, true, false]
    ![true, false, true, false, true, true, false, true, false] 6 2 (by decide +kernel)

/-- The order of the second rim is `0, 2, 4, 1, 3, 7, 5, 8, 6`; the list is `(5, 4, 2)`. -/
theorem row3 : HasTheta (permGraph (⟨![0, 3, 1, 4, 2, 6, 8, 5, 7],
    ![0, 2, 4, 1, 3, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 4, 3, 0, 1, 2, 1, 2]
    ![5, 0, 3, 4, 3, 4, 6, 5, 6] ![0, 0, 6, 0, 4, 2, 0, 0, 0]
    ![false, true, false, true, false, false, true, false, true]
    ![false, true, true, false, true, false, true, false, true] 2 6 (by decide +kernel)

/-- The order of the second rim is `2, 0, 3, 1, 4, 6, 8, 5, 7`; the list is `(0, 8, 6)`. -/
theorem row4 : HasTheta (permGraph (⟨![1, 3, 0, 2, 4, 7, 5, 8, 6],
    ![2, 0, 3, 1, 4, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 1, 2, 1, 2, 4, 3, 0]
    ![4, 6, 5, 6, 5, 0, 3, 4, 3] ![2, 0, 0, 0, 0, 0, 6, 0, 4]
    ![false, true, false, true, false, true, false, true, false]
    ![false, true, false, true, false, true, true, false, true] 6 1 (by decide +kernel)

/-- The order of the second rim is `2, 0, 3, 1, 4, 7, 5, 8, 6`; the list is `(0, 8, 6)`. -/
theorem row5 : HasTheta (permGraph (⟨![1, 3, 0, 2, 4, 6, 8, 5, 7],
    ![2, 0, 3, 1, 4, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 1, 2, 1, 2, 4, 3, 0]
    ![6, 4, 3, 4, 3, 4, 3, 0, 5] ![2, 0, 0, 0, 0, 0, 6, 0, 4]
    ![false, true, false, true, false, true, false, true, false]
    ![false, true, false, true, false, true, false, true, true] 6 1 (by decide +kernel)

/-- The order of the second rim is `1, 3, 0, 2, 4, 6, 8, 5, 7`; the list is `(0, 1, 7)`. -/
theorem row6 : HasTheta (permGraph (⟨![2, 0, 3, 1, 4, 7, 5, 8, 6],
    ![1, 3, 0, 2, 4, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![0, 1, 2, 1, 2, 1, 2, 4, 3]
    ![1, 2, 6, 5, 6, 5, 6, 5, 0] ![4, 2, 0, 0, 0, 0, 0, 6, 0]
    ![false, false, true, false, true, false, true, false, true]
    ![true, false, true, false, true, false, true, false, true] 7 2 (by decide +kernel)

/-- The order of the second rim is `1, 3, 0, 2, 4, 7, 5, 8, 6`; the list is `(5, 4, 2)`. -/
theorem row7 : HasTheta (permGraph (⟨![2, 0, 3, 1, 4, 6, 8, 5, 7],
    ![1, 3, 0, 2, 4, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 4, 3, 0, 1, 2, 1, 2]
    ![5, 6, 5, 0, 3, 4, 6, 5, 6] ![0, 0, 6, 0, 4, 2, 0, 0, 0]
    ![false, true, false, true, false, false, true, false, true]
    ![false, true, false, true, true, false, true, false, true] 2 6 (by decide +kernel)

/-- The order of the second rim is `4, 2, 0, 3, 1, 6, 8, 5, 7`; the list is `(5, 4, 2)`. -/
theorem row8 : HasTheta (permGraph (⟨![2, 4, 1, 3, 0, 7, 5, 8, 6],
    ![4, 2, 0, 3, 1, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 4, 3, 0, 1, 2, 1, 2]
    ![0, 5, 6, 5, 6, 5, 6, 4, 3] ![0, 0, 6, 0, 4, 2, 0, 0, 0]
    ![false, true, false, true, false, false, true, false, true]
    ![true, true, false, true, false, true, false, true, false] 2 7 (by decide +kernel)

/-- The order of the second rim is `4, 2, 0, 3, 1, 7, 5, 8, 6`; the list is `(0, 1, 7)`. -/
theorem row9 : HasTheta (permGraph (⟨![2, 4, 1, 3, 0, 6, 8, 5, 7],
    ![4, 2, 0, 3, 1, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![0, 1, 2, 1, 2, 1, 2, 4, 3]
    ![5, 6, 2, 1, 0, 5, 6, 5, 6] ![4, 2, 0, 0, 0, 0, 0, 6, 0]
    ![false, false, true, false, true, false, true, false, true]
    ![true, false, true, false, true, true, false, true, false] 7 2 (by decide +kernel)

/-- The order of the second rim is `4, 1, 3, 0, 2, 6, 8, 5, 7`; the list is `(0, 8, 6)`. -/
theorem row10 : HasTheta (permGraph (⟨![3, 1, 4, 2, 0, 7, 5, 8, 6],
    ![4, 1, 3, 0, 2, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 1, 2, 1, 2, 4, 3, 0]
    ![4, 3, 4, 6, 5, 0, 3, 4, 3] ![2, 0, 0, 0, 0, 0, 6, 0, 4]
    ![false, true, false, true, false, true, false, true, false]
    ![false, true, false, true, false, true, true, false, true] 6 3 (by decide +kernel)

/-- The order of the second rim is `4, 1, 3, 0, 2, 7, 5, 8, 6`; the list is `(0, 8, 6)`. -/
theorem row11 : HasTheta (permGraph (⟨![3, 1, 4, 2, 0, 6, 8, 5, 7],
    ![4, 1, 3, 0, 2, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 1, 2, 1, 2, 4, 3, 0]
    ![6, 5, 6, 4, 3, 4, 3, 0, 5] ![2, 0, 0, 0, 0, 0, 6, 0, 4]
    ![false, true, false, true, false, true, false, true, false]
    ![false, true, false, true, false, true, false, true, true] 6 3 (by decide +kernel)

/-- The order of the second rim is `3, 1, 4, 2, 0, 6, 8, 5, 7`; the list is `(5, 4, 2)`. -/
theorem row12 : HasTheta (permGraph (⟨![4, 1, 3, 0, 2, 7, 5, 8, 6],
    ![3, 1, 4, 2, 0, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![1, 2, 4, 3, 0, 1, 2, 1, 2]
    ![4, 3, 0, 5, 6, 5, 6, 4, 3] ![0, 0, 6, 0, 4, 2, 0, 0, 0]
    ![false, true, false, true, false, false, true, false, true]
    ![true, false, true, true, false, true, false, true, false] 2 7 (by decide +kernel)

/-- The order of the second rim is `3, 1, 4, 2, 0, 7, 5, 8, 6`; the list is `(4, 3, 6)`. -/
theorem row13 : HasTheta (permGraph (⟨![4, 1, 3, 0, 2, 6, 8, 5, 7],
    ![3, 1, 4, 2, 0, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![3, 4, 3, 0, 1, 2, 4, 3, 4]
    ![3, 4, 6, 5, 6, 5, 6, 5, 0] ![0, 0, 0, 4, 2, 0, 6, 0, 0]
    ![true, false, true, false, false, true, false, true, false]
    ![true, false, true, false, true, false, true, false, true] 6 2 (by decide +kernel)

/-- The order of the second rim is `2, 4, 1, 3, 0, 6, 8, 5, 7`; the list is `(4, 5, 7)`. -/
theorem row14 : HasTheta (permGraph (⟨![4, 2, 0, 3, 1, 7, 5, 8, 6],
    ![2, 4, 1, 3, 0, 6, 8, 5, 7], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![4, 3, 4, 3, 0, 1, 2, 4, 3]
    ![6, 2, 1, 2, 1, 2, 1, 0, 5] ![0, 0, 0, 0, 4, 2, 0, 6, 0]
    ![false, true, false, true, false, false, true, false, true]
    ![false, true, false, true, false, true, false, true, true] 7 1 (by decide +kernel)

/-- The order of the second rim is `2, 4, 1, 3, 0, 7, 5, 8, 6`; the list is `(1, 0, 7)`. -/
theorem row15 : HasTheta (permGraph (⟨![4, 2, 0, 3, 1, 6, 8, 5, 7],
    ![2, 4, 1, 3, 0, 7, 5, 8, 6], by decide, by decide⟩ : Equiv.Perm (Fin 9))) :=
  hasTheta_of_codes _ ![0, 1, 2, 1, 2, 1, 2, 4, 3]
    ![5, 6, 4, 3, 0, 5, 6, 5, 6] ![4, 2, 0, 0, 0, 0, 0, 6, 0]
    ![false, false, true, false, true, false, true, false, true]
    ![true, false, true, false, true, true, false, true, false] 7 2 (by decide +kernel)

end JCommon
end FrankPermutation
end GraphPuzzles
