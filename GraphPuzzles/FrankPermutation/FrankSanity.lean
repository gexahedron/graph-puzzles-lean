module

public import GraphPuzzles.FrankPermutation.FrankStatementsRoot
public import GraphPuzzles.FrankPermutation.FrankStatementsBridge
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Checks of the statements of the part on Frank pairs on small arrangements

Finite instances of the definitions of `FrankStatements*.lean`, verified by the kernel. Nothing
in the formalization depends on this file.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FrankSanity

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

/-- An arrangement with nine labels whose two orders form an even pair. -/
def evenNine : Equiv.Perm (Fin 9) :=
  ⟨![0, 5, 1, 6, 2, 7, 3, 8, 4], ![0, 2, 4, 6, 8, 1, 3, 5, 7], by decide, by decide⟩

/-- The first arrangement of the table (48): the order of the second rim is
`0, 2, 4, 1, 3, 6, 8, 5, 7`. -/
def tableNine : Equiv.Perm (Fin 9) :=
  ⟨![0, 3, 1, 4, 2, 7, 5, 8, 6], ![0, 2, 4, 1, 3, 6, 8, 5, 7], by decide, by decide⟩

/-! ### Section 2 -/

example : ∀ F ∈ ({0, 1, -1} : Finset ℤ), ∀ U ∈ ({0, 1, -1} : Finset ℤ), (F ≠ 0 ∨ U ≠ 0) →
    (F + 2 * U ≠ 0 ∧ 2 * F - U ≠ 0) ∧ (F ≠ 0 → F = U → |F + 2 * U| = 3 ∧ |2 * F - U| = 1) ∧
    (F ≠ 0 → F = -U → |F + 2 * U| = 1 ∧ |2 * F - U| = 3) ∧
    (U ≠ 0 → (0 < F + 2 * U ↔ 0 < U)) ∧ (F ≠ 0 → (0 < 2 * F - U ↔ 0 < F)) := by decide

/-! ### Section 3: `RootSetsStatement` for `evenNine` and all roots -/

example : ∀ r, KSet evenNine r = (JSet evenNine r)ᶜ := by decide +kernel

example : ∀ r v, (permGraph evenNine).degreeIn (JSet evenNine r) v = 1 := by decide +kernel

example : ∀ r v,
    (permGraph evenNine).degreeIn (QSet evenNine r) v = (if lab evenNine v = r then 2 else 1) ∧
    (permGraph evenNine).degreeIn (PSet evenNine r) v = (if lab evenNine v = r then 0 else 1) ∧
    (permGraph evenNine).degreeIn (SSet r) v = (if lab evenNine v = r then 0 else 1) := by
  decide +kernel

/-! ### Section 4: the standing assumption, displacements and the table (6) -/

example : Standing evenNine ∧ EvenPair evenNine := by
  unfold Standing EvenPair NoCommonAdjacency
  decide +kernel

example : ∀ u, 2 ≤ eD evenNine u ∧ eD evenNine u + 3 ≤ 9 ∧ 2 ≤ hD evenNine u ∧
    hD evenNine u + 3 ≤ 9 := by decide +kernel

example : ∀ u, eD tableNine u < 9 ∧ sh u (eD tableNine u) = up tableNine u ∧
    sh (tableNine (sh u 1)) (hD tableNine u) = tableNine u := by decide +kernel

example : ∀ u, sh (tableNine u) 1 = tableNine (up tableNine u) ∧
    up (Fin.revPerm * tableNine⁻¹) (tableNine u) = tableNine (sh u 8) ∧
    eD (Fin.revPerm * tableNine⁻¹) (tableNine u) = hD tableNine (sh u 8) ∧
    hD (Fin.revPerm * tableNine⁻¹) (tableNine u) = eD tableNine u := by decide +kernel

example : ∀ u, sh (Fin.rev (tableNine u)) 1 = Fin.rev (tableNine (dn tableNine u)) ∧
    up (tableNine⁻¹ * Fin.revPerm) (Fin.rev (tableNine u)) = Fin.rev (tableNine (sh u 1)) ∧
    eD (tableNine⁻¹ * Fin.revPerm) (Fin.rev (tableNine u)) = hD tableNine u ∧
    hD (tableNine⁻¹ * Fin.revPerm) (Fin.rev (tableNine u)) = eD tableNine (dn tableNine u) := by
  decide +kernel

example : ∀ u, sh (Fin.rev u) 1 = Fin.rev (sh u 8) ∧
    up (Fin.revPerm * tableNine * Fin.revPerm) (Fin.rev u) = Fin.rev (dn tableNine u) ∧
    eD (Fin.revPerm * tableNine * Fin.revPerm) (Fin.rev u) = eD tableNine (dn tableNine u) ∧
    hD (Fin.revPerm * tableNine * Fin.revPerm) (Fin.rev u) = hD tableNine (sh u 8) := by
  decide +kernel

/-! ### Section 13: the first row of the table (48) -/

/-- The reduced graph of `tableNine` with the block `D` of the last four positions. -/
def tableFive : Equiv.Perm (Fin 5) :=
  ⟨![0, 3, 1, 4, 2], ![0, 2, 4, 1, 3], by decide, by decide⟩

example : Reduces (k := 5) (m := 4) tableNine tableFive ∧ ¬ EndsApart tableFive := by
  unfold Reduces EndsApart
  decide

/-- The matching of the list `(4, 3, 6)`. -/
def matchM : Finset (PEdge 9) :=
  {.inl (false, 3), .inl (true, 4), .inr 0, .inr 1, .inr 2, .inr 5, .inr 7, .inr 8}

/-- The index of the path of an edge. -/
def pathIdx (e : PEdge 9) : Fin 3 :=
  if e ∈ ({.inl (false, 4), .inl (false, 5), .inr 4} : Finset (PEdge 9)) then 0
  else if e ∈ ({.inl (false, 6), .inl (false, 7), .inl (false, 8), .inl (false, 0),
    .inl (false, 1), .inl (false, 2), .inr 3, .inl (true, 2), .inl (true, 3)} :
      Finset (PEdge 9)) then 1 else 2

/-- The parity of the number of an edge on its path. -/
def pathOdd (e : PEdge 9) : Bool :=
  decide (e ∈ ({.inl (false, 5), .inr 4, .inl (false, 6), .inl (false, 8), .inl (false, 1), .inr 3,
    .inl (true, 2), .inr 6, .inl (true, 6), .inl (true, 8), .inl (true, 1)} : Finset (PEdge 9)))

/-- The bipartition. -/
def colC (v : Bool × Fin 9) : Bool :=
  decide (v ∈ ({(false, 1), (false, 3), (false, 4), (false, 6), (false, 8), (true, 1), (true, 3),
    (true, 6), (true, 8)} : Finset (Bool × Fin 9)))

theorem theta : IsTheta (permGraph tableNine) matchM (false, 6) (true, 2) pathIdx pathOdd colC where
  matching := by unfold IsMatching; decide +kernel
  card := by decide +kernel
  bip := by unfold IsBipartition; decide +kernel
  ne := by decide
  inner := by decide +kernel
  ends := by decide +kernel

/-- The matching `L₁` of the proof of Lemma 13.8. -/
def matchL : Finset (PEdge 9) :=
  pathClass matchM pathIdx pathOdd 0 true ∪ pathClass matchM pathIdx pathOdd 1 false ∪
    pathClass matchM pathIdx pathOdd 2 false

/-- A cyclic direction of the circuits of `G - L`. -/
def signF (e : PEdge 9) : ℤ :=
  if e ∈ matchL then 0 else if e ∈ ({.inl (false, 3), .inl (false, 4), .inl (false, 8), .inr 0,
    .inr 1, .inr 5, .inr 6} : Finset (PEdge 9)) then -1 else 1

/-- The assignment `U`. -/
def signU (e : PEdge 9) : ℤ :=
  if e ∈ matchM then 0
  else if e ∈ matchL then (if colC ((permGraph tableNine).endAt e 0) then 1 else -1)
  else if colC ((permGraph tableNine).endAt e 0) then -1 else 1

theorem signedPair : IsSignedPair (permGraph tableNine) matchM matchL colC signF signU := by
  refine ⟨theta.matching, theta.card, theta.bip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | decide +kernel | (unfold IsPerfectMatching; decide +kernel)

/-- Lemma 13.1(i) and (iii) for this pair. -/
example : (∀ v, 2 ≤ outWeight (permGraph tableNine) (fOf signF signU) {v} ∧
      2 ≤ outWeight (permGraph tableNine) (fOf signF signU) {v}ᶜ ∧
      2 ≤ outWeight (permGraph tableNine) (gOf signF signU) {v} ∧
      2 ≤ outWeight (permGraph tableNine) (gOf signF signU) {v}ᶜ) ∧
    ∀ v, outDegree (permGraph tableNine) (orientationOf (gOf signF signU)) v =
      if colC v then 1 else 2 := by
  decide +kernel

/-- Lemma 13.1(ii) for this pair: the white hole is `(true, 2)`, the black hole `(false, 6)`. -/
example : missed (permGraph tableNine) matchM = {(false, 6), (true, 2)} ∧
    (∀ v, divergence (permGraph tableNine) (fOf signF signU) v =
      if v = (false, 6) then -2 else if v = (true, 2) then 2 else 0) ∧
    ∀ v, divergence (permGraph tableNine) (gOf signF signU) v =
      if v = (false, 6) then 1 else if v = (true, 2) then -1 else 0 := by
  decide +kernel

/-- The cut of the block `D` has weight at least two in both directions. -/
example : 2 ≤ outWeight (permGraph tableNine) (fOf signF signU)
      (Finset.univ.filter fun v ↦ 5 ≤ v.2.val) ∧
    2 ≤ outWeight (permGraph tableNine) (fOf signF signU)
      (Finset.univ.filter fun v ↦ v.2.val < 5) := by
  decide +kernel

end FrankSanity
end FrankPermutation
end GraphPuzzles
