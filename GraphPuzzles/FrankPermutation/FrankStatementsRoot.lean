module

public import GraphPuzzles.FrankPermutation.FrankStatements

@[expose] public section

/-!
# Frank number of cycle permutation graphs: roots, displacements, a maximum displacement

The definitions and statements of Sections 3 to 5 of *Graph Puzzles IV.9* for the model
`permGraph π`.

The labels are the positions `Fin n` of the first rim. The label `u` has the vertices
`A_u = (false, u)` and `B_u = (true, π u)`. Both rims are directed by `finRotate n`: `Au = sh u 1`,
`A⁻¹u = sh u (n - 1)`, `Bu = up π u`, `B⁻¹u = dn π u`. The `A`-distance from `u` to `v` is
`off u v`, the `B`-distance is `off (π u) (π v)`. Other directions and the exchange of the rims
are obtained by replacing `π`: `Fin.revPerm * π` reverses `B`, `π * Fin.revPerm` reverses `A`,
`π⁻¹` exchanges the rims.
-/

namespace GraphPuzzles
namespace FrankPermutation

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation

variable {n : ℕ}

/-! ### Section 3: the edge sets of a root -/

/-- The rank of a vertex: its distance on its rim from the vertex with the label `r`. -/
def rank (π : Equiv.Perm (Fin n)) (r : Fin n) (v : Bool × Fin n) : ℕ :=
  off (if v.1 then π r else r) v.2

/-- The set `P`: the rim edges from an odd rank to the next rank. -/
def PSet (π : Equiv.Perm (Fin n)) (r : Fin n) : Finset (PEdge n) :=
  Finset.univ.filter fun e ↦ ∃ v, e = .inl v ∧ rank π r v % 2 = 1

/-- The set `Q`: the rim edges from an even rank to the next rank. -/
def QSet (π : Equiv.Perm (Fin n)) (r : Fin n) : Finset (PEdge n) :=
  Finset.univ.filter fun e ↦ ∃ v, e = .inl v ∧ rank π r v % 2 = 0

/-- The set `S`: all spokes except the root spoke. -/
def SSet (r : Fin n) : Finset (PEdge n) := Finset.univ.filter fun e ↦ ∃ i, e = .inr i ∧ i ≠ r

/-- The perfect matching `J = P ∪ {A_r B_r}`. -/
def JSet (π : Equiv.Perm (Fin n)) (r : Fin n) : Finset (PEdge n) := insert (.inr r) (PSet π r)

/-- The 2-factor `K = Q ∪ S`. -/
def KSet (π : Equiv.Perm (Fin n)) (r : Fin n) : Finset (PEdge n) := QSet π r ∪ SSet r

/-- The elementary facts on `P, Q, S, J, K` stated at the beginning of Section 3. -/
def RootSetsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n), n % 2 = 1 → 3 ≤ n →
    KSet π r = (JSet π r)ᶜ ∧ (permGraph π).IsPerfectMatching (JSet π r) ∧
    (∀ v, (permGraph π).degreeIn (KSet π r) v = 2) ∧
    (∀ v, (permGraph π).degreeIn (QSet π r) v = if lab π v = r then 2 else 1) ∧
    (∀ v, (permGraph π).degreeIn (PSet π r) v = if lab π v = r then 0 else 1) ∧
    ∀ v, (permGraph π).degreeIn (SSet r) v = if lab π v = r then 0 else 1

/-- Lemma 3.1 (`fr:odd`). If the ends of the root spoke lie on one circuit of `K`, then all
circuits of `K` are even and the graph is colourable; otherwise the odd circuits of `K` are the
two circuits that contain these ends. -/
def OddStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n), n % 2 = 1 → 3 ≤ n →
    (FConn (permGraph π) (KSet π r) (false, r) (true, π r) →
      oddComponents (permGraph π) (KSet π r) = ∅ ∧ IsColourable (permGraph π)) ∧
    (¬ FConn (permGraph π) (KSet π r) (false, r) (true, π r) →
      oddComponents (permGraph π) (KSet π r) =
        {comp (permGraph π) (KSet π r) (false, r), comp (permGraph π) (KSet π r) (true, π r)})

/-- The matching `T` of `K` covers all vertices except the marks `a` and `b`, and `U` directs
`J ∪ T`: the path from `a` to `b` is directed from `a` to `b` and the circuits are directed
cyclically. Since every vertex except `a, b` has degree two in `J ∪ T`, this says that the
divergence of `U` is `1` at `a`, `-1` at `b` and `0` elsewhere. -/
structure IsMarked (π : Equiv.Perm (Fin n)) (r : Fin n) (T : Finset (PEdge n))
    (a b : Bool × Fin n) (U : PEdge n → ℤ) : Prop where
  ne : a ≠ b
  sub : T ⊆ KSet π r
  cover : ∀ v, (permGraph π).degreeIn T v = if v = a ∨ v = b then 0 else 1
  signs : IsSigns (JSet π r ∪ T) U
  div : ∀ v, divergence (permGraph π) U v = if v = a then 1 else if v = b then -1 else 0

/-- The contact condition (2) (`fr:contacts`) with the edges `ya` and `bz` in the set `X`: the
edge of `T` at `y` leaves `y`, and the edge of `T` at `z` enters `z`. -/
def Contacts (π : Equiv.Perm (Fin n)) (X T : Finset (PEdge n)) (a b : Bool × Fin n)
    (U : PEdge n → ℤ) : Prop :=
  (∃ y, (∃ e ∈ X, Bridge.Joins (permGraph π) e y a) ∧
    ∃ t ∈ T, Leaves (permGraph π) U t y) ∧
  ∃ z, (∃ e ∈ X, Bridge.Joins (permGraph π) e b z) ∧ ∃ t ∈ T, Enters (permGraph π) U t z

/-- Lemma 3.2 (`fr:marks`) in the case `ya, bz ∈ Q`: everything after "Moving the marks". -/
def TwoMarksQStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n), n % 2 = 1 → 5 ≤ n →
    ¬ FConn (permGraph π) (KSet π r) (false, r) (true, π r) →
    ∀ T a b U, IsMarked π r T a b U → Contacts π (QSet π r) T a b U → HasPair (permGraph π)

/-- Lemma 3.2 (`fr:marks`), two marks. -/
def TwoMarksStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n), n % 2 = 1 → 5 ≤ n →
    ¬ FConn (permGraph π) (KSet π r) (false, r) (true, π r) →
    ∀ T a b U, IsMarked π r T a b U → Contacts π (KSet π r) T a b U → HasPair (permGraph π)

/-- The four rim neighbours of the ends of the root spoke. -/
def rootNbrs (π : Equiv.Perm (Fin n)) (r : Fin n) : Finset (Bool × Fin n) :=
  {(false, sh r 1), (false, sh r (n - 1)), (true, sh (π r) 1), (true, sh (π r) (n - 1))}

/-- `U` is a cyclic direction of the circuits of `P ∪ S` such that the edge of `P` at each of the
four rim neighbours of the root spoke leaves that neighbour. -/
def IsRootDirection (π : Equiv.Perm (Fin n)) (r : Fin n) (U : PEdge n → ℤ) : Prop :=
  IsSigns (PSet π r ∪ SSet r) U ∧ (∀ v, divergence (permGraph π) U v = 0) ∧
    ∀ v ∈ rootNbrs π r, ∃ e ∈ PSet π r, Leaves (permGraph π) U e v

/-- The root `r` is blocked: the four rim neighbours lie on one circuit of `P ∪ S`, and for one of
the two cyclic directions of this circuit the edges of `P` at the four vertices all leave them. -/
def Blocked (π : Equiv.Perm (Fin n)) (r : Fin n) : Prop :=
  (∀ v ∈ rootNbrs π r, ∀ w ∈ rootNbrs π r, FConn (permGraph π) (PSet π r ∪ SSet r) v w) ∧
    ∃ U, IsRootDirection π r U

/-- Lemma 3.3 (`fr:block`). -/
def BlockStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n), n % 2 = 1 → 5 ≤ n → ¬ Blocked π r →
    HasPair (permGraph π)

/-- Lemma 3.4 (`fr:parity`) in the form used in Sections 4 and 5. The function `χ` is the parity
of the distance from `a` on the path (`true` for odd). Only the following is used of the path:
adjacent vertices of `J ∪ T` have different parities, and `a` is even and `b` is odd. -/
def ParityStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n), n % 2 = 1 → 5 ≤ n →
    ∀ (T : Finset (PEdge n)) (a b : Bool × Fin n) (χ : Bool × Fin n → Bool),
      T ⊆ KSet π r → (∀ v, (permGraph π).degreeIn T v = if v = a ∨ v = b then 0 else 1) →
      (∀ e ∈ JSet π r ∪ T, χ ((permGraph π).endAt e 0) ≠ χ ((permGraph π).endAt e 1)) →
      χ a = false → χ b = true →
      (∃ y, χ y = true ∧ ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e y a) →
      (∃ z, χ z = false ∧ ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e b z) →
      HasPair (permGraph π)

/-- Lemma 3.4 (`fr:parity`) as in the paper: `J ∪ T` is a Hamilton path from `a` to `b`, given by
the distances `pos v` from `a`. -/
def HamiltonParityStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n), n % 2 = 1 → 5 ≤ n →
    ∀ (T : Finset (PEdge n)) (a b : Bool × Fin n) (pos : Bool × Fin n → ℕ),
      T ⊆ KSet π r → (∀ v, (permGraph π).degreeIn T v = if v = a ∨ v = b then 0 else 1) →
      Function.Injective pos → pos a = 0 → pos b + 1 = 2 * n → (∀ v, pos v < 2 * n) →
      (∀ e ∈ JSet π r ∪ T, pos ((permGraph π).endAt e 0) + 1 = pos ((permGraph π).endAt e 1) ∨
        pos ((permGraph π).endAt e 1) + 1 = pos ((permGraph π).endAt e 0)) →
      (∃ y, pos y % 2 = 1 ∧ ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e y a) →
      (∃ z, pos z % 2 = 0 ∧ ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e b z) →
      HasPair (permGraph π)

/-! ### Section 4: displacements -/

/-- The assumption of Sections 4 and 5: `n ≥ 7` is odd and no two labels are adjacent on both
rims. -/
def Standing (π : Equiv.Perm (Fin n)) : Prop := n % 2 = 1 ∧ 7 ≤ n ∧ NoCommonAdjacency π

/-- The displacement `e(u)`: `Bu = A ^ e(u) u`. -/
def eD (π : Equiv.Perm (Fin n)) (u : Fin n) : ℕ := off u (up π u)

/-- The displacement `h(u)`: `Au = B ^ (-h(u)) u`. -/
def hD (π : Equiv.Perm (Fin n)) (u : Fin n) : ℕ := off (π (sh u 1)) (π u)

/-- An even pair of orders. -/
def EvenPair (π : Equiv.Perm (Fin n)) : Prop := ∀ u, eD π u % 2 = 0 ∧ hD π u % 2 = 0

/-- Lemma 4.1 (`fr:one`), one added spoke, for the directions of the rims in which the
`A`-distance from `r` to `Br` is even. -/
def OneStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → ∀ r : Fin n,
    off r (up π r) % 2 = 0 → off (π (up π r)) (π (sh (up π r) 1)) % 2 = 0 →
    HasPair (permGraph π)

/-- Reversing or exchanging the rims does not change the graph, nor the standing assumption. -/
def TurnGraphStatement : Prop :=
  ∀ (n : ℕ) (π π' : Equiv.Perm (Fin n)),
    (π' = Fin.revPerm * π ∨ π' = π * Fin.revPerm ∨ π' = π⁻¹) →
    (HasPair (permGraph π') → HasPair (permGraph π)) ∧ (Standing π → Standing π')

/-- Lemma 4.2 (`fr:even`): the direction of the first rim can be chosen so that the orders form
an even pair. -/
def EvenStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → ¬ HasPair (permGraph π) →
    EvenPair π ∨ EvenPair (π * Fin.revPerm)

/-- The range (5) (`fr:range`) of the displacements. -/
def RangeStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → EvenPair π →
    ∀ u, 2 ≤ eD π u ∧ eD π u + 3 ≤ n ∧ 2 ≤ hD π u ∧ hD π u + 3 ≤ n

/-- The table (6) (`fr:turns`). The arrangement `π'` has the orders `(A', B')`, and the label
`u` of `π` is the label `σ u` of `π'`. For each line of the table: the two new successors, the two
displacements, and the evenness of the new pair. -/
def TurnTableStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 2 ≤ n →
    -- `(A', B') = (B, A⁻¹)`
    ((∀ u, sh (π u) 1 = π (up π u) ∧
        up (Fin.revPerm * π⁻¹) (π u) = π (sh u (n - 1)) ∧
        eD (Fin.revPerm * π⁻¹) (π u) = hD π (sh u (n - 1)) ∧
        hD (Fin.revPerm * π⁻¹) (π u) = eD π u) ∧
      (EvenPair π → EvenPair (Fin.revPerm * π⁻¹))) ∧
    -- `(A', B') = (B⁻¹, A)`
    ((∀ u, sh (Fin.rev (π u)) 1 = Fin.rev (π (dn π u)) ∧
        up (π⁻¹ * Fin.revPerm) (Fin.rev (π u)) = Fin.rev (π (sh u 1)) ∧
        eD (π⁻¹ * Fin.revPerm) (Fin.rev (π u)) = hD π u ∧
        hD (π⁻¹ * Fin.revPerm) (Fin.rev (π u)) = eD π (dn π u)) ∧
      (EvenPair π → EvenPair (π⁻¹ * Fin.revPerm))) ∧
    -- `(A', B') = (A⁻¹, B⁻¹)`
    ((∀ u, sh (Fin.rev u) 1 = Fin.rev (sh u (n - 1)) ∧
        up (Fin.revPerm * π * Fin.revPerm) (Fin.rev u) = Fin.rev (dn π u) ∧
        eD (Fin.revPerm * π * Fin.revPerm) (Fin.rev u) = eD π (dn π u) ∧
        hD (Fin.revPerm * π * Fin.revPerm) (Fin.rev u) = hD π (sh u (n - 1))) ∧
      (EvenPair π → EvenPair (Fin.revPerm * π * Fin.revPerm)))

/-- The two directed rims `F` in the proof of Lemma 4.3. -/
def rimF : PEdge n → ℤ := Sum.elim (fun _ ↦ 1) fun _ ↦ 0

/-- The assignment `(a → b)` of the root spoke, from its end on `A` to its end on `B`. -/
def rootF (r : Fin n) : PEdge n → ℤ := fun e ↦ if e = .inr r then 1 else 0

/-- The assignment `f = F + 2U + (a → b)` in the proof of Lemma 4.3. -/
def stepF (r : Fin n) (U : PEdge n → ℤ) (e : PEdge n) : ℤ := rimF e + 2 * U e + rootF r e

/-- The assignment `g = 2F - U - (a → b)` in the proof of Lemma 4.3. -/
def stepG (r : Fin n) (U : PEdge n → ℤ) (e : PEdge n) : ℤ := 2 * rimF e - U e - rootF r e

/-- The parts "The assignments" (weights) and "Unit arcs" of the proof of Lemma 4.3
(`fr:twostep`), for any cyclic direction `U` of `P ∪ S`. Both orientations are strong; the edges
of `Q` other than `ya` and `bz`, the unaligned edges of `P` and the root spoke are deletable in
`f`; the aligned edges of `P` and all spokes are deletable in `g`. The edge `ya` is
`inl (false, A⁻¹r)`, and `bz` is `inl (true, π r)`. -/
def StepUnitStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)) (r : Fin n) (U : PEdge n → ℤ), n % 2 = 1 → 5 ≤ n →
    IsSigns (PSet π r ∪ SSet r) U → (∀ v, divergence (permGraph π) U v = 0) →
    IsStrong (permGraph π) (orientationOf (stepF r U)) ∧
    IsStrong (permGraph π) (orientationOf (stepG r U)) ∧
    (∀ e ∈ QSet π r, e ≠ .inl (false, sh r (n - 1)) → e ≠ .inl (true, π r) →
      IsDeletable (permGraph π) (orientationOf (stepF r U)) e) ∧
    (∀ e ∈ PSet π r, U e = -1 → IsDeletable (permGraph π) (orientationOf (stepF r U)) e) ∧
    IsDeletable (permGraph π) (orientationOf (stepF r U)) (.inr r) ∧
    (∀ e ∈ PSet π r, U e = 1 → IsDeletable (permGraph π) (orientationOf (stepG r U)) e) ∧
    ∀ i, IsDeletable (permGraph π) (orientationOf (stepG r U)) (.inr i)

/-- Lemma 4.3 (`fr:twostep`), two successive steps. -/
def TwoStepStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → EvenPair π → ∀ r : Fin n,
    n - 1 < eD π r + eD π (up π r) → Blocked π r → Blocked π (up π r) → HasPair (permGraph π)

/-! ### Section 5: a maximum displacement -/

/-- Lemma 5.1 (`fr:pivot`), two added spokes. -/
def PivotStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → EvenPair π → ∀ r : Fin n,
    hD π r < hD π (up π r) → eD π r + eD π (sh (up π r) 1) ≤ n - 1 → HasPair (permGraph π)

/-- Lemma 5.2 (`fr:shift`), three added spokes. -/
def ShiftStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → EvenPair π → ∀ r : Fin n,
    (∀ u, eD π u ≤ eD π r) → 4 ≤ hD π (up π r) →
    hD π (sh r (n - 1)) + hD π (up π r) ≤ n - 1 → HasPair (permGraph π)

/-- Lemma 5.3 (`fr:last`). -/
def LastStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → EvenPair π → ∀ r : Fin n,
    (∀ u, eD π u ≤ eD π r) → hD π (up π r) = 2 → hD π (sh r (n - 1)) = 2 →
    ¬ Blocked π (sh (up π r) (n - 1))

/-- Proposition 5.4 (`fr:two`). The proof uses only the standing assumption, which holds for every
permutation snark other than the Petersen graph by Lemma 2.9 (`SnarkModelStatement`). -/
def StandingPairStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), Standing π → HasPair (permGraph π)

end FrankPermutation
end GraphPuzzles
