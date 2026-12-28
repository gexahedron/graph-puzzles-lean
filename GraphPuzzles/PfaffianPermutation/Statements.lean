module

public import GraphPuzzles.PfaffianPermutation.Defs
public import GraphPuzzles.Graph.LoopMultigraphIso

@[expose] public section

/-!
# Pfaffian orientations of cycle permutation graphs: statements

Every statement of the formalization of *Graph Puzzles IV.8* is a `def …Statement : Prop` of
this file.

The four statements `TriangleStatement`, `SmallStatement`, `EasyStatement` and
`ReductionStatement` are Lemma 3.1, Proposition 4.1, Lemma 5.2 and Proposition 6.1 of the paper.
Their proofs in the paper rest on the computations of the accompanying programs, and they enter
the formalization as explicit hypotheses.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

universe u v u' v'

variable {n : ℕ}

/-! ### The theorem -/

/-- **Theorem 1.1.** A loopless cubic graph with a 2-factor of two induced circuits that has a
Pfaffian orientation has a Tait colouring. -/
def MainStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) →
    (∀ e, G.endAt e 0 ≠ G.endAt e 1) → IsPfaffian G → ∃ c : E → Fin 3, IsTait G c

/-- Theorem 1.1 for the model. -/
def ModelStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 2 ≤ n → IsPfaffian (permGraph π) → Colourable π

/-- Theorem 1.1 for arrangements: rims of odd length directed so that the sign rule holds. -/
def ArrangementStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → SignRule π → Colourable π

/-! ### The model and the graph -/

/-- A Pfaffian orientation is carried by an isomorphism. -/
def PfaffianIsoStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {V' : Type u'} {E' : Type v'} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V E) (H : LoopMultigraph V' E') (_f : EndpointIso G H),
    IsPfaffian G → IsPfaffian H

/-- A Tait colouring is carried back by an isomorphism. -/
def TaitIsoStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {V' : Type u'} {E' : Type v'} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V E) (H : LoopMultigraph V' E') (_f : EndpointIso G H),
    (∃ c : E' → Fin 3, IsTait H c) → ∃ c : E → Fin 3, IsTait G c

/-- A proper colouring of the model is a Tait colouring of its graph. -/
def TaitOfColourableStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 2 ≤ n → Colourable π →
    ∃ c : PEdge n → Fin 3, IsTait (permGraph π) c

/-- Reversing the direction of one rim does not change the graph. -/
def RevColourStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n →
    (Colourable (π * Fin.revPerm) → Colourable π) ∧ (Colourable (Fin.revPerm * π) → Colourable π)

/-! ### Section 2: supports and the sign rule -/

/-- The supports are the sets of spokes of the perfect matchings. -/
def SupportMatchingStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → ∀ S : Finset (Fin n),
    IsSupport π S ↔ ∃ M : Finset (PEdge n), (permGraph π).IsPerfectMatching M ∧ spokes M = S

/-- **Lemma 2.1**, the last assertion: if the sign rule holds, the orientation that directs every
rim edge forwards and every spoke from `A` to `B` is Pfaffian. -/
def SignConverseStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → SignRule π →
    IsPfaffianOrientation (permGraph π) fun _ ↦ false

/-- **Lemma 2.1**: if the graph is Pfaffian, the directions of the two rims can be chosen so
that the sign rule holds. Reversing the direction of the rim `A` replaces `π` by
`π * Fin.revPerm`, and reversing that of `B` replaces it by `Fin.revPerm * π`. -/
def SignStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → IsPfaffian (permGraph π) →
    SignRule π ∨ SignRule (π * Fin.revPerm) ∨ SignRule (Fin.revPerm * π) ∨
      SignRule (Fin.revPerm * π * Fin.revPerm)

/-- The number of edges of the agreement graph on `S`. -/
def agreeCount (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ Agree π p.1 p.2).card

/-- **Lemma 2.2(i).** -/
def AgreementStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ S : Finset (Fin n), S.card % 2 = 1 →
    agreeCount π S % 2 = (S.card.choose 2 + inv π S) % 2

/-- **Lemma 2.2(ii).** -/
def AgreementSignStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ S : Finset (Fin n), IsSupport π S →
    (inv π S % 2 = (S.card - 1) / 2 % 2 ↔ agreeCount π S % 2 = 0)

/-- **Lemma 2.2(iii)**, the triple rule: the two rows induce the same cyclic order on three
labels if and only if these labels span an odd number of edges of the agreement graph. -/
def TripleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
    ((off x y < off x z ↔ off (π x) (π y) < off (π x) (π z)) ↔
      agreeCount π {x, y, z} % 2 = 1)

/-- **Lemma 2.2(iv).** -/
def NoDirectedTriangleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π →
    ¬ ∃ x y z : Fin n, Arrow π x y ∧ Arrow π y z ∧ Arrow π z x

/-- **Lemma 2.3.** With the sign rule, a common link or an alternating square gives a Tait
colouring. -/
def SquareStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → SignRule π →
    (¬ NoCommonAdjacency π ∨ AltSquare π) → Colourable π

/-- The restriction of an arrangement to a support is an arrangement with the same supports,
signs, agreement graph and arrows. -/
def RestrictStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ S : Finset (Fin n), IsSupport π S →
    ∃ (m : ℕ) (ρ : Equiv.Perm (Fin m)) (e : Fin m → Fin n), m % 2 = 1 ∧ StrictMono e ∧
      Finset.univ.image e = S ∧
      (∀ T : Finset (Fin m), IsSupport ρ T ↔ IsSupport π (T.image e)) ∧
      (∀ T : Finset (Fin m), inv ρ T = inv π (T.image e)) ∧
      (∀ x y : Fin m, Agree ρ x y ↔ Agree π (e x) (e y)) ∧
      (∀ x y : Fin m, Arrow ρ x y ↔ Arrow π (e x) (e y)) ∧
      ∀ (k : ℕ) (q : Fin (k + 1) → Fin (k + 1)), EquivTo ρ Finset.univ q → EquivTo π S q

/-- Reversing both rows or exchanging them preserves the sign rule, the absence of common links
and of alternating squares, and the graph. -/
def VariantStatement : Prop :=
  ∀ (n : ℕ) (π π' σ : Equiv.Perm (Fin n)), n % 2 = 1 → 3 ≤ n → IsVariant π π' σ →
    (SignRule π → SignRule π') ∧ (NoCommonAdjacency π → NoCommonAdjacency π') ∧
      (AltSquare π' → AltSquare π) ∧ (Colourable π' → Colourable π)

/-! ### The four statements that rest on the computations -/

/-- **Lemma 3.1.** An arrangement with at least five labels that has neither a common link nor an
alternating square has a triangle in its agreement graph. -/
def TriangleStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → 5 ≤ n → NoCommonAdjacency π → ¬ AltSquare π →
    HasTriangleIn π Finset.univ

/-- **Proposition 4.1.** An arrangement satisfying the sign rule whose agreement graph has a
triangle, and in which no proper support contains a triangle, is equivalent to `H_{9a}`,
`H_{9b}` or `H_{13}`. -/
def SmallStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → HasTriangleIn π Finset.univ →
    (∀ S : Finset (Fin n), IsSupport π S → S ≠ Finset.univ → ¬ HasTriangleIn π S) →
    EquivTo π Finset.univ rowB9a ∨ EquivTo π Finset.univ rowB9b ∨ EquivTo π Finset.univ rowB13

/-- **Lemma 5.2**, in positive form: if the sign rule holds, there is neither a common link nor
an alternating square, and some support has a restriction equivalent to `H_{9a}` or `H_{13}`,
then there is a Tait colouring. -/
def EasyStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → NoCommonAdjacency π →
    ¬ AltSquare π → ∀ S : Finset (Fin n), IsSupport π S →
    (EquivTo π S rowB9a ∨ EquivTo π S rowB13) → Colourable π

/-- **Proposition 6.1.** In an arrangement that satisfies the sign rule, has neither a common
link nor an alternating square and has no Tait colouring, if some support has a restriction
equivalent to `H_{9b}`, then after reversing or exchanging the rows there is a copy `f` of
`H_{9b}` for which one of the three statements on the occupied gaps holds or every outside
label has one of the fifteen types. -/
def ReductionStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → NoCommonAdjacency π →
    ¬ AltSquare π → ¬ Colourable π →
    (∃ S : Finset (Fin n), IsSupport π S ∧ EquivTo π S rowB9b) →
    ∃ π' σ : Equiv.Perm (Fin n), IsVariant π π' σ ∧ ∃ f : Fin 9 → Fin n, Reads π' f rowB9b ∧
      IsSupport π' (Finset.univ.image f) ∧
      (GapStmt π' f [1, 2, 8, 9] [2, 3, 4, 8, 9] ∨ GapStmt π' f [1, 3, 4, 5, 6] [6, 7, 8, 9] ∨
        GapStmt π' f [7, 8, 9] [2, 5, 6] ∨ AllFifteen π' f)

/-! ### Sections 7 and 8 -/

/-- **Lemma 7.1.** Each of the three statements on the occupied gaps gives a Tait colouring. -/
def CutsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → ∀ f : Fin 9 → Fin n, Reads π f rowB9b →
    IsSupport π (Finset.univ.image f) →
    (GapStmt π f [1, 2, 8, 9] [2, 3, 4, 8, 9] ∨ GapStmt π f [1, 3, 4, 5, 6] [6, 7, 8, 9] ∨
      GapStmt π f [7, 8, 9] [2, 5, 6]) → Colourable π

/-- **Lemma 8.1.** If every outside label has one of the fifteen types, there are no outside
labels. -/
def FifteenStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), n % 2 = 1 → SignRule π → ∀ f : Fin 9 → Fin n,
    Reads π f rowB9b → IsSupport π (Finset.univ.image f) → AllFifteen π f →
    ∀ x : Fin n, x ∈ Set.range f

end PfaffianPermutation
end GraphPuzzles
