module

public import GraphPuzzles.FrankPermutation.FrankStatements

@[expose] public section

/-!
# A signed pair for permutation snarks: statements

The definitions and statements of Section 13 (`sec:joint`) of *Graph Puzzles IV.9*. The lemmas on
signed pairs of cubic graphs are stated for an arbitrary `LoopMultigraph V E`, the others for the
model `permGraph π`, whose labels are the positions of the first rim; the label `i` has the
position `π i` on the second rim.

The even block `D` is brought into the last `m` positions of both rims: `π` is a permutation of
`Fin (k + m)`, the complement of `D` consists of the positions `Fin.castAdd m i` with `i : Fin k`
on both rims, and `Reduces π ρ` says that `π` acts on them as `ρ`. The reduced graph `H` is
`permGraph ρ`; its caps are the edges `inl (b, i)` with `i + 1 = k`.
-/

namespace GraphPuzzles
namespace FrankPermutation

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow BergeFulkersonPermutation

universe u v

section Defs

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The graph has an admissible signed pair. -/
def HasAdmissible (G : LoopMultigraph V E) : Prop :=
  ∃ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U ∧
    CutCondition G (fOf F U) ∧ CutCondition G (gOf F U)

/-- The edges outside `M` on the path `j` with an odd (`b = true`) or even number. -/
def pathClass (M : Finset E) (idx : E → Fin 3) (odd : E → Bool) (j : Fin 3) (b : Bool) :
    Finset E :=
  Finset.univ.filter fun e ↦ e ∉ M ∧ idx e = j ∧ odd e = b

/-- The matching `M` misses only `p` and `q`, and `G - M` is a union of three internally disjoint
paths of odd length from `p` to `q`: the edge `e` lies on the path `idx e`, and `odd e` says
whether its number on this path, counted from `p`, is odd. An inner vertex meets one odd and one
even edge of one path. Each of `p, q` meets one odd edge of each path. The vertices are coloured
alternately along the paths by `c`.

These conditions also allow further circuits of even length in `G - M`; the use made of the
paths in Lemma 13.8 is not affected by them. -/
structure IsTheta (G : LoopMultigraph V E) (M : Finset E) (p q : V) (idx : E → Fin 3)
    (odd : E → Bool) (c : V → Bool) : Prop where
  matching : IsMatching G M
  card : 2 * M.card + 2 = Fintype.card V
  bip : IsBipartition G M c
  ne : p ≠ q
  inner : ∀ v, v ≠ p → v ≠ q →
    ∃ i, ∀ j b, G.degreeIn (pathClass M idx odd j b) v = if j = i then 1 else 0
  ends : ∀ v, v = p ∨ v = q →
    ∀ j b, G.degreeIn (pathClass M idx odd j b) v = if b then 1 else 0

/-- The graph has a matching as in Lemma 13.8. -/
def HasTheta (G : LoopMultigraph V E) : Prop :=
  ∃ (M : Finset E) (p q : V) (idx : E → Fin 3) (odd : E → Bool) (c : V → Bool),
    IsTheta G M p q idx odd c

end Defs

/-! ### From a matching to two orientations -/

/-- The construction of a signed pair at the beginning of Section 13.1: the matchings and the
bipartition are given, and some cyclic directions of the circuits of `G - L` are chosen. -/
def SignedPairStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → ∀ (M L : Finset E) (c : V → Bool),
    IsMatching G M → 2 * M.card + 2 = Fintype.card V → IsBipartition G M c → Disjoint M L →
    G.IsPerfectMatching L → ∃ F U : E → ℤ, IsSignedPair G M L c F U

/-- Lemma 13.1 (`jt:lem:local`). -/
def JointLocalStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) →
    ∀ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U →
    -- (i)
    (∀ v, 2 ≤ outWeight G (fOf F U) {v} ∧ 2 ≤ outWeight G (fOf F U) {v}ᶜ ∧
      2 ≤ outWeight G (gOf F U) {v} ∧ 2 ≤ outWeight G (gOf F U) {v}ᶜ) ∧
    -- (ii)
    (∃ b w, missed G M = {b, w} ∧ c b = true ∧ c w = false ∧
      (∀ v, divergence G (fOf F U) v = if v = b then -2 else if v = w then 2 else 0) ∧
      ∀ v, divergence G (gOf F U) v = if v = b then 1 else if v = w then -1 else 0) ∧
    -- (iii)
    ((∀ v, outDegree G (orientationOf (gOf F U)) v = if c v then 1 else 2) ∧
      IsTwoBisection G c ∧ ∀ e, c (G.endAt e 0) = c (G.endAt e 1) → e ∈ M) ∧
    -- (iv)
    (CutCondition G (fOf F U) → CutCondition G (gOf F U) →
      IsFrankPair G (orientationOf (fOf F U)) (orientationOf (gOf F U)))

/-- Lemma 13.2 (`jt:lem:cuts`). The holes are the two vertices missed by `M`; an edge of `R` is
opposing if `F` and `U` have opposite values. -/
def JointCutsStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → NoCyclicCutBelow G 4 →
    ∀ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U →
    ¬ (CutCondition G (fOf F U) ∧ CutCondition G (gOf F U)) →
    ∃ X : Finset V, IsCyclicCut G X ∧ cutCard G X = 4 ∧ (missed G M ∩ X).card = 1 ∧
      ∀ e, Crosses G X e → |fOf F U e| = 1 ∧ e ∉ L ∧ (e ∈ M ∨ e ∉ M ∧ F e = -U e)

/-! ### Common intervals -/

/-- Lemma 13.3 (`jt:lem:intervals`), and the remark that the complement of a common interval is a
common interval. The proof uses of a permutation snark only `n ≥ 5` and that no two labels are
adjacent on both rims (Lemma 2.9). -/
def IntervalsStatement : Prop :=
  ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), 5 ≤ n → NoCommonAdjacency π →
    (∀ I, CommonInterval π I → CommonInterval π Iᶜ ∧ over π Iᶜ = (over π I)ᶜ) ∧
    (∀ I, CommonInterval π I → I.card ≠ 2 ∧ I.card ≠ 3) ∧
    NoCyclicCutBelow (permGraph π) 4 ∧
    (∀ X, (IsCyclicCut (permGraph π) X ∧ cutCard (permGraph π) X = 4) ↔
      ∃ I, CommonInterval π I ∧ 4 ≤ I.card ∧ I.card + 4 ≤ n ∧ X = over π I) ∧
    ∀ I, CommonInterval π I → 4 ≤ I.card → I.card + 4 ≤ n →
      rimCross π (over π I) false = 2 ∧ rimCross π (over π I) true = 2 ∧
        spokeCross π (over π I) = 0

/-- The choice (45) (`jt:eq:min`): `m` is the smallest even size at least four of a common
interval whose complement has at least four elements (at least five, since `n` is odd). -/
def MinEven {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  4 ≤ m ∧ m % 2 = 0 ∧ m + 5 ≤ n ∧ (∃ D, CommonInterval π D ∧ D.card = m) ∧
    ∀ I, CommonInterval π I → I.card % 2 = 0 → 4 ≤ I.card → I.card + 4 ≤ n → m ≤ I.card

/-- A permutation snark with a smallest even common interval of size `m`. The second and the
third condition follow from the first one by Lemma 2.9. -/
structure IsBlockSnark {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) : Prop where
  snark : ¬ IsColourable (permGraph π)
  odd : n % 2 = 1
  adj : NoCommonAdjacency π
  min : MinEven π m

/-- The first `k` positions of both rims carry the same labels, and `π` acts on them as `ρ`. The
other `m` labels form the block `D`, and `permGraph ρ` is the reduced graph `H`. -/
def Reduces {k m : ℕ} (π : Equiv.Perm (Fin (k + m))) (ρ : Equiv.Perm (Fin k)) : Prop :=
  ∀ i, π (Fin.castAdd m i) = Fin.castAdd m (ρ i)

/-- A common interval of size `m` can be brought to the end of both rims by rotating them. -/
def BlockNormalStatement : Prop :=
  ∀ (k m : ℕ) (π : Equiv.Perm (Fin (k + m))), 0 < k → 0 < m →
    (∃ D, CommonInterval π D ∧ D.card = m) →
    ∃ (π' : Equiv.Perm (Fin (k + m))) (ρ : Equiv.Perm (Fin k)),
      Nonempty (EndpointIso (permGraph π) (permGraph π')) ∧ Reduces π' ρ ∧
      (NoCommonAdjacency π → NoCommonAdjacency π') ∧ (MinEven π m → MinEven π' m)

/-- Lemma 13.4 (`jt:lem:nosplit`). -/
def NoSplitStatement : Prop :=
  ∀ (k m : ℕ) (π : Equiv.Perm (Fin (k + m))) (ρ : Equiv.Perm (Fin k)), IsBlockSnark π m →
    Reduces π ρ → ∀ I, CommonInterval π I → 4 ≤ I.card → I.card + 4 ≤ k + m →
    ¬ ((∃ i ∈ I, k ≤ i.val) ∧ (∃ i ∉ I, k ≤ i.val) ∧ (∃ i ∈ I, i.val < k) ∧ ∃ i ∉ I, i.val < k)

/-- Lemma 13.5 (`jt:lem:H`). -/
def ReducedSnarkStatement : Prop :=
  ∀ (k m : ℕ) (π : Equiv.Perm (Fin (k + m))) (ρ : Equiv.Perm (Fin k)), IsBlockSnark π m →
    Reduces π ρ → ¬ IsColourable (permGraph ρ)

/-! ### Reduced graphs other than the Petersen graph -/

/-- The edge of `G` that corresponds to an edge of `H`. A cap corresponds to the boundary edge
from the position `k - 1` to the position `k`. -/
def liftE {k : ℕ} (m : ℕ) : PEdge k → PEdge (k + m) :=
  Sum.map (Prod.map id (Fin.castAdd m)) (Fin.castAdd m)

/-- The vertex of `G` that corresponds to a vertex of `H`. -/
def liftV {k : ℕ} (m : ℕ) : Bool × Fin k → Bool × Fin (k + m) := Prod.map id (Fin.castAdd m)

/-- The signed pair of `G` given by `M, c, F, U` extends the signed pair of `H` given by
`M', c', F', U'`: it agrees with it outside the block, both boundary edges on a rim have the
values of the cap on that rim in the forward direction of the rim, and the holes are the same. -/
structure Extends {k m : ℕ} (π : Equiv.Perm (Fin (k + m))) (ρ : Equiv.Perm (Fin k))
    (M' : Finset (PEdge k)) (c' : Bool × Fin k → Bool) (F' U' : PEdge k → ℤ)
    (M : Finset (PEdge (k + m))) (c : Bool × Fin (k + m) → Bool) (F U : PEdge (k + m) → ℤ) :
    Prop where
  liftF : ∀ e, F (liftE m e) = F' e
  liftU : ∀ e, U (liftE m e) = U' e
  lastF : ∀ (b : Bool) (i : Fin (k + m)) (j : Fin k), i.val + 1 = k + m → j.val + 1 = k →
    F (.inl (b, i)) = F' (.inl (b, j))
  lastU : ∀ (b : Bool) (i : Fin (k + m)) (j : Fin k), i.val + 1 = k + m → j.val + 1 = k →
    U (.inl (b, i)) = U' (.inl (b, j))
  colour : ∀ v, c (liftV m v) = c' v
  holes : missed (permGraph π) M = (missed (permGraph ρ) M').image (liftV m)

/-- The parts "Extension through the even block", "Paths through the block" and "The signed pair
of `G`" of the proof of Lemma 13.6: every signed pair of `H` extends to `G`. -/
def ExtendPairStatement : Prop :=
  ∀ (k m : ℕ) (π : Equiv.Perm (Fin (k + m))) (ρ : Equiv.Perm (Fin k)), IsBlockSnark π m →
    Reduces π ρ → ∀ M' L' c' F' U', IsSignedPair (permGraph ρ) M' L' c' F' U' →
    ∃ M L c F U, IsSignedPair (permGraph π) M L c F U ∧ Extends π ρ M' c' F' U' M c F U

/-- Lemma 13.6 (`jt:lem:extend`). -/
def ExtendStatement : Prop :=
  ∀ (k m : ℕ) (π : Equiv.Perm (Fin (k + m))) (ρ : Equiv.Perm (Fin k)), IsBlockSnark π m →
    Reduces π ρ → HasAdmissible (permGraph ρ) → HasAdmissible (permGraph π)

/-! ### The Petersen graph as reduced graph -/

/-- Lemma 13.7 (`jt:lem:twocuts`): two vertices are separated by at most two cyclic cuts with
four edges. For vertices with the labels `u` and `v`, each such cut has exactly one shore `over I`
with `u ∈ I` and `v ∉ I`. -/
def TwoCutsStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)), IsBlockSnark π m → n = 5 + m → ∀ u v : Fin n,
    ∀ I : Fin 3 → Finset (Fin n),
      (∀ j, CommonInterval π (I j) ∧ 4 ≤ (I j).card ∧ (I j).card + 4 ≤ n ∧ u ∈ I j ∧ v ∉ I j) →
      I 0 = I 1 ∨ I 0 = I 2 ∨ I 1 = I 2

/-- Lemma 13.8 (`jt:lem:threepaths`). -/
def ThreePathsStatement : Prop :=
  ∀ (n m : ℕ) (π : Equiv.Perm (Fin n)), IsBlockSnark π m → n = 5 + m →
    HasTheta (permGraph π) → HasAdmissible (permGraph π)

/-- The pairs of end labels of the complement of `D` on the two rims are disjoint. The labels of
the ends of the cap on the first rim are `0, 4`; those on the second rim have the positions
`0, 4`. -/
def EndsApart (ρ : Equiv.Perm (Fin 5)) : Prop := ρ 0 ≠ 0 ∧ ρ 0 ≠ 4 ∧ ρ 4 ≠ 0 ∧ ρ 4 ≠ 4

/-- Lemma 13.9 (`jt:lem:petersen`), four distinct end labels. -/
def PetersenApartStatement : Prop :=
  ∀ (m : ℕ) (π : Equiv.Perm (Fin (5 + m))) (ρ : Equiv.Perm (Fin 5)), 4 ≤ m → m % 2 = 0 →
    Reduces π ρ → NoCommonAdjacency ρ → EndsApart ρ → HasTheta (permGraph π)

/-- Lemma 13.9 (`jt:lem:petersen`), a common end label. -/
def PetersenCommonStatement : Prop :=
  ∀ (m : ℕ) (π : Equiv.Perm (Fin (5 + m))) (ρ : Equiv.Perm (Fin 5)), IsBlockSnark π m →
    Reduces π ρ → NoCommonAdjacency ρ → ¬ EndsApart ρ → HasTheta (permGraph π)

end FrankPermutation
end GraphPuzzles
