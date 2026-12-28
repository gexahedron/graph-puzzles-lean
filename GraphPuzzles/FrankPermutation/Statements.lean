module

public import GraphPuzzles.Frank.Defs
public import GraphPuzzles.RemovableCircuits.Defs
public import GraphPuzzles.FiveFlowOddness.Defs
public import GraphPuzzles.CycleCovers.CircuitExtensionCorollaries
public import GraphPuzzles.Planarity.Faces

@[expose] public section

/-!
# Frank number and bipartizing matchings of cycle permutation graphs: the theorems

The statements of the results of *Graph Puzzles IV.9* in the endpoint-multigraph model. A cycle
permutation graph is a cubic graph `G` with `G.IsSimple` and a `Display` (two disjoint induced circuits
covering the vertices); it is a permutation snark if it is not `IsColourable`.

* `FrankStatement`: Theorem 1.2 without the assertion on the running time.
* `MatchingStatement`, `PetersenMatchingStatement`: Theorem 1.4 without the running time.
* `OddnessStatement`: Corollary 1.5.
* `JointStatement`: Theorem 1.7.
* `JointCorollaryStatement`: Corollary 1.8.
-/

namespace GraphPuzzles
namespace FrankPermutation

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

/-- **Theorem 1.2.** Every cycle permutation graph other than the Petersen graph has Frank number
two. -/
def FrankStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ¬ Nonempty (EndpointIso G petersen) → FrankNumberEq G 2

/-- **Theorem 1.4**, existence. A cycle permutation graph on `2n` vertices other than the
Petersen graph has a matching `M` of size `n - 1` such that `G - M` is bipartite and has a
perfect matching `L`. -/
def MatchingStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ¬ Nonempty (EndpointIso G petersen) →
    ∃ (M L : Finset E) (c : V → Bool), IsMatching G M ∧ 2 * M.card + 2 = Fintype.card V ∧
      IsBipartition G M c ∧ Disjoint M L ∧ G.IsPerfectMatching L

/-- **Theorem 1.4**, the exception. The Petersen graph has no matching `M` of size four for which
`G - M` is bipartite. -/
def PetersenMatchingStatement : Prop :=
  ∀ M : Finset (Fin 15), IsMatching petersen M → M.card = 4 →
    ¬ ∃ c : Fin 10 → Bool, IsBipartition petersen M c

/-- **Corollary 1.5.** A permutation snark other than the Petersen graph has oddness two: some
2-factor has two odd circuits and every 2-factor has at least two. A matching `M` as in
Theorem 1.4 misses exactly two vertices, and for every perfect matching `L` of `G - M` the
2-factor `G - L` has exactly two odd circuits, each containing exactly one vertex missed by
`M`. -/
def OddnessStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ¬ IsColourable G → ¬ Nonempty (EndpointIso G petersen) →
    (∃ L : Finset E, G.IsPerfectMatching L ∧ (oddComponents G Lᶜ).card = 2) ∧
    (∀ L : Finset E, G.IsPerfectMatching L → 2 ≤ (oddComponents G Lᶜ).card) ∧
    ∀ (M L : Finset E) (c : V → Bool), IsMatching G M → 2 * M.card + 2 = Fintype.card V →
      IsBipartition G M c → Disjoint M L → G.IsPerfectMatching L →
      (missed G M).card = 2 ∧ (oddComponents G Lᶜ).card = 2 ∧
        ∀ K ∈ oddComponents G Lᶜ, (K ∩ missed G M).card = 1

/-- The signed pair of Theorem 1.7 for the matchings `M` and `L`, the bipartition `c` of `G - M`
(with `true` for black and `false` for white) and a cyclic direction of each circuit of `G - L`.
The assignment `F` is `0` on `L`, `1` or `-1` on the other edges, and at every vertex one edge
outside `L` enters and one leaves. The assignment `U` is `0` on `M`, directs each edge of `L`
from its black end to its white end and each other edge of `G - M` from its white end to its
black end. A positive value directs an edge from its end `0` to its end `1`. -/
def IsSignedPair {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (M L : Finset E) (c : V → Bool) (F U : E → ℤ) :
    Prop :=
  IsMatching G M ∧ 2 * M.card + 2 = Fintype.card V ∧ IsBipartition G M c ∧ Disjoint M L ∧
    G.IsPerfectMatching L ∧
    (∀ e, e ∈ L → F e = 0) ∧ (∀ e, e ∉ L → F e = 1 ∨ F e = -1) ∧ (∀ v, divergence G F v = 0) ∧
    (∀ e, e ∈ M → U e = 0) ∧ (∀ e, e ∈ L → U e = if c (G.endAt e 0) then 1 else -1) ∧
    ∀ e, e ∉ M → e ∉ L → U e = if c (G.endAt e 0) then -1 else 1

/-- **Theorem 1.7.** A permutation snark other than the Petersen graph has a signed pair `F`, `U`
such that each of `F + 2U` and `2F - U` has weight at least two in each direction across every
cut. -/
def JointStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ¬ IsColourable G → ¬ Nonempty (EndpointIso G petersen) →
    ∃ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U ∧
      CutCondition G (fun e ↦ F e + 2 * U e) ∧ CutCondition G (fun e ↦ 2 * F e - U e)

/-- **Corollary 1.8.** For a signed pair as in Theorem 1.7 the orientations of `F + 2U` and of
`2F - U` form a Frank pair; in the second every black vertex has outdegree one and every white
vertex has outdegree two, and the two colour classes form a 2-bisection. -/
def JointCorollaryStatement : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ¬ IsColourable G → ¬ Nonempty (EndpointIso G petersen) →
    ∀ (M L : Finset E) (c : V → Bool) (F U : E → ℤ), IsSignedPair G M L c F U →
      CutCondition G (fun e ↦ F e + 2 * U e) → CutCondition G (fun e ↦ 2 * F e - U e) →
      IsFrankPair G (orientationOf fun e ↦ F e + 2 * U e) (orientationOf fun e ↦ 2 * F e - U e) ∧
        (∀ v, outDegree G (orientationOf fun e ↦ 2 * F e - U e) v = if c v then 1 else 2) ∧
        IsTwoBisection G c

end FrankPermutation
end GraphPuzzles
