module

public import GraphPuzzles.NineHalves.Defs
public import GraphPuzzles.FrankPermutation.FrankStatements

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: definitions of Section 2

Signings, cuts and labels (`sec:pre`). The basic notions are in `Defs.lean`; this file adds

* for general graphs: girth, induced circuits, 2-bisections, edge functions with their sums over
  cuts, and the excess;
* for frames: the part of a vertex set on a rim, the full labels, the numbers of rim edges and of
  spokes in a cut, the long path of a shore, the label at a given forward distance, the maximal
  intervals of a set of labels, and the renumbering of the labels.

An edge function `J` of the paper is a function `E → ℤ`: the value on the edge `e` is
`J(v, w)` for `v = endAt e 0` and `w = endAt e 1`, and `J(w, v)` is its negative. Its divergence is
`SixFlow.div G J`. The components of the subgraph induced by `X` are `FrankPermutation.compsIn G X`,
and `X` induces a forest if `¬ HasCycle G X`.
-/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Girth at least `g`: every non-empty even edge set (so every circuit) has at least `g`
edges. -/
def GirthAtLeast (G : LoopMultigraph V E) (g : ℕ) : Prop :=
  ∀ C : Finset E, C.Nonempty → G.IsEvenEdgeSet C → g ≤ C.card

/-- The vertex set `X` induces a circuit of length `k` (a pentagon for `k = 5`, a hexagon for
`k = 6`): the edges with both ends in `X` are the edges of a circuit with vertex set `X`. -/
def InducesCircuit [DecidableEq E] (G : LoopMultigraph V E) (k : ℕ) (X : Finset V) : Prop :=
  X.card = k ∧ ∃ C : G.OrdinaryCircuit,
    C.edges = Finset.univ.filter (Inside G X) ∧ G.edgeSupport C.edges = X

/-- A 2-bisection: a signing with sum zero in which every vertex has at most one neighbour of its
own sign. -/
def IsBisection (G : LoopMultigraph V E) (s : V → ℤ) : Prop :=
  IsSigning s ∧ ∑ v, s v = 0 ∧
    ∀ v, Frank.sameColourDegree G (fun w ↦ decide (s w = 1)) v ≤ 1

/-- The value `J(v, w)` of the edge function `J` on an edge `e = vw` with `v ∈ X` and
`w ∉ X`. (Meaningful for the edges leaving `X` only.) -/
def outOf (G : LoopMultigraph V E) (J : E → ℤ) (X : Finset V) (e : E) : ℤ :=
  if G.endAt e 0 ∈ X then J e else -J e

/-- The sum `J(X)` of the values `J(v, w)` over the edges `vw` leaving `X`, with `v ∈ X`. -/
def outSum (G : LoopMultigraph V E) (J : E → ℤ) (X : Finset V) : ℤ :=
  ∑ e ∈ Finset.univ.filter (Crosses G X), outOf G J X e

/-- The excess `z = 2 s - div J` of a signing and an edge function. -/
def excess (G : LoopMultigraph V E) (s : V → ℤ) (J : E → ℤ) (v : V) : ℤ := 2 * s v - div G J v

end General

namespace Frame

variable {n : ℕ} [NeZero n] (F : Frame n)

instance (c : Bool) (u v : Fin n) : Decidable (F.Adj c u v) := by
  unfold Adj; infer_instance

instance (X : Finset (Vertex n)) (u : Fin n) : Decidable (IsFull X u) := by
  unfold IsFull; infer_instance

instance (X : Finset (Vertex n)) (u : Fin n) : Decidable (IsSplit X u) := by
  unfold IsSplit; infer_instance

/-- The labels of the vertices of `X` on the rim `c`. -/
def onRim (c : Bool) (X : Finset (Vertex n)) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ (c, u) ∈ X

/-- The set `I` of the labels that are full in `X`. -/
def fullLabels (X : Finset (Vertex n)) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ (false, u) ∈ X ∧ (true, u) ∈ X

/-- The number of edges of the rim `c` in the cut of `X`. -/
def rimCut (c : Bool) (X : Finset (Vertex n)) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ Crosses F.graph X (.inl (c, u))).card

/-- The number of spokes in the cut of `X`. -/
def spokeCut (X : Finset (Vertex n)) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ Crosses F.graph X (.inr u)).card

/-- The label `t` is the split label of the cut of `X`, and the long path of the shore `X` lies on
the rim `c`: `t` is the only label split by `X`, and the vertex over `t` in `X` is on the rim
`c`. Then `onRim c X` is the set `I ∪ {t}` and `onRim (!c) X` is the set `I = fullLabels X`. -/
def IsLongPath (X : Finset (Vertex n)) (c : Bool) (t : Fin n) : Prop :=
  (∀ u, IsSplit X u ↔ u = t) ∧ (c, t) ∈ X

/-- The label at forward distance `i` from `u` on the rim `c` (`i` is read modulo `n`). -/
def fwd (c : Bool) (u : Fin n) (i : ℕ) : Fin n := (F.pos c).symm (F.pos c u + Fin.ofNat n i)

/-- The number of labels of `K` whose successor on the rim `c` is not in `K`. For a non-empty
proper set `K` this is the number of maximal intervals of `K` on the rim `c`. -/
def runs (c : Bool) (K : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun u ↦ u ∈ K ∧ F.succ c u ∉ K).card

/-- `J` is a maximal interval of `K` on the rim `c`. -/
def IsMaxInterval (c : Bool) (K J : Finset (Fin n)) : Prop :=
  F.IsInterval c J ∧ J ⊆ K ∧ ∀ J', F.IsInterval c J' → J ⊆ J' → J' ⊆ K → J' = J

/-- The frame in which the label `ρ i` of `F` receives the new name `i`. -/
def relabel (ρ : Equiv.Perm (Fin n)) : Frame n := ⟨fun c ↦ ρ.trans (F.pos c)⟩

/-- The vertices of `F.relabel ρ` as vertices of `F`. -/
def relV (ρ : Equiv.Perm (Fin n)) : Vertex n ≃ Vertex n :=
  ⟨fun v ↦ (v.1, ρ v.2), fun v ↦ (v.1, ρ.symm v.2), fun v ↦ by simp, fun v ↦ by simp⟩

/-- The vertices of `F.swap` as vertices of `F`, and conversely: the rims are exchanged. -/
def swapV (n : ℕ) : Vertex n ≃ Vertex n :=
  ⟨fun v ↦ (!v.1, v.2), fun v ↦ (!v.1, v.2), fun v ↦ by simp, fun v ↦ by simp⟩

/-- The labels are numbered in the forward order of the rim `A`. -/
def IsNumbered : Prop := ∀ i : Fin n, F.succ false i = i + 1

end Frame

end NineHalves
end GraphPuzzles
