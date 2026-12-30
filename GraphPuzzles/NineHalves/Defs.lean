module

public import GraphPuzzles.Frank.Defs
public import GraphPuzzles.RemovableCircuits.Defs
public import GraphPuzzles.FiveFlowOddness.Defs
public import GraphPuzzles.Planarity.Faces
public import GraphPuzzles.Graph.Petersen
public import GraphPuzzles.Graph.LoopMultigraphIso
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: the shared definitions

Definitions for the formalization of *Graph Puzzles V.9-preview: Circular flow numbers of
permutation snarks*.

* `IsSigning`, `Violates`, `IsBalanced`, `HasBalancedSigning`: signings of the vertices and the
  `(a, c)`-balanced signings of v1 Definition 2.3.
* `HasCircularFlow G r`: a circular nowhere-zero `r`-flow, for the reference orientation of the
  edges from end `0` to end `1`; a negative value reverses the edge.
* `Frame n`: two cyclic orders of the `n` labels, given by the positions of the labels on the two
  rims. `F.graph` is the cycle permutation graph with these rims. The rim `false` is the rim `A`
  of the paper and the rim `true` is the rim `B`; the vertex `(c, u)` is the vertex over the
  label `u` on the rim `c`.
* `F.succ`, `F.pred`, `F.dist`: successor, predecessor and forward distance on a rim.
* `F.lift`, `F.exits`, `F.bdry`, `F.exitCount`, `F.IsTerminal`, `F.TerminalsDistinct`,
  `F.IsInterval`, `F.Adj`, `F.IsFull`, `F.IsSplit`: the notions of Section 2 for sets of labels.
* `F.reverse`, `F.swap`: the frame with one rim reversed, and with the names of the rims
  exchanged.
* `F.IsCounter`: a counterexample to the balanced-signing step of v2.
-/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A signing: every vertex has the value `1` or `-1`. -/
def IsSigning (s : V → ℤ) : Prop := ∀ v, s v = 1 ∨ s v = -1

/-- The vertex set `X` violates the signing `s` for the pair `(a, c)`. -/
def Violates (G : LoopMultigraph V E) (a c : ℤ) (s : V → ℤ) (X : Finset V) : Prop :=
  c * (cutCard G X : ℤ) < a * |∑ v ∈ X, s v|

/-- The function `s` satisfies `a |s(X)| ≤ c |δ(X)|` for every vertex set `X`. -/
def IsBalanced (G : LoopMultigraph V E) (a c : ℤ) (s : V → ℤ) : Prop :=
  ∀ X : Finset V, a * |∑ v ∈ X, s v| ≤ c * (cutCard G X : ℤ)

/-- The graph has an `(a, c)`-balanced signing. -/
def HasBalancedSigning (G : LoopMultigraph V E) (a c : ℤ) : Prop :=
  ∃ s : V → ℤ, IsSigning s ∧ IsBalanced G a c s

/-- The graph has a circular nowhere-zero `r`-flow: a real flow all of whose values have
absolute value in `[1, r - 1]`. -/
def HasCircularFlow (G : LoopMultigraph V E) (r : ℝ) : Prop :=
  ∃ φ : E → ℝ, IsFlow G φ ∧ ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ r - 1

end General

/-- Two cyclic orders of the labels `0, …, n - 1`: `pos c u` is the position of the label `u` on
the rim `c`, where `false` is the rim `A` and `true` is the rim `B`. -/
structure Frame (n : ℕ) where
  pos : Bool → Equiv.Perm (Fin n)

namespace Frame

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- The vertices: `(c, u)` is the vertex over the label `u` on the rim `c`. -/
abbrev Vertex (n : ℕ) := Bool × Fin n

/-- The edges: `inl (c, u)` is the edge of the rim `c` from the label `u` to its successor, and
`inr u` is the spoke of the label `u`. -/
abbrev Edge (n : ℕ) := (Bool × Fin n) ⊕ Fin n

/-- The successor of the label `u` on the rim `c`. -/
def succ (c : Bool) (u : Fin n) : Fin n := (F.pos c).symm (F.pos c u + 1)

/-- The predecessor of the label `u` on the rim `c`. -/
def pred (c : Bool) (u : Fin n) : Fin n := (F.pos c).symm (F.pos c u - 1)

/-- The forward distance from `u` to `v` on the rim `c`, a number in `{0, …, n - 1}`. -/
def dist (c : Bool) (u v : Fin n) : ℕ := (F.pos c v - F.pos c u).val

/-- The cycle permutation graph of the frame. -/
def graph : LoopMultigraph (Vertex n) (Edge n) :=
  ⟨fun e ↦ match e with
    | .inl (c, u) => ![(c, u), (c, F.succ c u)]
    | .inr u => ![(false, u), (true, u)]⟩

/-- The frame in which the direction of the rim `c` is reversed. -/
def reverse (c : Bool) : Frame n :=
  ⟨fun c' ↦ if c' = c then (F.pos c').trans (Equiv.neg (Fin n)) else F.pos c'⟩

/-- The frame in which the names of the two rims are exchanged. -/
def swap : Frame n := ⟨fun c ↦ F.pos (!c)⟩

/-- The two labels are adjacent on the rim `c`. -/
def Adj (c : Bool) (u v : Fin n) : Prop := F.succ c u = v ∨ F.succ c v = u

/-- The set of the vertices over the labels of `K`. -/
def lift (K : Finset (Fin n)) : Finset (Vertex n) := Finset.univ.filter fun v ↦ v.2 ∈ K

/-- The edges of the label graph `Γ` are the rim edges: `(c, u)` joins `u` to its successor on
the rim `c`. The exits of `K` are the edges of `Γ` with exactly one end in `K`. -/
def exits (K : Finset (Fin n)) : Finset (Bool × Fin n) :=
  Finset.univ.filter fun e ↦ ¬ (e.2 ∈ K ↔ F.succ e.1 e.2 ∈ K)

/-- The boundary `b(K)` of a set of labels: the number of its exits. -/
def bdry (K : Finset (Fin n)) : ℕ := (F.exits K).card

/-- The edge `e` of the label graph is incident with the label `u`. -/
def Incident (e : Bool × Fin n) (u : Fin n) : Prop := e.2 = u ∨ F.succ e.1 e.2 = u

instance (e : Bool × Fin n) (u : Fin n) : Decidable (F.Incident e u) := by
  unfold Incident; infer_instance

/-- The number of exits of `K` incident with the label `u`. -/
def exitCount (K : Finset (Fin n)) (u : Fin n) : ℕ :=
  ((F.exits K).filter fun e ↦ F.Incident e u).card

/-- The label `u` is a terminal of `K`. -/
def IsTerminal (K : Finset (Fin n)) (u : Fin n) : Prop := u ∈ K ∧ 0 < F.exitCount K u

/-- The label `u` is a terminal of the rim `c` for `K`: it lies in `K` and is incident with an
exit of `K` on the rim `c`. -/
def IsTerminalOn (K : Finset (Fin n)) (c : Bool) (u : Fin n) : Prop :=
  u ∈ K ∧ ∃ e ∈ F.exits K, e.1 = c ∧ F.Incident e u

/-- The terminals of `K` are distinct: every label of `K` is incident with at most one exit. -/
def TerminalsDistinct (K : Finset (Fin n)) : Prop := ∀ u ∈ K, F.exitCount K u ≤ 1

/-- The edge `e` of the label graph is an internal edge of `K`: both its ends lie in `K`. -/
def IsInternal (K : Finset (Fin n)) (e : Bool × Fin n) : Prop := e.2 ∈ K ∧ F.succ e.1 e.2 ∈ K

/-- `K` is an interval of the rim `c`: a non-empty proper set of labels that are consecutive on
the rim, namely the `m` labels starting at `u`. -/
def IsInterval (c : Bool) (K : Finset (Fin n)) : Prop :=
  ∃ (u : Fin n) (m : ℕ), 0 < m ∧ m < n ∧
    K = (Finset.range m).image fun i : ℕ ↦ (F.pos c).symm (F.pos c u + Fin.ofNat n i)

/-- The label `u` is full in the vertex set `X`. -/
def IsFull (X : Finset (Vertex n)) (u : Fin n) : Prop := (false, u) ∈ X ∧ (true, u) ∈ X

/-- The label `u` is split by the vertex set `X`. -/
def IsSplit (X : Finset (Vertex n)) (u : Fin n) : Prop := ¬ ((false, u) ∈ X ↔ (true, u) ∈ X)

/-- A counterexample is a cyclically 5-edge-connected cycle permutation graph with
`n` odd and `n ≥ 7` that has no `(9, 5)`-balanced signing. -/
structure IsCounter : Prop where
  odd : Odd n
  seven : 7 ≤ n
  cyc : NoCyclicCutBelow F.graph 5
  none : ¬ HasBalancedSigning F.graph 9 5

end Frame

end NineHalves
end GraphPuzzles
