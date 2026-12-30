module

public import GraphPuzzles.NineHalves.S2Statements
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: definitions of Section 3

Signings along matchings (`sec:sg`).

* `IsAlternating G M s`: the alternating pairs of v1 Definition 3.1, for general graphs. The exposed
  vertices of `M` are the vertices of `Frank.missed G M`; `exposedSum G M s U` is `h(U)`.
* `F.IsLabelPath c l`: the list `l = [a₀, …, a_k]` is a label path (v1 Definition 3.5) whose first
  edge `e₁` lies on the rim `c`; then `e₂` lies on the rim `!c`, and so on.
  `F.pathRim c l` is the list of the edges `e₁, …, e_k`, `F.pathMatching c l` is the matching of
  the label path and `Frame.liftedPath c l` is the list of the vertices of the lifted path.
* `F.rootMatching c x`: the matching `Q_A(x)` (`c = false`) or `Q_B(x)` (`c = true`), as a set of
  edges of the label graph; `F.rootEdges x y` is the edge set `Q_A(x) ∪ Q_B(y)` of the graph `Q`.
* `F.rootComp x y u`: the component of the label `u` in `Q`. The root path is `F.rootComp x y x`.
* `F.IsRootSign x y σ`: the signings of the labels in the two-root test, and `Frame.rootSigning σ`:
  the signing of the graph given by such a signing of the labels.
-/

namespace GraphPuzzles
namespace NineHalves

open LoopMultigraph SixFlow FiveFlowOddness

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- An alternating pair (v1 Definition 3.1): `M` is a matching that covers all vertices except exactly
two, and `s` is a signing with `s v = -s w` for every edge `vw` outside `M`. -/
structure AlternatingWith (G : LoopMultigraph V E) (M : Finset E) (s : V → ℤ) (holes : ℕ) : Prop where
  matching : Frank.IsMatching G M
  two : (Frank.missed G M).card = holes
  sign : IsSigning s
  alt : ∀ e, e ∉ M → s (G.endAt e 0) = -s (G.endAt e 1)

/-- The two-hole case. -/
abbrev IsAlternating (G : LoopMultigraph V E) (M : Finset E) (s : V → ℤ) :=
  AlternatingWith G M s 2

/-- The sum `h(U)` of the values of `s` at the exposed vertices of `M` in `U`. -/
def exposedSum (G : LoopMultigraph V E) (M : Finset E) (s : V → ℤ) (U : Finset V) : ℤ :=
  ∑ v ∈ U.filter (fun v ↦ v ∈ Frank.missed G M), s v

end General

namespace Frame

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### Label paths -/

/-- Consecutive labels of the list are adjacent, the first two on the rim `c`, the next two on the
other rim, and so on alternately. -/
def AltChain (F : Frame n) : Bool → List (Fin n) → Prop
  | c, a :: b :: l => F.Adj c a b ∧ AltChain F (!c) (b :: l)
  | _, _ => True

/-- The list `l` of distinct labels is a label path whose first edge lies on the rim `c`. -/
def IsLabelPath (c : Bool) (l : List (Fin n)) : Prop :=
  2 ≤ l.length ∧ l.Nodup ∧ F.AltChain c l

/-- The rim edge that joins the vertices over the adjacent labels `a` and `b` on the rim `c`, as an
edge of the label graph. -/
def rimEdge (c : Bool) (a b : Fin n) : Bool × Fin n := (c, if F.succ c a = b then a else b)

/-- The edges `e₁, …, e_k` of a label path, as edges of the label graph. -/
def pathRim (F : Frame n) : Bool → List (Fin n) → List (Bool × Fin n)
  | c, a :: b :: l => F.rimEdge c a b :: pathRim F (!c) (b :: l)
  | _, _ => []

/-- The matching of a label path: its rim edges and the spokes of all labels not on it. -/
def pathMatching (c : Bool) (l : List (Fin n)) : Finset (Edge n) :=
  (F.pathRim c l).toFinset.disjSum (Finset.univ.filter fun u ↦ u ∉ l)

/-- The vertices of the lifted path of a label path in their order. It begins with the vertex over
`a₀` on the rim that does not contain `e₁`. -/
def liftedPath : Bool → List (Fin n) → List (Vertex n)
  | c, a :: l => (!c, a) :: (c, a) :: liftedPath (!c) l
  | _, [] => []

/-! ### The matchings with a root -/

/-- The matching `Q_C(x)`: the edges of the perfect matching of the path `C - C_x`. They are the
edges of the rim that start at the odd forward distances from `x`. (Used for odd `n`.) -/
def rootMatching (c : Bool) (x : Fin n) : Finset (Bool × Fin n) :=
  Finset.univ.filter fun e ↦ e.1 = c ∧ Odd (F.dist c x e.2)

/-- The edge set of the graph `Q`, namely `Q_A(x) ∪ Q_B(y)`. -/
def rootEdges (x y : Fin n) : Finset (Bool × Fin n) :=
  F.rootMatching false x ∪ F.rootMatching true y

/-- The labels `u` and `v` are joined by an edge of `Q`. -/
def RootAdj (x y u v : Fin n) : Prop :=
  ∃ e ∈ F.rootEdges x y, (e.2 = u ∧ F.succ e.1 e.2 = v) ∨ (e.2 = v ∧ F.succ e.1 e.2 = u)

/-- The number of edges of `Q` at the label `u`. -/
def rootDegree (x y u : Fin n) : ℕ :=
  ((F.rootEdges x y).filter fun e ↦ F.Incident e u).card

open Classical in
/-- The vertex set of the component of the label `u` in `Q`. -/
noncomputable def rootComp (x y u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ Relation.ReflTransGen (F.RootAdj x y) u v

/-- The set `S` of labels is a union of components of `Q`: no edge of `Q` leaves it. -/
def RootClosed (x y : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ F.rootEdges x y, e.2 ∈ S ↔ F.succ e.1 e.2 ∈ S

/-- A signing of the labels with the value `1` at both roots and with different values at the two
ends of every edge of `Q`. -/
structure IsRootSign (x y : Fin n) (σ : Fin n → ℤ) : Prop where
  sign : IsSigning σ
  left : σ x = 1
  right : σ y = 1
  alt : ∀ e ∈ F.rootEdges x y, σ e.2 = -σ (F.succ e.1 e.2)

/-- The signing of the graph with `s(A_u) = σ(u)` and `s(B_u) = -σ(u)`. -/
def rootSigning (σ : Fin n → ℤ) : Vertex n → ℤ := fun v ↦ if v.1 then -σ v.2 else σ v.2

end Frame

end NineHalves
end GraphPuzzles
