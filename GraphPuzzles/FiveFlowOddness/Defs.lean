module

public import GraphPuzzles.SixFlow.Cuts
public import GraphPuzzles.Graph.Connectivity
public import GraphPuzzles.Cuts.Shores.ShoreConnectivity
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Nowhere-zero 5-flows on cubic graphs of oddness at most four: definitions

The headline definitions of *Graph Puzzles V.6* in the endpoint-multigraph model.

* `HasFiveFlow G`: a nowhere-zero `ℤ₅`-flow.
* `oddComponents G F`: the components of odd order of the spanning subgraph with edge set `F`.
* `Admissible G`: bridgeless, cubic, and some spanning even subgraph has at most four components
  of odd order (isolated vertices included): weak oddness at most four.
* `capGraph`: a shore of an edge cut closed by a few new vertices and edges.
-/

namespace GraphPuzzles
namespace FiveFlowOddness

open LoopMultigraph SixFlow

universe u v

section Basic

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A nowhere-zero `ℤ₅`-flow. -/
def HasFiveFlow (G : LoopMultigraph V E) : Prop :=
  ∃ φ : E → ZMod 5, IsFlow G φ ∧ ∀ e, φ e ≠ 0

/-- Adjacency in the spanning subgraph with edge set `F`. -/
def FAdj (G : LoopMultigraph V E) (F : Finset E) (a b : V) : Prop :=
  ∃ e ∈ F, (G.endAt e 0 = a ∧ G.endAt e 1 = b) ∨ (G.endAt e 0 = b ∧ G.endAt e 1 = a)

/-- Connected by a walk of edges of `F`. -/
def FConn (G : LoopMultigraph V E) (F : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (FAdj G F)

open Classical in
/-- The component of `v` in the spanning subgraph with edge set `F`. -/
noncomputable def comp (G : LoopMultigraph V E) (F : Finset E) (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ FConn G F v w

open Classical in
/-- The components of the spanning subgraph with edge set `F`. -/
noncomputable def comps (G : LoopMultigraph V E) (F : Finset E) : Finset (Finset V) :=
  Finset.univ.image (comp G F)

/-- The components of odd order. -/
noncomputable def oddComponents (G : LoopMultigraph V E) (F : Finset E) : Finset (Finset V) :=
  (comps G F).filter fun K ↦ Odd K.card

/-- The number of vertices of degree three in a vertex set. -/
def cubicCount (G : LoopMultigraph V E) (K : Finset V) : ℕ :=
  (K.filter fun v ↦ G.degree v = 3).card

/-- The components with an odd number of vertices of degree three. For a cubic graph these are
the components of odd order. -/
noncomputable def oddComps₃ (G : LoopMultigraph V E) (F : Finset E) : Finset (Finset V) :=
  (comps G F).filter fun K ↦ Odd (cubicCount G K)

/-- The hypothesis of the theorem: bridgeless, cubic, weak oddness at most four. -/
structure Admissible (G : LoopMultigraph V E) : Prop where
  bridgeless : G.IsBridgeless
  cubic : ∀ v, G.degree v = 3
  factor : ∃ F : Finset E, G.IsEvenEdgeSet F ∧ (oddComponents G F).card ≤ 4

/-- The same for graphs with vertices of degree two and three in which every edge has an end
of degree three. -/
structure Admissible₂ (G : LoopMultigraph V E) : Prop where
  bridgeless : G.IsBridgeless
  deg : ∀ v, G.degree v = 2 ∨ G.degree v = 3
  apart : ∀ e, G.degree (G.endAt e 0) = 3 ∨ G.degree (G.endAt e 1) = 3
  factor : ∃ F : Finset E, G.IsEvenEdgeSet F ∧ (oddComps₃ G F).card ≤ 4

end Basic

/-- Every admissible graph with fewer than `n` vertices has a nowhere-zero `ℤ₅`-flow. -/
def SmallerOK (n : ℕ) : Prop :=
  ∀ (V' : Type u) (E' : Type v) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G' : LoopMultigraph V' E'), Fintype.card V' < n → Admissible G' → HasFiveFlow G'

/-- The version for degrees two and three; the order is the number of vertices of degree
three. -/
def SmallerOK₂ (n : ℕ) : Prop :=
  ∀ (V' : Type u) (E' : Type v) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G' : LoopMultigraph V' E'), cubicCount G' Finset.univ < n → Admissible₂ G' →
      HasFiveFlow G'

section Cuts

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A minimum counterexample. -/
structure MinCounter (G : LoopMultigraph V E) : Prop where
  adm : Admissible G
  noFlow : ¬ HasFiveFlow G
  smaller : SmallerOK.{u, v} (Fintype.card V)

/-- Both ends of `e` lie in `X`. -/
def Inside (G : LoopMultigraph V E) (X : Finset V) (e : E) : Prop :=
  G.endAt e 0 ∈ X ∧ G.endAt e 1 ∈ X

/-- Some end of `e` lies in `X`. -/
def Meets (G : LoopMultigraph V E) (X : Finset V) (e : E) : Prop :=
  G.endAt e 0 ∈ X ∨ G.endAt e 1 ∈ X

instance (G : LoopMultigraph V E) (X : Finset V) : DecidablePred (Inside G X) := fun e ↦ by
  unfold Inside; infer_instance

instance (G : LoopMultigraph V E) (X : Finset V) : DecidablePred (Meets G X) := fun e ↦ by
  unfold Meets; infer_instance

/-- `X` contains a cycle: a nonempty even edge set with all ends in `X`, taken inside the edge
set `S`. -/
def HasCycleIn (G : LoopMultigraph V E) (S : Finset E) (X : Finset V) : Prop :=
  ∃ C : Finset E, C.Nonempty ∧ C ⊆ S ∧ G.IsEvenEdgeSet C ∧ ∀ e ∈ C, Inside G X e

/-- `X` contains a cycle of `G`. -/
def HasCycle (G : LoopMultigraph V E) (X : Finset V) : Prop := HasCycleIn G Finset.univ X

/-- Both shores of the cut `δ(X)` contain a cycle. -/
def IsCyclicCut (G : LoopMultigraph V E) (X : Finset V) : Prop :=
  HasCycle G X ∧ HasCycle G Xᶜ

/-- Every cut with a cycle on both shores has at least `d` edges. -/
def NoCyclicCutBelow (G : LoopMultigraph V E) (d : ℕ) : Prop :=
  ∀ X : Finset V, IsCyclicCut G X → d ≤ cutCard G X

/-- The edges of the cut `δ(X)`. -/
def ports (G : LoopMultigraph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter (Crosses G X)

/-- The number of edges of `S` in the cut `δ(X)`. -/
def crossCard (G : LoopMultigraph V E) (S : Finset E) (X : Finset V) : ℕ :=
  (S.filter (Crosses G X)).card

/-- The number of edges of `S` with both ends in `X`. -/
def insideCard (G : LoopMultigraph V E) (S : Finset E) (X : Finset V) : ℕ :=
  (S.filter (Inside G X)).card

/-- The end of a cut edge in `X`. -/
def innerEnd (G : LoopMultigraph V E) (X : Finset V) (e : E) : V :=
  if G.endAt e 0 ∈ X then G.endAt e 0 else G.endAt e 1

/-- The value of `x` on `e` in the direction leaving `X`. -/
def outVal (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5) (e : E) : ZMod 5 :=
  if G.endAt e 0 ∈ X then x e else -x e

/-- A nowhere-zero flow on the shore `X`: nonzero on the edges that meet `X`, zero elsewhere,
conserved at the vertices of `X`. -/
def IsShoreFlow (G : LoopMultigraph V E) (X : Finset V) (ψ : E → ZMod 5) : Prop :=
  (∀ e, Meets G X e → ψ e ≠ 0) ∧ (∀ e, ¬ Meets G X e → ψ e = 0) ∧ ∀ v ∈ X, div G ψ v = 0

/-- The shore `X` has a flow with the values `x` on the cut. -/
def Realizes (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5) : Prop :=
  ∃ ψ, IsShoreFlow G X ψ ∧ ∀ e ∈ ports G X, ψ e = x e

open Classical in
/-- The number of flows on the shore `X` with the values `x` on the cut. -/
noncomputable def shoreCount (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5) : ℕ :=
  (Finset.univ.filter fun ψ : E → ZMod 5 ↦
    IsShoreFlow G X ψ ∧ ∀ e ∈ ports G X, ψ e = x e).card

/-- Nonzero values on the cut whose outward sum vanishes. -/
def IsPortTuple (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5) : Prop :=
  (∀ e ∈ ports G X, x e ≠ 0) ∧ ∑ e ∈ ports G X, outVal G X x e = 0

/-- The properties of a shore of a cyclic cut used by the replacements. -/
structure GoodShore (G : LoopMultigraph V E) (X : Finset V) : Prop where
  conn : G.IsConnectedOn X
  noBridge : ∀ e, Inside G X e → ∀ c : V → Bool,
    (∀ f, f ≠ e → Inside G X f → c (G.endAt f 0) = c (G.endAt f 1)) →
      c (G.endAt e 0) = c (G.endAt e 1)
  distinct : ∀ e ∈ ports G X, ∀ e' ∈ ports G X, e ≠ e' → innerEnd G X e ≠ innerEnd G X e'
  large : (ports G X).card ≤ X.card

/-- The number of odd components of `F` contained in `X`. -/
noncomputable def fullOdd (G : LoopMultigraph V E) (F : Finset E) (X : Finset V) : ℕ :=
  ((oddComponents G F).filter fun K ↦ K ⊆ X).card

/-- Connected by a walk of edges of `F` inside `X`. -/
def InConn (G : LoopMultigraph V E) (F : Finset E) (X : Finset V) : V → V → Prop :=
  Relation.ReflTransGen fun a b ↦
    ∃ e ∈ F, Inside G X e ∧
      ((G.endAt e 0 = a ∧ G.endAt e 1 = b) ∨ (G.endAt e 0 = b ∧ G.endAt e 1 = a))

/-! ### Replacements -/

/-- The edges kept when the shore `Xᶜ` is replaced. -/
abbrev KeptEdge (G : LoopMultigraph V E) (X : Finset V) := {e : E // Meets G X e}

/-- Replace the shore `Xᶜ` by `k` new vertices and `j` new edges. The cut edge `e` is attached
to the new vertex `att e`; the new edge `n` joins `tree n 0` and `tree n 1`. -/
def capGraph (G : LoopMultigraph V E) (X : Finset V) {k j : ℕ} (att : E → Fin k)
    (tree : Fin j → Fin 2 → Fin k) :
    LoopMultigraph ({w : V // w ∈ X} ⊕ Fin k) (KeptEdge G X ⊕ Fin j) :=
  ⟨fun e i ↦ match e with
    | .inl e => if h : G.endAt e.1 i ∈ X then .inl ⟨_, h⟩ else .inr (att e.1)
    | .inr n => .inr (tree n i)⟩

/-- The edge set of the replaced graph given by `F` on the kept edges and by `J` on the new
edges. -/
def capFactor (G : LoopMultigraph V E) (X : Finset V) (F : Finset E) {j : ℕ}
    (J : Finset (Fin j)) : Finset (KeptEdge G X ⊕ Fin j) :=
  (Finset.univ.filter fun e : KeptEdge G X ↦ e.1 ∈ F).disjSum J

/-- All cut edges at one new vertex. -/
def att1 : E → Fin 1 := fun _ ↦ 0

/-- The cut edges of `S` at the first new vertex, the others at the second. -/
def att2 (S : Finset E) : E → Fin 2 := fun e ↦ if e ∈ S then 0 else 1

/-- The cut edges of `S` at the first new vertex, those of `T` at the third, the others at the
second. -/
def att3 (S T : Finset E) : E → Fin 3 := fun e ↦ if e ∈ S then 0 else if e ∈ T then 2 else 1

/-- No new edge. -/
def noTree {k : ℕ} : Fin 0 → Fin 2 → Fin k := fun n _ ↦ n.elim0

/-- One new edge joining the two new vertices. -/
def tree1 : Fin 1 → Fin 2 → Fin 2 := fun _ i ↦ i

/-- Two new edges forming a path on the three new vertices. -/
def tree2 : Fin 2 → Fin 2 → Fin 3 := fun n i ↦
  if n = 0 then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 2)

/-! ### The matching structure on the factor -/

/-- `N` is a matching inside `F` that misses at most one vertex of each component of `F`. -/
structure IsFrame (G : LoopMultigraph V E) (F N : Finset E) : Prop where
  sub : N ⊆ F
  matching : ∀ w, G.degreeIn N w ≤ 1
  one : ∀ a b, G.degreeIn N a = 0 → G.degreeIn N b = 0 → FConn G F a b → a = b

/-- The vertices missed by `N`. -/
def terminals (G : LoopMultigraph V E) (N : Finset E) : Finset V :=
  Finset.univ.filter fun w ↦ G.degreeIn N w = 0

/-- Adjacent in `G`. -/
def GAdj (G : LoopMultigraph V E) (a b : V) : Prop := FAdj G Finset.univ a b

/-- The vertices of degree zero in `F`. -/
def isolated (G : LoopMultigraph V E) (F : Finset E) : Finset V :=
  Finset.univ.filter fun w ↦ G.degreeIn F w = 0

/-- Girth at least six. -/
def Girth6 (G : LoopMultigraph V E) : Prop :=
  ∀ C : Finset E, C.Nonempty → G.IsEvenEdgeSet C → 6 ≤ C.card

/-- A sign on the vertices missed by `N`, zero elsewhere, with sum zero on every vertex set that
no edge outside `F \ N` leaves. -/
structure IsBalanced (G : LoopMultigraph V E) (F N : Finset E) (b : V → ℤ) : Prop where
  pm : ∀ w, G.degreeIn N w = 0 → b w = 1 ∨ b w = -1
  zero : ∀ w, G.degreeIn N w ≠ 0 → b w = 0
  closed : ∀ Y : Finset V, (∀ e, e ∉ F \ N → ¬ Crosses G Y e) → ∑ w ∈ Y, b w = 0

/-- A valuation with values `±1` controlled by the cut edges outside `F` and in `N`. -/
structure IsValuation (G : LoopMultigraph V E) (F N : Finset E) (b σ : V → ℤ) : Prop where
  pm : ∀ w, σ w = 1 ∨ σ w = -1
  outer : ∀ X : Finset V, |∑ w ∈ X, σ w| ≤ (crossCard G Fᶜ X : ℤ)
  inner : ∀ X : Finset V, |∑ w ∈ X, σ w - ∑ w ∈ X, b w| ≤ (crossCard G N X : ℤ)

/-- The form of a set violating the condition of the valuation lemma. -/
structure IsBadCut (G : LoopMultigraph V E) (F N : Finset E) (b : V → ℤ) (X : Finset V) :
    Prop where
  six : cutCard G X = 6
  outer : crossCard G Fᶜ X = 4
  inner : crossCard G N X = 2
  rest : crossCard G (F \ N) X = 0
  two : |∑ w ∈ X, b w| = 2


/-! ### Counting with prescribed divergence -/

open Classical in
/-- The number of edge functions supported on `T` with divergence `δ` on `X`. -/
noncomputable def demandCount (G : LoopMultigraph V E) (X : Finset V) (T : Finset E)
    (δ : V → ZMod 5) : ℕ :=
  (Finset.univ.filter fun ψ : E → ZMod 5 ↦
    (∀ e, e ∉ T → ψ e = 0) ∧ ∀ w ∈ X, div G ψ w = δ w).card

/-- No edge of `T` leaves `Y`. -/
def IsClosedFor (G : LoopMultigraph V E) (T : Finset E) (Y : Finset V) : Prop :=
  ∀ e ∈ T, ¬ Crosses G Y e

/-- `δ` sums to zero on every subset of `X` that no edge of `T` leaves. -/
def IsBalancedFor (G : LoopMultigraph V E) (X : Finset V) (T : Finset E) (δ : V → ZMod 5) :
    Prop :=
  ∀ Y ⊆ X, IsClosedFor G T Y → ∑ w ∈ Y, δ w = 0

/-! ### Cuts in a minimum counterexample -/

/-- A cut of `d` edges with a cycle on both shores in a minimum counterexample without smaller
such cuts, and an even subgraph with at most four odd components. -/
structure CutCtx (G : LoopMultigraph V E) (F : Finset E) (X : Finset V) (d : ℕ) : Prop where
  min : MinCounter G
  below : NoCyclicCutBelow G d
  cyclic : IsCyclicCut G X
  card : cutCard G X = d
  even : G.IsEvenEdgeSet F
  odd : (oddComponents G F).card ≤ 4

/-- The cut edges in `F`. -/
def fports (G : LoopMultigraph V E) (F : Finset E) (X : Finset V) : Finset E :=
  (ports G X).filter fun e ↦ e ∈ F

/-- Some flow on the shore `X` has opposite values on the cut edges `p`, `q`. -/
def RealizesPair (G : LoopMultigraph V E) (X : Finset V) (p q : E) : Prop :=
  ∃ x, Realizes G X x ∧ outVal G X x p + outVal G X x q = 0

/-- Some flow on the shore `X` has values on the cut edges `p`, `q` that are not opposite. -/
def RealizesApart (G : LoopMultigraph V E) (X : Finset V) (p q : E) : Prop :=
  ∃ x, Realizes G X x ∧ outVal G X x p + outVal G X x q ≠ 0

/-- A union of components of `F \ N` with one vertex missed by `N` and a cut of at most five
edges. -/
structure IsCorner (G : LoopMultigraph V E) (F N : Finset E) (Q : Finset V) : Prop where
  closed : crossCard G (F \ N) Q = 0
  one : (terminals G N ∩ Q).card = 1
  small : cutCard G Q ≤ 5

/-- The neighbours on the circuits of the vertices missed by `N`, and these vertices themselves,
are not adjacent to a vertex outside the circuits. -/
def Avoiding (G : LoopMultigraph V E) (F N : Finset E) : Prop :=
  ∀ x a b, G.degreeIn F x = 0 → G.degreeIn N a = 0 → G.degreeIn F a = 2 →
    (b = a ∨ FAdj G F a b) → ¬ GAdj G x b

end Cuts

end FiveFlowOddness
end GraphPuzzles
