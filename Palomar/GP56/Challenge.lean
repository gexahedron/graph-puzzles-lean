module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Relation

/-!
# Graph Puzzles V.6 — Nowhere-zero 5-flows on cubic graphs of weak oddness at most four

We compare Theorem 1.1, Corollary 1.2 and Proposition 5.1. Graphs are finite,
possibly disconnected, with loops and parallel edges allowed. A loop contributes
two to the degree. A bridge is an edge that forms a cut by itself.

An even factor is a spanning subgraph with all degrees even. In a cubic graph its
components are circuits and isolated vertices. Weak oddness is the minimum number
of odd-order components over all even factors. Ordinary oddness uses only
2-factors. We exhibit each bound by taking a factor witnessing it as input.

The reference direction of an edge runs from end 0 to end 1. A negative value
reverses this direction, so a signed integer flow of absolute values one to four
gives a nowhere-zero 5-flow in the paper's sense.

Proposition 5.1 is the cut reduction for a hypothetical smallest counterexample
within this class. The unrestricted 5-flow conjecture is outside the comparison.
-/

@[expose] public section

namespace GraphPuzzles

/-- A finite multigraph with two numbered ends per edge. The ends may coincide. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The vertex of a half-edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- Half-edges incident with a vertex. A loop contributes both of its numbered ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

/-- A vertex has finitely many incident half-edges. -/
instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

universe u_5 u_6

variable {V : Type u_5} {E : Type u_6} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)

/-- The degree in an edge set counts the ends at `v`, including both ends of a loop. -/
def degreeIn (F : Finset E) (v : V) : ℕ :=
  ((F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ G.endAt h.1 h.2 = v).card

end LoopMultigraph

namespace LoopMultigraph

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

-- Name the separate proofs used for numerals in Fin 2 in the source modules.
section
set_option linter.auxLemma false
theorem IsBridgeless._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsBridgeless._proof_1

/-- The ends of every edge receive the same colour under every two-colouring
constant along the other edges. Loops satisfy this condition automatically. -/
def IsBridgeless (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)

end

end LoopMultigraph

namespace SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

section Divergence

variable (G : LoopMultigraph V E)

set_option linter.auxLemma false
theorem div._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] div._proof_1

/-- The divergence (outflow minus inflow) of an edge function at a vertex, for the reference
orientation `endAt e 0 → endAt e 1`. -/
def div {A : Type*} [AddCommGroup A] (f : E → A) (v : V) : A :=
  (∑ e, if G.endAt e 0 = v then f e else 0) - ∑ e, if G.endAt e 1 = v then f e else 0

/-- A flow is an edge function of divergence zero at every vertex. -/
def IsFlow {A : Type*} [AddCommGroup A] (f : E → A) : Prop := ∀ v, div G f v = 0

end Divergence
end SixFlow

namespace SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E)

set_option linter.auxLemma false
theorem Crosses._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] Crosses._proof_1

/-- The edge `f` has exactly one end in `Y`. -/
def Crosses (Y : Finset V) (f : E) : Prop :=
  (G.endAt f 0 ∈ Y ∧ G.endAt f 1 ∉ Y) ∨ (G.endAt f 0 ∉ Y ∧ G.endAt f 1 ∈ Y)

instance (Y : Finset V) : DecidablePred (Crosses G Y) := fun f ↦ by
  unfold Crosses; infer_instance

/-- The number of edges of the cut `δ(Y)`. -/
def cutCard (Y : Finset V) : ℕ := (Finset.univ.filter (Crosses G Y)).card

end SixFlow

namespace FiveFlowOddness

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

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

end FiveFlowOddness
end GraphPuzzles

namespace GraphPuzzles.FiveFlowOddness.GP56

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A shore contains a circuit if it supports a nonempty even edge set.
In a cubic graph every nontrivial component of this edge set is a circuit. -/
def ContainsCircuit (G : LoopMultigraph V E) (X : Finset V) : Prop :=
  ∃ C : Finset E, C.Nonempty ∧ (∀ v, Even (G.degreeIn C v)) ∧
    ∀ e ∈ C, ∀ i, G.endAt e i ∈ X

/-- **Theorem 1.1.** An even factor with at most four odd-order components suffices
for a nowhere-zero 5-flow. Isolated vertices of the factor count individually. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : ∀ v, Even (G.degreeIn F v)) (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 := by sorry

/-- **Corollary 1.2.** A 2-factor with at most four odd circuits also suffices. -/
theorem corollary_1_2 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : ∀ v, G.degreeIn F v = 2) (hodd : (oddComponents G F).card ≤ 4) :
    ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5 := by sorry

/-- **Proposition 5.1.** Suppose a counterexample has the fewest vertices among all
graphs satisfying the hypotheses of Theorem 1.1 and lacking a nowhere-zero 5-flow.
Every cut with a circuit on each shore has at least six edges. -/
theorem proposition_5_1 (G : LoopMultigraph V E) (hb : G.IsBridgeless) (h3 : ∀ v, G.degree v = 3)
    (F : Finset E) (hF : ∀ v, Even (G.degreeIn F v)) (hodd : (oddComponents G F).card ≤ 4)
    (hno : ¬ ∃ φ : E → ℤ, IsFlow G φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5)
    (hsmall : ∀ (V' : Type u) (E' : Type v) [Fintype V'] [Fintype E']
      [DecidableEq V'] [DecidableEq E'] (G' : LoopMultigraph V' E'),
      Fintype.card V' < Fintype.card V → G'.IsBridgeless → (∀ v, G'.degree v = 3) →
        ∀ F' : Finset E', (∀ v, Even (G'.degreeIn F' v)) → (oddComponents G' F').card ≤ 4 →
          ∃ φ : E' → ℤ, IsFlow G' φ ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 5)
    (X : Finset V) (hX : ContainsCircuit G X) (hY : ContainsCircuit G Xᶜ) :
    6 ≤ cutCard G X := by sorry

end GraphPuzzles.FiveFlowOddness.GP56
