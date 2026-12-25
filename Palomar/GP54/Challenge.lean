module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Graph Puzzles V.4 — Golden inequalities and snark flow polynomials

For finite bridgeless cubic multigraphs, the lower golden inequality of Agol and Krushkal
holds with equality exactly for planar graphs. The conjugate identity also characterises
planarity, both with and without an absolute value. The upper golden inequality remains open.
The deduction of strictness for snarks takes the four-colour theorem in Tait's form as an
explicit hypothesis. The other results here do not need that hypothesis.

For every finite cubic multigraph without a proper three-edge-colouring, Royle's divisor
240 at zero and the divisor 1680 at eight are both optimal. We also count the covering
three-dimensional subspaces of the binary cycle space.

We characterise the polynomial by its values on orders of finite abelian groups and prove
existence and uniqueness. Planarity has its combinatorial meaning via rotation systems
of genus zero. The statement makes no appeal to a formalisation of topological embeddings.
-/

@[expose] public section

namespace GraphPuzzles

/-- The field with two elements. -/
abbrev F₂ := ZMod 2

/-- Edge colours come from the three nonzero elements of this group. -/
abbrev Color := F₂ × F₂

/-- A finite multigraph with two labelled ends per edge. Loops and parallel edges are allowed. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The vertex of a half-edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- The incidences at a vertex. A loop contributes both of its ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counts incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

/-- Proper three-edge-colouring after deleting vertices in `S`. Here `S = ∅`, so every edge
has a nonzero colour and incidences at each vertex have pairwise distinct colours. -/
def ProperOff (H : LoopMultigraph V E) (S : Finset V) (g : E → Color) : Prop :=
  (∀ e, (∀ i, H.endAt e i ∉ S) → g e ≠ 0) ∧
  ∀ v, v ∉ S → ∀ h₁ h₂ : H.halfEdgesAt v,
    (∀ i, H.endAt h₁.1.1 i ∉ S) → (∀ i, H.endAt h₂.1.1 i ∉ S) →
      g h₁.1.1 = g h₂.1.1 → h₁ = h₂

end LoopMultigraph

namespace Planarity

open LoopMultigraph Equiv Relation

universe u v

variable {V : Type u} {E : Type v}

/-- Number of permutation cycles, including fixed points. -/
noncomputable def numCycles {D : Type*} (π : Perm D) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid π))

/-- The involution exchanging the two ends of each edge. -/
def endFlip (E : Type v) : Perm (HalfEdge E) where
  toFun h := (h.1, Fin.rev h.2)
  invFun h := (h.1, Fin.rev h.2)
  left_inv h := by simp
  right_inv h := by simp

variable [Fintype V] [Fintype E]

/-- A permutation giving one cyclic order of the incidences at each nonisolated vertex. -/
structure RotationSystem (G : LoopMultigraph V E) where
  rot : Perm (HalfEdge E)
  vertex_rot : ∀ h, G.vertex (rot h) = G.vertex h
  sameCycle : ∀ h h', G.vertex h = G.vertex h' → rot.SameCycle h h'

/-- An isolated vertex has no incident half-edges. -/
def IsIsolated (G : LoopMultigraph V E) (w : V) : Prop :=
  ∀ h : HalfEdge E, G.vertex h ≠ w

/-- Number of isolated vertices. -/
noncomputable def numIsolated (G : LoopMultigraph V E) : ℕ :=
  Nat.card {w // IsIsolated G w}

/-- Faces come from crossing an edge then turning to the next half-edge in the rotation.
An isolated vertex contributes one face. -/
noncomputable def RotationSystem.numFaces {G : LoopMultigraph V E} (ρ : RotationSystem G) : ℕ :=
  numCycles (ρ.rot * endFlip E) + numIsolated G

end Planarity

namespace FlowPolynomial

open Polynomial

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Value of an integer polynomial at a real argument. -/
noncomputable def evR (P : Polynomial ℤ) (x : ℝ) : ℝ := aeval x P

end FlowPolynomial

namespace GP54

open FlowPolynomial

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A graph is bridgeless if no two-colouring of its vertices cuts just one edge. -/
def Bridgeless (G : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) →
    c (G.endAt e 0) = c (G.endAt e 1)

/-- The components are the classes of the equivalence relation generated by adjacency. -/
noncomputable def components (G : LoopMultigraph V E) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid
    (fun x y : V ↦ ∃ e, G.endAt e 0 = x ∧ G.endAt e 1 = y)))

/-- Euler's formula for a rotation system on a separate sphere for each component. -/
def Planar (G : LoopMultigraph V E) : Prop :=
  ∃ ρ : Planarity.RotationSystem G,
    (Fintype.card V : ℤ) - Fintype.card E + ρ.numFaces = 2 * components G

/-- Kirchhoff's conservation law at each vertex, orienting each edge from end 0 to end 1. -/
def Conserved {A : Type} [AddCommGroup A] (G : LoopMultigraph V E) (f : E → A) : Prop :=
  ∀ x, (∑ e, ((if G.endAt e 1 = x then f e else 0) - (if G.endAt e 0 = x then f e else 0))) = 0

/-- Number of nowhere-zero flows over a finite abelian group. -/
noncomputable def flowCount (A : Type) [AddCommGroup A] (G : LoopMultigraph V E) : ℕ :=
  Nat.card {f : E → A // Conserved G f ∧ ∀ e, f e ≠ 0}

/-- The flow polynomial counts nowhere-zero flows over each finite abelian group by its order. -/
def IsFlowPolynomial (G : LoopMultigraph V E) (P : Polynomial ℤ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A], P.eval (Nat.card A : ℤ) = flowCount A G

/-- An integer dividing every value at `k` for cubic multigraphs without a proper
three-edge-colouring. Finite vertex and edge sets in `Type` suffice to witness optimality. -/
def CommonDivisor (n k : ℤ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → (¬ ∃ g : E → Color, G.ProperOff ∅ g) →
      ∀ P : Polynomial ℤ, IsFlowPolynomial G P → n ∣ P.eval k

/-- Three-dimensional subspaces of binary flows whose supports together cover every edge. -/
def Covers (G : LoopMultigraph V E) (W : Submodule F₂ (E → F₂)) : Prop :=
  (∀ w ∈ W, Conserved G w) ∧ Module.finrank F₂ W = 3 ∧ ∀ e, ∃ w ∈ W, w e ≠ 0

/-- Every finite multigraph has a unique flow polynomial with integer coefficients. -/
theorem flow_polynomial (G : LoopMultigraph V E) :
    ∃! P : Polynomial ℤ, IsFlowPolynomial G P := by sorry

/-- Lower golden inequality of Agol and Krushkal, including the characterisation of equality. -/
theorem theorem_golden (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : Bridgeless G) (P : Polynomial ℤ) (hP : IsFlowPolynomial G P) :
    evR P (2 - phi) ^ 2 ≤ (-phi) ^ Fintype.card E * evR P (3 - phi) ∧
      ((-phi) ^ Fintype.card E * evR P (3 - phi) = evR P (2 - phi) ^ 2 ↔
        Planar G) := by sorry

/-- The strict case for graphs with no proper three-edge-colouring, conditional on Tait's
form of the four-colour theorem. -/
theorem strict_of_tait
    (h4 : ∀ (V' : Type u) (E' : Type v) [Fintype V'] [Fintype E']
      [DecidableEq V'] [DecidableEq E'] (H : LoopMultigraph V' E'),
      (∀ w, H.degree w = 3) → Bridgeless H → Planar H →
        ∃ g : E' → Color, H.ProperOff ∅ g)
    (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3) (hb : Bridgeless G)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) (P : Polynomial ℤ) (hP : IsFlowPolynomial G P) :
    evR P (2 - phi) ^ 2 < (-phi) ^ Fintype.card E * evR P (3 - phi) := by sorry

/-- Equality in the conjectured upper golden inequality characterises planar graphs.
The absolute-value form gives the same characterisation. -/
theorem corollary_conjugate_eq (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : Bridgeless G) (P : Polynomial ℤ) (hP : IsFlowPolynomial G P) :
    (evR P (phi + 2) = phi ^ Fintype.card E * evR P (phi + 1) ^ 2 ↔ Planar G) ∧
      (|evR P (phi + 2)| = phi ^ Fintype.card E * evR P (phi + 1) ^ 2 ↔
        Planar G) := by sorry

/-- Royle's conjecture for all cubic multigraphs without a proper three-edge-colouring. -/
theorem theorem_240 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) (P : Polynomial ℤ) (hP : IsFlowPolynomial G P) :
    (240 : ℤ) ∣ P.eval 0 := by sorry

/-- Divisibility at eight under the same hypothesis. -/
theorem corollary_1680 (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) (P : Polynomial ℤ) (hP : IsFlowPolynomial G P) :
    (1680 : ℤ) ∣ P.eval 8 := by sorry

/-- No larger positive divisor works for every such graph at either argument. -/
theorem optimal_divisors (n : ℤ) :
    (CommonDivisor n 0 → n ∣ 240) ∧ (CommonDivisor n 8 → n ∣ 1680) := by sorry

/-- Each covering subspace accounts for 168 flows over the elementary abelian group of order
eight, one per ordered basis. The number of these subspaces is divisible by ten. -/
theorem covering_subspaces (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hnc : ¬ ∃ g : E → Color, G.ProperOff ∅ g) (P : Polynomial ℤ) (hP : IsFlowPolynomial G P) :
    P.eval 8 = 168 * Nat.card {W : Submodule F₂ (E → F₂) // Covers G W} ∧
      10 ∣ Nat.card {W : Submodule F₂ (E → F₂) // Covers G W} := by sorry

end GP54
end GraphPuzzles
