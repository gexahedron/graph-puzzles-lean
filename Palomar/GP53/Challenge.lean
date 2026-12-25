module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Set.Function
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Graph Puzzles V.3 · Every bridgeless cubic graph has a proper ℤ₃ × ℤ₃-colouring

Theorem 1.1 gives the ℤ₃ × ℤ₃ case of the group-colouring conjecture of Máčajová, Raspaud
and Škoviera. A single colour belongs to each edge. At a vertex the three colours must
be non-zero and pairwise distinct and their unsigned sum must vanish. The graph may be
disconnected and have parallel edges. A loop contributes twice to the degree. The
Möbius–Kantor formulation follows because the triples that meet the colour rule are the
eight affine lines avoiding the origin.

Theorem 1.2 classifies the nonempty subsets of these lines by their omitted lines, including
the exact counts. In (iii) the proof needs only the common point hypothesis. Corollary 4.3
characterises when a fixed colouring of a cubic graph without a three-edge-colouring
transfers to each of three other groups. Maps on colours are total on the ambient point
set and only their restrictions to used points matter. This comparison covers the two
theorems, the Möbius–Kantor equivalence and the transfer corollary. It leaves the auxiliary
lemmas in the proof development. Existence for each of the other three groups in general
remains outside the claim.
-/

@[expose] public section

namespace GraphPuzzles

/-- A finite multigraph with two numbered ends per edge. Loops and parallel edges are allowed. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The vertex incident with a given half-edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- Half-edges incident with a vertex. A loop contributes both of its numbered ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

end

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- The ends of every edge receive the same colour under every two-colouring
constant along the other edges. Loops satisfy this condition automatically. -/
def IsBridgeless (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)

end LoopMultigraph
end GraphPuzzles

namespace GraphPuzzles.GroupColourings

open scoped BigOperators

section General

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

set_option linter.unusedSectionVars false

/-- The points covered by a family of blocks. -/
def pointsOf (S : Finset (Finset P)) : Finset P := S.biUnion id

/-- On each block of `S`, `φ` takes distinct non-zero values with sum zero.
For three-point blocks this defines a homomorphism to `C(A)`. -/
def IsHomToC (A : Type*) [AddCommGroup A] (S : Finset (Finset P)) (φ : P → A) : Prop :=
  ∀ b ∈ S, (∀ y ∈ b, ∀ z ∈ b, φ y = φ z → y = z) ∧ (∀ y ∈ b, φ y ≠ 0) ∧ ∑ y ∈ b, φ y = 0

/-- A homomorphism carries each block of `S` onto some block of `T`. -/
def IsHom (S : Finset (Finset P)) (T : Finset (Finset Q)) (φ : P → Q) : Prop :=
  ∀ b ∈ S, b.image φ ∈ T

/-- The configuration `I` with three points and one block. Its colourings are the
3-edge-colourings. -/
def configI : Finset (Finset (Fin 3)) := {Finset.univ}

/-- A non-empty configuration is of class 1 if it admits a homomorphism to `I`. -/
def IsClassOne (S : Finset (Finset P)) : Prop :=
  S.Nonempty ∧ ∃ φ : P → Fin 3, IsHom S configI φ

/-- A non-empty configuration is of class 2 if it admits no homomorphism to `I`. -/
def IsClassTwo (S : Finset (Finset P)) : Prop :=
  S.Nonempty ∧ ¬ ∃ φ : P → Fin 3, IsHom S configI φ

/-- An isomorphism is a bijection between the covered points that carries the
blocks of `S` onto the blocks of `T`. -/
def IsIso (S : Finset (Finset P)) (T : Finset (Finset Q)) : Prop :=
  ∃ φ : P → Q, Set.BijOn φ (pointsOf S : Set P) (pointsOf T : Set Q) ∧
    S.image (Finset.image φ) = T

end General

/-- Points of the affine plane `AG(2,3)`, the group `ℤ₃ × ℤ₃`. -/
abbrev Pt := ZMod 3 × ZMod 3

/-- The eight blocks of `C(ℤ₃ × ℤ₃)`, the lines of `AG(2,3)` that avoid the origin. The pairs
`{0,1}`, `{2,3}`, `{4,5}`, `{6,7}` are the parallel pairs, parallel to the lines `y = 0`,
`x = 0`, `x = y` and `x = -y` through the origin. -/
def blk : Fin 8 → Finset Pt
  | 0 => {(0, 1), (1, 1), (2, 1)}
  | 1 => {(0, 2), (1, 2), (2, 2)}
  | 2 => {(1, 0), (1, 1), (1, 2)}
  | 3 => {(2, 0), (2, 1), (2, 2)}
  | 4 => {(1, 0), (2, 1), (0, 2)}
  | 5 => {(2, 0), (0, 1), (1, 2)}
  | 6 => {(1, 0), (0, 1), (2, 2)}
  | 7 => {(2, 0), (0, 2), (1, 1)}

/-- The blocks of `C(ℤ₃ × ℤ₃)`. -/
def C33 : Finset (Finset Pt) := Finset.univ.image blk

/-- A parallel pair consists of two disjoint blocks in `O`. -/
def HasParallelPair (O : Finset (Finset Pt)) : Prop := ∃ b ∈ O, ∃ b' ∈ O, Disjoint b b'

/-- A triangle consists of three distinct blocks meeting pairwise with no common point. -/
def IsTriangle (b₁ b₂ b₃ : Finset Pt) : Prop :=
  b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧ ¬ Disjoint b₁ b₂ ∧ ¬ Disjoint b₁ b₃ ∧ ¬ Disjoint b₂ b₃ ∧
    b₁ ∩ b₂ ∩ b₃ = ∅

/-- `O` contains a triangle. -/
def HasTriangle (O : Finset (Finset Pt)) : Prop :=
  ∃ b₁ ∈ O, ∃ b₂ ∈ O, ∃ b₃ ∈ O, IsTriangle b₁ b₂ b₃

/-- All blocks of `O` pass through a common point of `ℤ₃² \ {0}`. -/
def HasCommonPoint (O : Finset (Finset Pt)) : Prop := ∃ x : Pt, x ≠ 0 ∧ ∀ b ∈ O, x ∈ b

/-- The blocks missing `x` form `𝓜ₓ`. For non-zero `x` there are five. -/
def Mx (x : Pt) : Finset (Finset Pt) := C33.filter fun b ↦ x ∉ b

instance : DecidablePred HasParallelPair := fun O ↦ by unfold HasParallelPair; infer_instance
instance (b₁ b₂ b₃ : Finset Pt) : Decidable (IsTriangle b₁ b₂ b₃) := by
  unfold IsTriangle; infer_instance
instance : DecidablePred HasTriangle := fun O ↦ by unfold HasTriangle; infer_instance
instance : DecidablePred HasCommonPoint := fun O ↦ by unfold HasCommonPoint; infer_instance

/-- The ambient vector space whose non-zero elements are the points of the Fano plane. -/
abbrev Fano := Fin 3 → ZMod 2

/-- `F₄` consists of the three Fano lines through `e₀` and the line through `e₁, e₂`. -/
def F4 : Finset (Finset Fano) :=
  {{![1, 0, 0], ![0, 1, 0], ![1, 1, 0]}, {![1, 0, 0], ![0, 0, 1], ![1, 0, 1]},
    {![1, 0, 0], ![0, 1, 1], ![1, 1, 1]}, {![0, 1, 0], ![0, 0, 1], ![0, 1, 1]}}

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Each edge has a non-zero colour. The colours at any vertex are distinct and sum to zero. -/
def IsProperColouring {A : Type*} [AddCommGroup A] (G : LoopMultigraph V E) (c : E → A) :
    Prop :=
  (∀ e, c e ≠ 0) ∧ (∀ v, ∑ h : G.halfEdgesAt v, c h.1.1 = 0) ∧
    ∀ v (h₁ h₂ : G.halfEdgesAt v), c h₁.1.1 = c h₂.1.1 → h₁ = h₂

/-- The half-edges at each vertex have distinct colours forming a block of `B`. -/
def IsConfigColouring {P : Type*} [DecidableEq P] (G : LoopMultigraph V E)
    (B : Finset (Finset P)) (c : E → P) : Prop :=
  ∀ v, Function.Injective (fun h : G.halfEdgesAt v ↦ c h.1.1) ∧
    Finset.univ.image (fun h : G.halfEdgesAt v ↦ c h.1.1) ∈ B

/-- The colours at a vertex. -/
def colourSet {P : Type*} [DecidableEq P] (G : LoopMultigraph V E) (c : E → P) (v : V) :
    Finset P :=
  Finset.univ.image fun h : G.halfEdgesAt v ↦ c h.1.1

/-- A three-edge-colouring gives all three colours at every vertex of a cubic graph. -/
def IsThreeEdgeColourable (G : LoopMultigraph V E) : Prop :=
  ∃ c : E → Fin 3, IsConfigColouring G configI c

/-- Each vertex contributes its set of incident colours to the family of used blocks. -/
def usedBlocks {P : Type*} [DecidableEq P] (G : LoopMultigraph V E) (c : E → P) :
    Finset (Finset P) :=
  Finset.univ.image (colourSet G c)

end GraphPuzzles.GroupColourings

namespace GraphPuzzles.Palomar.GP53

open GraphPuzzles.GroupColourings

/-- The five lines `B₁, …, B₅` of Theorem 1.2 in the numbering of `blk`. -/
def A5 : Finset (Finset Pt) := {blk 2, blk 0, blk 1, blk 5, blk 7}

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem 1.1.** Every bridgeless cubic graph admits a proper `ℤ₃ × ℤ₃`-colouring. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∃ c : E → ZMod 3 × ZMod 3, IsProperColouring G c := by sorry

/-- **Section 1, the Möbius–Kantor configuration.**  The proper `ℤ₃ × ℤ₃`-colourings of a cubic
graph are exactly its colourings by `C(ℤ₃ × ℤ₃)`, the Möbius–Kantor configuration `8₃`. -/
theorem properColouring_iff_mobiusKantor (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) (c : E → ZMod 3 × ZMod 3) :
    IsProperColouring G c ↔ IsConfigColouring G C33 c := by sorry

/-- **Theorem 1.2 (i).** A non-empty subconfiguration `𝓢` of
`C(ℤ₃ × ℤ₃)` is of class `1` if and only if the set `𝓞` of omitted blocks contains a parallel
pair. -/
theorem theorem_1_2_i {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (hne : S.Nonempty) : IsClassOne S ↔ HasParallelPair (C33 \ S) := by sorry

/-- **Theorem 1.2 (ii).** In class 2, the omitted lines either share a non-zero point
or contain a triangle. These cases are mutually exclusive. -/
theorem theorem_1_2_ii {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (h2 : IsClassTwo S) : Xor (HasCommonPoint (C33 \ S)) (HasTriangle (C33 \ S)) := by sorry

/-- **Theorem 1.2 (iii).**  If all blocks of `𝓞` pass through `x ≠ 0`, then `𝓜ₓ ⊆ 𝓢`, and `𝓢`
admits no homomorphism to `C(A)` whenever `A` has no element of order `3`. -/
theorem theorem_1_2_iii {S : Finset (Finset (ZMod 3 × ZMod 3))} {x : ZMod 3 × ZMod 3}
    (hx0 : x ≠ 0) (hx : ∀ b ∈ C33 \ S, x ∈ b) :
    Mx x ⊆ S ∧ ∀ (A : Type) [AddCommGroup A], (∀ a : A, addOrderOf a ≠ 3) →
      ¬ ∃ φ : ZMod 3 × ZMod 3 → A, IsHomToC A S φ := by sorry

/-- **Theorem 1.2 (iii), "in particular".**  No homomorphism to `C(ℤ₄ × ℤ₂)`, `C(ℤ₁₀)` or
`C(ℤ₁₁)`. -/
theorem theorem_1_2_iii_groups {S : Finset (Finset (ZMod 3 × ZMod 3))} {x : ZMod 3 × ZMod 3}
    (hx0 : x ≠ 0) (hx : ∀ b ∈ C33 \ S, x ∈ b) :
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 11, IsHomToC (ZMod 11) S φ) := by sorry

/-- **Theorem 1.2 (iv).**  If `𝓢` is of class `2` and `𝓞` contains a triangle, then `𝓢` is
isomorphic to `A₅` or to `F₄`, according as it has five or four blocks, and it admits
homomorphisms to each of `C(ℤ₄ × ℤ₂)`, `C(ℤ₁₀)` and `C(ℤ₁₁)`. -/
theorem theorem_1_2_iv {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (h2 : IsClassTwo S) (htri : HasTriangle (C33 \ S)) :
    ((S.card = 5 ∧ IsIso S A5) ∨ (S.card = 4 ∧ IsIso S F4)) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 11, IsHomToC (ZMod 11) S φ) := by sorry

/-- **Theorem 1.2, counts.** Of 255 possible sets of omitted lines, 174 contain a parallel pair.
Of the other 81, exactly 41 share a point (the empty set, 8 singletons, 24 pairs and 8 triples).
The other 40 consist of 24 triangles and 16 four-line families containing a triangle. -/
theorem theorem_1_2_counts :
    (C33.powerset.erase C33).card = 255 ∧
    ((C33.powerset.erase C33).filter HasParallelPair).card = 174 ∧
    ((C33.powerset.erase C33).filter fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O).card = 41 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 0).card = 1 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 1).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 2).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 3).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O).card = 40 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 3 ∧ HasTriangle O).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 4 ∧ HasTriangle O).card = 16 := by sorry

/-- **Corollary 4.3.**  Let `c` be a proper `ℤ₃ × ℤ₃`-colouring of a cubic graph
that is not `3`-edge-colourable, and let `𝓞` be the set of blocks of `C(ℤ₃ × ℤ₃)` that are not
the set of colours at any vertex.  For `A = ℤ₄ × ℤ₂`, `ℤ₁₀`, `ℤ₁₁`, a mapping `ψ` of the colours
with `ψ ∘ c` a proper `A`-colouring exists if and only if `𝓞` contains a triangle. -/
theorem corollary_4_3 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hn : ¬ IsThreeEdgeColourable G) {c : E → ZMod 3 × ZMod 3} (hc : IsProperColouring G c) :
    ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 10, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 11, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) := by sorry

end GraphPuzzles.Palomar.GP53
