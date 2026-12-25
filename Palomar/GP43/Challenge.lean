module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets

/-!
# Unrealisable colour sets of cubic 6-poles and non-removable hexagons in snarks

Graph Puzzles IV.3, Theorems 1.1 and 1.4 and the defect criterion from Corollary 1.5.
The first theorem excludes five candidate boundary colour sets for ordered cubic six-poles.
The second shows that every non-removable six-cycle in a snark is a core hexagon, answering
Problem 7.9 of Karabáš, Máčajová, Nedela and Škoviera (2024). The criterion characterises
critical snarks of defect three. Section 5's catalogue reduction lies outside this comparison.
-/

@[expose] public section

namespace GraphPuzzles

/-- The two-element field. -/
abbrev F₂ := ZMod 2
/-- The three edge colours are the nonzero elements of this group. -/
abbrev Color := F₂ × F₂

/-- A finite multigraph with labelled vertices, edges and two numbered ends per edge. -/
structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph
section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- An edge with a choice of one of its two ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2
/-- The vertex incident with the chosen end. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2
/-- The incidences at a vertex, counting both ends of a loop. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) := {h : HalfEdge E // G.vertex h = v}
instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ := Fintype.card (G.halfEdgesAt v)

section
universe u_5 u_6
variable {V : Type u_5} {E : Type u_6} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : LoopMultigraph V E)
/-- Degree in the subgraph on edge set F. -/
def degreeIn (F : Finset E) (v : V) : ℕ :=
  ((F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun h ↦ G.endAt h.1 h.2 = v).card
end

/-- Proper three-edge-colouring after deleting vertices S. Values on deleted edges are ignored. -/
def ProperOff (H : LoopMultigraph V E) (S : Finset V) (g : E → Color) : Prop :=
  (∀ e, (∀ i, H.endAt e i ∉ S) → g e ≠ 0) ∧
  ∀ v, v ∉ S → ∀ h₁ h₂ : H.halfEdgesAt v,
    (∀ i, H.endAt h₁.1.1 i ∉ S) → (∀ i, H.endAt h₂.1.1 i ∉ S) →
      g h₁.1.1 = g h₂.1.1 → h₁ = h₂
end
section
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- No nontrivial vertex bipartition has an empty cut. -/
def IsConnected (H : LoopMultigraph V E) : Prop :=
  ∀ c : V → Bool, (∀ e, c (H.endAt e 0) = c (H.endAt e 1)) → ∀ u w, c u = c w

-- Each source module synthesises its own proof for numerals in Fin 2.
-- Name the proofs separately here to preserve the same terms in one file.
section
set_option linter.auxLemma false
theorem IsBridgeless._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsBridgeless._proof_1
/-- No vertex bipartition cuts just one edge. -/
def IsBridgeless (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)
end

/-- A snark without girth or cyclic-connectivity restrictions. -/
structure IsSnark (H : LoopMultigraph V E) : Prop where
  connected : H.IsConnected
  bridgeless : H.IsBridgeless
  loopless : ∀ e, H.endAt e 0 ≠ H.endAt e 1
  cubic : ∀ v, H.degree v = 3
  notColourable : ¬ ∃ g : E → Color, H.ProperOff ∅ g
end

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section
set_option linter.auxLemma false
theorem IsCritical._proof_1 : @NeZero ℕ Zero.ofOfNat0 (1 + 1) := @Nat.instNeZeroSucc 1
attribute [local instance] IsCritical._proof_1
/-- Deleting any two adjacent vertices leaves a three-edge-colourable graph. -/
def IsCritical (H : LoopMultigraph V E) : Prop :=
  ∀ e : E, ∃ g : E → Color, H.ProperOff {H.endAt e 0, H.endAt e 1} g
end

/-- A perfect matching meets every vertex exactly once. -/
def IsPerfectMatching (H : LoopMultigraph V E) (M : Finset E) : Prop :=
  ∀ v, H.degreeIn M v = 1

variable {H : LoopMultigraph V E}

/-- Three indexed perfect matchings. Repetitions are allowed. -/
structure MatchingTriple (H : LoopMultigraph V E) where
  matching : Fin 3 → Finset E
  perfect : ∀ i, H.IsPerfectMatching (matching i)

namespace MatchingTriple
variable (M : H.MatchingTriple)

/-- How many of the three indexed matchings contain an edge. -/
def multiplicity (e : E) : ℕ := (Finset.univ.filter fun i ↦ e ∈ M.matching i).card
/-- The edges covered exactly `n` times. -/
def edgesOfMultiplicity (n : ℕ) : Finset E := Finset.univ.filter fun e ↦ M.multiplicity e = n
/-- Edges omitted by the matching triple. -/
def uncovered : Finset E := M.edgesOfMultiplicity 0
/-- The core consists of the edges covered zero, two or three times. -/
def core : Finset E := Finset.univ.filter fun e ↦ M.multiplicity e ≠ 1

/-- Optimality minimizes the number of uncovered edges among all matching triples. -/
def IsOptimal : Prop := ∀ N : H.MatchingTriple, M.uncovered.card ≤ N.uncovered.card
end MatchingTriple

/-- The minimum number of missed edges is attained and equals d. -/
def HasColoringDefect (H : LoopMultigraph V E) (d : ℕ) : Prop :=
  ∃ M : H.MatchingTriple, M.uncovered.card = d ∧ M.IsOptimal

end LoopMultigraph

namespace SixPoles
open LoopMultigraph
-- Use the same ZMod ring operations as in the pole modules.
attribute [-instance] ZMod.instField
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A six-cycle on six distinct vertices. The choice o orients each edge along the cycle. -/
structure SixCycle (H : LoopMultigraph V E) where
  v : Fin 6 → V
  h : Fin 6 → E
  o : Fin 6 → Fin 2
  v_injective : Function.Injective v
  h_start : ∀ i, H.endAt (h i) (o i) = v i
  h_finish : ∀ i, H.endAt (h i) (Fin.rev (o i)) = v (i + 1)

/-- The six vertices of a cycle. -/
def SixCycle.vset {H : LoopMultigraph V E} (C : SixCycle H) : Finset V := Finset.univ.image C.v

/-- A boundary word of length `k`. -/
abbrev Word (k : ℕ) := Fin k → Color

/-- The colour `1`. -/
def c₁ : Color := (1, 0)
/-- The colour `2`. -/
def c₂ : Color := (0, 1)
/-- The colour `3`. -/
def c₃ : Color := (1, 1)

/-- An ordered pole in an ambient graph. A terminal represents one free end when live.
Edges between terminals and disconnected poles are allowed. -/
structure Pole (H : LoopMultigraph V E) (k : ℕ) where
  /-- The pole edges. -/
  Es : Finset E
  /-- The ordinary vertices. -/
  inner : Finset V
  /-- The terminal vertices, in boundary order. -/
  term : Fin k → V
  term_injective : Function.Injective term
  term_not_inner : ∀ t, term t ∉ inner
  /-- Every end of a pole edge is an ordinary vertex or a terminal. -/
  ends_mem : ∀ e ∈ Es, ∀ i, H.endAt e i ∈ inner ∨ ∃ t, H.endAt e i = term t
  inner_cubic : ∀ v ∈ inner, H.degree v = 3
  /-- All half-edges at an ordinary vertex are pole edges. -/
  inner_closed : ∀ d : HalfEdge E, H.vertex d ∈ inner → d.1 ∈ Es
  /-- A terminal carries at most one half-edge of a pole edge. -/
  term_unique : ∀ t (d d' : HalfEdge E), H.vertex d = term t → d.1 ∈ Es →
    H.vertex d' = term t → d'.1 ∈ Es → d = d'

namespace Pole
variable {H : LoopMultigraph V E} {k : ℕ} (P : Pole H k)

/-- A terminal carrying a pole edge. -/
def Live (t : Fin k) : Prop := ∃ d : HalfEdge E, H.vertex d = P.term t ∧ d.1 ∈ P.Es

open Classical in
/-- The half-edge at a live terminal. -/
noncomputable def termHalf {t : Fin k} (h : P.Live t) : HalfEdge E := h.choose

/-- All six free ends are present. -/
def AllLive (P : Pole H 6) : Prop := ∀ t, P.Live t

/-- A proper colouring of the pole edges, zero off the pole. -/
def IsColouring (g : E → Color) : Prop :=
  (∀ e ∈ P.Es, g e ≠ 0) ∧ (∀ e, e ∉ P.Es → g e = 0) ∧
  ∀ d d' : HalfEdge E, H.vertex d ∈ P.inner → H.vertex d' = H.vertex d → g d.1 = g d'.1 → d = d'

open Classical in
/-- The boundary word of a colouring. Dead terminals read `0`. -/
noncomputable def bd (g : E → Color) : Word k :=
  fun t ↦ if h : P.Live t then g (P.termHalf h).1 else 0
end Pole

/-! ## Colour types and masks of Karabáš, Máčajová and Nedela (2013), Tables 1 and 2 -/

/-- Word from six colours. -/
def w6 (a b c d e f : Color) : Word 6 := ![a, b, c, d, e, f]

/-- The paper's colour `j ∈ {1,2,3}`. -/
def dg : ℕ → Color
  | 1 => c₁ | 2 => c₂ | _ => c₃

/-- A colour vector written with the paper's digits. -/
def wd (a b c d e f : ℕ) : Word 6 := w6 (dg a) (dg b) (dg c) (dg d) (dg e) (dg f)

/-- Representatives up to colour permutation, in the order of Table 1 of KMN13. Bits 0–14
record three pairs, bits 15–29 record a pair and a block of four, and bit 30 records a single
colour on all six terminals. -/
def typeList : List (Word 6) := [
  wd 1 2 3 3 2 1, wd 1 2 3 2 3 1, wd 1 2 2 3 3 1, wd 1 2 3 3 1 2, wd 1 2 3 2 1 3,
  wd 1 2 2 3 1 3, wd 1 2 3 1 3 2, wd 1 2 3 1 2 3, wd 1 2 2 1 3 3, wd 1 2 1 3 3 2,
  wd 1 2 1 3 2 3, wd 1 2 1 2 3 3, wd 1 1 2 3 3 2, wd 1 1 2 3 2 3, wd 1 1 2 2 3 3,
  wd 1 1 1 1 2 2, wd 1 1 1 2 1 2, wd 1 1 1 2 2 1, wd 1 1 2 1 1 2, wd 1 1 2 1 2 1,
  wd 1 1 2 2 1 1, wd 1 2 1 1 1 2, wd 1 2 1 1 2 1, wd 1 2 1 2 1 1, wd 1 2 2 1 1 1,
  wd 1 2 2 2 2 1, wd 1 2 2 2 1 2, wd 1 2 2 1 2 2, wd 1 2 1 2 2 2, wd 1 1 2 2 2 2,
  wd 1 1 1 1 1 1]

theorem typeList_length : typeList.length = 31 := rfl

/-- The colour type with bit number `i` (Table 1 of KMN13). -/
def typeWord (i : Fin 31) : Word 6 := typeList.get (i.cast typeList_length.symm)

/-- A colour set of degree `6`: a set of colour types, given by their bit numbers. -/
abbrev ColourSet := Finset (Fin 31)

/-- The colour set with characteristic vector `n` (the decimal integers of KMN13, Table 2). -/
def ofMask (n : ℕ) : ColourSet := Finset.univ.filter fun i ↦ n.testBit i.val

/-- The six invertible matrices over `F₂` realise every permutation of the nonzero colours. -/
def permMat : Fin 6 → F₂ × F₂ × F₂ × F₂ :=
  ![(1, 0, 0, 1), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 0)]

/-- The `s`-th global colour permutation. -/
def cperm (s : Fin 6) (x : Color) : Color :=
  ((permMat s).1 * x.1 + (permMat s).2.1 * x.2, (permMat s).2.2.1 * x.1 + (permMat s).2.2.2 * x.2)

/-- Apply a global colour permutation to a word. -/
def act {k : ℕ} (s : Fin 6) (x : Word k) : Word k := fun i ↦ cperm s (x i)

/-- The colour vector `x` lies in the `S₃`-orbit `[a]` of the colour type `a = typeWord t`. -/
def InOrbit (t : Fin 31) (x : Word 6) : Prop := ∃ s : Fin 6, act s (typeWord t) = x

/-- The characteristic vectors of `E₀, …, E₂₈` (KMN13, Table 2). -/
def eMask : ℕ → ℕ
  | 0 => 15275 | 1 => 986027 | 2 => 1003880 | 3 => 1003955 | 4 => 1005470
  | 5 => 107940770 | 6 => 108429655 | 7 => 108429708 | 8 => 108431226 | 9 => 108441953
  | 10 => 108442042 | 11 => 108454116 | 12 => 108456866 | 13 => 259391628
  | 14 => 259394506 | 15 => 259407114 | 16 => 259415138 | 17 => 1112539354
  | 18 => 1112542108 | 19 => 1112554410 | 20 => 1113522412 | 21 => 1113525162
  | 22 => 1113543090 | 23 => 1113545460 | 24 => 1113545730 | 25 => 1186479009
  | 26 => 1186490916 | 27 => 112984273 | 28 => 127372309 | _ => 0

/-- The colour set `E_i` of KMN13, Table 2. -/
def Eset (i : ℕ) : ColourSet := ofMask (eMask i)

namespace Palomar

/-- Theorem 1.1. If all boundary words of a six-pole have types in one of the five
specified sets, the pole has no proper three-edge-colouring. -/
theorem five_obstructions {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive) {i : ℕ}
    (hi : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 28)
    (h : ∀ g, P.IsColouring g → ∃ t ∈ Eset i, InOrbit t (P.bd g)) (g : E → Color) :
    ¬ P.IsColouring g := by sorry

/-- Theorem 1.4. If deleting a six-cycle leaves a three-edge-colourable graph, the snark
has defect three. The cycle is induced and its edges form the core of an optimal triple. -/
theorem problem79 {H : LoopMultigraph V E} (hs : H.IsSnark) (C : SixCycle H)
    (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    H.HasColoringDefect 3 ∧ (∀ e, (∀ k, H.endAt e k ∈ C.vset) → ∃ m, C.h m = e) ∧
      ∃ M : H.MatchingTriple, M.IsOptimal ∧ M.uncovered.card = 3 ∧
        M.core = Finset.univ.image C.h := by sorry

/-- Corollary 1.5, defect criterion. A critical snark has defect three exactly when
it contains a six-cycle. -/
theorem critical_defect_three_iff {H : LoopMultigraph V E} (hs : H.IsSnark)
    (hcrit : H.IsCritical) : H.HasColoringDefect 3 ↔ Nonempty (SixCycle H) := by sorry

end Palomar
end SixPoles
end GraphPuzzles
