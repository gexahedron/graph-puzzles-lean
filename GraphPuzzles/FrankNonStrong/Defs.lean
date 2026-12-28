module

public import GraphPuzzles.Bricks.Brick
public import GraphPuzzles.FiveFlowOddness.ConnMain
public import GraphPuzzles.FrankPermutation.FrankStatements

@[expose] public section

/-!
# Frank number of non-strong snarks: definitions

The definitions of *Graph Puzzles IV.10-preview: Frank number of non-strong snarks* used by the
headline theorems, and the literature input `GMRCensus`. The second input is the closed
computation `IntervalSpec.check = true` of `IntervalSpec.lean`.

Reused: `LoopMultigraph`, `OrdinaryCircuit`, `IsConnected`, `IsSimple`, `petersen`, `EndpointIso`,
`NoCyclicCutBelow`, `IsCyclicCut`, `comps`, `oddComponents`, `cutCard`, `Conn.sub`, `IsColourable`,
`IsStrong`, `IsDeletable`, `FrankNumberEq`, `HasPair`.

`[R1]` … `[R12]` mark the places where the wording of the paper admits two formal readings; each
says which one was chosen and why. `[R11]` and `[R12]` are at Theorem 1.2.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Girth at least `g`: every circuit has at least `g` edges.
Paper: "girth at least five". A graph without circuits satisfies it for every `g`; a cubic graph
always has a circuit, so nothing is lost. -/
def GirthAtLeast (G : LoopMultigraph V E) (g : ℕ) : Prop :=
  ∀ C : G.OrdinaryCircuit, g ≤ C.edges.card

/-- A snark.
Paper (Section 1): "a snark is a connected cubic graph of girth at least five that is cyclically
4-edge-connected and has no 3-edge-colouring", and "Graphs are finite and simple".

[R1] "Finite and simple": finiteness is in `LoopMultigraph`, simplicity is the field `simple`.
     It follows from the girth, but it is stated because the paper states it.
[R2] "Cyclically k-edge-connected": the paper says "every edge cut whose two sides both contain
     circuits has at least k edges". This is `NoCyclicCutBelow G k`. There a side "contains a
     circuit" if some nonempty edge set with all degrees even has all its ends in the side. In a
     finite graph this is equivalent to containing a circuit
     (`LoopMultigraph.exists_circuit_of_even`). The other common convention also asks for at
     least k independent cycles or excludes small graphs; the paper does not, and neither do we.
[R3] The project has `LoopMultigraph.IsProperSnark` with an additional field `bridgeless`, which
     follows from the others. We use the wording of the paper and prove the equivalence of the
     two in `Sanity.lean`. -/
structure IsSnark (G : LoopMultigraph V E) : Prop where
  connected : G.IsConnected
  simple : G.IsSimple
  cubic : ∀ v, G.degree v = 3
  girth : GirthAtLeast G 5
  cyclic : NoCyclicCutBelow G 4
  uncolourable : ¬ IsColourable G

/-- The pair `u, v` is non-removable.
Paper: "a pair {u,v} of distinct vertices is non-removable if the graph G - {u,v} is
3-edge-colourable". `Conn.sub G X` is the subgraph induced on `X`.

[R4] The colouring is one of the graph `G - {u,v}`, not of the graph with terminals of Section 2.
     The paper proves that the two notions agree; in Lean this is `ColourRestrictStatement`. -/
def IsNonRemovable (G : LoopMultigraph V E) (u v : V) : Prop :=
  u ≠ v ∧ IsColourable (Conn.sub G ({u, v} : Finset V)ᶜ)

/-- The edge `e` is critical: its ends form a non-removable pair. Paper: the same words. -/
def IsCriticalEdge (G : LoopMultigraph V E) (e : E) : Prop :=
  IsNonRemovable G (G.endAt e 0) (G.endAt e 1)

/-- Non-strong. Paper: "we call a snark non-strong if it has a critical edge".

[R5] The paper has two descriptions of strong snarks: Jaeger's (no `G ∼ e` is 3-edge-colourable)
     and "without a critical edge". The definition of "non-strong" in the paper is the second,
     and we take it literally. The equivalence of the two is Nedela–Škoviera, Proposition 4.2. It
     is proved, not assumed: `nedela_skoviera_4_2` and `nonStrong_iff_not_jaegerStrong` below. -/
def IsNonStrong (G : LoopMultigraph V E) : Prop := ∃ e, IsCriticalEdge G e

/-- Critical. Paper: "a snark is critical if all its edges are critical". -/
def IsCritical (G : LoopMultigraph V E) : Prop := ∀ e, IsCriticalEdge G e

/-- Bicritical. Paper: "bicritical if every pair of distinct vertices is non-removable". -/
def IsBicriticalSnark (G : LoopMultigraph V E) : Prop :=
  ∀ u v : V, u ≠ v → IsNonRemovable G u v

/-- Some circuit of `G` contains exactly the vertices of `S`. For `S = univ` this is a Hamilton
circuit of `G`; for `S = V \ {w}` it is a Hamilton circuit of `G - w`, because a circuit of `G`
that avoids `w` is a circuit of `G - w`. -/
def HasCircuitOn (G : LoopMultigraph V E) (S : Finset V) : Prop :=
  ∃ C : G.OrdinaryCircuit, G.edgeSupport C.edges = S

/-- Some circuit contains all vertices but one. Paper: "some circuit of G contains all vertices
of G but one".

[R6] "All vertices but one" is read as "all vertices except exactly one", not "at least all but
     one". For a snark the readings agree, since a cubic graph with a Hamilton circuit is
     3-edge-colourable. -/
def HasNearHamiltonCircuit (G : LoopMultigraph V E) : Prop :=
  ∃ w : V, HasCircuitOn G (Finset.univ.erase w)

/-- Hypohamiltonian. Paper: "no Hamilton circuit, and the deletion of any vertex leaves a graph
with a Hamilton circuit". -/
def IsHypohamiltonian (G : LoopMultigraph V E) : Prop :=
  ¬ HasCircuitOn G Finset.univ ∧ ∀ w : V, HasCircuitOn G (Finset.univ.erase w)

/-- `F` is the edge set of a 2-factor. Paper: a spanning 2-regular subgraph. -/
def IsTwoFactor (G : LoopMultigraph V E) (F : Finset E) : Prop := ∀ v, G.degreeIn F v = 2

/-- A 2-factor that consists of two circuits. The circuits of a 2-factor are the components of
the spanning subgraph `F`; `comps G F` is the set of their vertex sets.

[R7] The two circuits need not be induced. The paper asks for this only for permutation snarks,
     which are mentioned as a special case and are not part of the statement. -/
def HasTwoCircuitFactor (G : LoopMultigraph V E) : Prop :=
  ∃ F : Finset E, IsTwoFactor G F ∧ (comps G F).card = 2

/-! ### The graph `G ∼ e`

It is used only for Nedela–Škoviera, Proposition 4.2, and for Jaeger's definition; the main
theorem does not depend on it. -/

/-- The vertices other than the ends of `e`. -/
def rest (G : LoopMultigraph V E) (e : E) : Finset V := ({G.endAt e 0, G.endAt e 1} : Finset V)ᶜ

/-- `nb k 0` and `nb k 1` are the neighbours of the end number `k` of `e` along the two other
edges at that end. -/
def IsOtherEnds (G : LoopMultigraph V E) (e : E)
    (nb : Fin 2 → Fin 2 → {w : V // w ∈ rest G e}) : Prop :=
  ∀ k : Fin 2, ∃ f₀ f₁ : E, f₀ ≠ f₁ ∧ f₀ ≠ e ∧ f₁ ≠ e ∧
    G.Joins f₀ (G.endAt e k) (nb k 0) ∧ G.Joins f₁ (G.endAt e k) (nb k 1)

/-- The graph `G ∼ e`. Paper: "the cubic graph obtained from G - e by suppressing the two vertices
of degree two". Both ends of `e` are removed; the edges with no end there are kept, and for each
end of `e` one new edge joins its two other neighbours.

[R8] Suppression is written out for a graph without triangles, where the four neighbours are
     different from the ends of `e`; this is the only case in which the paper uses `G ∼ e`. The
     result may have parallel edges, which `LoopMultigraph` allows. -/
def suppressed (G : LoopMultigraph V E) (e : E)
    (nb : Fin 2 → Fin 2 → {w : V // w ∈ rest G e}) :
    LoopMultigraph {w : V // w ∈ rest G e} ({f : E // Inside G (rest G e) f} ⊕ Fin 2) :=
  ⟨fun f i ↦ match f with
    | .inl f => (Conn.sub G (rest G e)).endAt f i
    | .inr k => nb k i⟩

/-- Strong in the sense of Jaeger: no graph `G ∼ e` has a 3-edge-colouring. The quantifier over
`nb` only names the neighbours; that such an `nb` exists for every edge of a snark is part of
`nedela_skoviera_4_2`, so the condition is not vacuous. -/
def IsJaegerStrong (G : LoopMultigraph V E) : Prop :=
  ∀ (e : E) (nb : Fin 2 → Fin 2 → {w : V // w ∈ rest G e}), IsOtherEnds G e nb →
    ¬ IsColourable (suppressed G e nb)

/-! ### The two inputs -/

/-- **The census of Goedgebeur, Máčajová and Renders.** Every snark with at most 36 vertices other
than the Petersen graph has Frank number two. J. Goedgebeur, E. Máčajová and J. Renders,
*The Frank number and nowhere-zero flows on graphs*, European J. Combin. 126 (2025), 104127,
Proposition 2; a computer search. It is a hypothesis of the theorems that need it.

[R9] The statement is about graphs on `Fin n` with edges `Fin m`: a closed proposition without
     universe levels, about finitely many graphs. The transfer to arbitrary finite types is proved
     (`CensusTransferStatement`).
[R10] The source covers all cyclically 4-edge-connected cubic graphs without a 3-edge-colouring
     with at most 36 vertices, with no condition on the girth. We assume the result only for
     snarks in the sense of this paper (girth at least five), which is the weaker hypothesis. -/
def GMRCensus : Prop :=
  ∀ (n m : ℕ) (G : LoopMultigraph (Fin n) (Fin m)), IsSnark G → n ≤ 36 →
    ¬ Nonempty (EndpointIso G petersen) → FrankNumberEq G 2

end FrankNonStrong
end GraphPuzzles
