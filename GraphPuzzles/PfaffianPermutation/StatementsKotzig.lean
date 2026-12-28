module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

/-!
# Kotzig's theorem on graphs with exactly one perfect matching

Section 4.1 of *Graph Puzzles IV.8* uses a theorem of Kotzig (Lovász and Plummer, *Matching
Theory*, Theorem 5.3.10): a connected graph with exactly one perfect matching has a bridge that
belongs to this matching. Here it is stated for a simple graph on a finite type in which isolated
vertices are allowed and are left unmatched, so that deleting vertices does not change the type.
A matching is given by its mate function.
-/

namespace GraphPuzzles
namespace PfaffianPermutation

/-- `μ` is the mate function of a perfect matching of `G`: an involution that moves exactly the
vertices that are not isolated, each to a neighbour. -/
def IsMateFunction {V : Type} (G : SimpleGraph V) (μ : V → V) : Prop :=
  (∀ v, μ (μ v) = v) ∧ (∀ v, μ v ≠ v → G.Adj v (μ v)) ∧ (∀ v w, G.Adj v w → μ v ≠ v)

/-- **Kotzig's theorem.** If a finite graph with at least one edge has exactly one perfect
matching, then some edge of this matching is a bridge. -/
def KotzigStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (μ : V → V),
    IsMateFunction G μ → (∀ ν : V → V, IsMateFunction G ν → ν = μ) → (∃ v w, G.Adj v w) →
    ∃ v, μ v ≠ v ∧ ¬ (G.deleteEdges {s(v, μ v)}).Reachable v (μ v)

end PfaffianPermutation
end GraphPuzzles
