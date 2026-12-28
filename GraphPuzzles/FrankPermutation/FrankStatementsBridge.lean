module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint

@[expose] public section

/-!
# Isomorphisms and displays: statements

The transfer of the notions of `GraphPuzzles/Frank/Defs.lean` along an `EndpointIso`, and the
passage from a cubic graph with a `Display` to the model `permGraph π`.
-/

namespace GraphPuzzles
namespace FrankPermutation

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v u' v'

/-- The existence of Frank pairs and of Frank covers is carried by an isomorphism. -/
def PairIsoStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (V' : Type u') (E' : Type v') [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V E) (H : LoopMultigraph V' E') (_f : EndpointIso G H),
    (HasPair G → HasPair H) ∧ ∀ k, HasFrankCover G k → HasFrankCover H k

/-- Colourability is carried by an isomorphism. -/
def ColourIsoStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (V' : Type u') (E' : Type v') [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V E) (H : LoopMultigraph V' E') (_f : EndpointIso G H),
    IsColourable G → IsColourable H

/-- Matchings, missed vertices, bipartitions, perfect matchings and odd components correspond
under an isomorphism. -/
def MatchingIsoStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (V' : Type u') (E' : Type v') [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V E) (H : LoopMultigraph V' E') (f : EndpointIso G H),
    (∀ M, (IsMatching H (f.mapEdges M) ↔ IsMatching G M) ∧ (f.mapEdges M).card = M.card ∧
      missed H (f.mapEdges M) = (missed G M).map f.vertexEquiv.toEmbedding ∧
      ∀ c : V → Bool, IsBipartition H (f.mapEdges M) (c ∘ f.vertexEquiv.symm) ↔
        IsBipartition G M c) ∧
    (∀ M L, Disjoint (f.mapEdges M) (f.mapEdges L) ↔ Disjoint M L) ∧
    ∀ L, (H.IsPerfectMatching (f.mapEdges L) ↔ G.IsPerfectMatching L) ∧
      (f.mapEdges L)ᶜ = f.mapEdges Lᶜ ∧
      (oddComponents H (f.mapEdges L)).card = (oddComponents G L).card ∧
      ∀ K, K.map f.vertexEquiv.toEmbedding ∈ oddComponents H (f.mapEdges L) ↔
        K ∈ oddComponents G L

/-- Admissible signed pairs, and the matchings of Lemma 13.8, are carried by an isomorphism. -/
def SignedIsoStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (V' : Type u') (E' : Type v') [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
    (G : LoopMultigraph V E) (H : LoopMultigraph V' E') (_f : EndpointIso G H),
    (HasAdmissible G → HasAdmissible H) ∧ (HasTheta G → HasTheta H)

/-- A simple cubic graph with a display is a model with rims of length at least three. -/
def DisplayModelStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (_D : Display G), (∀ v, G.degree v = 3) → G.IsSimple →
    ∃ (n : ℕ) (π : Equiv.Perm (Fin n)), 3 ≤ n ∧ Nonempty (EndpointIso G (permGraph π)) ∧
      Fintype.card V = 2 * n ∧
      (¬ Nonempty (EndpointIso G petersen) → NotPetersen π)

end FrankPermutation
end GraphPuzzles
