module

public import GraphPuzzles.NineHalves.S2Statements
public import GraphPuzzles.FrankPermutation.FCutsForest
public import GraphPuzzles.FrankNonStrong.PreCensus
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-! # Submodularity, parity, excess and forest shores -/

namespace GraphPuzzles
namespace NineHalves
namespace S2Gen

open LoopMultigraph SixFlow FiveFlowOddness

universe u v u' v'

set_option linter.unusedSectionVars false

section General

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem cutCard_eq_sum (G : LoopMultigraph V E) (X : Finset V) :
    cutCard G X = ∑ e, if Crosses G X e then 1 else 0 := by
  unfold cutCard
  rw [Finset.card_filter]

omit [DecidableEq E] in
theorem cutCard_inter_union (G : LoopMultigraph V E) (X Y : Finset V) :
    cutCard G (X ∩ Y) + cutCard G (X ∪ Y) ≤ cutCard G X + cutCard G Y := by
  simp only [cutCard_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold Crosses
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;>
    by_cases k0 : G.endAt e 0 ∈ Y <;> by_cases k1 : G.endAt e 1 ∈ Y <;>
    simp [h0, h1, k0, k1]

omit [DecidableEq E] in
theorem cutCard_sdiff (G : LoopMultigraph V E) (X Y : Finset V) :
    cutCard G (X \ Y) + cutCard G (Y \ X) ≤ cutCard G X + cutCard G Y := by
  simp only [cutCard_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold Crosses
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;>
    by_cases k0 : G.endAt e 0 ∈ Y <;> by_cases k1 : G.endAt e 1 ∈ Y <;>
    simp [h0, h1, k0, k1]

omit [Fintype V] [DecidableEq V] in
/-- The sum of a signing over a set has the parity of the size of the set. -/
theorem even_sum_signing {s : V → ℤ} (hs : IsSigning s) (X : Finset V) :
    Even (∑ v ∈ X, s v) ↔ Even X.card := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert a X ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Int.even_add, ih, Nat.even_add]
    rcases hs a with h | h <;> simp [h]

omit [DecidableEq E] in
theorem outSum_eq (G : LoopMultigraph V E) (J : E → ℤ) (X : Finset V) :
    outSum G J X = ∑ v ∈ X, div G J v := by
  rw [sum_div_eq_cross, ← Finset.sum_sub_distrib, outSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  unfold Crosses outOf
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;> simp [h0, h1]

omit [DecidableEq E] in
theorem abs_outSum_le (G : LoopMultigraph V E) (J : E → ℤ) (X : Finset V)
    (hJ : ∀ e, |J e| ≤ 1) : |outSum G J X| ≤ (cutCard G X : ℤ) := by
  unfold outSum cutCard
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  unfold outOf
  split_ifs
  · simpa using hJ e
  · simpa using hJ e

end General

theorem preSubmodStatement : PreSubmodStatement.{u, v} := by
  intro V E _ _ _ _ G X Y
  refine ⟨cutCard_inter_union G X Y, cutCard_sdiff G X Y, Shore.cutCard_compl G X, ?_⟩
  unfold IsCyclicCut
  rw [compl_compl]
  exact and_comm

theorem preParityStatement : PreParityStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg
  refine ⟨FrankNonStrong.Pre.even_order hdeg, fun X ↦ ?_⟩
  have h : Even X.card ↔ Even (cutCard G X) := by
    have := Forest.cutCountStatement V E G hdeg X
    rw [Nat.even_iff, Nat.even_iff]
    omega
  exact ⟨h, fun s hs ↦ (even_sum_signing hs X).trans h⟩

theorem preForestStatement : PreForestStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg X hX
  exact FrankPermutation.FCuts.forestCut V E G hdeg X hX

theorem preExcessStatement : PreExcessStatement.{u, v} := by
  intro V E _ _ _ _ G J X
  refine ⟨outSum_eq G J X, abs_outSum_le G J X, fun s ↦ ?_⟩
  unfold excess
  rw [outSum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### Isomorphisms -/

section Iso

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {V' : Type u'} {E' : Type v'} [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
  {G : LoopMultigraph V E} {H : LoopMultigraph V' E'}

open FrankNonStrong.Pre (pull)

theorem pull_map (f : EndpointIso G H) (X : Finset V) :
    pull f (X.map f.vertexEquiv.toEmbedding) = X := by
  ext v
  simp [pull]

theorem pull_symm (f : EndpointIso G H) (X : Finset V) :
    pull f.symm X = X.map f.vertexEquiv.toEmbedding := by
  ext v
  rw [Finset.mem_map_equiv, pull, Finset.mem_filter]
  exact ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

theorem map_compl (f : EndpointIso G H) (X : Finset V) :
    (X.map f.vertexEquiv.toEmbedding)ᶜ = Xᶜ.map f.vertexEquiv.toEmbedding := by
  ext v
  simp [Finset.mem_map_equiv]

theorem hasCycle_map (f : EndpointIso G H) (X : Finset V) :
    HasCycle H (X.map f.vertexEquiv.toEmbedding) ↔ HasCycle G X := by
  constructor
  · intro h
    have := FrankNonStrong.Pre.hasCycle_map f h
    rwa [pull_map] at this
  · intro h
    have := FrankNonStrong.Pre.hasCycle_map f.symm h
    rwa [pull_symm] at this

theorem isCyclicCut_map (f : EndpointIso G H) (X : Finset V) :
    IsCyclicCut H (X.map f.vertexEquiv.toEmbedding) ↔ IsCyclicCut G X := by
  unfold IsCyclicCut
  rw [map_compl, hasCycle_map, hasCycle_map]

/-- The edge function of `G` that corresponds to an edge function of `H`: the sign changes at the
edges whose numbered ends are exchanged. -/
def pullFlow (f : EndpointIso G H) (ψ : E' → ℝ) (e : E) : ℝ :=
  if f.endEquiv e 0 = 0 then ψ (f.edgeEquiv e) else -ψ (f.edgeEquiv e)

end Iso

end S2Gen
end NineHalves
end GraphPuzzles
