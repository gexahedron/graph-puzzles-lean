module

public import GraphPuzzles.NineHalves.Eliminate
public import GraphPuzzles.NineHalves.S13TopMain
public import GraphPuzzles.NineHalves.S13EvnMain
public import GraphPuzzles.NineHalves.PetersenWords

@[expose] public section

/-! # Graph Puzzles V.9, version 2

The five-cut argument proves the balanced-signing bound. Induction at a
cyclic four-cut then gives the circular flow in full generality. -/

namespace GraphPuzzles.NineHalves

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

/-- The intermediate result when no cyclic cut has size below five. -/
theorem balanced_cyc5 : Cyc5Statement.{u,v} := S13Top.cyc5Statement noCounter

/-- Theorem 1.1. Every cycle permutation graph other than the Petersen graph
has a circular nowhere-zero 9/2-flow. -/
theorem theorem_1_1 : MainStatement.{u,v} :=
  S13Top.mainStatement noCounter PetersenWords.certificates S13Evn.fcWordsStatement3

/-- Additional consequences for non-3-edge-colourable cycle permutation graphs,
including the exact characterization at five. -/
theorem snark_bounds : CorollaryStatement.{u,v} :=
  S13Top.corollaryStatement noCounter PetersenWords.certificates S13Evn.fcWordsStatement3

/-- No cycle permutation graph has circular flow number 14/3.
We exclude it even as a greatest lower bound. -/
theorem no_fourteen_thirds {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (D : Display G)
    (h3 : ∀ v, G.degree v = 3) (hs : G.IsSimple) :
    ¬ IsGLB {r : ℝ | HasCircularFlow G r} (14 / 3) := by
  intro h
  by_cases hp : Nonempty (EndpointIso G petersen)
  · obtain ⟨f⟩ := hp
    have hl : (5 : ℝ) ∈ lowerBounds {r : ℝ | HasCircularFlow G r} := by
      intro r hr
      by_contra! hlt
      exact S13Pet.fcPetersenFiveStatement.2.2 r hlt
        ((S13Iso.fcIsoStatement _ _ _ _ _ _ f).2.1 r hr)
    have hh := h.2 hl
    norm_num at hh
  · have hh : (14 / 3 : ℝ) ≤ 9 / 2 := h.1 (theorem_1_1 G D h3 hs hp)
    norm_num at hh

end GraphPuzzles.NineHalves
