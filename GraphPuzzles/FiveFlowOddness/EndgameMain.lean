module

public import GraphPuzzles.FiveFlowOddness.SignMain
public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.ConnMain
public import GraphPuzzles.FiveFlowOddness.ShoreMain
public import GraphPuzzles.FiveFlowOddness.FrameMain
public import GraphPuzzles.FiveFlowOddness.IsoMain
public import GraphPuzzles.FiveFlowOddness.ValMain
public import GraphPuzzles.FiveFlowOddness.SmallMain
public import GraphPuzzles.FiveFlowOddness.CornerAMain
public import GraphPuzzles.FiveFlowOddness.CornerBMain

@[expose] public section

/-!
# A minimum counterexample has a cyclic cut of fewer than six edges

* `exists_factor`: an even edge set with at most four odd components and the least number of
  isolated vertices;
* `exists_badCut`: in a graph without a nowhere-zero 5-flow every balanced sign has a bad cut;
* `endgameStatement`: two balanced signs of an avoiding frame with different partitions of the
  four terminals have bad cuts, which is impossible.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Endgame

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- Among the even edge sets with at most four odd components one has the least number of
isolated vertices. -/
theorem exists_factor (G : LoopMultigraph V E)
    (h : ∃ F : Finset E, G.IsEvenEdgeSet F ∧ (oddComponents G F).card ≤ 4) :
    ∃ F : Finset E, G.IsEvenEdgeSet F ∧ (oddComponents G F).card ≤ 4 ∧
      ∀ F', G.IsEvenEdgeSet F' → (oddComponents G F').card ≤ 4 →
        (isolated G F).card ≤ (isolated G F').card := by
  classical
  obtain ⟨F₀, h₀⟩ := h
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun F : Finset E ↦ G.IsEvenEdgeSet F ∧ (oddComponents G F).card ≤ 4)
    (fun F ↦ (isolated G F).card) ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  have hF' := (Finset.mem_filter.mp hF).2
  exact ⟨F, hF'.1, hF'.2, fun F' h1 h2 ↦
    hmin F' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩

/-- Without a nowhere-zero 5-flow every balanced sign has a bad cut. -/
theorem exists_badCut (G : LoopMultigraph V E) (F N : Finset E) (b : V → ℤ)
    (hdeg : ∀ w, G.degree w = 3) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (h3 : IsThreeEdgeConnected G) (hno : ¬ HasFiveFlow G) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) (h4 : (terminals G N).card ≤ 4) (hb : IsBalanced G F N b) :
    ∃ X, IsBadCut G F N b X := by
  obtain ⟨σ, hσ⟩ := Val.valuationStatement V E G F N b hdeg hloop hF hN h4 hb
  by_contra hbad
  refine hno (Sign.signStatement V E G hdeg σ hσ.pm fun X ↦ ?_)
  by_contra hX
  exact hbad ⟨X, Val.violationStatement V E G F N b σ hdeg h3 hN.sub hσ
    (Val.boundStatement V E G F N b hb h4) X (not_le.mp hX)⟩

/-- A minimum counterexample has a cyclic cut of fewer than six edges. -/
theorem endgameStatement : EndgameStatement.{u, v} := by
  intro V E _ _ _ _ G hG hcut
  have hdeg := hG.adm.cubic
  have hB := hG.adm.bridgeless
  have hloop := Forest.looplessStatement V E G hB hdeg
  have hconn := Conn.connectedStatement V E G hG
  have h3 := Shore.threeConnStatement V E G hdeg hB hconn
    (Shore.NoCyclicCutBelow.mono hcut (by omega))
  obtain ⟨F, hF, hodd, hmin⟩ := exists_factor G hG.adm.factor
  have hF2 := Small.degreeIn_even G F hdeg hF
  have hterm : ∀ N, IsFrame G F N → (terminals G N).card ≤ 4 := fun N hN ↦
    (Frame.terminalStatement V E G F N hdeg hF hN).1.trans hodd
  have hbad : ∀ N b, IsFrame G F N → IsBalanced G F N b → ∃ X, IsBadCut G F N b X :=
    fun N b hN hb ↦ exists_badCut G F N b hdeg hloop h3 hG.noFlow hF hN (hterm N hN) hb
  -- a first frame gives the order and the girth
  obtain ⟨N₀, hN₀⟩ := Frame.frameExistsStatement V E G hloop F hF2
  have hiso := Iso.isoStatement Frame.terminalStatement V E G F N₀ hdeg hloop hF hodd hmin hN₀
  obtain ⟨b₀, hb₀⟩ := (Val.balancedStatement V E G F N₀ hdeg hloop hF hN₀ (hterm N₀ hN₀)).1
  obtain ⟨X₀, hX₀⟩ := hbad N₀ b₀ hN₀ hb₀
  have hcard := Small.smallStatement V E G F N₀ b₀ X₀ hdeg hloop hF hN₀ hiso (hterm N₀ hN₀)
    hb₀ hX₀
  have hgirth := Shore.girthStatement V E G hdeg hB hconn hcut (by omega)
  -- an avoiding frame has four terminals and two balanced signs with different partitions
  obtain ⟨N, hN, hav⟩ := Frame.frameAvoidStatement V E G hdeg hloop hgirth F hF2 hiso
  obtain ⟨⟨b, hb⟩, htwo⟩ := Val.balancedStatement V E G F N hdeg hloop hF hN (hterm N hN)
  obtain ⟨X, hX⟩ := hbad N b hN hb
  have h4 : (terminals G N).card = 4 :=
    le_antisymm (hterm N hN) (Small.four_le_terminals G F N b X hb hX.two)
  obtain ⟨b₁, b₂, hb₁, hb₂, hne, hnop⟩ := htwo h4
  obtain ⟨X₁, hX₁⟩ := hbad N b₁ hN hb₁
  obtain ⟨X₂, hX₂⟩ := hbad N b₂ hN hb₂
  obtain ⟨Q₁, Q₂, hd, hQ₁, hQ₂, h6, h2⟩ := CornerA.cornerPairStatement V E G F N b₁ b₂ X₁ X₂
    hdeg hloop hF hN h4 hb₁ hb₂ hne hnop hX₁ hX₂
  exact CornerB.cornerFinalStatement V E G F N Q₁ Q₂ hdeg hloop hcut hgirth hF hN hiso hav h4
    hd hQ₁ hQ₂ h6 h2

end Endgame
end FiveFlowOddness
end GraphPuzzles
