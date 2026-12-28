module

public import GraphPuzzles.FiveFlowOddness.FactCore

@[expose] public section

/-!
# Lane `fact`: the even subgraph on a shore and in a replaced graph
-/

namespace GraphPuzzles.FiveFlowOddness.Fact

universe u v

theorem fullOddAddStatement : FullOddAddStatement.{u, v} := by
  intro V E _ _ _ _ G F X
  exact fullOdd_add_le G F X

theorem parityStatement : ParityStatement.{u, v} := by
  intro V E _ _ _ _ G F h
  exact even_card_oddComps₃ F h

theorem oddCompsStatement : OddCompsStatement.{u, v} := by
  intro V E _ _ _ _ G F h
  exact oddComps₃_eq F h

theorem partnerStatement (h : FactorPortsEvenStatement.{u, v}) : PartnerStatement.{u, v} := by
  intro V E _ _ _ _ G F X hF a ha haF
  exact exists_partner h hF ha haF

theorem factorAdjStatement : FactorAdjStatement.{u, v} := by
  intro V E _ _ _ _ G X F k j att tree J
  exact ⟨fadj_inl_inl, fadj_inl_inr, fadj_inr_inr⟩

theorem inConnCapStatement : InConnCapStatement.{u, v} := by
  intro V E _ _ _ _ G X F k j att tree J a b ha hb h
  exact fconn_of_inConn a b ha hb h

theorem capFactorEvenStatement : CapFactorEvenStatement.{u, v} := by
  intro V E _ _ _ _ G X F k j att tree J hF h
  exact even_capFactor hF h

theorem factorCoreStatement : FactorCoreStatement.{u, v} := by
  intro V E _ _ _ _ G X F k j att tree J hG
  exact factorCore hG

end GraphPuzzles.FiveFlowOddness.Fact
