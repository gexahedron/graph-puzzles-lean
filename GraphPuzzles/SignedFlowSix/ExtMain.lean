module

public import GraphPuzzles.SignedFlowSix.ExtExtension
public import GraphPuzzles.SignedFlowSix.ExtCover
public import GraphPuzzles.SignedFlowSix.ExtRing

@[expose] public section

/-!
# Lemmas 5.1–5.3 and Theorem 5.4 (lane `ext`)
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Ext

/-- Lemma 5.1. -/
theorem balancedCut : BalancedCutStatement := fun _ d hk ↦ noSmall_pieceRing d hk

/-- Lemma 5.2. -/
theorem extension : ExtensionStatement := extension_aux

/-- Lemma 5.3. -/
theorem generated : GeneratedStatement := by
  intro B T M hc hT hM h
  obtain ⟨S, hS, h1⟩ := generated_aux hM (cubic_of_switchIso h hc) (noSmall_of_switchIso h hT)
  exact ⟨S, hS, SwitchIso.trans h1 (SwitchIso.symm h)⟩

/-- Theorem 5.4. -/
theorem irreducibleRings : IrreducibleRingsStatement := by
  intro k d hk
  have hc := cubic_pieceRing d
  have hn := balancedCut k d hk
  refine ⟨(extension _ hc hn).2.2, ?_⟩
  rintro ⟨i, hi⟩ M hM h
  obtain ⟨S, hS, h1⟩ := generated _ _ M hc hn hM h
  exact not_switchIso_of_isBasic d i hi hS h1

end Ext
end SignedFlowSix
end GraphPuzzles
