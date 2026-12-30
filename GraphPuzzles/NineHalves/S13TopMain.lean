module

public import GraphPuzzles.NineHalves.Statements
public import GraphPuzzles.NineHalves.S13FinMain
public import GraphPuzzles.NineHalves.S13GluMain
public import GraphPuzzles.NineHalves.S13PetMain
public import GraphPuzzles.FrankPermutation.FBridgeMain

@[expose] public section

/-! # From the five-cut argument to the 9/2 theorem and its consequences -/

namespace GraphPuzzles
namespace NineHalves
namespace S13Top

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness

universe u v

/-- The signing of a coloured cubic graph is `(9, 5)`-balanced. -/
theorem signing_of_colourable {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : IsColourable (permGraph π)) : HasBalancedSigning (permGraph π) 9 5 := by
  obtain ⟨hs, h3, -⟩ := S13Iso.fcModelStatement n π hn
  obtain ⟨s, hs1, hs2⟩ := S13Col.fcColourSigningStatement _ _ _ h3 hs.loopless hc
  refine ⟨s, hs1, fun X ↦ ?_⟩
  have h := hs2 X
  have h0 := abs_nonneg (∑ v ∈ X, s v)
  linarith

/-- **The cyclically 5-edge-connected case** for the model display. -/
theorem modelCyc5Statement (hNo : NoCounterStatement) : ModelCyc5Statement := by
  intro n π hn hcyc hP
  obtain ⟨h5, -, hfive, heven⟩ := S13Cut.fcBasicStatement n π hn hcyc
  rcases Nat.even_or_odd n with he | ho
  · exact signing_of_colourable π hn (heven he)
  have h7 : 7 ≤ n := by
    have h : n ≠ 5 := fun h ↦ hP (hfive h)
    obtain ⟨k, rfl⟩ := ho
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨f⟩ := S13Iso.fcFrameStatement n π
  by_contra hB
  exact hNo n (Frame.ofPerm π) ⟨ho, h7,
    (S13Iso.fcIsoStatement _ _ _ _ _ _ f).2.2.1 5 hcyc,
    fun h ↦ hB ((S13Iso.fcIsoStatement _ _ _ _ _ _ f.symm).1 9 5 h)⟩

/-- **The cyclically 5-edge-connected case.** -/
theorem cyc5Statement (hNo : NoCounterStatement) : Cyc5Statement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs hcyc hP
  obtain ⟨n, π, hn, ⟨f⟩, -, -⟩ := FrankPermutation.FBridge.displayModelStatement V E G D h3 hs
  have h := S13Iso.fcIsoStatement _ _ _ _ _ _ f.symm
  exact h.1 9 5 (modelCyc5Statement hNo n π hn
    ((S13Iso.fcIsoStatement _ _ _ _ _ _ f).2.2.1 5 hcyc) fun hp ↦ hP (h.2.2.2.2 hp))

/-- **Theorem 1.1.** -/
theorem mainStatement (hNo : NoCounterStatement) (hCheck : FcPetersenStatement)
    (hW3 : FcWordsStatement3) : MainStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs hP
  obtain ⟨n, π, hn, ⟨f⟩, -, -⟩ := FrankPermutation.FBridge.displayModelStatement V E G D h3 hs
  have h := S13Iso.fcIsoStatement _ _ _ _ _ _ f.symm
  exact h.2.1 _ (S13Fin.modelMainStatement hCheck S13Glu.fcGlueStatement hW3
    (modelCyc5Statement hNo) n π hn fun hp ↦ hP (h.2.2.2.2 hp))

/-- **Additional bounds for permutation snarks.** -/
theorem corollaryStatement (hNo : NoCounterStatement) (hCheck : FcPetersenStatement)
    (hW3 : FcWordsStatement3) : CorollaryStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs hc
  have hM := mainStatement hNo hCheck hW3 G D h3 hs
  refine ⟨hM, ⟨_, ?_, S13Col.fcAboveFourStatement S13Mod.fcRoundStatement V E G h3 hc⟩, ?_, ?_⟩
  · have : (0 : ℝ) < 1 / ((Fintype.card E : ℝ) + 1) := by positivity
    linarith
  · rintro ⟨f⟩
    obtain ⟨-, h5, hlt⟩ := S13Pet.fcPetersenFiveStatement
    exact ⟨(S13Iso.fcIsoStatement _ _ _ _ _ _ f.symm).2.1 5 h5, fun r hr h ↦
      hlt r hr ((S13Iso.fcIsoStatement _ _ _ _ _ _ f).2.1 r h)⟩
  · rintro ⟨-, h⟩
    by_contra hP
    exact h _ (by norm_num) (hM hP)

end S13Top
end NineHalves
end GraphPuzzles
