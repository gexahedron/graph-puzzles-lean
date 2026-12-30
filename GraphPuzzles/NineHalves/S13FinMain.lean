module

public import GraphPuzzles.NineHalves.S13CutMain
public import GraphPuzzles.NineHalves.S13CloMain
public import GraphPuzzles.NineHalves.S13ModMain
public import GraphPuzzles.NineHalves.S13ColMain
public import GraphPuzzles.NineHalves.S13RecMain
public import GraphPuzzles.NineHalves.S13PerMain
public import GraphPuzzles.NineHalves.S13IsoMain
public import GraphPuzzles.NineHalves.S2JaeMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-! # Induction on rim length, including both Petersen closures -/

namespace GraphPuzzles
namespace NineHalves
namespace S13Fin

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness

theorem neg_loopWord (x y : ZMod 9) : -loopWord x y = loopWord (-x) (-y) := by
  funext i
  fin_cases i <;> simp [loopWord]

/-- The induction step of the proof of Theorem 1.1. -/
theorem fcStepStatement (hCheck : FcPetersenStatement) (hGlue : FcGlueStatement)
    (hW3 : FcWordsStatement3) : FcStepStatement := by
  intro p q σ ρ h hO hC
  suffices hw : ∃ w ∈ wordsOdd σ ρ h.pos, -w ∈ wordsEven σ ρ h.pos by
    obtain ⟨w, h1, h2⟩ := hw
    exact hGlue p q σ ρ h w h1 h2
  rcases hO with hO | hO
  · have hσ := (S13Per.fcPermsStatement p q σ ρ h).1 hO
    have hcap := hCheck.1 p σ hσ
    obtain ⟨hodd, heven⟩ := S13Rec.fcRecurrenceStatement p q σ ρ h
    rcases hC with hC | hC
    · have hρ := (S13Per.fcPermsStatement p q σ ρ h).2 hC
      rw [hodd, heven]
      exact hCheck.2 p q σ ρ hσ hρ
    · obtain ⟨w, hw, hs⟩ := S13Rec.fcWordsStatement2 p q σ ρ h
        ((S13Mod.fcModularStatement _ _ _).1 hC)
      obtain ⟨hS, h0⟩ := S13Rec.fcWordSumStatement p q σ ρ h w (.inr hw)
      refine ⟨-w, ?_, by rwa [neg_neg]⟩
      rw [hodd]
      refine hcap (-w) (fun i ↦ S13Rec.neg_mem_S9 (hS i)) ?_ ?_
      · simp only [Pi.neg_apply]
        linear_combination -h0
      · have := S13Rec.neg_mem_S9 hs
        rwa [neg_add] at this
  · obtain ⟨x, hx, y, hy, hw⟩ := S13Rec.fcWordsStatement1 p q σ ρ h
      ((S13Mod.fcModularStatement _ _ _).1 hO)
    refine ⟨_, hw, ?_⟩
    rw [neg_loopWord]
    exact hW3 p q σ ρ h _ (S13Rec.neg_mem_S9 hx) _ (S13Rec.neg_mem_S9 hy)

/-- A `3`-edge-colouring gives a nowhere-zero `4`-flow, which is a circular `9/2`-flow. -/
theorem flow_of_colourable {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : IsColourable (permGraph π)) : HasCircularFlow (permGraph π) (9 / 2) := by
  obtain ⟨hs, h3, -⟩ := S13Iso.fcModelStatement n π hn
  obtain ⟨ψ, hψ, hb⟩ := S13Col.fcColourFlowStatement _ _ _ h3 hs.loopless hc
  refine ⟨fun e ↦ (ψ e : ℝ), hψ.map (Int.castAddHom ℝ), fun e ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ |(ψ e : ℝ)| := by exact_mod_cast (hb e).1
  have h2 : |(ψ e : ℝ)| ≤ 3 := by exact_mod_cast (hb e).2
  exact ⟨h1, by linarith⟩

/-- A `(9, 5)`-balanced signing gives a circular `9/2`-flow. -/
theorem flow_of_signing {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (h : HasBalancedSigning (permGraph π) 9 5) : HasCircularFlow (permGraph π) (9 / 2) := by
  have h' := (S2Jae.fcJaegerStatement _ _ _ 9 5 (S13Iso.fcModelStatement n π hn).2.1
    (by norm_num) (by norm_num) h).2
  norm_num at h'
  exact h'

/-- **Theorem 1.1** for the model display. -/
theorem modelMainStatement (hCheck : FcPetersenStatement) (hGlue : FcGlueStatement)
    (hW3 : FcWordsStatement3) (hCyc5 : ModelCyc5Statement) : ModelMainStatement := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro π hn hP
  by_cases hc : IsColourable (permGraph π)
  · exact flow_of_colourable π hn hc
  obtain ⟨⟨ho, -⟩, hr⟩ := S13Cut.fcReduceStatement n π hn hc
  by_cases h : NoCyclicCutBelow (permGraph π) 5
  · exact flow_of_signing π hn (hCyc5 n π hn h hP)
  obtain ⟨I, hI, hodd, h3, h2, -⟩ := hr h
  obtain ⟨p, q, σ, ρ, f, hp, hpq, -⟩ := S13Cut.fcNumberStatement n π I hI
  rw [← hp] at hodd h3 h2
  have hiso := S13Iso.fcIsoStatement _ _ _ _ _ _ f.symm
  have hs : IsSplit p q σ ρ := ⟨hodd, h3, by
    rcases Nat.even_or_odd q with h | h
    · exact h
    · exact absurd (hpq ▸ hodd.add_odd h) (Nat.not_even_iff_odd.2 ho), by omega,
    fun h ↦ hc (hiso.2.2.2.1 h)⟩
  obtain ⟨-, -, l1, l2, l3, l4⟩ := S13Clo.fcClosuresStatement _ _ σ ρ hs
  refine hiso.2.1 _ (fcStepStatement hCheck hGlue hW3 _ _ σ ρ hs ?_ ?_)
  · by_cases hO : Nonempty (EndpointIso (permGraph σ) petersen)
    · exact .inl hO
    · exact .inr (ih _ (by omega) σ (by omega) hO)
  · by_cases hC : Nonempty (EndpointIso (permGraph (capPerm ρ)) petersen)
    · exact .inl hC
    · exact .inr (ih _ (by omega) _ (by omega) hC)

end S13Fin
end NineHalves
end GraphPuzzles
