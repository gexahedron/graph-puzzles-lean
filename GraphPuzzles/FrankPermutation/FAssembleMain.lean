module

public import GraphPuzzles.FrankPermutation.MatchingStatements
public import GraphPuzzles.FrankPermutation.FrankStatementsBridge
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# From the model to arbitrary cycle permutation graphs

Theorems 1.2, 1.4, 1.7 and Corollaries 1.5, 1.8 for every simple cubic graph with a display,
from the corresponding statements for the model `permGraph π` and the transfer along
isomorphisms.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FAssemble

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness

universe u v

section Helpers

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]

/-- A Frank pair is a Frank cover by two orientations. -/
theorem hasFrankCover_two {G : LoopMultigraph V E} {o₁ o₂ : Orientation E}
    (h : IsFrankPair G o₁ o₂) : HasFrankCover G 2 := by
  refine ⟨![o₁, o₂], fun i ↦ ?_, fun e ↦ ?_⟩
  · fin_cases i
    · exact h.1
    · exact h.2.1
  · rcases h.2.2 e with he | he
    · exact ⟨0, he⟩
    · exact ⟨1, he⟩

/-- Every edge set of the target is the image of an edge set. -/
theorem exists_mapEdges {V' : Type*} {E' : Type*} [Fintype V'] [Fintype E']
    {G : LoopMultigraph V E} {H : LoopMultigraph V' E'} (f : EndpointIso G H) (L : Finset E') :
    ∃ L' : Finset E, f.mapEdges L' = L := by
  refine ⟨L.map f.edgeEquiv.symm.toEmbedding, ?_⟩
  ext e
  simp [EndpointIso.mapEdges]

end Helpers

/-- **Theorem 1.2.** -/
theorem frankStatement (hM : ModelFrankStatement) (hL : LowerStatement.{u, v})
    (hP : PairIsoStatement.{0, 0, u, v}) (hD : DisplayModelStatement.{u, v}) :
    FrankStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs hne
  obtain ⟨n, π, hn, ⟨f⟩, hV, hNP⟩ := hD V E G D h3 hs
  obtain ⟨o₁, o₂, ho⟩ := hM n π hn (hNP hne)
  have hNV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨(hP _ _ V E (permGraph π) G f.symm).2 2 (hasFrankCover_two ho), ?_⟩
  rintro j hj ⟨o, hstrong, hcov⟩
  have hE : Nonempty E := by
    refine ⟨f.edgeEquiv.symm (Sum.inr ⟨0, by omega⟩)⟩
  obtain ⟨e₀⟩ := hE
  obtain ⟨i₀, -⟩ := hcov e₀
  obtain ⟨e, he⟩ := @hL V E _ _ _ _ G h3 hNV (o i₀) (hstrong i₀)
  obtain ⟨i, hi⟩ := hcov e
  have : i = i₀ := Fin.ext (by omega)
  exact he (this ▸ hi)

/-- **Theorem 1.4**, existence. -/
theorem matchingStatement (hM : ModelMatchingStatement)
    (hI : MatchingIsoStatement.{0, 0, u, v}) (hD : DisplayModelStatement.{u, v}) :
    MatchingStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs hne
  obtain ⟨n, π, hn, ⟨f⟩, hV, hNP⟩ := hD V E G D h3 hs
  obtain ⟨M, L, c, h1, h2, h4, h5, h6⟩ := hM n π hn (hNP hne)
  obtain ⟨iM, iD, iL⟩ := hI _ _ V E (permGraph π) G f.symm
  refine ⟨f.symm.mapEdges M, f.symm.mapEdges L, c ∘ f.symm.vertexEquiv.symm,
    (iM M).1.2 h1, ?_, ((iM M).2.2.2 c).2 h4, (iD M L).2 h5, (iL L).1.2 h6⟩
  rw [(iM M).2.1]
  omega

/-- **Corollary 1.5.** -/
theorem oddnessStatement (hM : ModelOddnessStatement)
    (hI : MatchingIsoStatement.{u, v, 0, 0}) (hC : ColourIsoStatement.{0, 0, u, v})
    (hD : DisplayModelStatement.{u, v}) : OddnessStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs hcol hne
  obtain ⟨n, π, hn, ⟨f⟩, hV, hNP⟩ := hD V E G D h3 hs
  obtain ⟨m1, m2, m3⟩ := hM n π hn
    (fun h ↦ hcol (hC _ _ V E (permGraph π) G f.symm h)) (hNP hne)
  obtain ⟨iM, iD, iL⟩ := hI V E _ _ G (permGraph π) f
  have hodd : ∀ L : Finset E, (oddComponents (permGraph π) (f.mapEdges L)ᶜ).card =
      (oddComponents G Lᶜ).card := fun L ↦ by
    rw [(iL L).2.1, (iL Lᶜ).2.2.1]
  refine ⟨?_, fun L hL ↦ ?_, fun M L c h1 h2 h4 h5 h6 ↦ ?_⟩
  · obtain ⟨L, hL, hc⟩ := m1
    obtain ⟨L, rfl⟩ := exists_mapEdges f L
    exact ⟨L, (iL L).1.1 hL, (hodd L).symm.trans hc⟩
  · exact (hodd L) ▸ m2 _ ((iL L).1.2 hL)
  · have hcard : 2 * (f.mapEdges M).card + 2 = Fintype.card (Bool × Fin n) := by
      rw [(iM M).2.1, h2, hV]
      simp
    obtain ⟨k1, k2, k3⟩ := m3 (f.mapEdges M) (f.mapEdges L) (c ∘ f.vertexEquiv.symm)
      ((iM M).1.2 h1) hcard (((iM M).2.2.2 c).2 h4) ((iD M L).2 h5) ((iL L).1.2 h6)
    rw [(iM M).2.2.1] at k1 k3
    refine ⟨by simpa using k1, (hodd L).symm.trans k2, fun K hK ↦ ?_⟩
    have hK' := ((iL Lᶜ).2.2.2 K).2 hK
    rw [← (iL L).2.1] at hK'
    have := k3 _ hK'
    rwa [← Finset.map_inter, Finset.card_map] at this

/-- **Theorem 1.7.** -/
theorem jointStatement (hM : ModelJointStatement) (hC : ColourIsoStatement.{0, 0, u, v})
    (hS : SignedIsoStatement.{0, 0, u, v}) (hD : DisplayModelStatement.{u, v}) :
    JointStatement.{u, v} := by
  intro V E _ _ _ _ G D h3 hs hcol hne
  obtain ⟨n, π, hn, ⟨f⟩, -, hNP⟩ := hD V E G D h3 hs
  exact (hS _ _ V E (permGraph π) G f.symm).1 (hM n π hn
    (fun h ↦ hcol (hC _ _ V E (permGraph π) G f.symm h)) (hNP hne))

/-- **Corollary 1.8.** -/
theorem jointCorollaryStatement (hJ : JointLocalStatement.{u, v}) :
    JointCorollaryStatement.{u, v} := by
  intro V E _ _ _ _ G _ h3 _ _ _ M L c F U hsp hf hg
  obtain ⟨-, -, h, hF⟩ := hJ V E G h3 M L c F U hsp
  exact ⟨hF hf hg, h.1, h.2.1⟩

end FAssemble
end FrankPermutation
end GraphPuzzles
