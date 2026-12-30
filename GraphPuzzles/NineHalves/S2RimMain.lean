module

public import GraphPuzzles.NineHalves.S2NumMain
public import GraphPuzzles.FrankPermutation.FCutsMain

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: the rim edges of a cyclic cut

`PreRimCutStatement`, the lemma of *Graph Puzzles IV.9* cited in the proof of v1 Lemma 2.5. It is
proved there for the model graph (`FrankPermutation.FCuts.modelCutsStatement`) and is carried
over along `S2Num.permIso F`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S2Rim

open LoopMultigraph SixFlow FiveFlowOddness RemovableCircuits

variable {n : ℕ} [NeZero n] (F : Frame n) (X : Finset (Frame.Vertex n))

/-- The set `X` of vertices of a frame as a set of vertices of the model graph. -/
abbrev toModel : Finset (Bool × Fin n) := X.map (S2Num.permIso F).vertexEquiv.toEmbedding

/-- An edge crosses `X` if and only if the corresponding edge of the model graph crosses the
corresponding set. -/
theorem crosses_toModel (e : Frame.Edge n) :
    Crosses (permGraph (S2Num.perm F)) (toModel F X) ((S2Num.permIso F).edgeEquiv e) ↔
      Crosses F.graph X e := by
  rw [FrankNonStrong.Pre.crosses_map, S2Num.pull_map]

theorem crosses_rim (c : Bool) (u : Fin n) :
    Crosses (permGraph (S2Num.perm F)) (toModel F X) (.inl (c, F.pos c u)) ↔
      Crosses F.graph X (.inl (c, u)) := crosses_toModel F X (.inl (c, u))

theorem crosses_spoke (u : Fin n) :
    Crosses (permGraph (S2Num.perm F)) (toModel F X) (.inr (F.pos false u)) ↔
      Crosses F.graph X (.inr u) := crosses_toModel F X (.inr u)

/-- The numbers of rim edges in the cut agree in a frame and in its model graph. -/
theorem rimCross_toModel (c : Bool) :
    FrankPermutation.rimCross (S2Num.perm F) (toModel F X) c = F.rimCut c X :=
  (Finset.card_equiv (F.pos c) fun u ↦ by simp [crosses_rim]).symm

/-- The numbers of spokes in the cut agree in a frame and in its model graph. -/
theorem spokeCross_toModel :
    FrankPermutation.spokeCross (S2Num.perm F) (toModel F X) = F.spokeCut X :=
  (Finset.card_equiv (F.pos false) fun u ↦ by simp [crosses_spoke]).symm

/-- A cyclic cut of a cycle permutation graph contains at least two edges of each rim or consists
of all `n` spokes. -/
theorem preRimCutStatement : PreRimCutStatement := by
  intro n _ F hn X hX
  have h := (FrankPermutation.FCuts.modelCutsStatement n (S2Num.perm F) hn).1 (toModel F X)
    ((S2Num.isCyclicCut_map (S2Num.permIso F) X).2 hX)
  simp only [rimCross_toModel, spokeCross_toModel] at h
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · exact .inl fun c ↦ by cases c <;> assumption
  · exact .inr ⟨fun c ↦ by cases c <;> assumption, h2⟩

end S2Rim
end NineHalves
end GraphPuzzles
