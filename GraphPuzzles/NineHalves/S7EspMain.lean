module

public import GraphPuzzles.NineHalves.S2CutBasic
public import GraphPuzzles.NineHalves.S2FiveMain
public import GraphPuzzles.NineHalves.S3PathMain
public import GraphPuzzles.NineHalves.S4BlkMain
public import GraphPuzzles.NineHalves.S4ParMain
public import GraphPuzzles.NineHalves.S6Statements

@[expose] public section

/-! # Inactive labels and incident edge parities -/

namespace GraphPuzzles
namespace NineHalves
namespace S7Esp

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- If a cyclic cut with five edges splits the label `z`, then no rim edge at the vertices over `z` lies in the
cut. -/
theorem same_side (hcyc : NoCyclicCutBelow F.graph 5) (hn : 7 ≤ n) {Z : Finset (Frame.Vertex n)}
    (hZ : IsCyclicCut F.graph Z) (h5 : cutCard F.graph Z = 5) {z : Fin n}
    (hz : Frame.IsSplit Z z) {c : Bool} {v : Fin n} (hv : F.Adj c z v) :
    (c, z) ∈ Z ↔ (c, v) ∈ Z := by
  have hends := (S2Five.preFivecutStatement n F hcyc hn Z hZ h5).1
  have hs : Crosses F.graph Z (.inr z) := (S2Cut.crosses_inr_iff_isSplit F).2 hz
  obtain ⟨i, hi⟩ : ∃ i, F.graph.endAt (.inr z) i = (c, z) := by
    cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  by_contra hne
  rcases hv with rfl | rfl
  · have hc : Crosses F.graph Z (.inl (c, z)) := (S2Cut.crosses_inl F).2 hne
    exact hends _ _ hs hc (by simp) i 0 hi
  · have hc : Crosses F.graph Z (.inl (c, v)) :=
      (S2Cut.crosses_inl F).2 fun h ↦ hne h.symm
    exact hends _ _ hs hc (by simp) i 1 hi

/-- An active label of a counterexample is split by a substantial cut. -/
theorem exists_substantial_of_isActive (hF : F.IsCounter) {t : Fin n} (ht : F.IsActive t) :
    ∃ U, F.IsSubstantial U ∧ Frame.IsSplit U t := by
  obtain ⟨x, y, hc, ha⟩ := ht
  obtain ⟨⟨U, hpos, hviol⟩, hall⟩ := S4Blk.acBlockedStatement S2Five.preFivecutStatement
    S2Five.preLongPathStatement S3Path.sgPathStatement n F hF x t y hc ha
  obtain ⟨⟨hU, h5, hsplit⟩, -, -, -, -, h7, h7'⟩ := hall U hpos hviol
  exact ⟨U, ⟨hU, h5, by omega, by omega⟩, (hsplit t).2 rfl⟩

/-- At an inactive label the two edges of each rim are steps of one parity. -/
theorem isOddStep_pred_iff (hn : 3 ≤ n) (hodd : Odd n) {t : Fin n} (ht : ¬ F.IsActive t) (c : Bool) :
    F.IsOddStep (c, F.pred c t) ↔ F.IsOddStep (c, t) := by
  obtain ⟨h1, h2, -⟩ := (S4Par.not_isActive_iff F hn hodd t).1 ht
  simp only [Frame.IsOddStep, Frame.head, S2Dist.succ_pred, Nat.odd_iff]
  cases c
  · simp only [Bool.not_false]
    rw [h2]
  · simp only [Bool.not_true]
    rw [h1]

end S7Esp
end NineHalves
end GraphPuzzles
