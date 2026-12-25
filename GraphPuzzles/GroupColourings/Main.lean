module

public import GraphPuzzles.GroupColourings.SixLines

@[expose] public section

/-!
# Theorem 1.1 of GP V.3

Every bridgeless cubic graph, with loops and parallel edges allowed, has a proper
`ℤ₃ × ℤ₃`-colouring: MS05 Theorem 1.1 (`exists_fano_six_lines`) gives a Fano colouring with at
most six lines, Lemma 2.1 (`startingData_of_fano`) the starting data, and Section 3
(`exists_properColouring_of_startingData`) the colouring.
-/

namespace GraphPuzzles.GroupColourings

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Lemma 2.1 (starting data).** -/
theorem startingData (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    ∃ M : Finset E, (∀ v, G.degreeIn M v = 1) ∧ ∃ U ⊆ M, IsAcyclicFor (qEnds G M) U ∧
      (∀ C, Even (qdeg G M (M \ U) C)) ∧
      ∀ Z : Finset (Circ G M), (∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)) →
        Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card := by
  obtain ⟨c, hc, h6⟩ := exists_fano_six_lines G hcubic hb
  exact startingData_of_fano G hcubic hc h6

/-- **Theorem 1.1.** Every bridgeless cubic graph admits a proper `ℤ₃ × ℤ₃`-colouring. -/
theorem exists_properColouring_Z3Z3 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∃ c : E → ZMod 3 × ZMod 3, IsProperColouring G c := by
  obtain ⟨M, hM, U, hUM, hac, hi, hii⟩ := startingData G hcubic hb
  exact exists_properColouring_of_startingData G hcubic (loopless_of_bridgeless G hcubic hb) M hM
    U hUM hac hi hii

/-- **Theorem 1.1, Möbius–Kantor form.** Every bridgeless cubic graph has a colouring by the
Möbius–Kantor configuration `C(ℤ₃ × ℤ₃)`. -/
theorem exists_mobiusKantor_colouring (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∃ c : E → Pt, IsConfigColouring G C33 c := by
  obtain ⟨c, hc⟩ := exists_properColouring_Z3Z3 G hcubic hb
  exact ⟨c, (isProperColouring_iff_isConfigColouring_C33 G hcubic c).mp hc⟩

/-- **Theorem 1.1, affine form.** Every bridgeless cubic graph has an `AG(2,3)`-colouring that
leaves one of the nine points unused. -/
theorem exists_AG23_colouring_missing_point (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) :
    ∃ c : E → Pt, IsConfigColouring G AG23 c ∧ ∃ p : Pt, ∀ e, c e ≠ p :=
  (exists_properColouring_iff_AG23 G hcubic).mp (exists_properColouring_Z3Z3 G hcubic hb)

end GraphPuzzles.GroupColourings
