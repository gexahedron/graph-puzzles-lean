module

public import GraphPuzzles.FiveFlowOddness.CountBMain
public import GraphPuzzles.FiveFlowOddness.Arith4Main
public import GraphPuzzles.FiveFlowOddness.D4AMain
public import GraphPuzzles.FiveFlowOddness.D23Main

@[expose] public section

/-!
# A minimum counterexample has no cyclic cut of four edges

The numbers of flows of the two shores, as functions of the values leaving `X`, have linear forms
and disjoint supports. So one pair of cut edges is opposite in every flow of one shore and in no
flow of the other, and one of the replacements by two new vertices contradicts this.
-/

namespace GraphPuzzles.FiveFlowOddness.D4

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {F : Finset E} {X : Finset V}

omit [DecidableEq E] in
/-- Passing to the values leaving `X` is an involution. -/
theorem outVal_outVal (x : E → ZMod 5) : outVal G X (outVal G X x) = x := by
  funext e
  unfold outVal
  split_ifs <;> simp

omit [DecidableEq E] in
/-- The values leaving `X` of a port tuple form a tuple. -/
theorem isTuple_outVal {x : E → ZMod 5} (hx : IsPortTuple G X x) :
    IsTuple (ports G X) (outVal G X x) :=
  ⟨fun _ he ↦ D23.outVal_ne_zero hx he, hx.2⟩

omit [DecidableEq E] in
theorem portTuple_outVal {z : E → ZMod 5} (hz : IsTuple (ports G X) z) :
    IsPortTuple G X (outVal G X z) := by
  refine ⟨fun e he ↦ ?_, by rw [outVal_outVal]; exact hz.2⟩
  unfold outVal
  split_ifs
  · exact hz.1 e he
  · exact neg_ne_zero.mpr (hz.1 e he)

omit [DecidableEq E] in
/-- Opposite values on two cut edges are opposite for both shores. -/
theorem opp_compl (x : E → ZMod 5) {a b : E} (ha : a ∈ ports G X) (hb : b ∈ ports G X) :
    outVal G Xᶜ x a + outVal G Xᶜ x b = 0 ↔ outVal G X x a + outVal G X x b = 0 := by
  classical
  have h := (ShoreFlow.shoreBasicStatement V E G X).2.2.2.1
  rw [h x a ha, h x b hb, ← neg_add, neg_eq_zero]

/-- The count of the shore `X` as a function of the values leaving `X`. -/
theorem linear_left (h5 : (ports G X).card ≤ 5) :
    HasLinearForm (ports G X) fun z ↦ (shoreCount G X (outVal G X z) : ℤ) := by
  obtain ⟨C, b, h⟩ := CountB.linearFormStatement V E G X h5
  refine ⟨C, b, fun z hz ↦ ?_⟩
  have h' := h _ (portTuple_outVal hz)
  rwa [outVal_outVal] at h'

/-- The count of the shore `Xᶜ` as a function of the values leaving `X`. -/
theorem linear_right (h5 : (ports G X).card ≤ 5) :
    HasLinearForm (ports G X) fun z ↦ (shoreCount G Xᶜ (outVal G X z) : ℤ) := by
  obtain ⟨C, b, h⟩ := CountB.linearFormStatement V E G Xᶜ (by rwa [ShoreFlow.ports_compl])
  refine ⟨C, b, fun z hz ↦ ?_⟩
  have h' := h _ (D23.portTuple_compl (portTuple_outVal hz))
  rw [ShoreFlow.ports_compl] at h'
  refine h'.trans (congrArg (C + ·) (Finset.sum_congr (Finset.filter_congr fun p hp ↦ ?_)
    fun _ _ ↦ rfl))
  obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.mp hp
  rw [opp_compl _ h1 h2, outVal_outVal]

theorem count_pos {Y : Finset V} {x : E → ZMod 5} (hx : Realizes G Y x) :
    0 < (shoreCount G Y (outVal G X (outVal G X x)) : ℤ) := by
  rw [outVal_outVal]
  exact_mod_cast ((ShoreFlow.shoreBasicStatement V E G Y).1 x).mpr hx

/-- A flow of the shore `Xᶜ` gives a tuple of values leaving `X`. -/
theorem portTuple_right {x : E → ZMod 5} (hx : Realizes G Xᶜ x) : IsPortTuple G X x := by
  have h := D23.portTuple_compl (ShoreFlow.portTupleStatement V E G Xᶜ x hx)
  rwa [compl_compl] at h

/-- In a graph without a flow no values on the cut are counted by both shores. -/
theorem disjoint_counts (hG : ¬ HasFiveFlow G) (z : E → ZMod 5) :
    (shoreCount G X (outVal G X z) : ℤ) = 0 ∨ (shoreCount G Xᶜ (outVal G X z) : ℤ) = 0 := by
  by_contra h
  have h1 : 0 < shoreCount G X (outVal G X z) := by omega
  have h2 : 0 < shoreCount G Xᶜ (outVal G X z) := by omega
  exact hG (ShoreFlow.glueStatement V E G X _ ((ShoreFlow.shoreBasicStatement V E G X).1 _ |>.mp h1)
    ((ShoreFlow.shoreBasicStatement V E G Xᶜ).1 _ |>.mp h2))

/-- One pair of cut edges is opposite in every flow of one shore and in no flow of the other. -/
theorem separated (hG : ¬ HasFiveFlow G) (h4 : (ports G X).card = 4)
    (hA : ∃ x, Realizes G X x) (hB : ∃ x, Realizes G Xᶜ x) :
    ∃ a b, a ∈ ports G X ∧ b ∈ ports G X ∧ a ≠ b ∧
      ((¬ RealizesApart G X a b ∧ ¬ RealizesPair G Xᶜ a b) ∨
        (¬ RealizesApart G Xᶜ a b ∧ ¬ RealizesPair G X a b)) := by
  have tA {x} (hx : Realizes G X x) := isTuple_outVal (ShoreFlow.portTupleStatement V E G X x hx)
  have tB {x} (hx : Realizes G Xᶜ x) := isTuple_outVal (portTuple_right hx)
  obtain ⟨a, b, ha, hb, hab, h⟩ := Arith4.arith4Statement E (ports G X) h4 _ _
    (linear_left h4.le.step) (linear_right h4.le.step)
    (fun _ _ ↦ ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩) (fun z _ ↦ disjoint_counts hG z)
    (hA.elim fun x hx ↦ ⟨_, tA hx, count_pos hx⟩) (hB.elim fun x hx ↦ ⟨_, tB hx, count_pos hx⟩)
  refine ⟨a, b, ha, hb, hab, h.imp ?_ ?_⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨x, hx, hne⟩ ↦ hne ((h1 _ (tA hx) (count_pos hx)).elim id id),
      fun ⟨x, hx, h0⟩ ↦ (h2 _ (tB hx) (count_pos hx)).1 ((opp_compl x ha hb).mp h0)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨x, hx, hne⟩ ↦ hne ((opp_compl x ha hb).mpr
        ((h1 _ (tB hx) (count_pos hx)).elim id id)),
      fun ⟨x, hx, h0⟩ ↦ (h2 _ (tA hx) (count_pos hx)).1 h0⟩

theorem ctx_compl {d : ℕ} (h : CutCtx G F X d) : CutCtx G F Xᶜ d :=
  ⟨h.min, h.below, (ShoreFlow.shoreBasicStatement V E G X).2.2.2.2.1.mpr h.cyclic,
    (Shore.cutCard_compl G X).trans h.card, h.even, h.odd⟩

/-- A pair of cut edges cannot be opposite in every flow of `X` and in no flow of `Xᶜ`. -/
theorem not_separated (h : CutCtx G F X 4) {a b : E} (ha : a ∈ ports G X) (hb : b ∈ ports G X)
    (hab : a ≠ b) (hA : ¬ RealizesApart G X a b) (hB : ¬ RealizesPair G Xᶜ a b) : False := by
  have h4 : (ports G X).card = 4 := h.card
  have hf : fports G F Xᶜ = fports G F X := by unfold fports; rw [ShoreFlow.ports_compl]
  have hle : (fports G F X).card ≤ 4 := (Finset.card_filter_le _ _).trans h4.le
  obtain ⟨r, hr⟩ : Even (fports G F X).card := Forest.factorPortsEvenStatement V E G F X h.even
  have hpair := (D4A.pair4Statement V E G F Xᶜ (ctx_compl h)).2 a b
    (by rwa [ShoreFlow.ports_compl]) (by rwa [ShoreFlow.ports_compl]) hab
  rw [hf] at hpair
  have htree := D4A.tree4Statement V E G F X h a b ha hb hab
  by_cases hlike : a ∈ F ↔ b ∈ F
  · have hn : ¬ ((fports G F X).card ≤ 2 ∨ fullOdd G F Xᶜ ≤ 3) := fun h' ↦ hB (hpair hlike h')
    have hadd := Fact.fullOddAddStatement V E G F X
    have hodd := h.odd
    exact hA (htree (Or.inr ⟨by omega, by omega⟩))
  · have h0 : (fports G F X).card ≠ 0 := fun h0 ↦ by
      have hn := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)
      exact hlike (iff_of_false (hn ha) (hn hb))
    have h4' : (fports G F X).card ≠ 4 := fun h4' ↦ by
      have hn := Finset.card_filter_eq_iff.mp (h4'.trans h4.symm)
      exact hlike (iff_of_true (hn a ha) (hn b hb))
    exact hA (htree (Or.inl ⟨by omega, by tauto⟩))

theorem cut4Statement : CutStatement.{u, v} 4 := by
  intro V E _ _ _ _ G hG hbelow X hX
  refine (hbelow X hX).lt_of_ne fun hd ↦ ?_
  obtain ⟨F, hF, hodd⟩ := hG.adm.factor
  have h : CutCtx G F X 4 := ⟨hG, hbelow, hX, hd.symm, hF, hodd⟩
  obtain ⟨a, b, ha, hb, hab, hs⟩ := separated hG.noFlow h.card
    (D4A.pair4Statement V E G F X h).1 (D4A.pair4Statement V E G F Xᶜ (ctx_compl h)).1
  rcases hs with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact not_separated h ha hb hab hA hB
  · exact not_separated (ctx_compl h) (by rwa [ShoreFlow.ports_compl])
      (by rwa [ShoreFlow.ports_compl]) hab hA (by rwa [compl_compl])

end GraphPuzzles.FiveFlowOddness.D4
