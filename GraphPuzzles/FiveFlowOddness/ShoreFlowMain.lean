module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Flows on shores: gluing, port tuples, basic facts, integer lifts
-/

namespace GraphPuzzles.FiveFlowOddness.ShoreFlow

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {X : Finset V}

omit [DecidableEq E] in
/-- The divergence at `w` depends only on the edges at `w`. -/
theorem div_congr {A : Type*} [AddCommGroup A] {f g : E → A} {w : V}
    (h : ∀ e, G.endAt e 0 = w ∨ G.endAt e 1 = w → f e = g e) : div G f w = div G g w := by
  unfold div
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
  · by_cases h0 : G.endAt e 0 = w
    · rw [h e (Or.inl h0)]
    · rw [ite_eq_right h0, ite_eq_right h0]
  · by_cases h1 : G.endAt e 1 = w
    · rw [h e (Or.inr h1)]
    · rw [ite_eq_right h1, ite_eq_right h1]

omit [DecidableEq E] in
theorem mem_ports {e : E} : e ∈ ports G X ↔ Crosses G X e := by
  simp [ports]

omit [DecidableEq E] in
theorem crosses_compl (e : E) : Crosses G Xᶜ e ↔ Crosses G X e := by
  simp only [Crosses, Finset.mem_compl]
  tauto

omit [DecidableEq E] in
theorem ports_compl : ports G Xᶜ = ports G X := by
  ext e
  rw [mem_ports, mem_ports, crosses_compl]

theorem glueStatement : GlueStatement.{u, v} := by
  intro V E _ _ _ _ G X x ⟨a, ⟨ha, _, haD⟩, hax⟩ ⟨b, ⟨hb, _, hbD⟩, hbx⟩
  refine ⟨fun e ↦ if Meets G X e then a e else b e, fun w ↦ ?_, fun e ↦ ?_⟩
  · by_cases hw : w ∈ X
    · rw [← haD w hw]
      refine div_congr fun e he ↦ ite_eq_left ?_
      rcases he with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr hw
    · rw [← hbD w (Finset.mem_compl.mpr hw)]
      refine div_congr fun e he ↦ ?_
      by_cases hm : Meets G X e
      · have hc : Crosses G X e := by
          rcases he with rfl | rfl
          · exact Or.inr ⟨hw, hm.resolve_left hw⟩
          · exact Or.inl ⟨hm.resolve_right hw, hw⟩
        have hp : e ∈ ports G X := mem_ports.mpr hc
        simp only [ite_eq_left hm]
        rw [hax e hp, hbx e (by rwa [ports_compl])]
      · simp only [ite_eq_right hm]
  · by_cases hm : Meets G X e
    · simp only [ite_eq_left hm]
      exact ha e hm
    · simp only [ite_eq_right hm]
      exact hb e (Or.inl (Finset.mem_compl.mpr fun h ↦ hm (Or.inl h)))

omit [DecidableEq E] in
/-- The outward sum over the cut is the sum of the divergences over the shore. -/
theorem sum_outVal (f : E → ZMod 5) :
    ∑ e ∈ ports G X, outVal G X f e = ∑ w ∈ X, div G f w := by
  rw [sum_div_eq_cross, ← Finset.sum_sub_distrib, ports, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;>
    simp [Crosses, outVal, h0, h1]

theorem portTupleStatement : PortTupleStatement.{u, v} := by
  intro V E _ _ _ _ G X x ⟨a, ⟨ha, _, haD⟩, hax⟩
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [← hax e he]
    refine ha e ?_
    rcases mem_ports.mp he with h | h
    · exact Or.inl h.1
    · exact Or.inr h.2
  · rw [← Finset.sum_eq_zero haD, ← sum_outVal]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [outVal, hax e he]

theorem shoreBasicStatement : ShoreBasicStatement.{u, v} := by
  intro V E _ _ _ _ G X
  refine ⟨fun x ↦ ?_, ports_compl, ?_, fun x e he ↦ ?_, ?_, ?_⟩
  · unfold shoreCount Realizes
    rw [Finset.card_pos]
    simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  · exact congrArg Finset.card (ports_compl (G := G) (X := X))
  · rcases mem_ports.mp he with h | h <;> simp [outVal, h.1]
  · unfold IsCyclicCut
    rw [compl_compl, and_comm]
  · rintro x c hc ⟨a, ⟨ha, ha0, haD⟩, hax⟩
    have hmul : ∀ s t : ZMod 5, s ≠ 0 → t ≠ 0 → s * t ≠ 0 := by decide
    refine ⟨fun e ↦ c * a e, ⟨fun e he ↦ hmul c _ hc (ha e he), fun e he ↦ ?_,
      fun w hw ↦ ?_⟩, fun e he ↦ ?_⟩
    · simp only [ha0 e he, mul_zero]
    · have h := div_map (G := G) (AddMonoidHom.mulLeft c) a w
      rw [haD w hw, map_zero] at h
      exact h
    · simp only [hax e he]

theorem integerStatement : IntegerStatement.{u, v} := by
  rintro V E _ _ _ _ G ⟨f, hf, hf0⟩
  obtain ⟨φ, hφ, hmod, hlt⟩ := tutte_lift_zmod 5 f hf
  refine ⟨φ, hφ, fun e ↦ ⟨abs_pos.mpr fun h ↦ hf0 e ?_, by exact_mod_cast hlt e⟩⟩
  rw [← hmod e, h, Int.cast_zero]

end GraphPuzzles.FiveFlowOddness.ShoreFlow
