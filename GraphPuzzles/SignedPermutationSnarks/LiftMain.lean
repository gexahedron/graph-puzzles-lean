module

public import GraphPuzzles.SignedPermutationSnarks.LiftBasic
public import GraphPuzzles.SignedPermutationSnarks.LiftCut

@[expose] public section

/-!
# Lemma 2.7: lifting a nowhere-zero `𝔽₅`-flow to a nowhere-zero `5`-flow

`lift_reps`: the lift for representatives with all vertex sums `5`. `lift_general`: the
switching at the vertices with sum `10`. `liftStatement`: the model display.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Lift

open LoopMultigraph SignedFlowSix RemovableCircuits

section General

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem lift_reps (hW : SignedPermutationSnarks.WeightedStatement) {neg : E → Bool}
    {r : E → Fin 2 → ℕ} (R : Reps G neg r) (hV : Even (Fintype.card V)) (hC : CutHyp G) :
    ∃ z : E → Fin 2 → ℤ, (∀ e i, z e i = r e i ∨ z e i = r e i - 5) ∧
      (∀ v, ∑ h ∈ ends G v, z h.1 h.2 = 0) ∧ (∀ e, neg e = true → z e 1 = z e 0) ∧
      (∀ e, neg e = false → z e 1 = - z e 0) := by
  obtain ⟨M, hM⟩ := hW (HV V neg) (H R) (wt G neg r) 5 (even_card R hV) (by norm_num)
    (wt_symm R) (fun _ _ ↦ Iff.rfl) (wt_degree R) (fun X hX ↦ boundary_ge R hV hC hX)
  exact flow_of_matching R M hM

theorem val_bounds : ∀ a : ZMod 5, a ≠ 0 → 1 ≤ a.val ∧ a.val ≤ 4 ∧ (-a).val = 5 - a.val := by
  decide

theorem lift_general (hW : SignedPermutationSnarks.WeightedStatement) (neg : E → Bool)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hs : ∀ h h' : E × Fin 2, G.endAt h.1 h.2 = G.endAt h'.1 h'.2 →
      G.endAt h.1 (1 - h.2) = G.endAt h'.1 (1 - h'.2) → h = h')
    (h3 : ∀ v, (ends G v).card = 3) (hV : Even (Fintype.card V)) (hC : CutHyp G)
    (φ : E → Fin 2 → ZMod 5) (hneg : ∀ e, neg e = true → φ e 1 = φ e 0)
    (hpos : ∀ e, neg e = false → φ e 1 = - φ e 0) (hv : ∀ v, ∑ h ∈ ends G v, φ h.1 h.2 = 0)
    (hz : ∀ e, φ e 0 ≠ 0) :
    ∃ ψ : E → Fin 2 → ℤ, (∀ e, neg e = true → ψ e 1 = ψ e 0) ∧
      (∀ e, neg e = false → ψ e 1 = - ψ e 0) ∧ (∀ v, ∑ h ∈ ends G v, ψ h.1 h.2 = 0) ∧
      ∀ e i, ((ψ e i : ℤ) : ZMod 5) = φ e i ∧ 1 ≤ |ψ e i| ∧ |ψ e i| ≤ 4 := by
  have hz' : ∀ e i, φ e i ≠ 0 := by
    intro e i
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact hz e
    · cases hn : neg e with
      | true => rw [hneg e hn]; exact hz e
      | false => rw [hpos e hn]; exact neg_ne_zero.2 (hz e)
  have hb := fun e i ↦ val_bounds (φ e i) (hz' e i)
  let S : V → ℕ := fun v ↦ ∑ h ∈ ends G v, (φ h.1 h.2).val
  have hS : ∀ v, S v = 5 ∨ S v = 10 := by
    intro v
    have h5 : 5 ∣ S v := by
      rw [← ZMod.natCast_eq_zero_iff]
      simp only [S, Nat.cast_sum, ZMod.natCast_val, ZMod.cast_id', id_eq]
      exact hv v
    have h1 : (ends G v).card • 1 ≤ S v := Finset.card_nsmul_le_sum _ _ _ fun h _ ↦ (hb _ _).1
    have h2 : S v ≤ (ends G v).card • 4 := Finset.sum_le_card_nsmul _ _ _ fun h _ ↦ (hb _ _).2.1
    rw [h3] at h1 h2
    simp only [smul_eq_mul] at h1 h2
    omega
  let s : V → Bool := fun v ↦ decide (S v = 10)
  let r : E → Fin 2 → ℕ := fun e i ↦
    if s (G.endAt e i) then 5 - (φ e i).val else (φ e i).val
  let neg' : E → Bool := fun e ↦ xor (neg e) (xor (s (G.endAt e 0)) (s (G.endAt e 1)))
  have hends : ∀ e, (neg e = true → (φ e 1).val = (φ e 0).val) ∧
      (neg e = false → (φ e 1).val = 5 - (φ e 0).val) := fun e ↦
    ⟨fun h ↦ by rw [hneg e h], fun h ↦ by rw [hpos e h, (hb e 0).2.2]⟩
  have R : Reps G neg' r := by
    refine ⟨hl, hs, h3, ?_, ?_, ?_, ?_, ?_⟩
    · intro e i
      have := hb e i
      simp only [r]; split_ifs <;> omega
    · intro e i
      have := hb e i
      simp only [r]; split_ifs <;> omega
    · intro v
      have hr : ∑ h ∈ ends G v, r h.1 h.2 =
          ∑ h ∈ ends G v, if s v then 5 - (φ h.1 h.2).val else (φ h.1 h.2).val := by
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have : G.endAt h.1 h.2 = v := by simpa [ends] using hh
        simp only [r, this]
      rw [hr]
      by_cases h10 : S v = 10
      · have hsv : s v = true := by simp [s, h10]
        simp only [hsv, ↓reduceIte]
        have : ∑ h ∈ ends G v, (5 - (φ h.1 h.2).val) + S v = 15 := by
          simp only [S]
          rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun h _ ↦
            Nat.sub_add_cancel ((hb h.1 h.2).2.1.trans (by norm_num))]
          simp [h3]
        omega
      · have hsv : s v = false := by simp [s, h10]
        simp only [hsv, Bool.false_eq_true, ↓reduceIte]
        exact (hS v).resolve_right h10
    · intro e hn
      have h0 := hb e 0
      have h1 := hends e
      simp only [neg', r] at hn ⊢
      cases h : neg e <;> cases a : s (G.endAt e 0) <;> cases b : s (G.endAt e 1) <;>
        simp [h, a, b] at hn h1 ⊢ <;> omega
    · intro e hn
      have h0 := hb e 0
      have h1 := hends e
      simp only [neg', r] at hn ⊢
      cases h : neg e <;> cases a : s (G.endAt e 0) <;> cases b : s (G.endAt e 1) <;>
        simp [h, a, b] at hn h1 ⊢ <;> omega
  obtain ⟨z, z1, z2, z3, z4⟩ := lift_reps hW R hV hC
  refine ⟨fun e i ↦ if s (G.endAt e i) then - z e i else z e i, ?_, ?_, ?_, ?_⟩
  · intro e hn
    have h3 := z3 e
    have h4 := z4 e
    simp only [neg', hn] at h3 h4
    cases a : s (G.endAt e 0) <;> cases b : s (G.endAt e 1) <;> simp [a, b] at h3 h4 ⊢ <;> omega
  · intro e hn
    have h3 := z3 e
    have h4 := z4 e
    simp only [neg', hn] at h3 h4
    cases a : s (G.endAt e 0) <;> cases b : s (G.endAt e 1) <;> simp [a, b] at h3 h4 ⊢ <;> omega
  · intro v
    have hr : ∑ h ∈ ends G v, (if s (G.endAt h.1 h.2) then - z h.1 h.2 else z h.1 h.2) =
        ∑ h ∈ ends G v, (if s v then -1 else 1) * z h.1 h.2 := by
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have : G.endAt h.1 h.2 = v := by simpa [ends] using hh
      rw [this]
      split_ifs <;> ring
    rw [hr, ← Finset.mul_sum, z2 v, mul_zero]
  · intro e i
    have h1 := z1 e i
    have hr1 := R.one_le e i
    have hr4 := R.le_four e i
    have h50 : (5 : ZMod 5) = 0 := by decide
    have hzr : ((z e i : ℤ) : ZMod 5) = (r e i : ZMod 5) := by
      rcases h1 with h | h <;> rw [h] <;> push_cast
      · rfl
      · rw [h50, sub_zero]
    have habs : 1 ≤ |z e i| ∧ |z e i| ≤ 4 := by
      rcases h1 with h | h
      · rw [abs_of_pos (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hval : (((φ e i).val : ℕ) : ZMod 5) = φ e i := ZMod.natCast_zmod_val _
    cases a : s (G.endAt e i) with
    | true =>
      simp only [a, ↓reduceIte, abs_neg]
      refine ⟨?_, habs⟩
      have hre : r e i = 5 - (φ e i).val := by simp only [r, a, ↓reduceIte]
      rw [Int.cast_neg, hzr, hre, Nat.cast_sub ((hb e i).2.1.trans (by norm_num)), hval]
      push_cast
      rw [h50, zero_sub, neg_neg]
    | false =>
      simp only [a, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, habs⟩
      have hre : r e i = (φ e i).val := by simp only [r, a, Bool.false_eq_true, ↓reduceIte]
      rw [hzr, hre, hval]

end General

/-- **Lemma 2.7**, for the model display. -/
theorem liftStatement (hW : SignedPermutationSnarks.WeightedStatement)
    (hC : ModelCutStatement) : LiftStatement := by
  intro n π neg hn φ hφ hz
  have hsg : ∀ (R : Type) [CommRing R] (e : (model π neg).E),
      (neg e = true → sgnIn R (model π neg) e = -1) ∧
      (neg e = false → sgnIn R (model π neg) e = 1) := by
    intro R _ e
    constructor <;> intro h <;> simp [sgnIn, model, h]
  obtain ⟨ψ, h1, h2, h3, h4⟩ := lift_general (G := permGraph π) hW neg
    (perm_loopless π (by omega)) (perm_simple π (by omega)) (perm_cubic π)
    (by simp [Fintype.card_prod])
    (fun Y hY hY' ↦ ⟨(hC n π Y (by omega) hY hY').1, (hC n π Y (by omega) hY hY').2 hn⟩)
    φ
    (fun e he ↦ by rw [hφ.ends e, (hsg _ e).1 he]; ring)
    (fun e he ↦ by rw [hφ.ends e, (hsg _ e).2 he]; ring)
    (fun v ↦ hφ.vertex v) hz
  refine ⟨ψ, ⟨fun e ↦ ?_, fun v ↦ h3 v⟩, h4⟩
  cases he : neg e with
  | true => rw [(hsg ℤ e).1 he, h1 e he]; ring
  | false => rw [(hsg ℤ e).2 he, h2 e he]; ring

end Lift
end SignedPermutationSnarks
end GraphPuzzles
