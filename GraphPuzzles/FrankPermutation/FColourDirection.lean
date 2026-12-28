module

public import GraphPuzzles.FrankPermutation.FrankStatements
public import GraphPuzzles.FiveFlowOddness.ValMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Directions of an edge set with divergence at most one

`directionStatement`: join every vertex of odd degree in `S` to a new vertex. By Hoffman's theorem
the resulting even edge set has a direction of divergence zero; its restriction to `S` is the
required direction.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FColour

open LoopMultigraph Frank FiveFlowOddness SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

theorem divergence_eq_div (G : LoopMultigraph V E) (w : E → ℤ) (v : V) :
    divergence G w v = div G w v := by
  unfold divergence div
  rw [Finset.sum_sub_distrib]

/-- The graph with a new vertex `none` and a new edge from every old vertex to it. -/
def cone (G : LoopMultigraph V E) : LoopMultigraph (Option V) (E ⊕ V) where
  endAt := Sum.elim (fun e i ↦ some (G.endAt e i)) fun v i ↦ if i = 0 then some v else none

theorem div_cone (G : LoopMultigraph V E) (w : E ⊕ V → ℤ) (v : V) :
    div (cone G) w (some v) = div G (fun e ↦ w (.inl e)) v + w (.inr v) := by
  unfold div
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [cone]
  ring

variable [DecidableEq E]

/-- The indicator of `S` and of the new edges at the vertices of odd degree in `S`. -/
def coneInd (G : LoopMultigraph V E) (S : Finset E) : E ⊕ V → ℤ :=
  Sum.elim (fun e ↦ if e ∈ S then 1 else 0) fun v ↦ if G.degreeIn S v % 2 = 1 then 1 else 0

theorem coneInd_cases (G : LoopMultigraph V E) (S : Finset E) (x : E ⊕ V) :
    coneInd G S x = 0 ∨ coneInd G S x = 1 := by
  rcases x with e | v
  · change (if e ∈ S then (1 : ℤ) else 0) = 0 ∨ (if e ∈ S then (1 : ℤ) else 0) = 1
    split_ifs <;> simp
  · change (if G.degreeIn S v % 2 = 1 then (1 : ℤ) else 0) = 0 ∨
      (if G.degreeIn S v % 2 = 1 then (1 : ℤ) else 0) = 1
    split_ifs <;> simp

theorem div_coneInd_some (G : LoopMultigraph V E) (S : Finset E) (v : V) :
    (2 : ℤ) ∣ div (cone G) (coneInd G S) (some v) := by
  rw [div_cone]
  have h1 : ((div G (fun e ↦ coneInd G S (.inl e)) v : ℤ) : ZMod 2) = (G.degreeIn S v : ZMod 2) := by
    rw [Val.div_cast_of_odd S _ (fun e he ↦ by simp [coneInd, he]) (fun e he ↦ by simp [coneInd, he])]
    exact Val.boundary_eq_degreeIn S v
  have h2 : ((div G (fun e ↦ coneInd G S (.inl e)) v : ℤ) : ZMod 2) =
      (((G.degreeIn S v : ℕ) : ℤ) : ZMod 2) := by rw [h1]; push_cast; rfl
  have h3 := (ZMod.intCast_eq_intCast_iff' _ _ 2).mp h2
  have h4 : coneInd G S (.inr v) = if G.degreeIn S v % 2 = 1 then 1 else 0 := rfl
  rw [h4]
  push_cast at h3
  split_ifs <;> omega

theorem div_coneInd (G : LoopMultigraph V E) (S : Finset E) (x : Option V) :
    (2 : ℤ) ∣ div (cone G) (coneInd G S) x := by
  rcases x with _ | v
  · have h := sum_univ_div (G := cone G) (coneInd G S)
    rw [Fintype.sum_option] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact (Finset.dvd_sum fun v _ ↦ div_coneInd_some G S v).neg_right
  · exact div_coneInd_some G S v

/-- **Directions of an edge set.** -/
theorem directionStatement : DirectionStatement.{u, v} := by
  intro V E _ _ _ _ G S
  choose d hd using fun x ↦ div_coneInd G S x
  have hsumY : ∀ Y : Finset (Option V),
      ∑ x ∈ Y, div (cone G) (coneInd G S) x = 2 * ∑ x ∈ Y, d x := fun Y ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ hd x
  have hsum : ∑ x, d x = 0 := by
    have h := hsumY Finset.univ
    rw [sum_univ_div] at h
    omega
  have hcut : SixFlow.CutCondition (cone G) (fun _ ↦ 0) (coneInd G S) d := by
    intro Y
    have h := hsumY Y
    rw [sum_div_eq_cross] at h
    have hcap : cap (cone G) (fun _ ↦ 0) (coneInd G S) Y =
        ∑ e, if (cone G).endAt e 0 ∈ Y ∧ (cone G).endAt e 1 ∉ Y then coneInd G S e else 0 := by
      unfold cap capTerm
      exact Finset.sum_congr rfl fun e _ ↦ by simp
    have h0 : ∀ p : E ⊕ V → Prop, ∀ _ : DecidablePred p,
        0 ≤ ∑ e, if p e then coneInd G S e else 0 := fun p _ ↦
      Finset.sum_nonneg fun e _ ↦ by
        rcases coneInd_cases G S e with h | h <;> rw [h] <;> split_ifs <;> norm_num
    have h1 := h0 (fun e ↦ (cone G).endAt e 0 ∈ Y ∧ (cone G).endAt e 1 ∉ Y) inferInstance
    have h2 := h0 (fun e ↦ (cone G).endAt e 0 ∉ Y ∧ (cone G).endAt e 1 ∈ Y) inferInstance
    rw [hcap]
    linarith
  obtain ⟨ψ, hψ, hdiv⟩ := hoffman (G := cone G) (fun _ ↦ 0) (coneInd G S)
    (fun e ↦ by rcases coneInd_cases G S e with h | h <;> simp [h]) d hsum hcut
  let W : E ⊕ V → ℤ := (2 : ℤ) • ψ - coneInd G S
  have hW : ∀ x, W x = 2 * ψ x - coneInd G S x := fun _ ↦ rfl
  have hW0 : ∀ x, div (cone G) W x = 0 := fun x ↦ by
    rw [div_sub, div_zsmul, hdiv, hd, smul_eq_mul, sub_self]
  have hval : ∀ x, (coneInd G S x = 0 → W x = 0) ∧ (coneInd G S x = 1 → W x = 1 ∨ W x = -1) := by
    intro x
    have h := hψ x
    rw [hW]
    constructor <;> intro h' <;> rw [h'] at h ⊢ <;> omega
  have hdv : ∀ v, divergence G (fun e ↦ W (.inl e)) v = -W (.inr v) := fun v ↦ by
    have h := hW0 (some v)
    rw [div_cone] at h
    rw [divergence_eq_div]
    linarith
  refine ⟨fun e ↦ W (.inl e), ⟨fun e he ↦ (hval _).1 (by simp [coneInd, he]),
    fun e he ↦ (hval _).2 (by simp [coneInd, he])⟩, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hdv, abs_neg]
    rcases coneInd_cases G S (.inr v) with h | h
    · rw [(hval _).1 h]; norm_num
    · rcases (hval _).2 h with h' | h' <;> rw [h'] <;> norm_num
  · rw [hdv, (hval _).1 (by simp [coneInd, hv]), neg_zero]

end FColour
end FrankPermutation
end GraphPuzzles
