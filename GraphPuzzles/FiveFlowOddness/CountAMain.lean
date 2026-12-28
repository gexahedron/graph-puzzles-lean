module

public import GraphPuzzles.FiveFlowOddness.Statements

@[expose] public section

/-!
# Counting edge functions with prescribed divergence

The number of functions supported on a set `T` of edges inside `X` with divergence `δ` on `X` is
a constant when `δ` sums to zero on every subset of `X` that no edge of `T` leaves, and zero
otherwise (`demandCountStatement`). Induction on `T`, splitting by the value of the new edge.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace CountA

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {X Y Z K : Finset V} {T : Finset E} {e : E}

/-- The demand left when the edge `e` has the value `t`. -/
def shift (G : LoopMultigraph V E) (e : E) (t : ZMod 5) (δ : V → ZMod 5) : V → ZMod 5 :=
  fun w ↦ δ w - div G (Pi.single e t) w

theorem sum_shift (δ : V → ZMod 5) (t : ZMod 5) (Y : Finset V) :
    ∑ w ∈ Y, shift G e t δ w = ∑ w ∈ Y, δ w -
      ((if G.endAt e 0 ∈ Y then t else 0) - if G.endAt e 1 ∈ Y then t else 0) := by
  have key : ∀ i : Fin 2, (∑ f, if G.endAt f i ∈ Y then (Pi.single e t : E → ZMod 5) f else 0) =
      if G.endAt e i ∈ Y then t else 0 := by
    intro i
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hf
      simp [Pi.single_eq_of_ne hf]
    · intro h
      exact absurd (Finset.mem_univ e) h
  unfold shift
  rw [Finset.sum_sub_distrib, sum_div, key, key]

/-! ### Closed sets -/

theorem closed_insert_iff : IsClosedFor G (insert e T) Y ↔
    (G.endAt e 0 ∈ Y ↔ G.endAt e 1 ∈ Y) ∧ IsClosedFor G T Y := by
  unfold IsClosedFor
  rw [Finset.forall_mem_insert]
  refine and_congr_left fun _ ↦ ?_
  unfold Crosses
  tauto

omit [DecidableEq E] in
theorem closed_sdiff (hY : IsClosedFor G T Y) (hZ : IsClosedFor G T Z) :
    IsClosedFor G T (Y \ Z) := by
  intro f hf
  have h1 := hY f hf
  have h2 := hZ f hf
  unfold Crosses at *
  simp only [Finset.mem_sdiff]
  tauto

omit [DecidableEq V] [DecidableEq E] in
theorem closed_self (hT : ∀ f ∈ T, Inside G X f) : IsClosedFor G T X := by
  intro f hf
  have h := hT f hf
  unfold Inside at h
  unfold Crosses
  tauto

open Classical in
/-- The intersection of all closed subsets of `X` that contain `a`. -/
noncomputable def hull (G : LoopMultigraph V E) (X : Finset V) (T : Finset E) (a : V) :
    Finset V :=
  X.filter fun w ↦ ∀ Y ⊆ X, IsClosedFor G T Y → a ∈ Y → w ∈ Y

omit [DecidableEq E] in
theorem mem_hull {a w : V} : w ∈ hull G X T a ↔
    w ∈ X ∧ ∀ Y ⊆ X, IsClosedFor G T Y → a ∈ Y → w ∈ Y := by
  classical
  unfold hull
  rw [Finset.mem_filter]

omit [DecidableEq E] in
theorem hull_step {a p q : V} (hp : p ∈ hull G X T a) (hq : q ∈ X)
    (h : ∀ Y, IsClosedFor G T Y → p ∈ Y → q ∈ Y) : q ∈ hull G X T a :=
  mem_hull.2 ⟨hq, fun Y hYX hY ha ↦ h Y hY ((mem_hull.1 hp).2 Y hYX hY ha)⟩

omit [DecidableEq E] in
theorem closed_hull (hT : ∀ f ∈ T, Inside G X f) (a : V) : IsClosedFor G T (hull G X T a) := by
  intro f hf hc
  have hin := hT f hf
  rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine h1 (hull_step h0 hin.2 fun Y hY hp ↦ ?_)
    by_contra hq
    exact hY f hf (Or.inl ⟨hp, hq⟩)
  · refine h0 (hull_step h1 hin.1 fun Y hY hp ↦ ?_)
    by_contra hq
    exact hY f hf (Or.inr ⟨hq, hp⟩)

/-! ### Balanced demands -/

/-- No closed set separates the ends of the new edge. -/
theorem balanced_shift_of_not_sep
    (h : ∀ Y ⊆ X, IsClosedFor G T Y → (G.endAt e 0 ∈ Y ↔ G.endAt e 1 ∈ Y))
    (δ : V → ZMod 5) (t : ZMod 5) :
    IsBalancedFor G X T (shift G e t δ) ↔ IsBalancedFor G X (insert e T) δ := by
  constructor
  · intro H Y hYX hY
    obtain ⟨hi, hY⟩ := closed_insert_iff.1 hY
    have := H Y hYX hY
    rw [sum_shift] at this
    simpa [hi] using this
  · intro H Y hYX hY
    have hi := h Y hYX hY
    rw [sum_shift, H Y hYX (closed_insert_iff.2 ⟨hi, hY⟩)]
    simp [hi]

/-- The closed set `K` separates the ends of the new edge and is the least closed set containing
the first end. -/
theorem balanced_shift_of_sep (hX : IsClosedFor G (insert e T) X)
    (hKX : K ⊆ X) (hK : IsClosedFor G T K) (h0 : G.endAt e 0 ∈ K) (h1 : G.endAt e 1 ∉ K)
    (hmin : ∀ Y ⊆ X, IsClosedFor G T Y → G.endAt e 0 ∈ Y → K ⊆ Y)
    (δ : V → ZMod 5) (t : ZMod 5) :
    IsBalancedFor G X T (shift G e t δ) ↔
      IsBalancedFor G X (insert e T) δ ∧ t = ∑ w ∈ K, δ w := by
  constructor
  · intro H
    constructor
    · intro Y hYX hY
      obtain ⟨hi, hY⟩ := closed_insert_iff.1 hY
      have := H Y hYX hY
      rw [sum_shift] at this
      simpa [hi] using this
    · have := H K hKX hK
      rw [sum_shift, ite_eq_left h0, ite_eq_right h1, sub_zero] at this
      exact (sub_eq_zero.1 this).symm
  · rintro ⟨H, ht⟩
    -- a closed set containing only the first end has sum `t`
    have main : ∀ Y ⊆ X, IsClosedFor G T Y → G.endAt e 0 ∈ Y → G.endAt e 1 ∉ Y →
        ∑ w ∈ Y, δ w = t := by
      intro Y hYX hY ha hb
      have hs := H (Y \ K) (Finset.sdiff_subset.trans hYX)
        (closed_insert_iff.2 ⟨by simp [h0, hb], closed_sdiff hY hK⟩)
      rw [← Finset.sum_sdiff (hmin Y hYX hY ha), hs, zero_add, ht]
    intro Y hYX hY
    rw [sum_shift]
    by_cases ha : G.endAt e 0 ∈ Y <;> by_cases hb : G.endAt e 1 ∈ Y
    · have := H Y hYX (closed_insert_iff.2 ⟨by simp [ha, hb], hY⟩)
      simp [ha, hb, this]
    · simp [ha, hb, main Y hYX hY ha hb]
    · have hc := main (X \ Y) Finset.sdiff_subset (closed_sdiff (closed_insert_iff.1 hX).2 hY)
        (Finset.mem_sdiff.2 ⟨hKX h0, ha⟩) (by simp [hb])
      have hs := Finset.sum_sdiff (f := δ) hYX
      rw [hc, H X subset_rfl hX] at hs
      rw [ite_eq_right ha, ite_eq_left hb, zero_sub, sub_neg_eq_add, add_comm]
      exact hs
    · have := H Y hYX (closed_insert_iff.2 ⟨by simp [ha, hb], hY⟩)
      simp [ha, hb, this]

/-! ### The count -/

/-- Splitting by the value of the new edge. -/
theorem demandCount_insert (he : e ∉ T) (δ : V → ZMod 5) :
    demandCount G X (insert e T) δ = ∑ t, demandCount G X T (shift G e t δ) := by
  classical
  unfold demandCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ψ : E → ZMod 5 ↦ ψ e) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.card_nbij' (fun ψ ↦ ψ - Pi.single e t) (fun ψ ↦ ψ + Pi.single e t) ?_ ?_
    (fun ψ _ ↦ sub_add_cancel _ _) (fun ψ _ ↦ add_sub_cancel_right _ _)
  · intro ψ hψ
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hψ ⊢
    obtain ⟨⟨hs, hd⟩, ht⟩ := hψ
    refine ⟨fun f hf ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hfe : f = e
      · subst hfe
        simp [ht]
      · simp [Pi.single_eq_of_ne hfe, hs f (by simp [hfe, hf])]
    · rw [div_sub, hd w hw, shift]
  · intro ψ hψ
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hψ ⊢
    obtain ⟨hs, hd⟩ := hψ
    refine ⟨⟨fun f hf ↦ ?_, fun w hw ↦ ?_⟩, by simp [hs e he]⟩
    · rw [Finset.mem_insert, not_or] at hf
      simp [Pi.single_eq_of_ne hf.1, hs f hf.2]
    · rw [div_add, hd w hw, shift, sub_add_cancel]

omit [DecidableEq V] [DecidableEq E] in
theorem balanced_empty (δ : V → ZMod 5) :
    IsBalancedFor G X ∅ δ ↔ ∀ w ∈ X, δ w = 0 := by
  constructor
  · intro H w hw
    simpa using H {w} (by simpa using hw) (fun f hf ↦ absurd hf (Finset.notMem_empty f))
  · intro H Y hYX _
    exact Finset.sum_eq_zero fun w hw ↦ H w (hYX hw)

open Classical in
theorem demandCount_empty (δ : V → ZMod 5) :
    demandCount G X ∅ δ = if IsBalancedFor G X ∅ δ then 1 else 0 := by
  unfold demandCount
  split_ifs with h
  · rw [balanced_empty] at h
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.notMem_empty, not_false_eq_true, forall_true_left]
    constructor
    · rintro ⟨hs, -⟩
      exact funext hs
    · rintro rfl
      exact ⟨fun _ ↦ rfl, fun w hw ↦ by rw [SixFlow.div_zero, h w hw]⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ψ - ⟨hs, hd⟩
    have h0 : ψ = 0 := funext fun f ↦ hs f (Finset.notMem_empty f)
    subst h0
    exact h ((balanced_empty δ).2 fun w hw ↦ by rw [← hd w hw, SixFlow.div_zero])

/-- The number of edge functions on `T` with prescribed divergence is a constant when the
divergence is balanced and zero otherwise. -/
theorem demandCountStatement : DemandCountStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G X T
  induction T using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨1, fun δ ↦ by convert demandCount_empty δ⟩
  | insert e T he ih =>
    intro hT
    have hT' : ∀ f ∈ T, Inside G X f := fun f hf ↦ hT f (Finset.mem_insert_of_mem hf)
    obtain ⟨c, hc⟩ := ih hT'
    by_cases h : ∀ Y ⊆ X, IsClosedFor G T Y → (G.endAt e 0 ∈ Y ↔ G.endAt e 1 ∈ Y)
    · refine ⟨5 * c, fun δ ↦ ?_⟩
      rw [demandCount_insert he]
      simp only [hc, balanced_shift_of_not_sep h]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_ite, mul_zero]
    · refine ⟨c, fun δ ↦ ?_⟩
      have hin := hT e (Finset.mem_insert_self e T)
      have hX : IsClosedFor G (insert e T) X := closed_self hT
      have h0 : G.endAt e 0 ∈ hull G X T (G.endAt e 0) :=
        mem_hull.2 ⟨hin.1, fun _ _ _ ha ↦ ha⟩
      have h1 : G.endAt e 1 ∉ hull G X T (G.endAt e 0) := by
        intro h1
        have h2 := (mem_hull.1 h1).2
        refine h fun Y hYX hY ↦ ⟨h2 Y hYX hY, fun hb ↦ ?_⟩
        by_contra ha
        exact (Finset.mem_sdiff.1 (h2 (X \ Y) Finset.sdiff_subset
          (closed_sdiff (closed_self hT') hY) (Finset.mem_sdiff.2 ⟨hin.1, ha⟩))).2 hb
      rw [demandCount_insert he]
      simp only [hc, balanced_shift_of_sep hX (fun w hw ↦ (mem_hull.1 hw).1)
        (closed_hull hT' _) h0 h1 (fun Y hYX hY ha w hw ↦ (mem_hull.1 hw).2 Y hYX hY ha)]
      by_cases hb : IsBalancedFor G X (insert e T) δ <;> simp [hb]

end CountA
end FiveFlowOddness
end GraphPuzzles
