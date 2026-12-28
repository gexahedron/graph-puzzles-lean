module

public import GraphPuzzles.FiveFlowOddness.CountBFamily
public import GraphPuzzles.FiveFlowOddness.CountAMain
public import GraphPuzzles.FiveFlowOddness.ShoreFlowMain

@[expose] public section

/-!
# The linear form of a shore of at most five cut edges

The number of nowhere-zero `ℤ₅`-flows of a shore with prescribed values on the cut is a constant
plus a sum of coefficients of the opposite pairs of cut edges (`linearFormStatement`).
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace CountB

open LoopMultigraph SixFlow ShoreFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {X Y : Finset V} {T U : Finset E} {e : E}

/-- The values on the cut, extended by zero. -/
def cutPart (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5) : E → ZMod 5 :=
  fun e ↦ if e ∈ ports G X then x e else 0

/-- The divergence that the edges inside `X` must have when the cut has the values `x`. -/
def demand (G : LoopMultigraph V E) (X : Finset V) (x : E → ZMod 5) : V → ZMod 5 :=
  fun w ↦ -div G (cutPart G X x) w

/-- The cut edges whose inner end lies in `Y`. -/
def innerPorts (G : LoopMultigraph V E) (X Y : Finset V) : Finset E :=
  (ports G X).filter fun e ↦ innerEnd G X e ∈ Y

/-! ### When the demand is balanced -/

theorem sum_demand (hY : Y ⊆ X) (x : E → ZMod 5) :
    ∑ w ∈ Y, demand G X x w = -∑ e ∈ innerPorts G X Y, outVal G X x e := by
  unfold demand
  rw [Finset.sum_neg_distrib, sum_div, ← Finset.sum_sub_distrib, innerPorts, ports,
    Finset.filter_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h0 := @hY (G.endAt e 0)
  have h1 := @hY (G.endAt e 1)
  by_cases a : G.endAt e 0 ∈ X <;> by_cases b : G.endAt e 1 ∈ X <;>
    by_cases c : G.endAt e 0 ∈ Y <;> by_cases d : G.endAt e 1 ∈ Y <;>
    simp_all [cutPart, ports, Crosses, outVal, innerEnd]

omit [DecidableEq E] in
theorem innerEnd_mem (he : e ∈ ports G X) : innerEnd G X e ∈ X := by
  unfold innerEnd
  rcases mem_ports.1 he with h | h
  · simp [h.1]
  · simp [h.1, h.2]

omit [DecidableEq E] in
theorem closed_inter {Z : Finset V} (hY : IsClosedFor G T Y) (hZ : IsClosedFor G T Z) :
    IsClosedFor G T (Y ∩ Z) := by
  intro f hf
  have h1 := hY f hf
  have h2 := hZ f hf
  unfold Crosses at *
  simp only [Finset.mem_inter]
  tauto

/-- The indicator that the demand is balanced is a linear form. -/
theorem isLin_balanced (hX : (ports G X).card ≤ 5) (hT : ∀ f ∈ T, Inside G X f)
    (g : (E → ZMod 5) → ℤ) (c : ℤ)
    (h1 : ∀ x, IsBalancedFor G X T (demand G X x) → g x = c)
    (h0 : ∀ x, ¬ IsBalancedFor G X T (demand G X x) → g x = 0) : IsLin G X g := by
  classical
  have hbal : ∀ x, IsBalancedFor G X T (demand G X x) ↔
      ∀ A, (∃ Y ⊆ X, IsClosedFor G T Y ∧ innerPorts G X Y = A) →
        ∑ e ∈ A, outVal G X x e = 0 := by
    intro x
    constructor
    · rintro H _ ⟨Y, hY, hc, rfl⟩
      have := H Y hY hc
      rwa [sum_demand hY, neg_eq_zero] at this
    · intro H Y hY hc
      rw [sum_demand hY, H _ ⟨Y, hY, hc, rfl⟩, neg_zero]
  have hval : ∀ x, IsPortTuple G X x → ∀ e ∈ ports G X, outVal G X x e ≠ 0 := by
    intro x hx e he
    unfold outVal
    split_ifs
    · exact hx.1 e he
    · exact neg_ne_zero.2 (hx.1 e he)
  have htri := family_trichotomy (ports G X) hX
    (fun A ↦ ∃ Y ⊆ X, IsClosedFor G T Y ∧ innerPorts G X Y = A) ?_ ?_ ?_
  · rcases htri with h | h | ⟨p, hp, q, hq, hpq, h⟩
    · exact (isLin_const 0).congr fun x hx ↦
        h0 x fun hb ↦ h _ (hval x hx) hx.2 ((hbal x).1 hb)
    · exact (isLin_const c).congr fun x hx ↦ h1 x ((hbal x).2 (h _ (hval x hx) hx.2))
    · refine (isLin_pair hp hq hpq c).congr fun x hx ↦ ?_
      have hiff := (hbal x).trans (h _ (hval x hx) hx.2)
      split_ifs with ho
      · exact h1 x (hiff.2 ho)
      · exact h0 x fun hb ↦ ho (hiff.1 hb)
  · rintro _ ⟨Y, _, _, rfl⟩
    exact Finset.filter_subset _ _
  · rintro _ ⟨Y, hY, hc, rfl⟩
    refine ⟨X \ Y, Finset.sdiff_subset, CountA.closed_sdiff (CountA.closed_self hT) hc, ?_⟩
    ext e
    have := innerEnd_mem (G := G) (X := X) (e := e)
    simp only [innerPorts, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  · rintro _ _ ⟨Y, hY, hc, rfl⟩ ⟨Z, _, hc', rfl⟩
    refine ⟨Y ∩ Z, Finset.inter_subset_left.trans hY, closed_inter hc hc', ?_⟩
    ext e
    simp only [innerPorts, Finset.mem_filter, Finset.mem_inter]
    tauto

theorem isLin_demandCount (hX : (ports G X).card ≤ 5) (hT : ∀ f ∈ T, Inside G X f) :
    IsLin G X fun x ↦ (demandCount G X T (demand G X x) : ℤ) := by
  obtain ⟨c, hc⟩ := CountA.demandCountStatement V E G X T hT
  refine isLin_balanced hX hT _ c (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [hc]
    simp [hx]
  · rw [hc]
    simp [hx]

/-! ### Inclusion–exclusion -/

open Classical in
/-- The number of edge functions supported on `U ∪ T`, nonzero on `U`, with divergence `δ`. -/
noncomputable def mixedCount (G : LoopMultigraph V E) (X : Finset V) (U T : Finset E)
    (δ : V → ZMod 5) : ℕ :=
  (Finset.univ.filter fun ψ : E → ZMod 5 ↦
    (∀ e ∈ U, ψ e ≠ 0) ∧ (∀ e, e ∉ U → e ∉ T → ψ e = 0) ∧ ∀ w ∈ X, div G ψ w = δ w).card

theorem mixedCount_empty (T : Finset E) (δ : V → ZMod 5) :
    mixedCount G X ∅ T δ = demandCount G X T δ := by
  unfold mixedCount demandCount
  simp

theorem mixedCount_insert (hU : e ∉ U) (hT : e ∉ T) (δ : V → ZMod 5) :
    mixedCount G X U (insert e T) δ =
      mixedCount G X (insert e U) T δ + mixedCount G X U T δ := by
  classical
  unfold mixedCount
  rw [← Finset.card_filter_add_card_filter_not (fun ψ : E → ZMod 5 ↦ ψ e ≠ 0),
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      not_or]
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩
      refine ⟨fun f hf ↦ ?_, fun f hf hf' ↦ b f hf.2 ⟨hf.1, hf'⟩, c⟩
      rcases hf with rfl | hf
      · exact d
      · exact a f hf
    · rintro ⟨a, b, c⟩
      exact ⟨⟨fun f hf ↦ a f (Or.inr hf), fun f hf hf' ↦ b f ⟨hf'.1, hf⟩ hf'.2, c⟩, a e (Or.inl rfl)⟩
  · ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or, not_not]
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩
      refine ⟨a, fun f hf hf' ↦ ?_, c⟩
      by_cases h : f = e
      · rw [h, d]
      · exact b f hf ⟨h, hf'⟩
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, fun f hf hf' ↦ b f hf hf'.2, c⟩, b e hU hT⟩

theorem isLin_mixedCount (hX : (ports G X).card ≤ 5) (U : Finset E) :
    ∀ T : Finset E, Disjoint U T → (∀ f ∈ U, Inside G X f) → (∀ f ∈ T, Inside G X f) →
      IsLin G X fun x ↦ (mixedCount G X U T (demand G X x) : ℤ) := by
  induction U using Finset.induction_on with
  | empty =>
    intro T _ _ hT
    simp only [mixedCount_empty]
    exact isLin_demandCount hX hT
  | insert e U he ih =>
    intro T hd hU hT
    rw [Finset.disjoint_insert_left] at hd
    rw [Finset.forall_mem_insert] at hU
    refine ((ih (insert e T) (Finset.disjoint_insert_right.2 ⟨he, hd.2⟩) hU.2
      (Finset.forall_mem_insert _ _ _ |>.2 ⟨hU.1, hT⟩)).sub (ih T hd.2 hU.2 hT)).congr
      fun x _ ↦ ?_
    rw [mixedCount_insert he hd.1]
    push_cast
    ring

/-! ### Splitting a shore flow -/

theorem shoreCount_eq {x : E → ZMod 5} (hx : IsPortTuple G X x) :
    shoreCount G X x = mixedCount G X (Finset.univ.filter (Inside G X)) ∅ (demand G X x) := by
  classical
  have hin : ∀ e, Inside G X e → e ∉ ports G X := by
    intro e he hp
    rw [mem_ports] at hp
    unfold Inside at he
    unfold Crosses at hp
    tauto
  have hmeets : ∀ e, Meets G X e ↔ Inside G X e ∨ e ∈ ports G X := by
    intro e
    rw [mem_ports]
    unfold Meets Inside Crosses
    tauto
  unfold shoreCount mixedCount
  refine Finset.card_nbij' (fun ψ ↦ ψ - cutPart G X x) (fun ψ ↦ ψ + cutPart G X x) ?_ ?_
    (fun ψ _ ↦ sub_add_cancel _ _) (fun ψ _ ↦ add_sub_cancel_right _ _)
  · intro ψ hψ
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hψ ⊢
    obtain ⟨⟨hn, hz, hd⟩, hp⟩ := hψ
    refine ⟨fun e he ↦ ?_, fun e he _ ↦ ?_, fun w hw ↦ ?_⟩
    · simpa [cutPart, hin e he] using hn e ((hmeets e).2 (Or.inl he))
    · by_cases h : e ∈ ports G X
      · simp [cutPart, h, hp e h]
      · simp [cutPart, h, hz e (by rw [hmeets]; tauto)]
    · rw [div_sub, hd w hw, demand, zero_sub]
  · intro ψ hψ
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hψ ⊢
    obtain ⟨hn, hz, hd⟩ := hψ
    have hport : ∀ e ∈ ports G X, (ψ + cutPart G X x) e = x e := by
      intro e he
      simp [cutPart, he, hz e (fun h ↦ hin e h he) (Finset.notMem_empty e)]
    refine ⟨⟨fun e he ↦ ?_, fun e he ↦ ?_, fun w hw ↦ ?_⟩, hport⟩
    · rcases (hmeets e).1 he with h | h
      · simpa [cutPart, hin e h] using hn e h
      · rw [hport e h]
        exact hx.1 e h
    · rw [hmeets, not_or] at he
      simp [cutPart, he.2, hz e he.1 (Finset.notMem_empty e)]
    · rw [div_add, hd w hw, demand, neg_add_cancel]

/-- The number of shore flows is a constant plus a sum of coefficients of the opposite pairs of
cut edges, for a cut of at most five edges. -/
theorem linearFormStatement : LinearFormStatement.{u, v} := by
  intro V E _ _ _ _ G X hX
  refine (isLin_mixedCount hX (Finset.univ.filter (Inside G X)) ∅ (Finset.disjoint_empty_right _)
    (fun f hf ↦ (Finset.mem_filter.1 hf).2) (fun f hf ↦ absurd hf (Finset.notMem_empty f))).congr
    fun x hx ↦ ?_
  rw [shoreCount_eq hx]

end CountB
end FiveFlowOddness
end GraphPuzzles
