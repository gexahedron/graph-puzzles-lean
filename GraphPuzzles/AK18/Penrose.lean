module

public import GraphPuzzles.AK18.Theorem31
public import GraphPuzzles.AK18.Diagram

@[expose] public section

/-!
# The Penrose formula at `q = 1` (AK18 (4.7))

At `Q = 4` the flow polynomial counts nowhere-zero flows with values in the Klein group
`Z₂ × Z₂`.  A flow is a family of local flows, one at the strand vertices and one at each
crossing gadget, which only see the values on the five local edges of the crossing.  Hence the
state sum `B(L, κ)` over a list `L` of crossings is a sum over the edge values of products of
local weights, the weight at a crossing of `L` being `χ_P - χ_X + χ_Q`.  The finite check
`lam_eq` shows that on nowhere-zero values this weight is `±χ_U` (`+1` if the two strands carry
equal values, `-1` otherwise: Penrose's formula, AK18 (4.7)).  So `B` over all crossings is a
signed count of the nowhere-zero `Z₂²`-flows of the uncrossed graph and vanishes when there are
none.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Polynomial Function

set_option linter.unusedSectionVars false

/-- The Klein four-group. -/
abbrev Kl := ZMod 2 × ZMod 2

/-- Values on the local edges of a crossing: the four port edges and the gadget edge. -/
abbrev Loc := Fin 4 ⊕ Unit → Kl

/-- Net inflow at the gadget vertex `j` of the local piece `t`. -/
def locIn (t : Cfg) (g : Loc) (j : Fin 3) : Kl :=
  (if t.slot 0 = j then g (Sum.inl 0) else 0) + (if t.slot 1 = j then g (Sum.inl 1) else 0) +
    (if t.slot 2 = j then g (Sum.inl 2) else 0) + (if t.slot 3 = j then g (Sum.inl 3) else 0) +
    ((if t.ecEnd 1 = j then g (Sum.inr ()) else 0) - (if t.ecEnd 0 = j then g (Sum.inr ()) else 0))

/-- The local weight of the piece `t`: `1` if the local Kirchhoff laws hold. -/
def chi (t : Cfg) (g : Loc) : ZMod 5 := if ∀ j, locIn t g j = 0 then 1 else 0

/-- The sign of the uncrossed state: `+1` if the two strands carry equal values. -/
def sgnL (g : Loc) : ZMod 5 := if g (Sum.inl 0) = g (Sum.inl 1) then 1 else -1

/-- The weight `χ_P - χ_X + χ_Q` of a crossing at `q = 1`. -/
def lam (g : Loc) : ZMod 5 := chi .P g - chi .X g + chi .Q g

/-- The values of a local edge family. -/
def mkLoc (a0 a1 a2 a3 e : Kl) : Loc
  | Sum.inl k => ![a0, a1, a2, a3] k
  | Sum.inr _ => e

set_option synthInstance.maxSize 4096 in
theorem lam_mkLoc : ∀ a0 a1 a2 a3 e : Kl, a0 ≠ 0 → a1 ≠ 0 → a2 ≠ 0 → a3 ≠ 0 → e ≠ 0 →
    lam (mkLoc a0 a1 a2 a3 e) = sgnL (mkLoc a0 a1 a2 a3 e) * chi .U (mkLoc a0 a1 a2 a3 e) := by
  decide +kernel

/-- **Penrose's local identity** (AK18 (4.7) at a crossing): on nowhere-zero values,
`χ_P - χ_X + χ_Q = ± χ_U`. -/
theorem lam_eq (g : Loc) (hg : ∀ s, g s ≠ 0) : lam g = sgnL g * chi .U g := by
  have : g = mkLoc (g (Sum.inl 0)) (g (Sum.inl 1)) (g (Sum.inl 2)) (g (Sum.inl 3))
      (g (Sum.inr ())) := by
    funext s
    rcases s with k | u
    · fin_cases k <;> rfl
    · rfl
  rw [this]
  exact lam_mkLoc _ _ _ _ _ (hg _) (hg _) (hg _) (hg _) (hg _)

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V] [DecidableEq E]
  [DecidableEq C]

variable (K : LoopMultigraph V E) (port : C × Fin 4 → V)

/-- The local values of an edge function at the crossing `c`. -/
def restrictLoc (f : E ⊕ ((C × Fin 4) ⊕ C) → Kl) (c : C) : Loc
  | Sum.inl k => f (pe E c k)
  | Sum.inr _ => f (ec E c)

theorem inflow_inl (κ κ' : C → Cfg) (f : E ⊕ ((C × Fin 4) ⊕ C) → Kl) (v : V) :
    inflow (cfg K port κ) f (Sum.inl v) = inflow (cfg K port κ') f (Sum.inl v) := by
  unfold inflow
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases x with e | ⟨c, k⟩ | c <;> simp [contrib]

theorem inflow_inr (κ : C → Cfg) (f : E ⊕ ((C × Fin 4) ⊕ C) → Kl) (c : C) (j : Fin 3) :
    inflow (cfg K port κ) f (Sum.inr (c, j)) = locIn (κ c) (restrictLoc f c) j := by
  unfold inflow
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∑ e : E, contrib (cfg K port κ) f (Sum.inr (c, j)) (Sum.inl e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by simp [contrib]
  have h2 : ∑ c' : C, ∑ k : Fin 4,
      contrib (cfg K port κ) f (Sum.inr (c, j)) (Sum.inr (Sum.inl (c', k))) =
      ∑ k : Fin 4, contrib (cfg K port κ) f (Sum.inr (c, j)) (Sum.inr (Sum.inl (c, k))) := by
    refine Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun k _ ↦ ?_) (by simp)
    simp [contrib, hc']
  have h3 : ∑ c' : C, contrib (cfg K port κ) f (Sum.inr (c, j)) (Sum.inr (Sum.inr c')) =
      contrib (cfg K port κ) f (Sum.inr (c, j)) (Sum.inr (Sum.inr c)) := by
    refine Finset.sum_eq_single c (fun c' _ hc' ↦ ?_) (by simp)
    simp [contrib, hc']
  rw [h1, h2, h3, zero_add, Fin.sum_univ_four]
  simp [contrib, locIn, restrictLoc]

/-- The fixed part of a flow: nowhere zero, Kirchhoff at the strand vertices. -/
def Base (f : E ⊕ ((C × Fin 4) ⊕ C) → Kl) : Prop :=
  (∀ e, f e ≠ 0) ∧ ∀ v, inflow (cfg K port (fun _ ↦ .U)) f (Sum.inl v) = 0

theorem isNZFlow_iff (κ : C → Cfg) (f : E ⊕ ((C × Fin 4) ⊕ C) → Kl) :
    IsNZFlow (cfg K port κ) f ↔ Base K port f ∧ ∀ c j, locIn (κ c) (restrictLoc f c) j = 0 := by
  constructor
  · rintro ⟨hf, hnz⟩
    refine ⟨⟨hnz, fun v ↦ ?_⟩, fun c j ↦ ?_⟩
    · rw [inflow_inl K port (fun _ ↦ .U) κ]; exact hf _
    · rw [← inflow_inr K port κ f c j]; exact hf _
  · rintro ⟨⟨hnz, hv⟩, hc⟩
    refine ⟨fun w ↦ ?_, hnz⟩
    rcases w with v | ⟨c, j⟩
    · rw [inflow_inl K port κ (fun _ ↦ .U)]; exact hv v
    · rw [inflow_inr]; exact hc c j

open Classical in
/-- The weighted count of edge functions with local weights `w`. -/
noncomputable def wCount (w : C → Loc → ZMod 5) : ZMod 5 :=
  ∑ f : E ⊕ ((C × Fin 4) ⊕ C) → Kl,
    if Base K port f then ∏ c, w c (restrictLoc f c) else 0

theorem prod_update (w : C → Loc → ZMod 5) (c : C) (u : Loc → ZMod 5) (r : C → Loc) :
    ∏ c', update w c u c' (r c') = u (r c) * ∏ c' ∈ Finset.univ.erase c, w c' (r c') := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), update_self]
  congr 1
  refine Finset.prod_congr rfl fun c' hc' ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hc')]

theorem wCount_update (w : C → Loc → ZMod 5) (c : C) (u₁ u₂ u₃ : Loc → ZMod 5) :
    wCount K port (update w c (fun g ↦ u₁ g - u₂ g + u₃ g)) =
      wCount K port (update w c u₁) - wCount K port (update w c u₂) +
        wCount K port (update w c u₃) := by
  unfold wCount
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs
  · simp only [prod_update]
    ring
  · ring

open Classical in
theorem nzCount_eq_wCount (κ : C → Cfg) :
    ((nzCount Kl (cfg K port κ) : ℕ) : ZMod 5) = wCount K port (fun c ↦ chi (κ c)) := by
  unfold nzCount wCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hprod : ∏ c, chi (κ c) (restrictLoc f c) =
      if ∀ c, ∀ j, locIn (κ c) (restrictLoc f c) j = 0 then 1 else 0 := by
    unfold chi
    rw [Finset.prod_boole]
    simp
  rw [hprod]
  by_cases h : IsNZFlow (cfg K port κ) f
  · have h' := (isNZFlow_iff K port κ f).mp h
    simp [h, h'.1, h'.2]
  · rw [isNZFlow_iff] at h
    by_cases hb : Base K port f
    · have : ¬ ∀ c j, locIn (κ c) (restrictLoc f c) j = 0 := fun h' ↦ h ⟨hb, h'⟩
      simp only [hb, this, ite_false, ite_true]
      rw [ite_eq_right]
      · simp
      · rw [isNZFlow_iff]; exact h
    · simp only [hb, ite_false]
      rw [ite_eq_right]
      · simp
      · rw [isNZFlow_iff]; exact h

/-- The local weights of the state sum over `L`. -/
def wOf (L : List C) (κ : C → Cfg) (c : C) : Loc → ZMod 5 := if c ∈ L then lam else chi (κ c)

theorem stB_eq_wCount :
    ∀ (L : List C), L.Nodup → ∀ κ,
      stB (fun κ ↦ ((nzCount Kl (cfg K port κ) : ℕ) : ZMod 5)) L κ = wCount K port (wOf L κ)
  | [], _, κ => by
    rw [stB, nzCount_eq_wCount]
    rfl
  | c :: L, hL, κ => by
    rw [List.nodup_cons] at hL
    have hw : ∀ t, wOf L (update κ c t) = update (wOf L κ) c (chi t) := by
      intro t
      funext c'
      by_cases hc : c' = c
      · subst hc; simp [wOf, hL.1]
      · simp [wOf, hc]
    have hw' : wOf (c :: L) κ = update (wOf L κ) c (fun g ↦ chi .P g - chi .X g + chi .Q g) := by
      funext c'
      by_cases hc : c' = c
      · subst hc; simp [wOf]; rfl
      · simp [wOf, hc]
    rw [stB, stB_eq_wCount L hL.2, stB_eq_wCount L hL.2, stB_eq_wCount L hL.2, hw, hw, hw, hw',
      wCount_update]

/-- **AK18 (4.7)**: if the uncrossed graph has no nowhere-zero `Z₂²`-flow, the state sum at
`q = 1` over all crossings vanishes. -/
theorem stB_all_eq_zero (hU : nzCount Kl (cfg K port (fun _ ↦ .U)) = 0) (L : List C)
    (hL : L.Nodup) (hall : ∀ c, c ∈ L) (κ : C → Cfg) :
    stB (fun κ ↦ (((flowPoly (cfg K port κ)).eval 4 : ℤ) : ZMod 5)) L κ = 0 := by
  have hb : (fun κ ↦ (((flowPoly (cfg K port κ)).eval 4 : ℤ) : ZMod 5)) =
      fun κ ↦ ((nzCount Kl (cfg K port κ) : ℕ) : ZMod 5) := by
    funext κ
    have := flowPoly_eval_card (cfg K port κ) Kl
    rw [show (Nat.card Kl : ℤ) = 4 by simp] at this
    rw [this]
    simp
  rw [hb, stB_eq_wCount K port L hL κ]
  have hw : wOf L κ = fun _ ↦ lam := by
    funext c; simp [wOf, hall c]
  rw [hw]
  unfold wCount
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  split_ifs with hbase
  · have hloc : ∀ c s, restrictLoc f c s ≠ 0 := by
      intro c s
      rcases s with k | u
      · exact hbase.1 _
      · exact hbase.1 _
    rw [Finset.prod_congr rfl fun c _ ↦ lam_eq _ (hloc c), Finset.prod_mul_distrib]
    have hnone : ¬ IsNZFlow (cfg K port (fun _ ↦ .U)) f := by
      intro hf
      have : Nat.card {f // IsNZFlow (cfg K port (fun _ : C ↦ Cfg.U)) f} ≠ 0 :=
        Nat.card_ne_zero.mpr ⟨⟨⟨f, hf⟩⟩, inferInstance⟩
      exact this hU
    rw [isNZFlow_iff] at hnone
    obtain ⟨c, j, hcj⟩ : ∃ c j, ¬ locIn Cfg.U (restrictLoc f c) j = 0 := by
      by_contra h
      push Not at h
      exact hnone ⟨hbase, h⟩
    rw [Finset.prod_eq_zero (f := fun c ↦ chi .U (restrictLoc f c)) (Finset.mem_univ c), mul_zero]
    unfold chi
    rw [ite_eq_right]
    exact fun h ↦ hcj (h j)
  · rfl

end GraphPuzzles.AK18
