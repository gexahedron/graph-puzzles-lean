module

public import GraphPuzzles.FlowPolynomial.F2Linear

@[expose] public section

/-!
# The cycle rank under deletion and contraction

`b₁ G` is the dimension of the binary cycle space of `G` (the `F₂`-flows), so that
`#F₂-flows = 2^{b₁}`.  It equals `|E| - |V| + c` and does not see isolated vertices, which makes it
the right exponent for signs under our contraction, which keeps the contracted end as an isolated
vertex.

* contraction of a non-loop edge keeps `b₁`;
* deletion of an edge lowers `b₁` by one if some `F₂`-flow is non-zero on it, and keeps it
  otherwise;
* removal of a loop lowers `b₁` by one;
* relabelling keeps `b₁`.

Duality: if every `F₂`-flow vanishes on `e`, then a two-colouring of the vertices separates the
ends of `e` and is constant along all other edges (`exists_separating_of_flows_vanish`); the proof
follows a walk from one end of `e` to the other in `G - e`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Module

universe u uV uE uV' uE'

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The cycle rank: the dimension of the binary cycle space. -/
noncomputable def b1 (G : LoopMultigraph V E) : ℕ := finrank F₂ (flowSpace G)

theorem card_flows_eq_pow (G : LoopMultigraph V E) :
    Nat.card {z : E → F₂ // IsFlow G z} = 2 ^ b1 G := card_flows_F₂ G

theorem b1_eq_of_card_eq {V' : Type uV'} {E' : Type uE'} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E'] {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (h : Nat.card {z : E → F₂ // IsFlow G z} = Nat.card {z : E' → F₂ // IsFlow G' z}) :
    b1 G = b1 G' := by
  rw [card_flows_eq_pow, card_flows_eq_pow] at h
  exact Nat.pow_right_injective (le_refl 2) h

section AllFlows

variable {A : Type u} [AddCommGroup A]

/-- All flows of `G` and `G'` correspond under a relabelling. -/
def Relabel.flowEquiv {V' : Type uV'} {E' : Type uE'} [Fintype V'] [Fintype E'] [DecidableEq V']
    {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'} (R : Relabel G G') :
    {f : E → A // IsFlow G f} ≃ {f' : E' → A // IsFlow G' f'} where
  toFun f := ⟨R.push f.1, (R.isFlow_push_iff f.1).mpr f.2⟩
  invFun f' := ⟨R.pull f'.1, (R.isFlow_pull_iff f'.1).mpr f'.2⟩
  left_inv f := by ext1; exact R.pull_push f.1
  right_inv f' := by ext1; exact R.push_pull f'.1

theorem b1_eq_of_relabel {V' : Type uV'} {E' : Type uE'} [Fintype V'] [Fintype E']
    [DecidableEq V'] [DecidableEq E'] {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'}
    (R : Relabel G G') : b1 G = b1 G' :=
  b1_eq_of_card_eq (Nat.card_congr R.flowEquiv)

/-- All flows of `G/e` and of `G` correspond (for a non-loop `e`). -/
def contractAllFlowEquiv (G : LoopMultigraph V E) (e : E) (huw : G.endAt e 0 ≠ G.endAt e 1) :
    {g : {x // x ≠ e} → A // IsFlow (contractEdge G e) g} ≃ {f : E → A // IsFlow G f} where
  toFun g := ⟨extendAt e (inflow (deleteEdge G e) g.1 (G.endAt e 0)) g.1, by
    intro v
    rw [inflow_extendAt]
    by_cases hu : v = G.endAt e 0
    · subst hu; simp [Ne.symm huw]
    by_cases hw : v = G.endAt e 1
    · subst hw
      have := g.2 (G.endAt e 1)
      rw [inflow_contract_head G e g.1 huw] at this
      simp only [ite_true, ite_eq_right huw, sub_zero]
      rw [add_comm]; exact this
    · have := g.2 v
      rw [inflow_contract_of_ne G e g.1 hu hw] at this
      simp [Ne.symm hu, Ne.symm hw, this]⟩
  invFun f := ⟨fun x ↦ f.1 x.1, by
    intro v
    have h0 := inflow_restrict G e f.1 (G.endAt e 0)
    have h1 := inflow_restrict G e f.1 (G.endAt e 1)
    rw [f.2] at h0 h1
    simp only [ite_eq_right (Ne.symm huw), ite_eq_right huw, ite_true, zero_sub, sub_zero] at h0 h1
    by_cases hu : v = G.endAt e 0
    · subst hu; exact inflow_contract_tail G e _ huw
    by_cases hw : v = G.endAt e 1
    · subst hw
      rw [inflow_contract_head G e _ huw]
      have e0 : inflow (deleteEdge G e) (fun x ↦ f.1 x.1) (G.endAt e 0) = f.1 e := by
        rw [← sub_eq_zero, sub_eq_add_neg]; exact h0.symm
      have e1 : inflow (deleteEdge G e) (fun x ↦ f.1 x.1) (G.endAt e 1) = -f.1 e := by
        rw [eq_neg_iff_add_eq_zero]; exact h1.symm
      rw [e0, e1, add_neg_cancel]
    · rw [inflow_contract_of_ne G e _ hu hw]
      have := inflow_restrict G e f.1 v
      rw [f.2] at this
      simpa [Ne.symm hu, Ne.symm hw] using this.symm⟩
  left_inv g := by
    ext1
    exact restrict_extendAt e _ g.1
  right_inv f := by
    ext1
    have h0 := inflow_restrict G e f.1 (G.endAt e 0)
    rw [f.2] at h0
    simp only [ite_eq_right (Ne.symm huw), ite_true, zero_sub] at h0
    have h : inflow (deleteEdge G e) (fun x : {x // x ≠ e} ↦ f.1 x.1) (G.endAt e 0) = f.1 e := by
      rw [← sub_eq_zero, sub_eq_add_neg]; exact h0.symm
    change extendAt e (inflow (deleteEdge G e) (fun x : {x // x ≠ e} ↦ f.1 x.1) (G.endAt e 0))
      (fun x ↦ f.1 x.1) = f.1
    rw [h, extendAt_restrict]

/-- All flows of `G - e` are the flows of `G` vanishing on `e`. -/
def deleteAllFlowEquiv (G : LoopMultigraph V E) (e : E) :
    {g : {x // x ≠ e} → A // IsFlow (deleteEdge G e) g} ≃ {f : E → A // IsFlow G f ∧ f e = 0} where
  toFun g := ⟨extendAt e 0 g.1, fun v ↦ by rw [inflow_extendAt, g.2 v]; simp, by simp⟩
  invFun f := ⟨fun x ↦ f.1 x.1, fun v ↦ by
    have := f.2.1 v
    rw [← extendAt_restrict e f.1, inflow_extendAt, f.2.2] at this
    simpa using this⟩
  left_inv g := by ext1; exact restrict_extendAt e _ g.1
  right_inv f := by
    ext1
    funext x
    by_cases h : x = e
    · subst h; simp [f.2.2]
    · simp [extendAt, h]

/-- The flows of `G` with a loop `e` are the flows of `G - e` with a free value on `e`. -/
def loopAllFlowEquiv (G : LoopMultigraph V E) (e : E) (hloop : G.endAt e 0 = G.endAt e 1) :
    {f : E → A // IsFlow G f} ≃ {g : {x // x ≠ e} → A // IsFlow (deleteEdge G e) g} × A where
  toFun f := (⟨fun x ↦ f.1 x.1, fun v ↦ by
      have := f.2 v
      rw [inflow_restrict G e f.1 v, hloop] at this
      simpa using this⟩, f.1 e)
  invFun p := ⟨extendAt e p.2 p.1.1, fun v ↦ by
      rw [inflow_extendAt, p.1.2 v, hloop]; simp⟩
  left_inv f := by ext1; exact extendAt_restrict e f.1
  right_inv p := by
    ext1
    · ext1; exact restrict_extendAt e _ _
    · exact extendAt_self e _ _

end AllFlows

theorem F₂_eq_one_of_ne_zero {x : F₂} (h : x ≠ 0) : x = 1 := by revert x; decide

/-- If some `F₂`-flow is `1` on `e`, exactly half of the flows vanish on `e`. -/
theorem card_flows_zero_mul_two (G : LoopMultigraph V E) (e : E) {z₀ : E → F₂}
    (hz₀ : IsFlow G z₀) (he : z₀ e = 1) :
    Nat.card {f : E → F₂ // IsFlow G f ∧ f e = 0} * 2 = Nat.card {f : E → F₂ // IsFlow G f} := by
  rw [card_subtype_split (fun f : E → F₂ ↦ IsFlow G f) (fun f ↦ f e = 0)]
  have e1 : {f : E → F₂ // IsFlow G f ∧ ¬ f e = 0} ≃ {f : E → F₂ // IsFlow G f ∧ f e = 0} :=
    { toFun := fun f ↦ ⟨f.1 + z₀, f.2.1.add hz₀, by
        have := F₂_eq_one_of_ne_zero f.2.2
        simp [this, he]⟩
      invFun := fun f ↦ ⟨f.1 + z₀, f.2.1.add hz₀, by
        simp [f.2.2, he]⟩
      left_inv := fun f ↦ by
        ext1; funext x; simp only [Pi.add_apply, add_assoc]
        rw [show z₀ x + z₀ x = 0 from by generalize z₀ x = y; revert y; decide, add_zero]
      right_inv := fun f ↦ by
        ext1; funext x; simp only [Pi.add_apply, add_assoc]
        rw [show z₀ x + z₀ x = 0 from by generalize z₀ x = y; revert y; decide, add_zero] }
  rw [Nat.card_congr e1]
  have : {f : E → F₂ // IsFlow G f ∧ f e = 0} = {f : E → F₂ // IsFlow G f ∧ f e = 0} := rfl
  ring

theorem b1_contract (G : LoopMultigraph V E) (e : E) (huw : G.endAt e 0 ≠ G.endAt e 1) :
    b1 (contractEdge G e) = b1 G :=
  b1_eq_of_card_eq (Nat.card_congr (contractAllFlowEquiv G e huw))

theorem b1_delete_add_one (G : LoopMultigraph V E) (e : E)
    (h : ∃ z : E → F₂, IsFlow G z ∧ z e = 1) : b1 (deleteEdge G e) + 1 = b1 G := by
  obtain ⟨z₀, hz₀, he⟩ := h
  have h1 := card_flows_zero_mul_two G e hz₀ he
  rw [← Nat.card_congr (deleteAllFlowEquiv G e), card_flows_eq_pow, card_flows_eq_pow] at h1
  rw [← pow_succ] at h1
  exact Nat.pow_right_injective (le_refl 2) h1

theorem b1_delete_of_vanish (G : LoopMultigraph V E) (e : E)
    (h : ∀ z : E → F₂, IsFlow G z → z e = 0) : b1 (deleteEdge G e) = b1 G := by
  apply b1_eq_of_card_eq
  rw [Nat.card_congr (deleteAllFlowEquiv G e)]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ⟨fun hf ↦ hf.1, fun hf ↦ ⟨hf, h f hf⟩⟩)

theorem b1_loop (G : LoopMultigraph V E) (e : E) (hloop : G.endAt e 0 = G.endAt e 1) :
    b1 (deleteEdge G e) + 1 = b1 G := by
  have h := Nat.card_congr (loopAllFlowEquiv (A := F₂) G e hloop)
  rw [Nat.card_prod, Nat.card_zmod, card_flows_eq_pow, card_flows_eq_pow, ← pow_succ] at h
  exact (Nat.pow_right_injective (le_refl 2) h).symm

/-! ### Duality -/

/-- Adjacency in `G - e`. -/
def AdjOff (G : LoopMultigraph V E) (e : E) (u v : V) : Prop :=
  ∃ f, f ≠ e ∧ ((G.endAt f 0 = u ∧ G.endAt f 1 = v) ∨ (G.endAt f 1 = u ∧ G.endAt f 0 = v))

theorem inflow_single_F₂ (G : LoopMultigraph V E) (f : E) (x : V) :
    inflow G (Pi.single f (1 : F₂)) x =
      (if G.endAt f 0 = x then 1 else 0) + (if G.endAt f 1 = x then 1 else 0) := by
  unfold inflow
  rw [Finset.sum_eq_single f]
  · unfold contrib
    simp only [Pi.single_eq_same]
    split_ifs <;> decide
  · intro g _ hg
    unfold contrib
    simp [Pi.single_eq_of_ne hg]
  · simp

theorem F₂_add_self (x : F₂) : x + x = 0 := by revert x; decide

theorem F₂_cancel₁ (a b c : F₂) : a + (b + (b + c)) = a + c := by revert a b c; decide

theorem F₂_cancel₂ (a b c : F₂) : a + (b + (c + b)) = a + c := by revert a b c; decide

/-- A walk from `end₀ e` to `v` in `G - e` gives a function vanishing on `e` with boundary
`end₀ e + v`. -/
theorem exists_walk_vector (G : LoopMultigraph V E) (e : E) {v : V}
    (h : Relation.ReflTransGen (AdjOff G e) (G.endAt e 0) v) :
    ∃ z : E → F₂, z e = 0 ∧ ∀ x, inflow G z x =
      (if G.endAt e 0 = x then 1 else 0) + (if v = x then 1 else 0) := by
  induction h with
  | refl =>
    refine ⟨0, rfl, fun x ↦ ?_⟩
    rw [inflow_zero, F₂_add_self]
  | @tail u w _ hstep ih =>
    obtain ⟨z, hze, hz⟩ := ih
    obtain ⟨f, hfe, hf⟩ := hstep
    refine ⟨z + Pi.single f 1, by simp [hze, Pi.single_eq_of_ne (Ne.symm hfe)], fun x ↦ ?_⟩
    rw [inflow_add, hz, inflow_single_F₂]
    rcases hf with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h0, h1, add_assoc]; exact F₂_cancel₁ _ _ _
    · rw [h0, h1, add_assoc]; exact F₂_cancel₂ _ _ _

/-- **Duality.** If no `F₂`-flow is non-zero on `e`, a two-colouring separates the ends of `e` and
is constant along all other edges. -/
theorem exists_separating_of_flows_vanish (G : LoopMultigraph V E) (e : E)
    (h : ∀ z : E → F₂, IsFlow G z → z e = 0) :
    ∃ c : V → Bool, (∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) ∧
      c (G.endAt e 0) ≠ c (G.endAt e 1) := by
  classical
  let R := Relation.ReflTransGen (AdjOff G e) (G.endAt e 0)
  refine ⟨fun v ↦ decide (R v), fun f hf ↦ ?_, ?_⟩
  · have h01 : R (G.endAt f 0) ↔ R (G.endAt f 1) :=
      ⟨fun hr ↦ hr.tail ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩, fun hr ↦ hr.tail ⟨f, hf, Or.inr ⟨rfl, rfl⟩⟩⟩
    simp only [h01]
  · intro hc
    have hr1 : R (G.endAt e 1) := by
      have : decide (R (G.endAt e 0)) = true := by simpa using Relation.ReflTransGen.refl
      have hc' : decide (R (G.endAt e 0)) = decide (R (G.endAt e 1)) := hc
      rw [hc'] at this
      simpa using this
    obtain ⟨z, hze, hz⟩ := exists_walk_vector G e hr1
    have hflow : IsFlow G (z + Pi.single e 1) := by
      intro x
      rw [inflow_add, hz, inflow_single_F₂, ← add_assoc, add_assoc _ _ (if G.endAt e 0 = x then
        (1 : F₂) else 0), add_comm (if G.endAt e 1 = x then (1 : F₂) else 0), ← add_assoc,
        F₂_add_self, zero_add, F₂_add_self]
    have := h _ hflow
    simp [hze] at this

/-- A non-bridge lies on a cycle: if `G` has no separating colouring at `e`, some `F₂`-flow is `1`
on `e`. -/
theorem exists_flow_one_of_not_separating (G : LoopMultigraph V E) (e : E)
    (h : ∀ c : V → Bool, (∀ f, f ≠ e → c (G.endAt f 0) = c (G.endAt f 1)) →
      c (G.endAt e 0) = c (G.endAt e 1)) :
    ∃ z : E → F₂, IsFlow G z ∧ z e = 1 := by
  by_contra hne
  push Not at hne
  obtain ⟨c, hc, hce⟩ := exists_separating_of_flows_vanish G e fun z hz ↦ by
    by_contra h'
    exact hne z hz (F₂_eq_one_of_ne_zero h')
  exact hce (h c hc)

end GraphPuzzles.FlowPolynomial
