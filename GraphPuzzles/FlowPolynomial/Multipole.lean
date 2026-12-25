module

public import GraphPuzzles.FlowPolynomial.SignLemma

@[expose] public section

/-!
# Multipoles, the multigraphs `A(P)`, `B(P)` and the functional `D`

A multipole is a multigraph `G` on `V` (its internal edges `E`) with dangling edges `D`, the
dangling edge `d` being attached at `att d`.  Its *multipole degree* at `v` counts the internal
half-edges and the dangling edges at `v`; it is *cubic* if all multipole degrees are `3`, and
*connected* if `G` is.

* `graphA G att` is `A(P)`: a new vertex, the hub `inr ()`, receives the free ends;
* `graphB G att` is `B(P)`: a second copy of `G` (on `inr`), the dangling edge `d` joining the
  two copies of `att d`.

Both are gluings (`Glue.lean`) of `G` with a local piece.  With `h = |V|`, `d = |D|` and
`|E(A(P))| = |E| + d`,
`L(P) = (-1)^{|E|+d+h+1} φ^{|E|+d} F_{A(P)}(b)`, `W(P) = (-1)^{d+1} F_{B(P)}(a)`, `D = L - W`.
For cubic `P` one has `3h = 2|E| + d`, and the exponent `|E| + d + h + 1` has the parity of the
paper's `(h + d)/2 - 1`; we use the form without division, which makes the recurrences of
`Recurrence.lean` hold without cubicity.

Also: degree formulas, `Lemma bridges` in the direction needed (`A(P)` has a bridge ⇒ `B(P)` has
one), connectivity of `B(P)`, and isomorphisms of multipoles.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD uV' uE' uD'

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} {D : Type uD}
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]

/-! ### Degrees -/

theorem degree_eq_sum {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    (G : LoopMultigraph V' E') (v : V') :
    G.degree v = ∑ e, ∑ i : Fin 2, if G.endAt e i = v then 1 else 0 := by
  unfold degree halfEdgesAt
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  rfl

theorem degree_glue_inl {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    (K : LoopMultigraph V E) (p : D → V) (r : F → Fin 2 → D ⊕ W) (v : V) :
    (glue K p r).degree (Sum.inl v) =
      K.degree v + ∑ f, ∑ i : Fin 2, if place p (r f i) = Sum.inl v then 1 else 0 := by
  rw [degree_eq_sum, degree_eq_sum K, Fintype.sum_sum_type]
  simp only [glue_inl, glue_inr, Sum.inl.injEq]
  congr

/-- A relabelling with a bijective vertex map preserves degrees. -/
theorem degree_relabel {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    {G : LoopMultigraph V E} {G' : LoopMultigraph V' E'} (R : Relabel G G') (σ : V ≃ V')
    (hσ : ∀ v, R.vert v = σ v) (v : V) : G'.degree (σ v) = G.degree v := by
  rw [degree_eq_sum, degree_eq_sum, ← R.edge.sum_comp]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [R.endAt_edge, hσ, σ.apply_eq_iff_eq, Fin.sum_univ_two]
  cases R.flip e
  · simp
  · simp only [ite_true]
    rw [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl, add_comm]

/-- If all half-edges at `z` of a finite set exhaust the degree, every half-edge at `z` is in
the set. -/
theorem mem_of_degree_le {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E'] (G : LoopMultigraph V' E') (z : V') (T : Finset (E' × Fin 2))
    (hT : ∀ h ∈ T, G.endAt h.1 h.2 = z) (hcard : G.degree z ≤ T.card) :
    ∀ e i, G.endAt e i = z → (e, i) ∈ T := by
  intro e i he
  have hsub : T ⊆ Finset.univ.filter (fun h : E' × Fin 2 ↦ G.endAt h.1 h.2 = z) := by
    intro h hh; simpa using hT h hh
  have hdeg : G.degree z = (Finset.univ.filter (fun h : E' × Fin 2 ↦ G.endAt h.1 h.2 = z)).card := by
    unfold degree halfEdgesAt; rw [Fintype.card_subtype]; rfl
  have := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [this]; simpa using he

/-! ### `A(P)` and `B(P)` -/

/-- The local piece of `A(P)`: every dangling edge goes to the hub. -/
def rHub (D : Type uD) : D → Fin 2 → D ⊕ Unit := fun d ↦ ![Sum.inl d, Sum.inr ()]

/-- `A(P)`. -/
abbrev graphA (G : LoopMultigraph V E) (att : D → V) : LoopMultigraph (V ⊕ Unit) (E ⊕ D) :=
  glue G att (rHub D)

/-- The local piece of `B(P)`: a second copy of `G` and the joined dangling edges. -/
def rJoin (G : LoopMultigraph V E) (att : D → V) : E ⊕ D → Fin 2 → D ⊕ V :=
  fun x i ↦ Sum.elim (fun e ↦ Sum.inr (G.endAt e i)) (fun d ↦ ![Sum.inl d, Sum.inr (att d)] i) x

@[simp] theorem place_inl {W : Type*} (p : D → V) (d : D) :
    place (W := W) p (Sum.inl d) = Sum.inl (p d) := rfl
@[simp] theorem place_inr {W : Type*} (p : D → V) (w : W) :
    place (D := D) p (Sum.inr w) = Sum.inr w := rfl
@[simp] theorem rHub_zero (d : D) : rHub D d 0 = Sum.inl d := rfl
@[simp] theorem rHub_one (d : D) : rHub D d 1 = Sum.inr () := rfl
@[simp] theorem rJoin_inl (G : LoopMultigraph V E) (att : D → V) (e : E) (i : Fin 2) :
    rJoin G att (Sum.inl e) i = Sum.inr (G.endAt e i) := rfl
@[simp] theorem rJoin_inr_zero (G : LoopMultigraph V E) (att : D → V) (d : D) :
    rJoin G att (Sum.inr d) 0 = Sum.inl d := rfl
@[simp] theorem rJoin_inr_one (G : LoopMultigraph V E) (att : D → V) (d : D) :
    rJoin G att (Sum.inr d) 1 = Sum.inr (att d) := rfl

/-- `B(P)`. -/
abbrev graphB (G : LoopMultigraph V E) (att : D → V) : LoopMultigraph (V ⊕ V) (E ⊕ (E ⊕ D)) :=
  glue G att (rJoin G att)

section Simp

variable (G : LoopMultigraph V E) (att : D → V)

@[simp] theorem graphA_inr_zero (d : D) : (graphA G att).endAt (Sum.inr d) 0 = Sum.inl (att d) :=
  rfl
@[simp] theorem graphA_inr_one (d : D) : (graphA G att).endAt (Sum.inr d) 1 = Sum.inr () := rfl
@[simp] theorem graphB_inr_inl (e : E) (i : Fin 2) :
    (graphB G att).endAt (Sum.inr (Sum.inl e)) i = Sum.inr (G.endAt e i) := rfl
@[simp] theorem graphB_inr_inr_zero (d : D) :
    (graphB G att).endAt (Sum.inr (Sum.inr d)) 0 = Sum.inl (att d) := rfl
@[simp] theorem graphB_inr_inr_one (d : D) :
    (graphB G att).endAt (Sum.inr (Sum.inr d)) 1 = Sum.inr (att d) := rfl

end Simp

/-- The multipole degree. -/
def mdeg (G : LoopMultigraph V E) (att : D → V) (v : V) : ℕ :=
  G.degree v + ∑ d, if att d = v then 1 else 0

theorem degree_graphA_inl (G : LoopMultigraph V E) (att : D → V) (v : V) :
    (graphA G att).degree (Sum.inl v) = mdeg G att v := by
  rw [degree_glue_inl]
  simp [mdeg, rHub, place, Fin.sum_univ_two]

/-- Cubic multipoles. -/
def IsCubicMP (G : LoopMultigraph V E) (att : D → V) : Prop := ∀ v, mdeg G att v = 3

theorem degree_graphA_hub (G : LoopMultigraph V E) (att : D → V) :
    (graphA G att).degree (Sum.inr ()) = Fintype.card D := by
  rw [degree_eq_sum, Fintype.sum_sum_type]
  simp [rHub, place, Fin.sum_univ_two]

/-! ### The functional `D` -/

/-- `L(P)`. -/
noncomputable def Lval (G : LoopMultigraph V E) (att : D → V) : ℝ :=
  (-1) ^ (Fintype.card E + Fintype.card D + Fintype.card V + 1) *
    phi ^ (Fintype.card E + Fintype.card D) * evR (flowPoly (graphA G att)) bG

/-- `W(P)`. -/
noncomputable def Wval (G : LoopMultigraph V E) (att : D → V) : ℝ :=
  (-1) ^ (Fintype.card D + 1) * evR (flowPoly (graphB G att)) aG

/-- `D(P) = L(P) - W(P)`. -/
noncomputable def Dval (G : LoopMultigraph V E) (att : D → V) : ℝ := Lval G att - Wval G att

/-! ### Lemma bridges -/

/-- **Lemma bridges** (the direction used): if `A(P)` has a bridge, so has `B(P)`. -/
theorem not_bridgeless_graphB (G : LoopMultigraph V E) (att : D → V)
    (h : ¬ (graphA G att).IsBridgeless) : ¬ (graphB G att).IsBridgeless := by
  unfold IsBridgeless at h
  push Not at h
  obtain ⟨x, c, hc, hx⟩ := h
  let c' : V ⊕ V → Bool := Sum.elim (fun v ↦ c (Sum.inl v)) (fun _ ↦ c (Sum.inr ()))
  have hd : ∀ d : D, Sum.inr d ≠ x → c (Sum.inl (att d)) = c (Sum.inr ()) := fun d hd ↦ by
    simpa using hc (Sum.inr d) hd
  have he : ∀ e : E, Sum.inl e ≠ x → c (Sum.inl (G.endAt e 0)) = c (Sum.inl (G.endAt e 1)) :=
    fun e he ↦ by simpa using hc (Sum.inl e) he
  intro hb
  rcases x with e0 | d0
  · refine hx ?_
    have := hb (Sum.inl e0) c' (fun f hf ↦ ?_)
    · simpa [c'] using this
    rcases f with e | e | d
    · simpa [c'] using he e (by simpa using hf)
    · simp [c']
    · simpa [c'] using hd d (by simp)
  · refine hx ?_
    have := hb (Sum.inr (Sum.inr d0)) c' (fun f hf ↦ ?_)
    · simpa [c'] using this
    rcases f with e | e | d
    · simpa [c'] using he e (by simp)
    · simp [c']
    · simpa [c'] using hd d (by simpa using hf)

theorem Dval_eq_zero_of_not_bridgeless (G : LoopMultigraph V E) (att : D → V)
    (h : ¬ (graphA G att).IsBridgeless) : Dval G att = 0 := by
  unfold Dval Lval Wval
  rw [flowPoly_eq_zero_of_not_bridgeless h,
    flowPoly_eq_zero_of_not_bridgeless (not_bridgeless_graphB G att h)]
  simp [evR_zero]

/-! ### Connectivity -/

theorem connected_graphB (G : LoopMultigraph V E) (att : D → V) (hG : G.IsConnected) (d₀ : D) :
    (graphB G att).IsConnected := by
  intro c hc
  have h1 : ∀ u w, c (Sum.inl u) = c (Sum.inl w) :=
    hG (fun v ↦ c (Sum.inl v)) fun e ↦ by simpa using hc (Sum.inl e)
  have h2 : ∀ u w, c (Sum.inr u) = c (Sum.inr w) :=
    hG (fun v ↦ c (Sum.inr v)) fun e ↦ by simpa using hc (Sum.inr (Sum.inl e))
  have h3 : c (Sum.inl (att d₀)) = c (Sum.inr (att d₀)) := by
    simpa using hc (Sum.inr (Sum.inr d₀))
  have key : ∀ x, c x = c (Sum.inl (att d₀)) := by
    rintro (u | u)
    · exact h1 u _
    · rw [h3]; exact h2 u _
  intro x y; rw [key x, key y]

/-- `b₁ + |V| = |E| + 1` for a connected multigraph. -/
theorem b1_add_card_of_connected {V' E' : Type*} [Fintype V'] [Fintype E'] [DecidableEq V']
    [DecidableEq E']
    (H : LoopMultigraph V' E') [Nonempty V'] (hH : H.IsConnected) :
    b1 H + Fintype.card V' = Fintype.card E' + 1 := by
  have := finrank_flowSpace_add H
  rw [finrank_lcSpace_of_connected H hH] at this
  exact this

/-! ### Isomorphisms of multipoles -/

variable {V' : Type uV'} {E' : Type uE'} {D' : Type uD'}
variable [Fintype V'] [Fintype E'] [Fintype D'] [DecidableEq V'] [DecidableEq E'] [DecidableEq D']

/-- An isomorphism of multipoles. -/
structure MIso (G : LoopMultigraph V E) (att : D → V) (G' : LoopMultigraph V' E') (att' : D' → V')
    where
  σ : V ≃ V'
  τ : E ≃ E'
  δ : D ≃ D'
  fl : E → Bool
  hend : ∀ e i, G'.endAt (τ e) i = σ (G.endAt e (if fl e then Fin.rev i else i))
  hatt : ∀ d, att' (δ d) = σ (att d)

namespace MIso

variable {G : LoopMultigraph V E} {att : D → V} {G' : LoopMultigraph V' E'} {att' : D' → V'}
variable (M : MIso G att G' att')

/-- The induced relabelling of `G`. -/
def relabelG : Relabel G G' where
  edge := M.τ
  vert := M.σ
  flip := M.fl
  endAt_edge := M.hend
  inj _ _ _ _ h := M.σ.injective h

/-- The induced relabelling of `A(P)`. -/
def relabelA : Relabel (graphA G att) (graphA G' att') where
  edge := Equiv.sumCongr M.τ M.δ
  vert := Sum.map M.σ id
  flip := Sum.elim M.fl (fun _ ↦ false)
  endAt_edge x i := by
    rcases x with e | d
    · (simp [glue, M.hend]; rfl)
    · fin_cases i <;> simp [glue, rHub, place, M.hatt]
  inj _ _ _ _ h := (Sum.map_injective.mpr ⟨M.σ.injective, Function.injective_id⟩) h

/-- The induced relabelling of `B(P)`. -/
def relabelB : Relabel (graphB G att) (graphB G' att') where
  edge := Equiv.sumCongr M.τ (Equiv.sumCongr M.τ M.δ)
  vert := Sum.map M.σ M.σ
  flip := Sum.elim M.fl (Sum.elim M.fl (fun _ ↦ false))
  endAt_edge x i := by
    rcases x with e | e | d
    · (simp [glue, M.hend]; rfl)
    · (simp [glue, rJoin, place, M.hend]; rfl)
    · fin_cases i <;> simp [glue, rJoin, place, M.hatt]
  inj _ _ _ _ h := (Sum.map_injective.mpr ⟨M.σ.injective, M.σ.injective⟩) h

include M in
theorem Dval_eq : Dval G att = Dval G' att' := by
  unfold Dval Lval Wval
  rw [flowPoly_eq_of_relabel M.relabelA, flowPoly_eq_of_relabel M.relabelB,
    Fintype.card_congr M.σ, Fintype.card_congr M.τ, Fintype.card_congr M.δ]

theorem degree_eq (v : V) : G'.degree (M.σ v) = G.degree v :=
  degree_relabel M.relabelG M.σ (fun _ ↦ rfl) v

theorem dangling_eq (v : V) :
    (∑ d', if att' d' = M.σ v then 1 else 0) = ∑ d, if att d = v then 1 else 0 := by
  rw [← M.δ.sum_comp]
  simp [M.hatt]

theorem mdeg_eq (v : V) : mdeg G' att' (M.σ v) = mdeg G att v := by
  unfold mdeg; rw [M.degree_eq, M.dangling_eq]

include M in
theorem isCubic_iff : IsCubicMP G att ↔ IsCubicMP G' att' := by
  constructor
  · intro h v'
    obtain ⟨v, rfl⟩ := M.σ.surjective v'
    rw [M.mdeg_eq]; exact h v
  · intro h v
    rw [← M.mdeg_eq]; exact h _

include M in
theorem connected_iff : G.IsConnected ↔ G'.IsConnected := by
  constructor
  · intro hG c hc u w
    obtain ⟨u, rfl⟩ := M.σ.surjective u
    obtain ⟨w, rfl⟩ := M.σ.surjective w
    refine hG (fun v ↦ c (M.σ v)) (fun e ↦ ?_) u w
    have := hc (M.τ e)
    simp only [M.hend] at this
    cases h : M.fl e
    · simpa [h] using this
    · simp only [h, ite_true] at this
      exact this.symm
  · intro hG' c hc u w
    have := hG' (fun v' ↦ c (M.σ.symm v')) (fun e' ↦ ?_) (M.σ u) (M.σ w)
    · simpa using this
    obtain ⟨e, rfl⟩ := M.τ.surjective e'
    simp only [M.hend, Equiv.symm_apply_apply]
    cases M.fl e
    · simpa using hc e
    · simpa using (hc e).symm

end MIso

end GraphPuzzles.FlowPolynomial
