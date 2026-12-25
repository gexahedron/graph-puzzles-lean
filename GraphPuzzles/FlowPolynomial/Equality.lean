module

public import GraphPuzzles.FlowPolynomial.Suppression
public import GraphPuzzles.FlowPolynomial.Conjugate

@[expose] public section

/-!
# Theorem golden: the equality case, and Corollary conjugate-eq

**Equality only for planar graphs** (`isPlanar_of_gap_eq_zero`, unconditional).  Suppose
`Δ(G) = 0` for a bridgeless cubic `G` of minimum order that is not planar.  Following the
paper:

* `G` is connected: otherwise `Δ = 0` on both parts (`gap_eq_zero_iff_split`), which are planar
  by minimality, and so is `G` (the planarity lane's `isPlanar_iff_induce`);
* `G` is `3`-edge-connected: otherwise Lemma sign-and-cut (`TwoCut.lean`) gives `G₁`, `G₂` with
  `Δ = 0`, planar by minimality, and `G` is their `2`-sum, planar;
* hence `G` is simple or `Θ₃` (`simple_or_theta`), and `Θ₃` is planar;
* by Kuratowski's theorem, in the planarity lane's form for cubic graphs
  (`Planarity.Claims.cubic_edge_choice`), `G ≅ K₃,₃` or `G - e₀` is non-planar for some edge
  `e₀`; the first is impossible as `Δ(K₃,₃) = 2φ ≠ 0`, the second by the descent
  (`isPlanar_deleteEdge_of_gap`).

The induction runs over vertex and edge types in one universe (Kuratowski is stated so); the
general statement follows by copying `G` onto `Fin` types (`mapEquiv`).

**Equality for planar graphs** follows from the golden identity (AK19, (7.1)). This module
takes `GoldenIdentityStatement` as a hypothesis. In `Final.lean`, the proof
`GoldenIdentity.Claims.golden_identity` discharges it for both `theorem_golden` and
`corollary_conjugate_eq`.

**Corollary conjugate-eq**: the Galois conjugation `golden_conj_iff`, and for `|F_G(φ+2)|` the
disjoint union `G ⊔ G` (`dunion`), which has `2m` edges and flow polynomial `F_G²`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

set_option linter.unusedSectionVars false

universe u u₁ u₂

/-! ### `3`-edge-connected cubic multigraphs are simple or `Θ₃` -/

section Theta

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem rev_ne_self (k : Fin 2) : Fin.rev k ≠ k := by
  rcases fin2_cases k with rfl | rfl <;> decide

theorem eq_or_eq_rev' (k l : Fin 2) : l = k ∨ l = Fin.rev k := eq_or_eq_rev k l

/-- A loopless `3`-edge-connected cubic multigraph is simple or `Θ₃`. -/
theorem simple_or_theta {G : LoopMultigraph V E} (hcub : ∀ x, G.degree x = 3)
    (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : Planarity.IsThreeEdgeConnected G) :
    Planarity.IsSimple G ∨ Nonempty (EndpointIso Planarity.Theta3 G) := by
  classical
  by_cases hs : Planarity.IsSimple G
  · exact Or.inl hs
  right
  have hnot : ¬ ∀ e f i j, G.endAt e i = G.endAt f j →
      G.endAt e (Fin.rev i) = G.endAt f (Fin.rev j) → e = f := fun h ↦ hs ⟨hl, h⟩
  push Not at hnot
  obtain ⟨e, f, i, j, hx, hy, hef⟩ := hnot
  have hxy : G.endAt e i ≠ G.endAt e (Fin.rev i) := (endAt_rev_ne G hl e i).symm
  obtain ⟨a, ia, ha, hae, ha01, hall⟩ := exists_two_others G hl (hcub _) (rfl : G.endAt e i = _)
  obtain ⟨b, ib, hb, hbe, hb01, hbll⟩ :=
    exists_two_others G hl (hcub _) (rfl : G.endAt e (Fin.rev i) = _)
  have ainj : ∀ k l, a k = a l → k = l := fun k l h ↦ EdgeNbhd.fin_inj ha01 h
  -- `f` is one of the `a k` and one of the `b l`
  obtain ⟨k₀, hfa, hj⟩ : ∃ k, f = a k ∧ j = ia k := by
    rcases hall f j hx.symm with ⟨h, -⟩ | h
    · exact absurd h.symm hef
    · exact h
  obtain ⟨l₀, hfb, hj'⟩ : ∃ l, f = b l ∧ Fin.rev j = ib l := by
    rcases hbll f (Fin.rev j) hy.symm with ⟨h, -⟩ | h
    · exact absurd h.symm hef
    · exact h
  set g := a (Fin.rev k₀) with hg
  set g' := b (Fin.rev l₀) with hg'
  -- every edge other than `g`, `g'` has both ends in `{x, y}` or none
  let c : V → Bool := fun z ↦ decide (z = G.endAt e i ∨ z = G.endAt e (Fin.rev i))
  have hin : ∀ h, (∃ i', G.endAt h i' = G.endAt e i ∨ G.endAt h i' = G.endAt e (Fin.rev i)) →
      h = e ∨ h = f ∨ h = g ∨ h = g' := by
    rintro h ⟨i', hi' | hi'⟩
    · rcases hall h i' hi' with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
      · exact Or.inl rfl
      · rcases eq_or_eq_rev' k₀ k with rfl | rfl
        · exact Or.inr (Or.inl hfa.symm)
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases hbll h i' hi' with ⟨rfl, -⟩ | ⟨l, rfl, -⟩
      · exact Or.inl rfl
      · rcases eq_or_eq_rev' l₀ l with rfl | rfl
        · exact Or.inr (Or.inl hfb.symm)
        · exact Or.inr (Or.inr (Or.inr rfl))
  have hbothe : ∀ i', G.endAt e i' = G.endAt e i ∨ G.endAt e i' = G.endAt e (Fin.rev i) := by
    intro i'
    rcases eq_or_eq_rev' i i' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hbothf : ∀ i', G.endAt f i' = G.endAt e i ∨ G.endAt f i' = G.endAt e (Fin.rev i) := by
    intro i'
    rcases eq_or_eq_rev' j i' with rfl | rfl
    · exact Or.inl hx.symm
    · exact Or.inr hy.symm
  have hcond : ∀ h, h ≠ g → h ≠ g' → c (G.endAt h 0) = c (G.endAt h 1) := by
    intro h hhg hhg'
    by_cases hh : ∃ i', G.endAt h i' = G.endAt e i ∨ G.endAt h i' = G.endAt e (Fin.rev i)
    · rcases hin h hh with rfl | rfl | rfl | rfl
      · simp only [c, decide_eq_decide]
        exact ⟨fun _ ↦ hbothe 1, fun _ ↦ hbothe 0⟩
      · simp only [c, decide_eq_decide]
        exact ⟨fun _ ↦ hbothf 1, fun _ ↦ hbothf 0⟩
      · exact absurd rfl hhg
      · exact absurd rfl hhg'
    · push Not at hh
      simp only [c, (hh 0).1, (hh 0).2, (hh 1).1, (hh 1).2, or_self, decide_false]
  have hV : ∀ z, z = G.endAt e i ∨ z = G.endAt e (Fin.rev i) := by
    intro z
    have := h3 g g' c hcond z (G.endAt e i)
    simpa [c] using this
  -- `g = g'`: the other end of `g` is `y`
  have hgy : G.endAt g (Fin.rev (ia (Fin.rev k₀))) = G.endAt e (Fin.rev i) := by
    rcases hV (G.endAt g (Fin.rev (ia (Fin.rev k₀)))) with h | h
    · exact absurd (h.trans (ha (Fin.rev k₀)).symm) (endAt_rev_ne G hl _ _)
    · exact h
  have hgg' : g = g' := by
    rcases hbll g _ hgy with ⟨h, -⟩ | ⟨l, h, -⟩
    · exact absurd h (hae _)
    · rcases eq_or_eq_rev' l₀ l with rfl | rfl
      · exact absurd (ainj _ _ (h.trans hfb.symm |>.trans hfa)) (rev_ne_self k₀)
      · exact h
  have hE : ∀ h, h = e ∨ h = f ∨ h = g := by
    intro h
    rcases hin h ⟨0, hV _⟩ with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inr (h'.trans hgg'.symm))
  have hfg : f ≠ g := fun h ↦ rev_ne_self k₀ (ainj _ _ (hfa.symm.trans h)).symm
  have hge : g ≠ e := hae _
  -- the isomorphism
  let σ : Fin 2 ≃ V := Equiv.ofBijective ![G.endAt e i, G.endAt e (Fin.rev i)] (by
    constructor
    · intro p q hpq
      rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
      · rfl
      · exact absurd hpq hxy
      · exact absurd hpq.symm hxy
      · rfl
    · intro z
      rcases hV z with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩)
  let τ : Fin 3 ≃ E := Equiv.ofBijective ![e, f, g] (by
    constructor
    · intro p q hpq
      fin_cases p <;> fin_cases q <;> simp at hpq ⊢
      · exact hef hpq
      · exact hge hpq.symm
      · exact hef hpq.symm
      · exact hfg hpq
      · exact hge hpq
      · exact hfg hpq.symm
    · intro h
      rcases hE h with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)
  refine ⟨EndpointIso.ofEnds σ τ ![decide (Fin.rev i = 0), decide (Fin.rev j = 0),
    decide (Fin.rev (ia (Fin.rev k₀)) = 0)] fun k i' ↦ ?_⟩
  fin_cases k
  · exact fin2_match (fun i' ↦ G.endAt e i') (fun i' ↦ σ i') (Fin.rev i)
      (by rw [Fin.rev_rev]; rfl) rfl i'
  · exact fin2_match (fun i' ↦ G.endAt f i') (fun i' ↦ σ i') (Fin.rev j)
      (by rw [Fin.rev_rev]; exact hx.symm) hy.symm i'
  · exact fin2_match (fun i' ↦ G.endAt g i') (fun i' ↦ σ i') (Fin.rev (ia (Fin.rev k₀)))
      (by rw [Fin.rev_rev]; exact ha _) hgy i'

end Theta

/-! ### The minimal counterexample -/

/-- **Theorem golden, equality only if planar**, for vertex and edge types in one universe. -/
theorem isPlanar_of_gap_aux : ∀ (n : ℕ) (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E), Fintype.card V = n → (∀ x, G.degree x = 3) →
    G.IsBridgeless → gap G = 0 → Planarity.IsPlanar G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ _ G hn hcub hb hgap
  have IH : ∀ (V' E' : Type u) [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']
      (G' : LoopMultigraph V' E'), Fintype.card V' < Fintype.card V → (∀ x, G'.degree x = 3) →
      G'.IsBridgeless → gap G' = 0 → Planarity.IsPlanar G' :=
    fun V' E' _ _ _ _ G' hlt ↦ ih _ (hn ▸ hlt) V' E' G' rfl
  by_cases hVe : IsEmpty V
  · have : IsEmpty E := ⟨fun e ↦ hVe.elim (G.endAt e 0)⟩
    exact Planarity.isPlanar_of_isEmpty G
  by_cases hconn : G.IsConnected
  · by_cases h3 : Planarity.IsThreeEdgeConnected G
    · rcases simple_or_theta hcub (no_loop_cubic G hcub hb hconn) h3 with hs | hψ
      · have : Nonempty V := not_isEmpty_iff.mp hVe
        by_contra hnp
        rcases Planarity.Claims.cubic_edge_choice hcub hs h3 hnp with ⟨g, hg⟩ | hψ
        · exact hg (isPlanar_deleteEdge_of_gap hcub hs h3 hgap IH g)
        · obtain ⟨ψ⟩ := hψ
          have h := EndpointIso.gap_eq ψ
          rw [gap_K33, hgap] at h
          linarith [phi_pos]
      · obtain ⟨ψ⟩ := hψ
        exact (Planarity.isPlanar_congr ψ).mp Planarity.isPlanar_Theta3
    · obtain ⟨c, e₁, e₂, T⟩ := exists_twoCut hconn hb h3
      obtain ⟨h₁, h₂⟩ := T.gap_eq_zero_of_twoCut hcub hb hgap
      exact T.isPlanar_of_twoCut_sides hb
        (IH _ _ T.G₁ T.card_G₁_lt (T.cubic_G₁ hcub) (T.bridgeless_G₁ hb) h₁)
        (IH _ _ T.G₂ T.card_G₂_lt (T.cubic_G₂ hcub) (T.bridgeless_G₂ hb) h₂)
  · unfold LoopMultigraph.IsConnected at hconn
    push Not at hconn
    obtain ⟨c, hc, x, y, hxy⟩ := hconn
    let p : V → Prop := fun z ↦ c z = true
    have hp : ∀ e, p (G.endAt e 0) ↔ p (G.endAt e 1) := fun e ↦ by simp [p, hc e]
    obtain ⟨h₁, h₂⟩ := (gap_eq_zero_iff_split G p hp hcub hb).mp hgap
    have hx : ∃ z, ¬ p z := by
      cases hcx : c x
      · exact ⟨x, by simp [p, hcx]⟩
      · exact ⟨y, by cases hcy : c y <;> simp_all [p]⟩
    have hy : ∃ z, p z := by
      cases hcx : c x
      · exact ⟨y, by cases hcy : c y <;> simp_all [p]⟩
      · exact ⟨x, hcx⟩
    obtain ⟨z₁, hz₁⟩ := hx
    obtain ⟨z₂, hz₂⟩ := hy
    have hP₁ := IH _ _ (part G p hp) (Fintype.card_subtype_lt hz₁)
      (fun v ↦ by rw [degree_part]; exact hcub _) (bridgeless_part G p hp hb) h₁
    have hP₂ := IH _ _ (part G (fun v ↦ ¬ p v) (not_closed G p hp))
      (Fintype.card_subtype_lt (p := fun v ↦ ¬ p v) (not_not.mpr hz₂))
      (fun v ↦ by rw [degree_part]; exact hcub _)
      (bridgeless_part G (fun v ↦ ¬ p v) (not_closed G p hp) hb) h₂
    exact (Planarity.isPlanar_iff_induce G p hp).mpr ⟨hP₁, hP₂⟩

section General

variable {V : Type u₁} {E : Type u₂} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **Theorem golden, equality only if planar** (unconditional): a bridgeless cubic multigraph
with `Δ(G) = 0` is planar. -/
theorem isPlanar_of_gap_eq_zero (G : LoopMultigraph V E) (hcub : ∀ x, G.degree x = 3)
    (hb : G.IsBridgeless) (h : gap G = 0) : Planarity.IsPlanar G := by
  let ι := isoMapEquiv G (Fintype.equivFin V) (Fintype.equivFin E)
  refine (Planarity.isPlanar_congr ι).mpr ?_
  exact isPlanar_of_gap_aux _ _ _ _ rfl (EndpointIso.cubic ι hcub) (EndpointIso.bridgeless ι hb)
    ((EndpointIso.gap_eq ι).symm.trans h)

/-- The golden identity (AK19, (7.1)) for planar cubic multigraphs, in the form proved by the
`golden` lane (`GoldenIdentity.Claims.golden_identity`), for vertex and edge types in `Type`. -/
def GoldenIdentityStatement : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 3) → Planarity.IsPlanar G →
    (-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2

/-- The golden lane's form for degrees in `{2, 3}` (`golden_identity_two_three`, first part),
with `nThree G` written out. -/
def GoldenTwoThreeStatement : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v = 2 ∨ G.degree v = 3) → Planarity.IsPlanar G →
    (-phi) ^ (3 * (Finset.univ.filter fun v ↦ G.degree v = 3).card / 2) *
      evR (flowPoly G) (3 - phi) = evR (flowPoly G) (2 - phi) ^ 2

/-- The golden lane's form for maximum degree `≤ 3` (`golden_identity_subcubic`), with
`nTwo G` written out. -/
def GoldenSubcubicStatement : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), (∀ v, G.degree v ≤ 3) → Planarity.IsPlanar G → ∀ t : ℝ,
    t ^ 2 = t + 1 →
    (-t) ^ (Fintype.card E - (Finset.univ.filter fun w ↦ G.degree w = 2).card) *
      evR (flowPoly G) (3 - t) = evR (flowPoly G) (2 - t) ^ 2

/-- The `{2, 3}` form of the golden identity contains the cubic one. -/
theorem goldenIdentityStatement_of_twoThree (h : GoldenTwoThreeStatement) :
    GoldenIdentityStatement := by
  intro V E _ _ _ _ G hcub hG
  have h' := h V E G (fun v ↦ Or.inr (hcub v)) hG
  have hc : (Finset.univ.filter fun v ↦ G.degree v = 3).card = Fintype.card V := by
    rw [Finset.filter_true_of_mem (fun v _ ↦ hcub v), Finset.card_univ]
  rw [hc, sum_degree_cubic G hcub, Nat.mul_div_cancel_left _ (by norm_num)] at h'
  exact h'

/-- The subcubic form of the golden identity contains the cubic one. -/
theorem goldenIdentityStatement_of_subcubic (h : GoldenSubcubicStatement) :
    GoldenIdentityStatement := by
  intro V E _ _ _ _ G hcub hG
  have h' := h V E G (fun v ↦ (hcub v).le) hG phi phi_sq
  have hc : (Finset.univ.filter fun w ↦ G.degree w = 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _; rw [hcub v]; decide
  rw [hc, Nat.sub_zero] at h'
  exact h'

/-- The golden identity transported to arbitrary vertex and edge types. -/
theorem gap_eq_zero_of_isPlanar (hgold : GoldenIdentityStatement) (G : LoopMultigraph V E)
    (hcub : ∀ x, G.degree x = 3) (hG : Planarity.IsPlanar G) : gap G = 0 := by
  let ι := isoMapEquiv G (Fintype.equivFin V) (Fintype.equivFin E)
  have h := hgold _ _ _ (EndpointIso.cubic ι hcub) ((Planarity.isPlanar_congr ι).mp hG)
  rw [EndpointIso.gap_eq ι]
  unfold gap gapL gapR
  rw [h, sub_self]

theorem gap_eq_zero_iff (G : LoopMultigraph V E) :
    gap G = 0 ↔ (-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2 := by
  unfold gap gapL gapR; exact sub_eq_zero

/-- **Theorem golden** (gp5_4): for every bridgeless cubic multigraph `G` with `m` edges,
`(-φ)^m F_G(3 - φ) ≥ F_G(2 - φ)²`, with equality iff `G` is planar.  The inequality and the
direction "equality ⇒ planar" are unconditional; "planar ⇒ equality" is the golden identity
`hgold`. -/
theorem theorem_golden (hgold : GoldenIdentityStatement) (G : LoopMultigraph V E)
    (hcub : ∀ x, G.degree x = 3) (hb : G.IsBridgeless) :
    evR (flowPoly G) aG ^ 2 ≤ (-phi) ^ Fintype.card E * evR (flowPoly G) bG ∧
      ((-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2 ↔
        Planarity.IsPlanar G) :=
  ⟨golden_inequality G hcub hb, fun h ↦ isPlanar_of_gap_eq_zero G hcub hb ((gap_eq_zero_iff G).mpr h),
    fun hG ↦ (gap_eq_zero_iff G).mp (gap_eq_zero_of_isPlanar hgold G hcub hG)⟩

/-! ### Corollary conjugate-eq -/

/-- The disjoint union `G ⊔ G`. -/
abbrev dunion (G : LoopMultigraph V E) : LoopMultigraph (V ⊕ V) (E ⊕ E) :=
  glue G (fun x : Empty ↦ x.elim) fun e i ↦ Sum.inr (G.endAt e i)

theorem flowPoly_dunion (G : LoopMultigraph V E) : flowPoly (dunion G) = flowPoly G ^ 2 := by
  rw [sq]; exact flowPoly_glue_empty G _ G _ rfl

theorem cubic_dunion (G : LoopMultigraph V E) (hcub : ∀ x, G.degree x = 3) :
    ∀ x, (dunion G).degree x = 3 := by
  rintro (x | x)
  · rw [degree_glue_inl]
    simp [place, hcub]
  · rw [degree_glue_inr, ← hcub x, degree_eq_sum G]
    simp

theorem bridgeless_dunion (G : LoopMultigraph V E) (hb : G.IsBridgeless) :
    (dunion G).IsBridgeless := by
  refine bridgeless_of_evR_ne_zero _ ?_
  rw [flowPoly_dunion, evR_pow]
  exact pow_ne_zero 2 (evR_aG_ne_zero G hb)

/-- `G` is a subgraph of `G ⊔ G`. -/
def dunionEmbedding (G : LoopMultigraph V E) : Planarity.SubgraphEmbedding G (dunion G) where
  vertexMap := Sum.inl
  vertexMap_injective := Sum.inl_injective
  edgeMap := Sum.inl
  edgeMap_injective := Sum.inl_injective
  endMap _ := Equiv.refl _
  map_endAt _ _ := rfl

/-- **Corollary conjugate-eq, only if** (unconditional): `F_G(φ+2) = φ^m F_G(φ+1)²` only for
planar `G`. -/
theorem isPlanar_of_conjugate_eq (G : LoopMultigraph V E) (hcub : ∀ x, G.degree x = 3)
    (hb : G.IsBridgeless)
    (h : evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2) :
    Planarity.IsPlanar G :=
  isPlanar_of_gap_eq_zero G hcub hb
    ((gap_eq_zero_iff G).mpr ((golden_conj_iff (flowPoly G) _).mpr h))

/-- **Corollary conjugate-eq, the `|F_G(φ+2)|` form, only if** (unconditional), via `G ⊔ G`. -/
theorem isPlanar_of_abs_conjugate_eq (G : LoopMultigraph V E) (hcub : ∀ x, G.degree x = 3)
    (hb : G.IsBridgeless)
    (h : |evR (flowPoly G) (phi + 2)| = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2) :
    Planarity.IsPlanar G := by
  have hU := isPlanar_of_conjugate_eq (dunion G) (cubic_dunion G hcub) (bridgeless_dunion G hb)
    (by
      rw [flowPoly_dunion, evR_pow, evR_pow, Fintype.card_sum, ← sq_abs, h]
      ring)
  exact hU.of_embedding (dunionEmbedding G)

/-- **Corollary conjugate-eq** (gp5_4): for every bridgeless cubic multigraph `G` with `m` edges,
`F_G(φ+2) = φ^m F_G(φ+1)²` iff `G` is planar, and the same with `|F_G(φ+2)|`.  The directions
"⇒" are unconditional; "⇐" is the golden identity `hgold`. -/
theorem corollary_conjugate_eq (hgold : GoldenIdentityStatement) (G : LoopMultigraph V E)
    (hcub : ∀ x, G.degree x = 3) (hb : G.IsBridgeless) :
    (evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 ↔
        Planarity.IsPlanar G) ∧
      (|evR (flowPoly G) (phi + 2)| = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 ↔
        Planarity.IsPlanar G) := by
  have hplan : Planarity.IsPlanar G →
      evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 :=
    fun hG ↦ (golden_conj_iff (flowPoly G) _).mp
      ((gap_eq_zero_iff G).mp (gap_eq_zero_of_isPlanar hgold G hcub hG))
  refine ⟨⟨isPlanar_of_conjugate_eq G hcub hb, hplan⟩,
    ⟨isPlanar_of_abs_conjugate_eq G hcub hb, fun hG ↦ ?_⟩⟩
  rw [hplan hG, abs_of_nonneg (by have := phi_pos; positivity)]

end General

end GraphPuzzles.FlowPolynomial
