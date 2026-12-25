module

public import GraphPuzzles.FlowPolynomial.Fragment

@[expose] public section

/-!
# Theorem golden: the inequality

For every bridgeless cubic multigraph `G` with `m` edges,
`F_G(2 - φ)² ≤ (-φ)^m F_G(3 - φ)` (`golden_inequality`).

Connected `G` (`golden_connected`): `G` has no loop and no cut vertex, so removing a vertex `u`
gives a connected cubic `3`-pole `P` with `A(P) = G`; by Lemma d3 `W(P) = F_G(a)²`, and since
`|V(G)|` is even `L(P) = (-φ)^m F_G(b)`, so the claim is `D(P) ≥ 0`, Prop fragment-nonneg.

Disconnected `G`: `G` splits along a closed vertex set into two bridgeless cubic multigraphs with
`F_G = F_{G₁} F_{G₂}` (`flowPoly_split`), and the inequalities multiply because both sides are
non-negative.  (The paper divides by `F_G(a)²`, which is non-zero by Wakelin's theorem; the
product of the two inequalities does not need this.)
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Disjoint unions -/

/-- `F` of a gluing with no terminals is the product. -/
theorem flowPoly_glue_empty {V₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype V₂] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq E₂] (G₂ : LoopMultigraph V₂ E₂) :
    ∀ (n : ℕ) {E₁ : Type uE} [Fintype E₁] [DecidableEq E₁] (K : LoopMultigraph V₁ E₁)
    (p : Empty → V₁), Fintype.card E₁ = n →
    flowPoly (glue K p (fun e i ↦ Sum.inr (G₂.endAt e i))) = flowPoly K * flowPoly G₂ := by
  intro n
  induction n with
  | zero =>
    intro E₁ _ _ K p hn
    have : IsEmpty E₁ := Fintype.card_eq_zero_iff.mp hn
    rw [flowPoly_of_isEmpty K, one_mul]
    refine (flowPoly_eq_of_relabel
      { edge := (Equiv.emptySum E₁ E₂).symm
        vert := Sum.inr
        flip := fun _ ↦ false
        endAt_edge := fun _ _ ↦ rfl
        inj := fun _ _ _ _ h ↦ Sum.inr_injective h }).symm
  | succ n ih =>
    intro E₁ _ _ K p hn
    obtain ⟨e⟩ : Nonempty E₁ := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {y : E₁ // y ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    by_cases hl : K.endAt e 0 = K.endAt e 1
    · rw [flowPoly_glue_loop K p _ e hl, flowPoly_loop K e hl, ih (deleteEdge K e) p hcard]
      ring
    · rw [flowPoly_glue_delete_contract K p _ e hl, flowPoly_delete_contract K e hl,
        ih (deleteEdge K e) p hcard, ih (contractEdge K e) _ hcard]
      ring

section Split

variable (G : LoopMultigraph V E) (p : V → Prop) [DecidablePred p]
  (hp : ∀ e, p (G.endAt e 0) ↔ p (G.endAt e 1))

/-- The part of `G` on a vertex set closed under edges. -/
def part : LoopMultigraph {v // p v} {e : E // p (G.endAt e 0)} where
  endAt e i := ⟨G.endAt e.1 i, by
    rcases fin2_cases i with rfl | rfl
    · exact e.2
    · exact (hp e.1).mp e.2⟩

include hp in
theorem not_closed : ∀ e, ¬ p (G.endAt e 0) ↔ ¬ p (G.endAt e 1) := fun e ↦ not_congr (hp e)

/-- `G` is the gluing of its two parts. -/
def splitRelabel :
    Relabel (glue (part G p hp) (fun x : Empty ↦ x.elim)
      (fun e i ↦ Sum.inr ((part G (fun v ↦ ¬ p v) (not_closed G p hp)).endAt e i))) G where
  edge := Equiv.sumCompl (fun e ↦ p (G.endAt e 0))
  vert := Equiv.sumCompl p
  flip := fun _ ↦ false
  endAt_edge x i := by rcases x with e | e <;> rfl
  inj _ _ _ _ h := (Equiv.sumCompl p).injective h

theorem flowPoly_split :
    flowPoly G = flowPoly (part G p hp) * flowPoly (part G (fun v ↦ ¬ p v) (not_closed G p hp)) :=
  (flowPoly_eq_of_relabel (splitRelabel G p hp)).symm.trans
    (flowPoly_glue_empty _ _ _ _ rfl)

theorem card_split : Fintype.card E = Fintype.card {e : E // p (G.endAt e 0)} +
    Fintype.card {e : E // ¬ p (G.endAt e 0)} := by
  rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl _).symm

theorem degree_part (v : {v // p v}) : (part G p hp).degree v = G.degree v.1 := by
  have h := degree_relabel (splitRelabel G p hp) (Equiv.sumCompl p) (fun _ ↦ rfl) (Sum.inl v)
  rw [degree_glue_inl] at h
  simpa [place] using h.symm

theorem bridgeless_part (hb : G.IsBridgeless) : (part G p hp).IsBridgeless := by
  intro e c hc
  let c' : V → Bool := fun v ↦ if h : p v then c ⟨v, h⟩ else false
  have := hb e.1 c' (fun f hf ↦ ?_)
  · have h0 : p (G.endAt e.1 0) := e.2
    have h1 : p (G.endAt e.1 1) := (hp e.1).mp e.2
    simpa [c', h0, h1, part] using this
  by_cases h0 : p (G.endAt f 0)
  · have h1 : p (G.endAt f 1) := (hp f).mp h0
    have := hc ⟨f, h0⟩ (fun h ↦ hf (congrArg Subtype.val h))
    simpa [c', h0, h1, part] using this
  · have h1 : ¬ p (G.endAt f 1) := fun h ↦ h0 ((hp f).mpr h)
    simp [c', h0, h1]

end Split

/-! ### Connected cubic multigraphs -/

theorem sum_degree_cubic (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3) :
    3 * Fintype.card V = 2 * Fintype.card E := by
  rw [← handshake G]; simp [hcub, mul_comm]

theorem no_loop_cubic (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hconn : G.IsConnected) (e : E) : G.endAt e 0 ≠ G.endAt e 1 := by
  intro he
  set x := G.endAt e 0
  by_cases hy : ∃ y, y ≠ x
  · obtain ⟨y, hy⟩ := hy
    obtain ⟨e1, e2, h12, he1, he2⟩ := two_separated G hb hconn (fun w ↦ decide (w = x)) x y
      (by simp [hy])
    have hat : ∀ f, decide (G.endAt f 0 = x) ≠ decide (G.endAt f 1 = x) →
        ∃ i, G.endAt f i = x ∧ f ≠ e := by
      intro f hf
      by_cases h0 : G.endAt f 0 = x
      · refine ⟨0, h0, ?_⟩
        rintro rfl
        simp [x, ← he] at hf
      · have h1 : G.endAt f 1 = x := by
          by_contra h1; simp [h0, h1] at hf
        refine ⟨1, h1, ?_⟩
        rintro rfl
        simp [x, ← he] at hf
    obtain ⟨i1, hi1, hn1⟩ := hat e1 he1
    obtain ⟨i2, hi2, hn2⟩ := hat e2 he2
    have h4 := four_le_degree G x (e, 0) (e, 1) (e1, i1) (e2, i2) rfl he.symm hi1 hi2 (by simp)
      (fun h ↦ hn1 (congrArg Prod.fst h).symm) (fun h ↦ hn2 (congrArg Prod.fst h).symm)
      (fun h ↦ hn1 (congrArg Prod.fst h).symm) (fun h ↦ hn2 (congrArg Prod.fst h).symm)
      (fun h ↦ h12 (congrArg Prod.fst h))
    rw [hcub] at h4
    omega
  · push Not at hy
    have h1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨x, hy⟩
    have := sum_degree_cubic G hcub
    omega

/-- **Theorem golden**, the inequality, for connected `G`. -/
theorem golden_connected (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) (hconn : G.IsConnected) (u : V) :
    evR (flowPoly G) aG ^ 2 ≤ (-phi) ^ Fintype.card E * evR (flowPoly G) bG := by
  have hl := no_loop_cubic G hcub hb hconn
  have hoff : ConnOff G u := by
    intro c hc x y hx hy
    by_contra hxy
    exact no_cut_vertex G hb hconn u (by rw [hcub]) c hc x y hx hy hxy
  let e3 : Fin 3 ≃ G.halfEdgesAt u := (Fintype.equivFinOfCardEq (hcub u)).symm
  have H : VData G (fun d : Empty ↦ d.elim) u (fun k ↦ (e3 k).1.1) (fun k ↦ (e3 k).1.2)
      (fun d : Empty ↦ d) := by
    refine ⟨?_, fun a _ _ ↦ a.elim, fun k ↦ (e3 k).2, fun k h ↦ ?_, fun e i h ↦ ?_,
      fun j ↦ j.elim, fun d ↦ d.elim⟩
    · intro a b hab
      apply e3.injective
      apply Subtype.ext
      refine Prod.ext hab ?_
      by_contra hi
      have ha : G.endAt (e3 a).1.1 (e3 a).1.2 = u := (e3 a).2
      have hb' : G.endAt (e3 b).1.1 (e3 b).1.2 = u := (e3 b).2
      simp only at hab
      rw [← hab] at hb'
      have : Fin.rev (e3 a).1.2 = (e3 b).1.2 := by
        rcases fin2_cases (e3 a).1.2 with h | h <;> rcases fin2_cases (e3 b).1.2 with h' | h' <;>
          simp_all
      exact endAt_rev_ne G hl _ _ ((this ▸ hb').trans ha.symm)
    · exact endAt_rev_ne G hl _ _ (h.trans (e3 k).2.symm)
    · let y : G.halfEdgesAt u := ⟨(e, i), h⟩
      exact ⟨e3.symm y, congrArg (fun z : G.halfEdgesAt u ↦ z.1.1) (e3.apply_symm_apply y).symm⟩
  -- the `3`-pole `P = G - u`
  set att3 : Fin 3 → {v : V // v ≠ u} := fun k ↦ H.att0 (Sum.inr k)
  have hA : flowPoly (graphA H.G0 att3) = flowPoly G :=
    flowPoly_eq_of_relabel (G := graphA H.G0 att3) H.miso.relabelG
  have hcubMP : IsCubicMP G (fun d : Empty ↦ d.elim) := fun v ↦ by simp [mdeg, hcub]
  have hcub3 : IsCubicMP H.G0 att3 := fun w ↦ by
    have := H.isCubic_G0 hcubMP w
    unfold mdeg at this ⊢
    rw [Fintype.sum_sum_type, Fintype.sum_empty, zero_add] at this
    exact this
  have hD := fragment_nonneg _ H.G0 att3 rfl hcub3 (H.connected_G0 hoff) ⟨0⟩
  have hB := evR_graphB_three H.G0 att3 (by simp)
  have hE : Fintype.card {e : E // e ∉ Finset.univ.image (fun k ↦ (e3 k).1.1)} + 3 =
      Fintype.card E := by
    have := Fintype.card_congr H.edgeEquiv
    simpa using this
  have hV : Fintype.card {v : V // v ≠ u} + 1 = Fintype.card V := by
    have := Fintype.card_congr (vEquiv u)
    simpa using this
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card V = 2 * t :=
    ⟨Fintype.card V / 2, by have := sum_degree_cubic G hcub; omega⟩
  unfold Dval Lval Wval at hD
  rw [hB, hA] at hD
  simp only [Fintype.card_fin] at hD
  have hexp : (-1 : ℝ) ^ (Fintype.card {e : E // e ∉ Finset.univ.image (fun k ↦ (e3 k).1.1)} +
      3 + Fintype.card {v : V // v ≠ u} + 1) *
      phi ^ (Fintype.card {e : E // e ∉ Finset.univ.image (fun k ↦ (e3 k).1.1)} + 3) =
      (-phi) ^ Fintype.card E := by
    rw [show Fintype.card {e : E // e ∉ Finset.univ.image (fun k ↦ (e3 k).1.1)} + 3 +
        Fintype.card {v : V // v ≠ u} + 1 = Fintype.card E + 2 * t by omega, hE, pow_add,
      pow_mul, neg_one_sq, one_pow, mul_one, neg_pow phi]
  rw [hexp] at hD
  norm_num at hD
  linarith

/-! ### The inequality -/

/-- **Theorem golden**, the inequality (eq:golden), by induction on the number of vertices. -/
theorem golden_inequality_aux : ∀ (n : ℕ) {V : Type uV} {E : Type uE} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E), Fintype.card V = n →
    (∀ v, G.degree v = 3) → G.IsBridgeless →
    evR (flowPoly G) aG ^ 2 ≤ (-phi) ^ Fintype.card E * evR (flowPoly G) bG := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ _ G hn hcub hb
  by_cases hV : IsEmpty V
  · have : IsEmpty E := ⟨fun e ↦ isEmptyElim (G.endAt e 0)⟩
    simp [flowPoly_of_isEmpty, evR]
  rw [not_isEmpty_iff] at hV
  obtain ⟨u⟩ := hV
  by_cases hconn : G.IsConnected
  · exact golden_connected G hcub hb hconn u
  unfold LoopMultigraph.IsConnected at hconn
  push Not at hconn
  obtain ⟨c, hc, x, y, hxy⟩ := hconn
  let p : V → Prop := fun v ↦ c v = c x
  have hp : ∀ e, p (G.endAt e 0) ↔ p (G.endAt e 1) := fun e ↦ by simp [p, hc e]
  have hx : p x := rfl
  have hy : ¬ p y := fun h ↦ hxy h.symm
  have hlt1 : Fintype.card {v // p v} < n := by
    rw [← hn]; exact Fintype.card_subtype_lt hy
  have hlt2 : Fintype.card {v // ¬ p v} < n := by
    rw [← hn]; exact Fintype.card_subtype_lt (by simpa using hx)
  have h1 := ih _ hlt1 (part G p hp) rfl (fun v ↦ by rw [degree_part, hcub])
    (bridgeless_part G p hp hb)
  have h2 := ih _ hlt2 (part G (fun v ↦ ¬ p v) (not_closed G p hp)) rfl
    (fun v ↦ by rw [degree_part, hcub]) (bridgeless_part G _ _ hb)
  rw [flowPoly_split G p hp, card_split G p, evR_mul, evR_mul, pow_add, mul_pow]
  calc evR (flowPoly (part G p hp)) aG ^ 2 *
        evR (flowPoly (part G (fun v ↦ ¬ p v) (not_closed G p hp))) aG ^ 2
      ≤ ((-phi) ^ Fintype.card {e : E // p (G.endAt e 0)} * evR (flowPoly (part G p hp)) bG) *
        ((-phi) ^ Fintype.card {e : E // ¬ p (G.endAt e 0)} *
          evR (flowPoly (part G (fun v ↦ ¬ p v) (not_closed G p hp))) bG) :=
        mul_le_mul h1 h2 (sq_nonneg _) (le_trans (sq_nonneg _) h1)
    _ = _ := by ring

/-- **Theorem golden**, the inequality: `F_G(2 - φ)² ≤ (-φ)^m F_G(3 - φ)` for every bridgeless
cubic multigraph `G` with `m` edges. -/
theorem golden_inequality (G : LoopMultigraph V E) (hcub : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    evR (flowPoly G) aG ^ 2 ≤ (-phi) ^ Fintype.card E * evR (flowPoly G) bG :=
  golden_inequality_aux _ G rfl hcub hb

end GraphPuzzles.FlowPolynomial
