module

public import GraphPuzzles.GoldenIdentity.Bridge

@[expose] public section

/-!
# Tutte's golden identity

For every planar multigraph `G` of maximum degree at most three and every real `t` with
`t² = t + 1`,
`(-t)^(|E| - n₂) F_G(3 - t) = F_G(2 - t)²`, where `n₂` is the number of vertices of degree two
(`gold_of_planar`).  For cubic `G` and `t = φ` this is Tutte's golden identity
`(-φ)^m F_G(3 - φ) = F_G(2 - φ)²`; `t = 1 - φ` gives the conjugate form.

The proof is the induction of Agol–Krushkal (arXiv:1801.00502, §7), made precise.  Let `Gold G`
be the identity for `G`.  Outer induction on `|E|`, inner induction on the length of one face of
a planar rotation:

* a vertex of degree one, or a bridge: `F_G = 0`;
* a loop at a vertex of degree two: `F_G = (Q - 1) F_{G - f}` and `(3 - t) - 1 = (2 - t - 1)²`;
  at a vertex of degree three, `G - f` has a vertex of degree one, so `F_G = 0`;
* a vertex of degree two on two distinct edges: `F_G = F_{G / f}`, with the same exponent;
* a digon `f, g` (all degrees `0` or `3`): `F_G = (Q - 2) F_H`, `H = (G / f) - g`, and
  `(-t)³ (3 - t - 2) = (2 - t - 2)²`;
* otherwise `G` is simple, bridgeless, with degrees `0` or `3`: flip the edge `e` that ends the
  given face dart.  The flip `G'` is planar with a shorter face (inner hypothesis), `G - e` and
  `G' - e` are smaller (outer hypothesis), `F_G - F_{G'} = F_{G' - e} - F_{G - e}`, and Tutte's
  relation at `Q = 2 - t` gives `F_G(2 - t)`; then `Gold G` is an identity in `t` modulo
  `t² - t - 1` (`alg_flip`).
-/

namespace GraphPuzzles.GoldenIdentity

open GraphPuzzles LoopMultigraph FlowPolynomial Equiv Polynomial Function
open GraphPuzzles.Planarity hiding deleteEdge

set_option linter.unusedSectionVars false

universe uV uE

variable {V : Type uV} [Fintype V] [DecidableEq V]

/-! ### Algebra -/

theorem alg_loop (t P a b : ℝ) (ht : t ^ 2 = t + 1) (h : P * a = b ^ 2) :
    P * ((3 - t - 1) * a) = ((2 - t - 1) * b) ^ 2 := by
  linear_combination (2 - t) * h - b ^ 2 * ht

theorem alg_digon (t a b : ℝ) (k : ℕ) (ht : t ^ 2 = t + 1) (h : (-t) ^ k * a = b ^ 2) :
    (-t) ^ (k + 3) * ((3 - t - 2) * a) = ((2 - t - 2) * b) ^ 2 := by
  rw [pow_add]
  linear_combination t ^ 2 * h + ((-t) ^ k * a * t ^ 2) * ht

/-- The flip step: `a = F(3 - t)`, `b = F(2 - t)`; index `1` is `G' - e`, `2` is `G - e`,
`3` is `G`, `4` is `G'`. -/
theorem alg_flip (t a1 b1 a2 b2 a3 b3 a4 b4 : ℝ) (k : ℕ) (ht : t ^ 2 = t + 1)
    (h1 : (-t) ^ k * a1 = b1 ^ 2) (h2 : (-t) ^ k * a2 = b2 ^ 2)
    (h4 : (-t) ^ (k + 3) * a4 = b4 ^ 2) (hA : a3 - a4 = a1 - a2) (hB : b3 - b4 = b1 - b2)
    (hT : (2 - t) * b3 - (2 - t - 1) * b1 + b2 = 0) :
    (-t) ^ (k + 3) * a3 = b3 ^ 2 := by
  have h2t : (2 - t) ≠ 0 := by
    intro h
    have : t = 2 := by linarith
    rw [this] at ht; norm_num at ht
  have hb3 : b3 = -t * b1 - t ^ 2 * b2 := by
    apply mul_left_cancel₀ h2t
    linear_combination hT - (b1 + (t - 1) * b2) * ht
  have hb4 : b4 = -t ^ 2 * b1 - t * b2 := by
    linear_combination -hB + hb3 + (b1 - b2) * ht
  have ha3 : a3 = a4 + a1 - a2 := by linarith
  subst hb3 hb4 ha3
  rw [pow_add] at h4 ⊢
  linear_combination h4 + (-t) ^ 3 * h1 - (-t) ^ 3 * h2 + t ^ 2 * (b1 ^ 2 - b2 ^ 2) * ht

/-! ### The predicate -/

section Defs

variable {E : Type uE} [Fintype E] [DecidableEq E]

/-- The golden identity for `G` with parameter `t`. -/
def Gold (t : ℝ) (G : LoopMultigraph V E) : Prop :=
  (-t) ^ (Fintype.card E - nTwo G) * evR (flowPoly G) (3 - t) = evR (flowPoly G) (2 - t) ^ 2

theorem gold_of_flowPoly_eq_zero {t : ℝ} {G : LoopMultigraph V E} (h : flowPoly G = 0) :
    Gold t G := by
  unfold Gold; simp only [h, evR_zero]; ring

theorem flowPoly_eq_zero_of_degree_one (G : LoopMultigraph V E) (w : V) (h : G.degree w = 1) :
    flowPoly G = 0 := by
  obtain ⟨⟨d, hd⟩, hu⟩ := Fintype.card_eq_one_iff.mp h
  apply flowPoly_eq_zero_of_lonely G d
  intro h' hh'
  exact congrArg Subtype.val ((hu ⟨h', hh'.trans hd⟩).trans (hu ⟨d, hd⟩).symm)

theorem card_delete (f : E) : Fintype.card {x // x ≠ f} + 1 = Fintype.card E := by
  have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨f⟩
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

theorem degree_deleteEdge_le (G : LoopMultigraph V E) (f : E) (w : V) :
    (deleteEdge G f).degree w ≤ G.degree w := by
  have := degree_deleteEdge G f w; omega

theorem degree_deleteEdge_of_ne (G : LoopMultigraph V E) (e : E) {w : V} (h0 : G.endAt e 0 ≠ w)
    (h1 : G.endAt e 1 ≠ w) : (deleteEdge G e).degree w = G.degree w := by
  have := degree_deleteEdge G e w
  rw [endCount_eq_zero G h0 h1] at this
  omega

theorem one_le_degree (G : LoopMultigraph V E) (z : HalfEdge E) : 1 ≤ G.degree (G.vertex z) := by
  have := card_le_degree G (G.vertex z) {z} (by simp)
  simpa using this

theorem nTwo_eq_zero (G : LoopMultigraph V E) (h : ∀ w, G.degree w ≠ 2) : nTwo G = 0 := by
  unfold nTwo
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun w _ ↦ h w

theorem nTwo_single {E' : Type*} [Fintype E'] [DecidableEq E'] (G : LoopMultigraph V E)
    (G' : LoopMultigraph V E') (a : V) (h : ∀ w, w ≠ a → G'.degree w = G.degree w) :
    nTwo G' + (if G.degree a = 2 then 1 else 0) = nTwo G + (if G'.degree a = 2 then 1 else 0) := by
  have := nTwo_add_of_agree G G' {a} (fun w hw ↦ h w (by simpa using hw))
  rwa [Finset.card_filter, Finset.card_filter, Finset.sum_singleton, Finset.sum_singleton] at this

theorem nTwo_pair {E' : Type*} [Fintype E'] [DecidableEq E'] (G : LoopMultigraph V E)
    (G' : LoopMultigraph V E') {a b : V} (hab : a ≠ b)
    (h : ∀ w, w ≠ a → w ≠ b → G'.degree w = G.degree w) :
    nTwo G' + ((if G.degree a = 2 then 1 else 0) + (if G.degree b = 2 then 1 else 0)) =
      nTwo G + ((if G'.degree a = 2 then 1 else 0) + (if G'.degree b = 2 then 1 else 0)) := by
  have := nTwo_add_of_agree G G' {a, b} (fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact h w hw.1 hw.2)
  rwa [Finset.card_filter, Finset.card_filter, Finset.sum_pair hab, Finset.sum_pair hab] at this

theorem nTwo_deleteEdge_three (G : LoopMultigraph V E) (e : E) (he : G.endAt e 0 ≠ G.endAt e 1)
    (h0 : G.degree (G.endAt e 0) = 3) (h1 : G.degree (G.endAt e 1) = 3) :
    nTwo (deleteEdge G e) = nTwo G + 2 := by
  have k0 := degree_deleteEdge G e (G.endAt e 0)
  have k1 := degree_deleteEdge G e (G.endAt e 1)
  rw [endCount_of_ne G he 0] at k0
  rw [endCount_of_ne G he 1] at k1
  have := nTwo_pair G (deleteEdge G e) he
    (fun w hw0 hw1 ↦ degree_deleteEdge_of_ne G e (Ne.symm hw0) (Ne.symm hw1))
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)] at this
  omega

end Defs

variable (V) in
/-- The outer induction hypothesis: the golden identity for every planar graph on `V` of maximum
degree at most three with fewer than `n` edges. -/
def GoldBelow (t : ℝ) (n : ℕ) : Prop :=
  ∀ {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E) (ρ : RotationSystem G),
    Fintype.card E < n → (∀ v, G.degree v ≤ 3) → IsPlanarMap ρ.rot (endFlip E) → Gold t G

section Cases

variable {E : Type uE} [Fintype E] [DecidableEq E]

/-! ### Loops -/

theorem gold_loop_case {t : ℝ} (ht : t ^ 2 = t + 1) {G : LoopMultigraph V E}
    {ρ : RotationSystem G} (IH : GoldBelow.{uV, uE} V t (Fintype.card E)) (hdeg : ∀ v, G.degree v ≤ 3)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (f : E) (hf : G.endAt f 0 = G.endAt f 1) :
    Gold t G := by
  have hdel := degree_deleteEdge G f (G.endAt f 0)
  rw [endCount_loop G hf] at hdel
  have hcard := card_delete f
  have h3 := hdeg (G.endAt f 0)
  rcases (by omega : G.degree (G.endAt f 0) = 2 ∨ G.degree (G.endAt f 0) = 3) with h2 | h3
  · have hn := nTwo_single G (deleteEdge G f) (G.endAt f 0) (fun w hw ↦
      degree_deleteEdge_of_ne G f (Ne.symm hw) (hf ▸ Ne.symm hw))
    rw [ite_eq_left h2, ite_eq_right (by omega)] at hn
    have hlt : Fintype.card {x // x ≠ f} < Fintype.card E := by omega
    have hG' := IH (deleteEdge G f) (deleteRot ρ f) hlt
      (fun v ↦ (degree_deleteEdge_le G f v).trans (hdeg v)) (isPlanarMap_deleteRot hρ f)
    unfold Gold at hG' ⊢
    rw [flowPoly_loop G f hf, evR_mul, evR_mul, evR_X_sub_one, evR_X_sub_one,
      show Fintype.card E - nTwo G = Fintype.card {x // x ≠ f} - nTwo (deleteEdge G f) by omega]
    exact alg_loop t _ _ _ ht hG'
  · apply gold_of_flowPoly_eq_zero
    rw [flowPoly_loop G f hf, flowPoly_eq_zero_of_degree_one _ (G.endAt f 0) (by omega), mul_zero]

/-! ### A vertex of degree two -/

theorem gold_two_case {t : ℝ} {G : LoopMultigraph V E} {ρ : RotationSystem G}
    (IH : GoldBelow.{uV, uE} V t (Fintype.card E)) (hdeg : ∀ v, G.degree v ≤ 3)
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (h1 : ∀ w, G.degree w ≠ 1)
    (hl : ∀ f, G.endAt f 0 ≠ G.endAt f 1) (w : V) (hw : G.degree w = 2) : Gold t G := by
  obtain ⟨⟨z, hz⟩⟩ : Nonempty (G.halfEdgesAt w) :=
    Fintype.card_pos_iff.mp (by unfold LoopMultigraph.degree at hw; omega)
  subst hz
  have hf := hl z.1
  have hz2 : G.degree (G.endAt z.1 0) = 2 ∨ G.degree (G.endAt z.1 1) = 2 := by
    rcases z with ⟨e, i⟩
    fin_cases i
    · exact Or.inl hw
    · exact Or.inr hw
  have ha1 := one_le_degree G (z.1, 0)
  have hb1 := one_le_degree G (z.1, 1)
  have ha3 := hdeg (G.endAt z.1 0)
  have hb3 := hdeg (G.endAt z.1 1)
  have ha' := h1 (G.endAt z.1 0)
  have hb' := h1 (G.endAt z.1 1)
  change 1 ≤ G.degree (G.endAt z.1 0) at ha1
  change 1 ≤ G.degree (G.endAt z.1 1) at hb1
  have hdel : flowPoly (deleteEdge G z.1) = 0 := by
    apply flowPoly_eq_zero_of_degree_one _ (G.vertex z)
    have := degree_deleteEdge G z.1 (G.vertex z)
    have hc : endCount G z.1 (G.vertex z) = 1 := endCount_of_ne G hf z.2
    rw [hc] at this
    omega
  have hta := degree_contractEdge_tail G z.1 hf
  have hhe := degree_contractEdge_head G z.1 hf
  have hagree : ∀ y, y ≠ G.endAt z.1 0 → y ≠ G.endAt z.1 1 →
      (contractEdge G z.1).degree y = G.degree y :=
    fun y hy0 hy1 ↦ degree_contractEdge_of_ne G z.1 hy0 hy1
  have hn := nTwo_pair G (contractEdge G z.1) hf hagree
  have hn' : nTwo (contractEdge G z.1) + 1 = nTwo G := by
    split_ifs at hn <;> omega
  have hcard := card_delete z.1
  have hsub : ∀ v, (contractEdge G z.1).degree v ≤ 3 := by
    intro v
    by_cases hv0 : v = G.endAt z.1 0
    · rw [hv0, hta]; omega
    by_cases hv1 : v = G.endAt z.1 1
    · rw [hv1]; omega
    rw [hagree v hv0 hv1]; exact hdeg v
  have hlt : Fintype.card {x // x ≠ z.1} < Fintype.card E := by omega
  have hG' := IH (contractEdge G z.1) (contractRot ρ z.1 hf) hlt hsub
    (isPlanarMap_contractRot hρ z.1 hf)
  unfold Gold at hG' ⊢
  rw [flowPoly_delete_contract G z.1 hf, hdel, sub_zero,
    show Fintype.card E - nTwo G = Fintype.card {x // x ≠ z.1} - nTwo (contractEdge G z.1) by
      omega]
  exact hG'

/-! ### Digons -/

/-- Contracting `f` of a digon `f, g` and deleting `g`, or deleting `f` and contracting `g`,
give the same graph up to relabelling. -/
theorem flowPoly_digon_relabel (G : LoopMultigraph V E) (f g : E) (hgf : g ≠ f)
    (hor : (G.endAt g 0 = G.endAt f 0 ∧ G.endAt g 1 = G.endAt f 1) ∨
      (G.endAt g 0 = G.endAt f 1 ∧ G.endAt g 1 = G.endAt f 0)) :
    flowPoly (deleteEdge (contractEdge G f) ⟨g, hgf⟩) =
      flowPoly (contractEdge (deleteEdge G f) ⟨g, hgf⟩) := by
  rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact flowPoly_eq_of_relabel (Relabel.ofEdgeEquiv (Equiv.refl _) fun y i ↦ by
      change contractVertex (deleteEdge G f) ⟨g, hgf⟩ (G.endAt y.1.1 i) =
        contractVertex G f (G.endAt y.1.1 i)
      unfold contractVertex
      change (if G.endAt y.1.1 i = G.endAt g 0 then G.endAt g 1 else _) = _
      rw [h0, h1])
  · exact flowPoly_eq_of_relabel
      { edge := Equiv.refl _
        vert := Equiv.swap (G.endAt f 0) (G.endAt f 1)
        flip := fun _ ↦ false
        endAt_edge := fun y i ↦ by
          simp only [Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]
          change contractVertex (deleteEdge G f) ⟨g, hgf⟩ (G.endAt y.1.1 i) =
            Equiv.swap (G.endAt f 0) (G.endAt f 1) (contractVertex G f (G.endAt y.1.1 i))
          unfold contractVertex
          change (if G.endAt y.1.1 i = G.endAt g 0 then G.endAt g 1 else _) = _
          rw [h0, h1]
          generalize G.endAt y.1.1 i = c
          by_cases hca : c = G.endAt f 0
          · subst hca; simp
          by_cases hcb : c = G.endAt f 1
          · subst hcb; simp
          rw [ite_eq_right hcb, ite_eq_right hca, Equiv.swap_apply_of_ne_of_ne hca hcb]
        inj := fun _ _ _ _ h ↦ (Equiv.swap _ _).injective h }

theorem flowPoly_digon (G : LoopMultigraph V E) (f g : E) (hgf : g ≠ f)
    (hf : G.endAt f 0 ≠ G.endAt f 1)
    (hor : (G.endAt g 0 = G.endAt f 0 ∧ G.endAt g 1 = G.endAt f 1) ∨
      (G.endAt g 0 = G.endAt f 1 ∧ G.endAt g 1 = G.endAt f 0))
    (h3 : G.degree (G.endAt f 0) = 3) :
    flowPoly G = (X - 2) * flowPoly (deleteEdge (contractEdge G f) ⟨g, hgf⟩) := by
  have hloop : (contractEdge G f).endAt ⟨g, hgf⟩ 0 = (contractEdge G f).endAt ⟨g, hgf⟩ 1 := by
    change contractVertex G f (G.endAt g 0) = contractVertex G f (G.endAt g 1)
    unfold contractVertex
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> simp [Ne.symm hf]
  have hg : (deleteEdge G f).endAt ⟨g, hgf⟩ 0 ≠ (deleteEdge G f).endAt ⟨g, hgf⟩ 1 := by
    change G.endAt g 0 ≠ G.endAt g 1
    rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    · exact hf
    · exact Ne.symm hf
  have hz : flowPoly (deleteEdge (deleteEdge G f) ⟨g, hgf⟩) = 0 := by
    apply flowPoly_eq_zero_of_degree_one _ (G.endAt f 0)
    have e1 := degree_deleteEdge G f (G.endAt f 0)
    rw [endCount_of_ne G hf 0] at e1
    have e2 := degree_deleteEdge (deleteEdge G f) ⟨g, hgf⟩ (G.endAt f 0)
    have : endCount (deleteEdge G f) ⟨g, hgf⟩ (G.endAt f 0) = 1 := by
      rcases hor with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have := endCount_of_ne (deleteEdge G f) hg 0
        rwa [show (deleteEdge G f).endAt ⟨g, hgf⟩ 0 = G.endAt f 0 from h0] at this
      · have := endCount_of_ne (deleteEdge G f) hg 1
        rwa [show (deleteEdge G f).endAt ⟨g, hgf⟩ 1 = G.endAt f 0 from h1] at this
    omega
  rw [flowPoly_delete_contract G f hf, flowPoly_loop _ _ hloop, flowPoly_delete_contract _ _ hg,
    hz, ← flowPoly_digon_relabel G f g hgf hor]
  ring

theorem digon_orient {G : LoopMultigraph V E} {z z' : HalfEdge E}
    (hv : G.vertex z = G.vertex z') (hfv : G.vertex (endFlip E z) = G.vertex (endFlip E z')) :
    (G.endAt z'.1 0 = G.endAt z.1 0 ∧ G.endAt z'.1 1 = G.endAt z.1 1) ∨
      (G.endAt z'.1 0 = G.endAt z.1 1 ∧ G.endAt z'.1 1 = G.endAt z.1 0) := by
  rcases z with ⟨f, i⟩
  rcases z' with ⟨g, j⟩
  simp only [LoopMultigraph.vertex, endFlip_apply] at hv hfv ⊢
  fin_cases i <;> fin_cases j <;> simp at hv hfv ⊢
  · exact Or.inl ⟨hv.symm, hfv.symm⟩
  · exact Or.inr ⟨hfv.symm, hv.symm⟩
  · exact Or.inr ⟨hv.symm, hfv.symm⟩
  · exact Or.inl ⟨hfv.symm, hv.symm⟩

/-- Degrees after contracting `f` of a digon `f, g` and deleting `g`. -/
theorem digon_degrees (G : LoopMultigraph V E) (f g : E) (hgf : g ≠ f)
    (hf : G.endAt f 0 ≠ G.endAt f 1)
    (hor : (G.endAt g 0 = G.endAt f 0 ∧ G.endAt g 1 = G.endAt f 1) ∨
      (G.endAt g 0 = G.endAt f 1 ∧ G.endAt g 1 = G.endAt f 0))
    (ha : G.degree (G.endAt f 0) = 3) (hb : G.degree (G.endAt f 1) = 3) :
    (deleteEdge (contractEdge G f) ⟨g, hgf⟩).degree (G.endAt f 0) = 0 ∧
      (deleteEdge (contractEdge G f) ⟨g, hgf⟩).degree (G.endAt f 1) = 2 ∧
      ∀ y, y ≠ G.endAt f 0 → y ≠ G.endAt f 1 →
        (deleteEdge (contractEdge G f) ⟨g, hgf⟩).degree y = G.degree y := by
  have hb0 : (contractEdge G f).endAt ⟨g, hgf⟩ 0 = G.endAt f 1 := by
    change contractVertex G f (G.endAt g 0) = _
    unfold contractVertex
    rcases hor with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] <;> simp [Ne.symm hf]
  have hb1 : (contractEdge G f).endAt ⟨g, hgf⟩ 1 = G.endAt f 1 := by
    change contractVertex G f (G.endAt g 1) = _
    unfold contractVertex
    rcases hor with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;> simp [Ne.symm hf]
  have hta := degree_contractEdge_tail G f hf
  have hhe := degree_contractEdge_head G f hf
  have hcnt := endCount_loop (contractEdge G f) (hb0.trans hb1.symm)
  rw [hb0] at hcnt
  have hdb := degree_deleteEdge (contractEdge G f) ⟨g, hgf⟩ (G.endAt f 1)
  rw [hcnt] at hdb
  have hda := degree_deleteEdge_of_ne (contractEdge G f) ⟨g, hgf⟩ (w := G.endAt f 0)
    (by rw [hb0]; exact Ne.symm hf) (by rw [hb1]; exact Ne.symm hf)
  refine ⟨by omega, by omega, fun y hy0 hy1 ↦ ?_⟩
  rw [degree_deleteEdge_of_ne _ _ (by rw [hb0]; exact Ne.symm hy1)
    (by rw [hb1]; exact Ne.symm hy1), degree_contractEdge_of_ne G f hy0 hy1]

theorem gold_digon_case {t : ℝ} (ht : t ^ 2 = t + 1) {G : LoopMultigraph V E}
    {ρ : RotationSystem G} (IH : GoldBelow.{uV, uE} V t (Fintype.card E))
    (h03 : ∀ w, G.degree w = 0 ∨ G.degree w = 3) (hρ : IsPlanarMap ρ.rot (endFlip E))
    (hl : ∀ f, G.endAt f 0 ≠ G.endAt f 1) (z z' : HalfEdge E) (hzz : z.1 ≠ z'.1)
    (hv : G.vertex z = G.vertex z') (hfv : G.vertex (endFlip E z) = G.vertex (endFlip E z')) :
    Gold t G := by
  have hor := digon_orient hv hfv
  obtain ⟨f, i⟩ := z
  obtain ⟨g, j⟩ := z'
  change f ≠ g at hzz
  change (G.endAt g 0 = G.endAt f 0 ∧ G.endAt g 1 = G.endAt f 1) ∨
    (G.endAt g 0 = G.endAt f 1 ∧ G.endAt g 1 = G.endAt f 0) at hor
  have hf := hl f
  have hgf : g ≠ f := Ne.symm hzz
  have ha3 : G.degree (G.endAt f 0) = 3 := by
    have := one_le_degree G (f, 0); have := h03 (G.endAt f 0)
    change 1 ≤ G.degree (G.endAt f 0) at *; omega
  have hb3 : G.degree (G.endAt f 1) = 3 := by
    have := one_le_degree G (f, 1); have := h03 (G.endAt f 1)
    change 1 ≤ G.degree (G.endAt f 1) at *; omega
  have hFG := flowPoly_digon G f g hgf hf hor ha3
  obtain ⟨hHa, hHb, hHo⟩ := digon_degrees G f g hgf hf hor ha3 hb3
  have hn := nTwo_pair G (deleteEdge (contractEdge G f) ⟨g, hgf⟩) hf hHo
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hHb] at hn
  have hn0 : nTwo G = 0 := nTwo_eq_zero G fun w ↦ by rcases h03 w with h | h <;> omega
  have hc1 := card_delete f
  have hc2 := card_delete (⟨g, hgf⟩ : {x // x ≠ f})
  have hpos : 0 < Fintype.card {y // y ≠ (⟨g, hgf⟩ : {x // x ≠ f})} := by
    have : 0 < (deleteEdge (contractEdge G f) ⟨g, hgf⟩).degree (G.endAt f 1) := by omega
    obtain ⟨⟨h, _⟩⟩ := Fintype.card_pos_iff.mp this
    exact Fintype.card_pos_iff.mpr ⟨h.1⟩
  have hsub : ∀ v, (deleteEdge (contractEdge G f) ⟨g, hgf⟩).degree v ≤ 3 := by
    intro v
    by_cases hv0 : v = G.endAt f 0
    · rw [hv0]; omega
    by_cases hv1 : v = G.endAt f 1
    · rw [hv1]; omega
    rw [hHo v hv0 hv1]; rcases h03 v with h | h <;> omega
  have hlt : Fintype.card {y // y ≠ (⟨g, hgf⟩ : {x // x ≠ f})} < Fintype.card E := by omega
  have hH := IH (deleteEdge (contractEdge G f) ⟨g, hgf⟩) (deleteRot (contractRot ρ f hf) _)
    hlt hsub (isPlanarMap_deleteRot (isPlanarMap_contractRot hρ f hf) _)
  unfold Gold at hH ⊢
  rw [hFG, evR_mul, evR_mul, evR_X_sub_two, evR_X_sub_two,
    show Fintype.card E - nTwo G =
      Fintype.card {y // y ≠ (⟨g, hgf⟩ : {x // x ≠ f})} -
        nTwo (deleteEdge (contractEdge G f) ⟨g, hgf⟩) + 3 by omega]
  exact alg_digon t _ _ _ ht hH

/-! ### The flip -/

/-- No two distinct edges have the same ends (darts at the same vertex on different edges end at
different vertices). -/
def NoDigon (G : LoopMultigraph V E) : Prop :=
  ∀ z z' : HalfEdge E, z.1 ≠ z'.1 → G.vertex z = G.vertex z' →
    G.vertex (endFlip E z) ≠ G.vertex (endFlip E z')

theorem vflip_ne {G : LoopMultigraph V E} (hl : ∀ f, G.endAt f 0 ≠ G.endAt f 1)
    (z : HalfEdge E) : G.vertex (endFlip E z) ≠ G.vertex z := by
  rcases z with ⟨e, i⟩
  simp only [LoopMultigraph.vertex, endFlip_apply]
  fin_cases i
  · exact Ne.symm (hl e)
  · exact hl e

theorem edge_ne_of {G : LoopMultigraph V E} (hl : ∀ f, G.endAt f 0 ≠ G.endAt f 1)
    {z z' : HalfEdge E} (hne : z ≠ z') (hv : G.vertex z = G.vertex z') : z.1 ≠ z'.1 := by
  intro he
  rcases halfEdge_eq_or_eq_flip he with h | h
  · exact hne h
  · rw [h] at hv; exact vflip_ne hl z' hv

/-- The ten darts around an edge of a simple graph are distinct, once the vertices of the near
darts and of their far ends are known. -/
theorem ten_sig_inj {W : Type*} (u v p1 p2 p3 p4 : W) (huv : u ≠ v) (h1u : p1 ≠ u)
    (h1v : p1 ≠ v) (h2u : p2 ≠ u) (h2v : p2 ≠ v) (h3u : p3 ≠ u) (h3v : p3 ≠ v) (h4u : p4 ≠ u)
    (h4v : p4 ≠ v) (h12 : p1 ≠ p2) (h34 : p3 ≠ p4) (i j : Fin 10)
    (hα : ![u, u, u, v, v, v, p1, p2, p3, p4] i = ![u, u, u, v, v, v, p1, p2, p3, p4] j)
    (hβ : ![v, p1, p2, u, p3, p4, u, u, v, v] i = ![v, p1, p2, u, p3, p4, u, u, v, v] j) :
    i = j := by
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso
       simp [huv, huv.symm, h1u, h1u.symm, h1v, h1v.symm, h2u, h2u.symm, h2v, h2v.symm,
        h3u, h3u.symm, h3v, h3v.symm, h4u, h4u.symm, h4v, h4v.symm, h12, h12.symm, h34,
        h34.symm] at hα hβ)

section FlipHyp

variable {G : LoopMultigraph V E} {ρ : RotationSystem G} {x : HalfEdge E}

set_option hygiene false in
local notation "D" => tenDarts ρ x

theorem flipHyp_of (h3 : ∀ z : HalfEdge E, G.degree (G.vertex z) = 3)
    (hl : ∀ f, G.endAt f 0 ≠ G.endAt f 1) (hnd : NoDigon G) : FlipHyp ρ x := by
  obtain ⟨-, hu1, hu2, hu12, -⟩ := rot_three ρ x (h3 x)
  obtain ⟨-, hv1, hv2, hv12, -⟩ := rot_three ρ (endFlip E x) (h3 _)
  have huv : G.vertex x ≠ G.vertex (endFlip E x) := Ne.symm (vflip_ne hl x)
  have hα : ∀ i, G.vertex (D i) = ![G.vertex x, G.vertex x, G.vertex x, G.vertex (endFlip E x),
      G.vertex (endFlip E x), G.vertex (endFlip E x), G.vertex (D 6), G.vertex (D 7),
      G.vertex (D 8), G.vertex (D 9)] i := by
    intro i
    fin_cases i
    · rfl
    · exact vertex_td1 ρ x
    · exact vertex_td2 ρ x
    · rfl
    · exact vertex_td4 ρ x
    · exact vertex_td5 ρ x
    all_goals rfl
  have hβ : ∀ i, G.vertex (endFlip E (D i)) = ![G.vertex (endFlip E x), G.vertex (D 6),
      G.vertex (D 7), G.vertex x, G.vertex (D 8), G.vertex (D 9), G.vertex x, G.vertex x,
      G.vertex (endFlip E x), G.vertex (endFlip E x)] i := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact congrArg G.vertex (flip_td3 ρ x)
    · rfl
    · rfl
    · exact (congrArg G.vertex (flip_td6 ρ x)).trans (vertex_td1 ρ x)
    · exact (congrArg G.vertex (flip_td7 ρ x)).trans (vertex_td2 ρ x)
    · exact (congrArg G.vertex (flip_td8 ρ x)).trans (vertex_td4 ρ x)
    · exact (congrArg G.vertex (flip_td9 ρ x)).trans (vertex_td5 ρ x)
  -- far ends
  have e10 : (D 1).1 ≠ (D 0).1 := edge_ne_of hl hu1 (vertex_td1 ρ x)
  have e20 : (D 2).1 ≠ (D 0).1 := edge_ne_of hl hu2 (vertex_td2 ρ x)
  have e12 : (D 1).1 ≠ (D 2).1 :=
    edge_ne_of hl (Ne.symm hu12) ((vertex_td1 ρ x).trans (vertex_td2 ρ x).symm)
  have e43 : (D 4).1 ≠ (D 3).1 := edge_ne_of hl hv1 (vertex_td4 ρ x)
  have e53 : (D 5).1 ≠ (D 3).1 := edge_ne_of hl hv2 (vertex_td5 ρ x)
  have e45 : (D 4).1 ≠ (D 5).1 :=
    edge_ne_of hl (Ne.symm hv12) ((vertex_td4 ρ x).trans (vertex_td5 ρ x).symm)
  have p1u : G.vertex (D 6) ≠ G.vertex x := by
    have := vflip_ne hl (D 1); rwa [vertex_td1] at this
  have p1v : G.vertex (D 6) ≠ G.vertex (endFlip E x) := hnd (D 1) (D 0) e10 (vertex_td1 ρ x)
  have p2u : G.vertex (D 7) ≠ G.vertex x := by
    have := vflip_ne hl (D 2); rwa [vertex_td2] at this
  have p2v : G.vertex (D 7) ≠ G.vertex (endFlip E x) := hnd (D 2) (D 0) e20 (vertex_td2 ρ x)
  have p12 : G.vertex (D 6) ≠ G.vertex (D 7) :=
    hnd (D 1) (D 2) e12 ((vertex_td1 ρ x).trans (vertex_td2 ρ x).symm)
  have p3v : G.vertex (D 8) ≠ G.vertex (endFlip E x) := by
    have := vflip_ne hl (D 4); rwa [vertex_td4] at this
  have p3u : G.vertex (D 8) ≠ G.vertex x := by
    have := hnd (D 4) (D 3) e43 (vertex_td4 ρ x)
    rwa [flip_td3] at this
  have p4v : G.vertex (D 9) ≠ G.vertex (endFlip E x) := by
    have := vflip_ne hl (D 5); rwa [vertex_td5] at this
  have p4u : G.vertex (D 9) ≠ G.vertex x := by
    have := hnd (D 5) (D 3) e53 (vertex_td5 ρ x)
    rwa [flip_td3] at this
  have p34 : G.vertex (D 8) ≠ G.vertex (D 9) :=
    hnd (D 4) (D 5) e45 ((vertex_td4 ρ x).trans (vertex_td5 ρ x).symm)
  refine ⟨fun i j h ↦ ?_, h3 x, h3 _⟩
  refine ten_sig_inj _ _ _ _ _ _ huv p1u p1v p2u p2v p3u p3v p4u p4v p12 p34 i j ?_ ?_
  · rw [← hα i, ← hα j, h]
  · rw [← hβ i, ← hβ j, h]

end FlipHyp

theorem eval_tutte {P : ℤ[X]} (h : (X ^ 2 - 3 * X + 1 : ℤ[X]) ∣ P) (s : ℝ)
    (hs : s ^ 2 - 3 * s + 1 = 0) : evR P s = 0 := by
  obtain ⟨Q, hQ⟩ := h
  rw [hQ]
  simp only [evR, map_mul, map_add, map_sub, aeval_X, map_one, map_pow, map_ofNat]
  rw [hs, zero_mul]

theorem gold_flip_case {t : ℝ} (ht : t ^ 2 = t + 1) {G : LoopMultigraph V E}
    {ρ : RotationSystem G} (d : HalfEdge E) (IH : GoldBelow.{uV, uE} V t (Fintype.card E))
    (IHk : ∀ (G' : LoopMultigraph V E) (ρ' : RotationSystem G'),
      minimalPeriod (ρ'.rot * endFlip E) d < minimalPeriod (ρ.rot * endFlip E) d →
      (∀ v, G'.degree v ≤ 3) → IsPlanarMap ρ'.rot (endFlip E) → Gold t G')
    (hρ : IsPlanarMap ρ.rot (endFlip E)) (hb : G.IsBridgeless)
    (h03 : ∀ w, G.degree w = 0 ∨ G.degree w = 3) (hl : ∀ f, G.endAt f 0 ≠ G.endAt f 1)
    (hnd : NoDigon G) : Gold t G := by
  have h3 : ∀ z : HalfEdge E, G.degree (G.vertex z) = 3 := fun z ↦ by
    have := one_le_degree G z; rcases h03 (G.vertex z) with h | h <;> omega
  have hdeg : ∀ v, G.degree v ≤ 3 := fun v ↦ by rcases h03 v with h | h <;> omega
  obtain ⟨x, hx⟩ : ∃ x, x = ρ.rot (endFlip E d) := ⟨_, rfl⟩
  have hF : FlipHyp ρ x := flipHyp_of h3 hl hnd
  have h7 : tenDarts ρ x 7 = d := by
    change endFlip E (ρ.rot (ρ.rot x)) = d
    rw [hx, (rot_three ρ (endFlip E d) (h3 _)).1, endFlip_endFlip]
  have nb : ∀ e, NotBridge G e := (isBridgeless_iff_notBridge G).mp hb
  have hlt := minimalPeriod_flip_lt hF hρ (nb _) (nb _) (nb _)
  rw [h7] at hlt
  have hG' := IHk (flipGraph ρ x) (flipRot hF) hlt
    (fun w ↦ by rw [degree_flipGraph hF w]; exact hdeg w) (isPlanarMap_flipRot hF hρ)
  -- the two deletions
  have hcard := card_delete x.1
  have h10 := Fintype.card_le_of_injective _ hF.inj
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at h10
  have hn0 : nTwo G = 0 := nTwo_eq_zero G fun w ↦ by rcases h03 w with h | h <;> omega
  have hnf : nTwo (flipGraph ρ x) = 0 := by rw [nTwo_flipGraph hF, hn0]
  have hx3 : ∀ j, G.degree (G.endAt x.1 j) = 3 := fun j ↦ h3 (x.1, j)
  have hn1 : nTwo (deleteEdge G x.1) = 2 := by
    rw [nTwo_deleteEdge_three G x.1 (hl _) (hx3 0) (hx3 1), hn0]
  have hn2 : nTwo (deleteEdge (flipGraph ρ x) x.1) = 2 := by
    rw [nTwo_deleteEdge_three (flipGraph ρ x) x.1
      (by rw [flipGraph_endAt_edge hF, flipGraph_endAt_edge hF]; exact hl _)
      (by rw [flipGraph_endAt_edge hF, degree_flipGraph hF]; exact hx3 0)
      (by rw [flipGraph_endAt_edge hF, degree_flipGraph hF]; exact hx3 1), hnf]
  have hlt' : Fintype.card {y // y ≠ x.1} < Fintype.card E := by omega
  have hGe := IH (deleteEdge G x.1) (deleteRot ρ x.1) hlt'
    (fun v ↦ (degree_deleteEdge_le G x.1 v).trans (hdeg v)) (isPlanarMap_deleteRot hρ x.1)
  have hG'e := IH (deleteEdge (flipGraph ρ x) x.1) (deleteRot (flipRot hF) x.1) hlt'
    (fun v ↦ (degree_deleteEdge_le _ x.1 v).trans (by rw [degree_flipGraph hF]; exact hdeg v))
    (isPlanarMap_deleteRot (isPlanarMap_flipRot hF hρ) x.1)
  have hDC := flowPoly_sub_flip hF
  have hA := congrArg (fun P ↦ evR P (3 - t)) hDC
  have hB := congrArg (fun P ↦ evR P (2 - t)) hDC
  simp only [evR_sub] at hA hB
  have hT := eval_tutte (tutte_flip hF hρ) (2 - t) (by linear_combination ht)
  simp only [evR, map_add, map_sub, map_mul, aeval_X, map_one] at hT
  unfold Gold at hGe hG'e hG' ⊢
  rw [hn1, show Fintype.card {y // y ≠ x.1} - 2 = Fintype.card E - 3 by omega] at hGe
  rw [hn2, show Fintype.card {y // y ≠ x.1} - 2 = Fintype.card E - 3 by omega] at hG'e
  rw [hnf, show Fintype.card E - 0 = Fintype.card E - 3 + 3 by omega] at hG'
  rw [hn0, show Fintype.card E - 0 = Fintype.card E - 3 + 3 by omega]
  exact alg_flip t _ _ _ _ _ _ _ _ _ ht hG'e hGe hG' hA hB hT

end Cases

/-! ### The induction -/

theorem gold_step {t : ℝ} (ht : t ^ 2 = t + 1) {E : Type uE} [Fintype E] [DecidableEq E]
    (IH : GoldBelow.{uV, uE} V t (Fintype.card E)) :
    ∀ (k : ℕ) (G : LoopMultigraph V E) (ρ : RotationSystem G) (d : HalfEdge E),
      minimalPeriod (ρ.rot * endFlip E) d ≤ k → (∀ v, G.degree v ≤ 3) →
      IsPlanarMap ρ.rot (endFlip E) → Gold t G := by
  intro k
  induction k with
  | zero =>
    intro G ρ d hk
    have := perm_minimalPeriod_pos (ρ.rot * endFlip E) d
    omega
  | succ k IHk =>
    intro G ρ d hk hdeg hρ
    by_cases hb : G.IsBridgeless
    swap
    · exact gold_of_flowPoly_eq_zero (flowPoly_eq_zero_of_not_bridgeless hb)
    by_cases h1 : ∃ w, G.degree w = 1
    · obtain ⟨w, hw⟩ := h1
      exact gold_of_flowPoly_eq_zero (flowPoly_eq_zero_of_degree_one G w hw)
    replace h1 : ∀ w, G.degree w ≠ 1 := fun w hw ↦ h1 ⟨w, hw⟩
    by_cases hl : ∃ f, G.endAt f 0 = G.endAt f 1
    · obtain ⟨f, hf⟩ := hl
      exact gold_loop_case ht IH hdeg hρ f hf
    replace hl : ∀ f, G.endAt f 0 ≠ G.endAt f 1 := fun f hf ↦ hl ⟨f, hf⟩
    by_cases h2 : ∃ w, G.degree w = 2
    · obtain ⟨w, hw⟩ := h2
      exact gold_two_case IH hdeg hρ h1 hl w hw
    replace h2 : ∀ w, G.degree w ≠ 2 := fun w hw ↦ h2 ⟨w, hw⟩
    have h03 : ∀ w, G.degree w = 0 ∨ G.degree w = 3 := fun w ↦ by
      have := hdeg w; have := h1 w; have := h2 w; omega
    by_cases hnd : NoDigon G
    · exact gold_flip_case ht d IH (fun G' ρ' hlt hdeg' hρ' ↦ IHk G' ρ' d (by omega) hdeg' hρ')
        hρ hb h03 hl hnd
    · simp only [NoDigon, not_forall, not_not, exists_prop] at hnd
      obtain ⟨z, z', hzz, hv, hfv⟩ := hnd
      exact gold_digon_case ht IH h03 hρ hl z z' hzz hv hfv

theorem gold_below {t : ℝ} (ht : t ^ 2 = t + 1) (n : ℕ) : GoldBelow.{uV, uE} V t n := by
  induction n with
  | zero => intro E _ _ G ρ hn; omega
  | succ n IH =>
    intro E _ _ G ρ hn hdeg hρ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
    · exact IH G ρ hlt hdeg hρ
    · subst heq
      by_cases hE : IsEmpty E
      · unfold Gold
        rw [flowPoly_of_isEmpty, Fintype.card_eq_zero, Nat.zero_sub, pow_zero]
        simp only [evR_one]
        ring
      · rw [not_isEmpty_iff] at hE
        obtain ⟨e⟩ := hE
        exact gold_step ht IH _ G ρ (e, 0) le_rfl hdeg hρ

/-- **The golden identity for planar graphs of maximum degree three.** -/
theorem gold_of_planar {t : ℝ} (ht : t ^ 2 = t + 1) {E : Type uE} [Fintype E] [DecidableEq E]
    (G : LoopMultigraph V E) (hdeg : ∀ v, G.degree v ≤ 3) (hG : IsPlanar G) : Gold t G := by
  obtain ⟨ρ, hρ⟩ := isPlanar_iff_map.mp hG
  exact gold_below ht (Fintype.card E + 1) G ρ (Nat.lt_succ_self _) hdeg hρ

/-! ### Consequences -/

section Consequences

variable {E : Type uE} [Fintype E] [DecidableEq E]

/-- The number of vertices of degree three. -/
def nThree (G : LoopMultigraph V E) : ℕ := (Finset.univ.filter fun w ↦ G.degree w = 3).card

theorem sum_degree (G : LoopMultigraph V E) : ∑ v, G.degree v = 2 * Fintype.card E := by
  have h1 : Fintype.card (HalfEdge E) = Fintype.card E * 2 := by
    simp [HalfEdge, Fintype.card_prod]
  have h2 : Fintype.card (HalfEdge E) = ∑ v, G.degree v := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv G.vertex).symm, Fintype.card_sigma]
    rfl
  omega

/-- Handshake for degrees two and three: `2|E| = 2 n₂ + 3 n₃`. -/
theorem card_edges_two_three (G : LoopMultigraph V E)
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3) :
    2 * Fintype.card E = 2 * nTwo G + 3 * nThree G := by
  rw [← sum_degree G, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun v ↦ G.degree v = 2)]
  have h1 : ∑ v ∈ Finset.univ.filter (fun v ↦ G.degree v = 2), G.degree v =
      ∑ v ∈ Finset.univ.filter (fun v ↦ G.degree v = 2), 2 :=
    Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
  have h2 : Finset.univ.filter (fun v ↦ ¬ G.degree v = 2) =
      Finset.univ.filter (fun v ↦ G.degree v = 3) :=
    Finset.filter_congr fun v _ ↦ by rcases hdeg v with h | h <;> simp [h]
  have h3 : ∑ v ∈ Finset.univ.filter (fun v ↦ G.degree v = 3), G.degree v =
      ∑ v ∈ Finset.univ.filter (fun v ↦ G.degree v = 3), 3 :=
    Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
  rw [h1, h2, h3, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  unfold nTwo nThree
  ring

/-- The conjugate form, from the identity at `t = 1 - φ`. -/
theorem gold_conj {G : LoopMultigraph V E} (h : Gold (1 - phi) G) :
    evR (flowPoly G) (phi + 2) =
      phi ^ (Fintype.card E - nTwo G) * evR (flowPoly G) (phi + 1) ^ 2 := by
  unfold Gold at h
  rw [show -(1 - phi) = phi - 1 by ring, show (3 : ℝ) - (1 - phi) = phi + 2 by ring,
    show (2 : ℝ) - (1 - phi) = phi + 1 by ring] at h
  rw [← h, ← mul_assoc, ← mul_pow, show phi * (phi - 1) = 1 by linear_combination phi_sq,
    one_pow, one_mul]

theorem one_sub_phi_sq : (1 - phi) ^ 2 = (1 - phi) + 1 := by linear_combination phi_sq

/-- Planar graphs of maximum degree three, any root `t` of `t² = t + 1`. -/
theorem gold_subcubic (G : LoopMultigraph V E) (hdeg : ∀ v, G.degree v ≤ 3) (hG : IsPlanar G)
    (t : ℝ) (ht : t ^ 2 = t + 1) :
    (-t) ^ (Fintype.card E - nTwo G) * evR (flowPoly G) (3 - t) =
      evR (flowPoly G) (2 - t) ^ 2 :=
  gold_of_planar ht G hdeg hG

theorem gold_subcubic_conj (G : LoopMultigraph V E) (hdeg : ∀ v, G.degree v ≤ 3)
    (hG : IsPlanar G) :
    evR (flowPoly G) (phi + 2) =
      phi ^ (Fintype.card E - nTwo G) * evR (flowPoly G) (phi + 1) ^ 2 :=
  gold_conj (gold_of_planar one_sub_phi_sq G hdeg hG)

/-- Degrees two and three: the exponent is `3 n₃ / 2`. -/
theorem gold_two_three (G : LoopMultigraph V E) (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hG : IsPlanar G) :
    (-phi) ^ (3 * nThree G / 2) * evR (flowPoly G) (3 - phi) = evR (flowPoly G) (2 - phi) ^ 2 ∧
      evR (flowPoly G) (phi + 2) =
        phi ^ (3 * nThree G / 2) * evR (flowPoly G) (phi + 1) ^ 2 := by
  have hc := card_edges_two_three G hdeg
  have hle : ∀ v, G.degree v ≤ 3 := fun v ↦ by rcases hdeg v with h | h <;> omega
  have he : Fintype.card E - nTwo G = 3 * nThree G / 2 := by omega
  rw [← he]
  exact ⟨gold_subcubic G hle hG phi phi_sq, gold_subcubic_conj G hle hG⟩

theorem nTwo_cubic (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) : nTwo G = 0 :=
  nTwo_eq_zero G fun v ↦ by rw [hcubic v]; omega

/-- **Tutte's golden identity** (AK18 (7.1)): `(-φ)^m F_G(3 - φ) = F_G(2 - φ)²`. -/
theorem gold_cubic (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) (hG : IsPlanar G) :
    (-phi) ^ Fintype.card E * evR (flowPoly G) bG = evR (flowPoly G) aG ^ 2 := by
  have := gold_subcubic G (fun v ↦ (hcubic v).le) hG phi phi_sq
  rwa [nTwo_cubic G hcubic, Nat.sub_zero] at this

/-- The conjugate (AK18 (1.1)): `F_G(φ + 2) = φ^m F_G(φ + 1)²`. -/
theorem gold_cubic_conj (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hG : IsPlanar G) :
    evR (flowPoly G) (phi + 2) = phi ^ Fintype.card E * evR (flowPoly G) (phi + 1) ^ 2 := by
  have := gold_subcubic_conj G (fun v ↦ (hcubic v).le) hG
  rwa [nTwo_cubic G hcubic, Nat.sub_zero] at this

end Consequences

end GraphPuzzles.GoldenIdentity
