module

public import GraphPuzzles.FrankNonStrong.OcAssign

@[expose] public section

/-! # Section 4, the paths of `M_0 ∪ T_0` and the extension of sign functions

* `chord_two`: a component of `M_0 ∪ T_0` contains at most two vertices of `R` that are not anchors;
* `chordMap_inv`: hence `D_0` is an involution on them;
* `exists_extend`: a sign function on `R` that alternates along `D_0` extends to all vertices.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V} {T₀ : Finset E}

theorem mem_chord {e : E} : e ∈ chordSet G w Φ ↔ e ∉ Φ ∧ ¬ AtVertex G e w := by
  simp [chordSet, at_iff]

/-- The edge outside `Φ` at a vertex is in `M_0` unless the vertex is an anchor. -/
theorem star_chord (hG : IsSnark G) (hc : IsCentralPair G w Φ R) {x : V} (hx : x ≠ w) {o a b : E}
    (h : Star G Φ x o a b) : o ∈ chordSet G w Φ ↔ ¬ IsAnchor G w x := by
  rw [mem_chord]
  constructor
  · rintro ⟨-, h1⟩ ⟨e, he⟩
    have heΦ := not_mem_of_at hG.simple hc (joins_at he).1
    rcases h.cases hG (joins_at he).2 with rfl | rfl | rfl
    · exact h1 (joins_at he).1
    · exact heΦ h.a_mem
    · exact heΦ h.b_mem
  · exact fun h1 ↦ ⟨h.o_not, fun h2 ↦ h1 ⟨o, joins_of_at hx.symm h2 h.ato⟩⟩

theorem deg_chord (hG : IsSnark G) (hc : IsCentralPair G w Φ R) {x : V} (hx : x ≠ w)
    (hxa : ¬ IsAnchor G w x) : G.degreeIn (chordSet G w Φ) x = 1 := by
  obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two x hx)
  have h1 : a ∉ chordSet G w Φ := fun h ↦ (mem_chord.1 h).1 hst.a_mem
  have h2 : b ∉ chordSet G w Φ := fun h ↦ (mem_chord.1 h).1 hst.b_mem
  rw [hst.sum_deg hG]
  simp only [(star_chord hG hc hx hst).2 hxa, h1, h2, ↓reduceIte]

omit [DecidableEq E] in
theorem not_anchor (hc : IsCentralPair G w Φ R) {x : V} (hx : x ∉ R) : ¬ IsAnchor G w x :=
  fun ⟨e, he⟩ ↦ hx (hc.anchors e x he)

/-- An end of an edge of `M_0 ∪ T_0` is neither `w` nor an anchor. -/
theorem end_chord (hG : IsSnark G) (hc : IsCentralPair G w Φ R) (h0 : IsEvenMatching G w Φ R T₀)
    {e : E} (he : e ∈ chordSet G w Φ ∪ T₀) {x : V} (hx : AtVertex G e x) :
    x ≠ w ∧ ¬ IsAnchor G w x := by
  have hs := hG.simple
  have hxw : x ≠ w := by
    rintro rfl
    rcases Finset.mem_union.1 he with h | h
    · exact (mem_chord.1 h).2 hx
    · exact not_mem_of_at hs hc hx (h0.sub h)
  refine ⟨hxw, fun ha ↦ ?_⟩
  obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two x hxw)
  rcases Finset.mem_union.1 he with h | h
  · rcases hst.cases hG hx with rfl | rfl | rfl
    · exact (star_chord hG hc hxw hst).1 h ha
    · exact (mem_chord.1 h).1 hst.a_mem
    · exact (mem_chord.1 h).1 hst.b_mem
  · obtain ⟨f, hf⟩ := ha
    have hz := h0.zero x (hc.anchors f x hf)
    rw [degreeIn_eq hs, Finset.card_eq_zero] at hz
    have : e ∈ T₀ ∩ inc G x := Finset.mem_inter.2 ⟨h, mem_inc.2 hx⟩
    rw [hz] at this
    simp at this

omit [DecidableEq V] [DecidableEq E] in
theorem fadj_iff {S : Finset E} {x y : V} : FAdj G S x y ↔ ∃ e ∈ S, G.Joins e x y := Iff.rfl

/-- Anchors are isolated in `M_0 ∪ T_0`. -/
theorem conn_nonanchor (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {x y : V} (h : FConn G (chordSet G w Φ ∪ T₀) x y)
    (hxy : x ≠ y) : ¬ IsAnchor G w x ∧ ¬ IsAnchor G w y := by
  constructor
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨z, ⟨e, he, hz⟩, -⟩
    · exact absurd h hxy
    · exact (end_chord hG hc h0 he (joins_at hz).1).2
  · rcases Relation.ReflTransGen.cases_tail h with h | ⟨z, -, ⟨e, he, hz⟩⟩
    · exact absurd h.symm hxy
    · exact (end_chord hG hc h0 he (joins_at hz).2).2

/-- At a vertex outside `R` the edges of `M_0 ∪ T_0` are two: one of `M_0` and one of `T_0`. -/
theorem star_out (hG : IsSnark G) (hc : IsCentralPair G w Φ R) (h0 : IsEvenMatching G w Φ R T₀)
    {x : V} (hx : x ≠ w) (hxR : x ∉ R) :
    ∃ o a b, Star G Φ x o a b ∧ o ∈ chordSet G w Φ ∧ a ∈ T₀ ∧ b ∉ T₀ := by
  obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two x hx)
  have ho := (star_chord hG hc hx hst).2 (not_anchor hc hxR)
  have h1 := h0.one x hxR hx
  rw [hst.sum_deg hG] at h1
  have ho' : o ∉ T₀ := fun h ↦ hst.o_not (h0.sub h)
  by_cases ha : a ∈ T₀ <;> by_cases hb : b ∈ T₀ <;>
    simp only [ho', ha, hb, ↓reduceIte] at h1 <;> try omega
  · exact ⟨o, a, b, hst, ho, ha, hb⟩
  · exact ⟨o, b, a, hst.symm, ho, hb, ha⟩

theorem not_T0 (hG : IsSnark G) (h0 : IsEvenMatching G w Φ R T₀) {x : V} (hx : x ∈ R) {e : E}
    (he : AtVertex G e x) : e ∉ T₀ := by
  intro hin
  have h := h0.zero x hx
  rw [degreeIn_eq hG.simple, Finset.card_eq_zero] at h
  have : e ∈ T₀ ∩ inc G x := Finset.mem_inter.2 ⟨hin, mem_inc.2 he⟩
  rw [h] at this
  simp at this

/-- The divergence of an assignment that vanishes outside `M_0 ∪ T_0`. -/
theorem div_chord (hG : IsSnark G) (hc : IsCentralPair G w Φ R) (h0 : IsEvenMatching G w Φ R T₀)
    {k : E → ℤ} (hk : ∀ e, e ∉ chordSet G w Φ ∪ T₀ → k e = 0) {x : V} (hx : x ≠ w)
    (hxa : ¬ IsAnchor G w x) :
    ∃ o ∈ chordSet G w Φ, AtVertex G o x ∧ (∀ e ∈ chordSet G w Φ, AtVertex G e x → e = o) ∧
      ((x ∈ R ∧ divergence G k x = valueAt G k o x ∧
        ∀ e ∈ chordSet G w Φ ∪ T₀, AtVertex G e x → e = o) ∨
      (x ∉ R ∧ ∃ t ∈ T₀, AtVertex G t x ∧
        divergence G k x = valueAt G k o x + valueAt G k t x ∧
        ∀ e ∈ chordSet G w Φ ∪ T₀, AtVertex G e x → e = o ∨ e = t)) := by
  have hz : ∀ e, e ∈ Φ → e ∉ T₀ → valueAt G k e x = 0 := fun e he heT ↦ valueAt_zero (hk e (by
    rw [Finset.mem_union, mem_chord]
    tauto))
  have huniq : ∀ {o a b}, Star G Φ x o a b → ∀ e ∈ chordSet G w Φ, AtVertex G e x → e = o := by
    intro o a b hst e he hex
    have := (mem_chord.1 he).1
    rcases hst.cases hG hex with rfl | rfl | rfl
    · rfl
    · exact absurd hst.a_mem this
    · exact absurd hst.b_mem this
  by_cases hxR : x ∈ R
  · obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two x hx)
    refine ⟨o, (star_chord hG hc hx hst).2 hxa, hst.ato, huniq hst, .inl ⟨hxR, ?_, ?_⟩⟩
    · rw [hst.div hG, hz a hst.a_mem (not_T0 hG h0 hxR hst.ata),
        hz b hst.b_mem (not_T0 hG h0 hxR hst.atb)]
      ring
    · intro e he hex
      rcases Finset.mem_union.1 he with h | h
      · exact huniq hst e h hex
      · exact absurd h (not_T0 hG h0 hxR hex)
  · obtain ⟨o, a, b, hst, ho, ha, hb⟩ := star_out hG hc h0 hx hxR
    refine ⟨o, ho, hst.ato, huniq hst, .inr ⟨hxR, a, ha, hst.ata, ?_, ?_⟩⟩
    · rw [hst.div hG, hz b hst.b_mem hb, add_zero]
    · intro e he hex
      rcases Finset.mem_union.1 he with h | h
      · exact .inl (huniq hst e h hex)
      · rcases hst.cases hG hex with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd h hb

/-- A component of `M_0 ∪ T_0` contains at most two vertices of `R`. -/
theorem chord_two (hG : IsSnark G) (hc : IsCentralPair G w Φ R) (h0 : IsEvenMatching G w Φ R T₀)
    {x y z : V} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (hxy : x ≠ y) (h1 : FConn G (chordSet G w Φ ∪ T₀) x y)
    (h2 : FConn G (chordSet G w Φ ∪ T₀) x z) : z = x ∨ z = y := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨ψ, -, hψ0, hψ⟩ := exists_value_flow (G := G) (chordSet G w Φ ∪ T₀) x y 1 (by
    intro Y hx hy
    obtain ⟨a, b, -, ⟨e, he, hj⟩, ha, hb⟩ := exists_step_out (P := fun v ↦ v ∈ Y) h1 hx hy
    refine Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he, ?_⟩⟩
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> unfold Crosses <;> rw [h3, h4]
    · exact .inl ⟨ha, hb⟩
    · exact .inr ⟨hb, ha⟩)
  simp only [← FColour.divergence_eq_div] at hψ
  have hxa := conn_nonanchor hG hc h0 h1 hxy
  -- all edges at the vertices of the component have nonzero value
  have hall : ∀ v, FConn G (chordSet G w Φ ∪ T₀) x v →
      ∀ e ∈ chordSet G w Φ ∪ T₀, AtVertex G e v → ψ e ≠ 0 := by
    have hw : ∀ v, FConn G (chordSet G w Φ ∪ T₀) x v → (∃ e ∈ chordSet G w Φ ∪ T₀,
        AtVertex G e v ∧ ψ e ≠ 0) → ∀ e ∈ chordSet G w Φ ∪ T₀, AtVertex G e v → ψ e ≠ 0 := by
      rintro v - ⟨e, he, hev, hne⟩ f hf hfv
      obtain ⟨hvw, hva⟩ := end_chord hG hc h0 he hev
      obtain ⟨o, -, hov, -, ⟨-, -, h3⟩ | ⟨hvR, t, -, htv, h3, h4⟩⟩ := div_chord hG hc h0 hψ0 hvw hva
      · rw [h3 f hf hfv, ← h3 e he hev]; exact hne
      · rw [hψ] at h3
        have h5 : v ≠ x := fun h ↦ hvR (h ▸ hx)
        have h6 : v ≠ y := fun h ↦ hvR (h ▸ hy)
        simp only [h5, h6, ↓reduceIte] at h3
        have h7 := abs_valueAt (h := ψ) hov
        have h8 := abs_valueAt (h := ψ) htv
        have h9 : |ψ o| = |ψ t| := by
          rw [← h7, ← h8, show valueAt G ψ o v = -valueAt G ψ t v by push_cast at h3; omega, abs_neg]
        have h10 : ψ o = 0 ↔ ψ t = 0 := by rw [← abs_eq_zero, h9, abs_eq_zero]
        rcases h4 e he hev with rfl | rfl <;> rcases h4 f hf hfv with rfl | rfl <;> tauto
    intro v hv
    induction hv with
    | refl =>
      refine hw x .refl ?_
      have hxw := ne_of_mem hc hx
      obtain ⟨o, ho, hox, -, ⟨-, h3, -⟩ | ⟨h3, -⟩⟩ := div_chord hG hc h0 hψ0 hxw hxa.1
      · refine ⟨o, Finset.mem_union_left _ ho, hox, ne_zero_of_valueAt (G := G) (x := x) ?_⟩
        rw [← h3, hψ]
        simp [hxy]
      · exact absurd hx h3
    | tail hv hstep ih =>
      obtain ⟨e, he, hj⟩ := hstep
      exact hw _ (hv.tail ⟨e, he, hj⟩) ⟨e, he, (joins_at hj).2, ih e he (joins_at hj).1⟩
  have hza := (conn_nonanchor hG hc h0 h2 (Ne.symm hno.1)).2
  obtain ⟨o, ho, hoz, -, ⟨-, h3, -⟩ | ⟨h3, -⟩⟩ := div_chord hG hc h0 hψ0 (ne_of_mem hc hz) hza
  · rw [hψ] at h3
    simp only [hno.1, hno.2, ↓reduceIte] at h3
    have h4 := abs_valueAt (h := ψ) hoz
    rw [← h3] at h4
    exact hall z h2 o (Finset.mem_union_left _ ho) hoz (abs_eq_zero.1 (h4.symm.trans (by simp)))
  · exact absurd hz h3

/-- `D_0` is an involution on `R` without fixed points outside the anchors. -/
theorem chordMap_inv (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {D : V → V} (hD : IsChordMap G w Φ R T₀ D) :
    ∀ x ∈ R, D x ∈ R ∧ D (D x) = x ∧ (D x = x ↔ IsAnchor G w x) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hD x hx
  by_cases ha : IsAnchor G w x
  · have := h1 ha
    exact ⟨by rwa [this], by rw [this, this], by simp [this, ha]⟩
  · obtain ⟨h3, h4, h5⟩ := h2 ha
    have hb := (conn_nonanchor hG hc h0 h5 h4.symm).2
    obtain ⟨h6, h7, h8⟩ := (hD _ h3).2 hb
    refine ⟨h3, ?_, by simp [h4, ha]⟩
    exact (chord_two hG hc h0 hx h3 h6 h4.symm h5 (h5.trans h8)).resolve_right h7

/-- There are signs that alternate along `M_0 ∪ T_0`. -/
theorem exists_base (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) :
    ∃ σ : V → Bool, ∀ e ∈ chordSet G w Φ ∪ T₀, ∀ x y, G.Joins e x y → σ y = !σ x := by
  classical
  have hs := hG.simple
  obtain ⟨U, hU, -, hdU⟩ := FColour.directionStatement V E G (chordSet G w Φ ∪ T₀)
  have hpm : ∀ e ∈ chordSet G w Φ ∪ T₀, ∀ x, AtVertex G e x →
      valueAt G U e x = 1 ∨ valueAt G U e x = -1 := fun e he x hx ↦ by
    have h1 := abs_valueAt (h := U) hx
    rcases hU.2 e he with h2 | h2 <;> rw [h2] at h1 <;> exact eq_or_eq_neg_of_abs_eq h1
  -- the sign of `x` is the direction of the edge of `M_0`
  let σ : V → Bool := fun x ↦ decide (∃ o ∈ chordSet G w Φ, valueAt G U o x = 1)
  have hσ : ∀ x, x ≠ w → ¬ IsAnchor G w x → ∀ o ∈ chordSet G w Φ, AtVertex G o x →
      σ x = decide (valueAt G U o x = 1) := by
    intro x hx hxa o ho hox
    obtain ⟨o', -, -, h, -⟩ := div_chord hG hc h0 hU.1 hx hxa
    simp only [σ, decide_eq_decide]
    refine ⟨fun ⟨o₂, ho₂, h2⟩ ↦ ?_, fun h2 ↦ ⟨o, ho, h2⟩⟩
    have h3 : AtVertex G o₂ x := by
      by_contra h3
      rw [valueAt_not h3] at h2
      omega
    rwa [h o ho hox, ← h o₂ ho₂ h3]
  have hT : ∀ t ∈ T₀, ∀ x, AtVertex G t x → σ x = decide (valueAt G U t x = -1) := by
    intro t ht x hx
    obtain ⟨hxw, hxa⟩ := end_chord hG hc h0 (Finset.mem_union_right _ ht) hx
    have hxR : x ∉ R := fun h ↦ not_T0 hG h0 h hx ht
    obtain ⟨o, ho, hox, -, ⟨h, -⟩ | ⟨-, t', ht', htx', hd, h⟩⟩ := div_chord hG hc h0 hU.1 hxw hxa
    · exact absurd h hxR
    · obtain rfl : t = t' := by
        rcases h t (Finset.mem_union_right _ ht) hx with h | h
        · rw [h] at ht
          exact absurd (h0.sub ht) (mem_chord.1 ho).1
        · exact h
      have hdeg : G.degreeIn (chordSet G w Φ ∪ T₀) x % 2 = 0 := by
        rw [Iso.degreeIn_union, deg_chord hG hc hxw hxa, h0.one x hxR hxw]
        rw [Finset.disjoint_left]
        exact fun e h1 h2 ↦ (mem_chord.1 h1).1 (h0.sub h2)
      rw [hdU x hdeg] at hd
      rw [hσ x hxw hxa o ho hox, decide_eq_decide]
      omega
  refine ⟨σ, fun e he x y hj ↦ ?_⟩
  have h1 := valueAt_joins hs U hj
  have h2 := hpm e he x (joins_at hj).1
  rcases Finset.mem_union.1 he with h | h
  · obtain ⟨h3, h4⟩ := end_chord hG hc h0 he (joins_at hj).1
    obtain ⟨h5, h6⟩ := end_chord hG hc h0 he (joins_at hj).2
    rw [hσ x h3 h4 e h (joins_at hj).1, hσ y h5 h6 e h (joins_at hj).2, h1]
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide
  · rw [hT e h x (joins_at hj).1, hT e h y (joins_at hj).2, h1]
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide

/-- The paths of `D_0` have odd length: signs that alternate along `M_0 ∪ T_0` are opposite at `x`
and `D_0 x`. -/
theorem base_chord (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {σ : V → Bool}
    (hσ : ∀ e ∈ chordSet G w Φ ∪ T₀, ∀ x y, G.Joins e x y → σ y = !σ x) {x y : V} (hx : x ∈ R)
    (hy : y ∈ R) (hxy : x ≠ y) (h : FConn G (chordSet G w Φ ∪ T₀) x y) : σ y = !σ x := by
  have hopp : ∀ e ∈ chordSet G w Φ ∪ T₀,
      signOf σ (G.endAt e 0) + signOf σ (G.endAt e 1) = 0 := fun e he ↦ by
    have := hσ e he _ _ (.inl ⟨rfl, rfl⟩)
    rw [signOf_ne (σ := σ) (x := G.endAt e 0) (y := G.endAt e 1) (by rw [this]; simp)]
    ring
  have h1 := sum_weighted (chordSet G w Φ) (comp G (chordSet G w Φ ∪ T₀) x) (signOf σ)
    (fun e he ↦ Iso.not_crosses_comp x (Finset.mem_union_left _ he))
    fun e he ↦ hopp e (Finset.mem_union_left _ he)
  have h2 := sum_weighted T₀ (comp G (chordSet G w Φ ∪ T₀) x) (signOf σ)
    (fun e he ↦ Iso.not_crosses_comp x (Finset.mem_union_right _ he))
    fun e he ↦ hopp e (Finset.mem_union_right _ he)
  have hna := conn_nonanchor hG hc h0 h hxy
  have h3 : ∑ v ∈ comp G (chordSet G w Φ ∪ T₀) x, (signOf σ v * (G.degreeIn (chordSet G w Φ) v : ℤ) -
      signOf σ v * (G.degreeIn T₀ v : ℤ)) = signOf σ x + signOf σ y := by
    have hterm : ∀ v ∈ R, ¬ IsAnchor G w v → signOf σ v * (G.degreeIn (chordSet G w Φ) v : ℤ) -
        signOf σ v * (G.degreeIn T₀ v : ℤ) = signOf σ v := fun v hv hva ↦ by
      rw [deg_chord hG hc (ne_of_mem hc hv) hva, h0.zero v hv]
      push_cast
      ring
    rw [Finset.sum_eq_add x y hxy, hterm x hx hna.1, hterm y hy hna.2]
    · rintro v hv ⟨hvx, hvy⟩
      rw [Iso.mem_comp] at hv
      have hva := (conn_nonanchor hG hc h0 hv hvx.symm).2
      have hvw : v ≠ w := by
        rcases Relation.ReflTransGen.cases_tail hv with h | ⟨z, -, ⟨e, he, hz⟩⟩
        · exact absurd h hvx
        · exact (end_chord hG hc h0 he (joins_at hz).2).1
      have hvR : v ∉ R := fun hvR ↦ by
        rcases chord_two hG hc h0 hx hy hvR hxy h hv with h | h
        · exact hvx h
        · exact hvy h
      rw [deg_chord hG hc hvw hva, h0.one v hvR hvw]
      ring
    · exact fun h' ↦ absurd (Iso.mem_comp.2 .refl) h'
    · exact fun h' ↦ absurd (Iso.mem_comp.2 h) h'
  rw [Finset.sum_sub_distrib, h1, h2] at h3
  have h4 := signOf_cases σ x
  have h5 := signOf_cases σ y
  rcases h4 with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;> rcases h5 with ⟨h5, h5'⟩ | ⟨h5, h5'⟩ <;>
    rw [h4', h5'] at h3 <;> first | (rw [h4, h5]; rfl) | omega

/-- **Extension of a sign function** from `R` to all vertices. -/
theorem exists_extend (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) {D : V → V} (hD : IsChordMap G w Φ R T₀ D) (τ : V → Bool)
    (hτ : ∀ x ∈ R, D x ≠ x → τ (D x) = !τ x) :
    ∃ σ : V → Bool, (∀ x ∈ R, σ x = τ x) ∧
      ∀ e ∈ chordSet G w Φ ∪ T₀, ∀ x y, G.Joins e x y → σ y = !σ x := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := exists_base hG hc h0
  have hinv := chordMap_inv hG hc h0 hD
  -- the components in which the signs are reversed
  let P : V → Prop := fun v ↦ ∃ x ∈ R, ¬ IsAnchor G w x ∧ FConn G (chordSet G w Φ ∪ T₀) x v ∧
    τ x ≠ σ₀ x
  refine ⟨fun v ↦ if P v then !σ₀ v else if IsAnchor G w v then τ v else σ₀ v, ?_, ?_⟩
  · intro x hx
    by_cases ha : IsAnchor G w x
    · have hP : ¬ P x := by
        rintro ⟨y, -, hya, hyx, -⟩
        by_cases hxy : y = x
        · exact hya (hxy ▸ ha)
        · exact (conn_nonanchor hG hc h0 hyx hxy).2 ha
      simp only [hP, ha, ↓reduceIte]
    · have hP : P x ↔ τ x ≠ σ₀ x := by
        refine ⟨?_, fun h ↦ ⟨x, hx, ha, .refl, h⟩⟩
        rintro ⟨y, hy, hya, hyx, hne⟩
        by_cases hxy : y = x
        · exact hxy ▸ hne
        · have hDy := (hinv y hy).2.2.not.2 hya
          obtain ⟨h1, h2, h3⟩ := (hD y hy).2 hya
          obtain rfl : D y = x :=
            (chord_two hG hc h0 hy hx h1 hxy hyx h3).resolve_left hDy
          rw [hτ y hy hDy, base_chord hG hc h0 hσ₀ hy hx hxy hyx]
          revert hne
          cases τ y <;> cases σ₀ y <;> simp
      by_cases h : τ x = σ₀ x
      · simp only [hP, ha, h, ne_eq, not_true_eq_false, ↓reduceIte]
      · simp only [hP, h, ne_eq, not_false_eq_true, ↓reduceIte]
        revert h
        cases τ x <;> cases σ₀ x <;> simp
  · intro e he x y hj
    have h1 := (end_chord hG hc h0 he (joins_at hj).1).2
    have h2 := (end_chord hG hc h0 he (joins_at hj).2).2
    have hP : P x ↔ P y := by
      constructor
      · rintro ⟨z, h3, h4, h5, h6⟩
        exact ⟨z, h3, h4, h5.tail ⟨e, he, hj⟩, h6⟩
      · rintro ⟨z, h3, h4, h5, h6⟩
        exact ⟨z, h3, h4, h5.tail ⟨e, he, joins_symm hj⟩, h6⟩
    have := hσ₀ e he x y hj
    by_cases h : P y
    · simp only [hP, h, this, ↓reduceIte]
    · simp only [hP, h, h1, h2, this, ↓reduceIte]

end Oc
end FrankNonStrong
end GraphPuzzles
