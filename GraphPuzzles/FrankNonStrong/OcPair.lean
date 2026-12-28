module

public import GraphPuzzles.FrankNonStrong.OcTest

@[expose] public section

/-! # Section 4, Lemma 4.2: a direction with the two signs gives a Frank pair -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- The two other edges at an end of an edge. -/
theorem exists_others (hG : IsSnark G) {e : E} {x : V} (he : AtVertex G e x) :
    ∃ a b, AtVertex G a x ∧ AtVertex G b x ∧ e ≠ a ∧ e ≠ b ∧ a ≠ b := by
  have h := card_inc hG.simple x
  rw [hG.cubic, ← Finset.card_erase_add_one (mem_inc.2 he)] at h
  obtain ⟨a, b, hab, h2⟩ := Finset.card_eq_two.1 (by omega : ((inc G x).erase e).card = 2)
  have ha : a ∈ (inc G x).erase e := by rw [h2]; simp
  have hb : b ∈ (inc G x).erase e := by rw [h2]; simp
  rw [Finset.mem_erase, mem_inc] at ha hb
  exact ⟨a, b, ha.2, hb.2, ha.1.symm, hb.1.symm, hab⟩

/-- A unit arc is not the only arc leaving a vertex of divergence zero. -/
theorem unit_out (hG : IsSnark G) {h : E → ℤ} (h0 : ∀ e, h e ≠ 0) {e : E} {x : V}
    (he : valueAt G h e x = 1) (hd : divergence G h x = 0) :
    ∃ a, a ≠ e ∧ 0 < valueAt G h a x := by
  have hex : AtVertex G e x := by
    by_contra hno
    rw [valueAt_not hno] at he
    omega
  obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := exists_others hG hex
  rw [div_three hG.simple (hG.cubic x) hex ha hb h1 h2 h3, he] at hd
  have h4 : valueAt G h b x ≠ 0 := by
    have := abs_valueAt (h := h) hb
    intro h5
    rw [h5, abs_zero] at this
    exact h0 b (abs_eq_zero.1 this.symm)
  by_cases h5 : 0 < valueAt G h a x
  · exact ⟨a, h1.symm, h5⟩
  · refine ⟨b, h2.symm, ?_⟩
    have h6 : valueAt G h a x ≠ 0 := by
      have := abs_valueAt (h := h) ha
      intro h5
      rw [h5, abs_zero] at this
      exact h0 a (abs_eq_zero.1 this.symm)
    omega

theorem third_colour : ∀ X Y : Fin 3, X ≠ Y → ∃ Z, Z ≠ X ∧ Z ≠ Y ∧ ∀ k, k = X ∨ k = Y ∨ k = Z := by
  decide

/-- **Lemma 4.2** (`oc:claim`). -/
theorem directionPair (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hunit : UnitStatement.{u, v}) (hcrit : CriticalEdgeStatement.{u, v}) :
    DirectionPairStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 e u v p q r s eP eQ eR eS hN X Y c hXY hc hcP hcQ hcR hcS F U hD hp hr
  have hs := hG.simple
  obtain ⟨hnd1, hnd2, -⟩ := (hcrit V E G hG e u v p q r s eP eQ eR eS hN).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd1 hnd2
  obtain ⟨⟨huv, hup, huq, hur, hus⟩, ⟨hvp, hvq, hvr, hvs⟩, ⟨hpq, hpr, hps⟩, ⟨hqr, hqs⟩, hrs⟩ := hnd1
  obtain ⟨⟨heP, heQ, heR, heS⟩, ⟨hPQ, hPR, hPS⟩, ⟨hQR, hQS⟩, hRS⟩ := hnd2
  obtain ⟨heP, heQ, heR, heS, hPQ, hRS⟩ : e ≠ eP ∧ e ≠ eQ ∧ e ≠ eR ∧ e ≠ eS ∧ eP ≠ eQ ∧ eR ≠ eS :=
    ⟨heP, heQ, heR, heS, hPQ, hRS⟩
  have hcol : ∀ x, x ≠ u → x ≠ v → ∀ f g, f ≠ g → AtVertex G f x → AtVertex G g x → c f ≠ c g :=
    fun x h1 h2 f g hfg hf hg ↦ hc.1 x (by simp [h1, h2]) f g hfg hf hg
  have hFs := hD.signsF
  have hUs := hD.signsU
  have hFz : ∀ f, f = e ∨ c f = Y → F f = 0 := fun f hf ↦ hFs.1 f (by simp; tauto)
  have hUz : ∀ f, f = e ∨ c f = X → U f = 0 := fun f hf ↦ hUs.1 f (by simp; tauto)
  have hF1 : ∀ f, f ≠ e → c f ≠ Y → F f = 1 ∨ F f = -1 := fun f h1 h2 ↦ hFs.2 f (by simp [h1, h2])
  have hU1 : ∀ f, f ≠ e → c f ≠ X → U f = 1 ∨ U f = -1 := fun f h1 h2 ↦ hUs.2 f (by simp [h1, h2])
  -- the values at `u` and `v`
  have hatu : ∀ {f}, AtVertex G f u → f = e ∨ f = eP ∨ f = eQ := fun h ↦
    at_cases hs (hG.cubic u) (joins_at hN.mid).1 (joins_at hN.up).1 (joins_at hN.uq).1 heP heQ hPQ h
  have hatv : ∀ {f}, AtVertex G f v → f = e ∨ f = eR ∨ f = eS := fun h ↦
    at_cases hs (hG.cubic v) (joins_at hN.mid).2 (joins_at hN.vr).1 (joins_at hN.vs).1 heR heS hRS h
  have hFP : valueAt G F eP u = 1 := hD.up
  have hFQ : valueAt G F eQ u = -1 := by
    have h := div_three hs (hG.cubic u) (joins_at hN.mid).1 (joins_at hN.up).1 (joins_at hN.uq).1
      heP heQ hPQ F
    rw [hD.divF, valueAt_zero (hFz e (.inl rfl)), hFP] at h
    omega
  have hUR : valueAt G U eR v = -1 := by rw [valueAt_joins hs U (joins_symm hN.vr), hD.rv]
  have hUS : valueAt G U eS v = 1 := by
    have h := div_three hs (hG.cubic v) (joins_at hN.mid).2 (joins_at hN.vr).1 (joins_at hN.vs).1
      heR heS hRS U
    rw [hD.divU, valueAt_zero (hUz e (.inl rfl)), hUR] at h
    omega
  have hFPp : valueAt G F eP p = -1 := by rw [valueAt_joins hs F hN.up, hFP]
  have hpat : AtVertex G eP p := (joins_at hN.up).2
  have hUP : U eP = 0 := hUz eP (.inr hcP)
  -- the two assignments
  let d : ℤ := if G.endAt e 0 = u then 1 else -1
  let f : E → ℤ := fun x ↦ if x = e then d else flipAt (fOf F U) eP x
  let g : E → ℤ := fun x ↦ if x = e then d else gOf F U x
  have hfe : ∀ {x}, x ≠ e → x ≠ eP → ∀ y, valueAt G f x y = valueAt G F x y + 2 * valueAt G U x y :=
    fun {x} h1 h2 y ↦ by
      rw [← valueAt_f]
      exact valueAt_congr (by simp [f, flipAt, h1, h2]) y
  have hfP : ∀ y, valueAt G f eP y = -valueAt G F eP y := fun y ↦ by
    have : valueAt G f eP y = -valueAt G (fOf F U) eP y :=
      valueAt_neg (by simp [f, flipAt, heP.symm]) y
    rw [this, valueAt_f, valueAt_zero hUP]
    ring
  have hge : ∀ {x}, x ≠ e → ∀ y, valueAt G g x y = 2 * valueAt G F x y - valueAt G U x y :=
    fun {x} h1 y ↦ by
      rw [← valueAt_g]
      exact valueAt_congr (by simp [g, h1]) y
  have hdu : ∀ {k : E → ℤ}, k e = d → valueAt G k e u = 1 := fun {k} hk ↦ by
    unfold valueAt
    rw [hk]
    rcases hN.mid with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [d, h1]
    · simp [d, h1, h2, Ne.symm huv]
  have hdv : ∀ {k : E → ℤ}, k e = d → valueAt G k e v = -1 := fun hk ↦ by
    rw [valueAt_joins hs _ hN.mid, hdu hk]
  have hfee : f e = d := by simp [f]
  have hgee : g e = d := by simp [g]
  have hd0 : d ≠ 0 := by simp only [d]; split_ifs <;> norm_num
  have hnz : ∀ x, x ≠ e → fOf F U x ≠ 0 ∧ gOf F U x ≠ 0 := by
    intro x hx
    have h1 := hFz x
    have h2 := hUz x
    have h3 := hF1 x hx
    have h4 := hU1 x hx
    unfold fOf gOf
    by_cases h6 : c x = X
    · have := h3 (by rw [h6]; exact hXY)
      have := h2 (.inr h6)
      omega
    · by_cases h7 : c x = Y
      · have := h4 h6
        have := h1 (.inr h7)
        omega
      · have := h3 h7
        have := h4 h6
        omega
  have hf0 : ∀ x, f x ≠ 0 := by
    intro x
    by_cases hx : x = e
    · simpa [f, hx] using hd0
    · have := (hnz x hx).1
      simp only [f, hx, flipAt, ↓reduceIte]
      split_ifs
      · exact neg_ne_zero.2 this
      · exact this
  have hg0 : ∀ x, g x ≠ 0 := by
    intro x
    by_cases hx : x = e
    · simpa [g, hx] using hd0
    · simpa [g, hx] using (hnz x hx).2
  have hee : ∀ {x}, x ≠ u → x ≠ v → ¬ AtVertex G e x := fun h1 h2 h ↦ by
    rcases joins_at_cases hN.mid h with h | h
    · exact h1 h
    · exact h2 h
  -- the divergences
  have hdf : ∀ x, divergence G f x = if x = p then 2 else if x = u ∨ x = v then -1 else 0 := by
    intro x
    have e1 : flipAt (fOf F U) eP e = 0 := by
      simp [flipAt, heP, fOf, hFz e (.inl rfl), hUz e (.inl rfl)]
    rw [div_update hs (k := flipAt (fOf F U) eP) (s := e) (fun y hy ↦ by simp [f, hy]),
      div_update hs (k := fOf F U) (s := eP) (fun y hy ↦ by simp [flipAt, hy]), div_f, hD.divF,
      hD.divU, valueAt_zero e1, valueAt_flip, valueAt_f, valueAt_zero hUP]
    by_cases h1 : x = p
    · subst h1
      rw [valueAt_not (hee (Ne.symm hup) (Ne.symm hvp)), hFPp]
      simp
    · by_cases h2 : x = u
      · subst h2
        rw [hdu hfee, hFP]
        simp [h1]
      · have h3 : ¬ AtVertex G eP x := fun h ↦ by
          rcases joins_at_cases hN.up h with h | h
          · exact h2 h
          · exact h1 h
        rw [valueAt_not h3]
        by_cases h4 : x = v
        · subst h4
          rw [hdv hfee]
          simp [h1]
        · rw [valueAt_not (hee h2 h4)]
          simp [h1, h2, h4]
  have hdg : ∀ x, divergence G g x = if x = u then 1 else if x = v then -1 else 0 := by
    intro x
    have e1 : gOf F U e = 0 := by simp [gOf, hFz e (.inl rfl), hUz e (.inl rfl)]
    rw [div_update hs (k := gOf F U) (s := e) (fun y hy ↦ by simp [g, hy]), div_g, hD.divF,
      hD.divU, valueAt_zero e1]
    by_cases h2 : x = u
    · subst h2
      rw [hdu hgee]
      simp
    · by_cases h4 : x = v
      · subst h4
        rw [hdv hgee]
        simp [h2]
      · rw [valueAt_not (hee h2 h4)]
        simp [h2, h4]
  have hfS : ∀ S : Finset V, ∑ x ∈ S, divergence G f x = (if p ∈ S then 2 else 0) +
      ((if u ∈ S then -1 else 0) + if v ∈ S then -1 else 0) := fun S ↦ by
    have : ∀ x, divergence G f x = (if x = p then 2 else 0) +
        ((if x = u then -1 else 0) + if x = v then -1 else 0) := fun x ↦ by
      rw [hdf]
      by_cases h1 : x = p
      · simp [h1, Ne.symm hup, Ne.symm hvp]
      · by_cases h2 : x = u
        · simp [h2, hup, huv]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl fun x _ ↦ this x, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  have hgS : ∀ S : Finset V, ∑ x ∈ S, divergence G g x = (if u ∈ S then 1 else 0) +
      if v ∈ S then -1 else 0 := fun S ↦ by
    have : ∀ x, divergence G g x = (if x = u then 1 else 0) + if x = v then -1 else 0 := fun x ↦ by
      rw [hdg]
      by_cases h2 : x = u
      · simp [h2, huv]
      · simp [h2]
    rw [Finset.sum_congr rfl fun x _ ↦ this x, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
  have hfS2 : ∀ S : Finset V, -2 ≤ ∑ x ∈ S, divergence G f x := fun S ↦ by
    rw [hfS]; split_ifs <;> norm_num
  have hgS2 : ∀ S : Finset V, -2 ≤ ∑ x ∈ S, divergence G g x := fun S ↦ by
    rw [hgS]; split_ifs <;> norm_num
  have hfs : IsStrong G (orientationOf f) := (hstrong V E G f).2.2 hG hf0 fun S ↦ by
    rw [hfS]; split_ifs <;> norm_num
  have hgs : IsStrong G (orientationOf g) := (hstrong V E G g).2.2 hG hg0 fun S ↦ by
    rw [hgS]; split_ifs <;> norm_num
  have habs : ∀ {k : E → ℤ} {e x} {t : ℤ}, valueAt G k e x = t → t ≠ 0 → |k e| = |t| :=
    fun {k e x t} h ht ↦ by
      by_cases hx : AtVertex G e x
      · rw [← abs_valueAt hx, h]
      · exact absurd (h ▸ valueAt_not hx) ht
  -- the edges at `p`
  obtain ⟨y, hyp, hyc, hyU⟩ := hp
  have hyP : eP ≠ y := by rintro rfl; exact hXY (hcP.symm.trans hyc)
  have hpZ : ∀ z, AtVertex G z p → z ≠ eP → z ≠ y → c z ≠ X ∧ c z ≠ Y ∧ valueAt G F z p = 1 ∧
      valueAt G U z p = 1 := by
    intro z hz h1 h2
    have hcol' := hcol p (Ne.symm hup) (Ne.symm hvp)
    have h3 := div_three hs (hG.cubic p) hpat hyp hz hyP h1.symm h2.symm F
    have h4 := div_three hs (hG.cubic p) hpat hyp hz hyP h1.symm h2.symm U
    rw [hD.divF, hFPp, valueAt_zero (hFz y (.inr hyc))] at h3
    rw [hD.divU, valueAt_zero hUP, hyU] at h4
    exact ⟨hcP ▸ hcol' z eP h1 hz hpat, hyc ▸ hcol' z y h2 hz hyp, by omega, by omega⟩
  refine ⟨_, _, hfs, hgs, fun x ↦ ?_⟩
  by_cases hxe : x = e
  · -- the edge `uv`
    right
    subst hxe
    have hconn : ∀ k : V → Bool, (∀ y, gOf F U y ≠ 0 → k (G.endAt y 0) = k (G.endAt y 1)) →
        ∀ a b, k a = k b := fun k hk ↦
      (hcuts V E G hG).2.2 x k fun y hy ↦ hk y (hnz y hy).2
    have hreach := (hstrong V E G (gOf F U)).2.1 hconn fun y ↦ by rw [div_g, hD.divF, hD.divU]; rfl
    intro a b
    refine Relation.ReflTransGen.mono ?_ _ _ (hreach a b)
    rintro a b ⟨y, hy, h1, h2⟩
    have hyx : y ≠ x := by
      rintro rfl
      exact hy (by simp [gOf, hFz y (.inl rfl), hUz y (.inl rfl)])
    have h3 : orientationOf g y = orientationOf (gOf F U) y := by simp [orientationOf, g, hyx]
    refine ⟨y, by simpa using hyx, ?_, ?_⟩
    · rw [← h1]; unfold tail; rw [h3]
    · rw [← h2]; unfold head; rw [h3]
  by_cases hxP : x = eP
  · -- the edge `up`, directed from `p` to `u`
    left
    subst hxP
    obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := exists_others hG hpat
    obtain ⟨z, hz, hzP, hzy⟩ : ∃ z, AtVertex G z p ∧ z ≠ x ∧ z ≠ y := by
      by_cases h : a = y
      · exact ⟨b, hb, h2.symm, fun h' ↦ h3 (h.trans h'.symm)⟩
      · exact ⟨a, ha, h1.symm, h⟩
    obtain ⟨-, -, h6, h7⟩ := hpZ z hz hzP hzy
    have hze : z ≠ e := by rintro rfl; exact hee (Ne.symm hup) (Ne.symm hvp) hz
    refine deletable_of hunit hG h5 hf0 hfs (joins_symm hN.up) (by rw [hfP, hFPp]; norm_num)
      hzP (by rw [hfe hze hzP, h6, h7]; norm_num) hPQ.symm
      (by rw [hfe heQ.symm hPQ.symm, hFQ, valueAt_zero (hUz eQ (.inr hcQ))]; norm_num)
      fun S _ _ ↦ ?_
    have h8 : |f x| = 1 := by rw [habs (hfP p) (by rw [hFPp]; norm_num), hFPp]; norm_num
    have := hfS2 S
    omega
  by_cases hxQ : x = eQ
  · -- the edge `uq`, directed from `q` to `u`
    left
    subst hxQ
    have hv1 : valueAt G f x u = -1 := by
      rw [hfe hxe hxP, hFQ, valueAt_zero (hUz x (.inr hcQ))]; norm_num
    have hv2 : valueAt G f x q = 1 := by rw [valueAt_joins hs f hN.uq, hv1]; norm_num
    obtain ⟨a, ha, hav⟩ := unit_out hG hf0 hv2 (by
      rw [hdf]; simp [Ne.symm hpq, Ne.symm huq, Ne.symm hvq])
    refine deletable_of hunit hG h5 hf0 hfs (joins_symm hN.uq) (by rw [hv2]; norm_num) ha hav hPQ
      (by rw [hfP, hFP]; norm_num) fun S _ _ ↦ ?_
    have h8 : |f x| = 1 := by rw [habs hv2 (by norm_num)]; norm_num
    have := hfS2 S
    omega
  by_cases hxR : x = eR
  · -- the edge `rv`, of weight two
    left
    subst hxR
    obtain ⟨a, ha, hac, haF⟩ := hr
    have hae : a ≠ e := by rintro rfl; exact hee (Ne.symm hur) (Ne.symm hvr) ha
    have haP : a ≠ eP := by
      rintro rfl
      rcases joins_at_cases hN.up ha with h | h
      · exact hur h.symm
      · exact hpr h.symm
    have hax : a ≠ x := by rintro rfl; exact hXY (hac.symm.trans hcR)
    have hv2 : valueAt G f x r = 2 := by
      rw [hfe hxe hxP, valueAt_zero (hFz x (.inr hcR)), hD.rv]; norm_num
    refine deletable_of hunit hG h5 hf0 hfs (joins_symm hN.vr) (by rw [hv2]; norm_num) hax
      (by rw [hfe hae haP, haF, valueAt_zero (hUz a (.inr hac))]; norm_num) heR
      (by rw [hdv hfee]; norm_num) fun S _ hS ↦ ?_
    have h8 : |f x| = 2 := by rw [habs hv2 (by norm_num)]; norm_num
    rw [h8, hfS]
    simp only [hS, ↓reduceIte]
    split_ifs <;> norm_num
  by_cases hxS : x = eS
  · -- the edge `sv`
    right
    subst hxS
    have hv1 : valueAt G g x v = -1 := by
      rw [hge hxe, valueAt_zero (hFz x (.inr hcS)), hUS]; norm_num
    have hv2 : valueAt G g x s = 1 := by rw [valueAt_joins hs g hN.vs, hv1]; norm_num
    obtain ⟨a, ha, hav⟩ := unit_out hG hg0 hv2 (by rw [hdg]; simp [Ne.symm hus, Ne.symm hvs])
    refine deletable_of hunit hG h5 hg0 hgs (joins_symm hN.vs) (by rw [hv2]; norm_num) ha hav heS
      (by rw [hdv hgee]; norm_num) fun S _ _ ↦ ?_
    have h8 : |g x| = 1 := by rw [habs hv2 (by norm_num)]; norm_num
    have := hgS2 S
    omega
  -- the edges with both ends outside `u, v`
  have hxu : ¬ AtVertex G x u := fun h ↦ by have := hatu h; tauto
  have hxv : ¬ AtVertex G x v := fun h ↦ by have := hatv h; tauto
  have hside : |g x| = 1 ∨ (|f x| = 1 ∧ ¬ AtVertex G x p) := by
    have h1 := hFz x
    have h2 := hUz x
    have h3 := hF1 x hxe
    have h4 := hU1 x hxe
    simp only [g, f, flipAt, hxe, hxP, ↓reduceIte, gOf, fOf]
    by_cases h6 : c x = X
    · right
      rw [h2 (.inr h6)]
      refine ⟨by rcases h3 (by rw [h6]; exact hXY) with h | h <;> rw [h] <;> norm_num, fun h ↦ ?_⟩
      exact hcol p (Ne.symm hup) (Ne.symm hvp) x eP hxP h hpat (h6.trans hcP.symm)
    · by_cases h7 : c x = Y
      · left
        rw [h1 (.inr h7)]
        rcases h4 h6 with h | h <;> rw [h] <;> norm_num
      · by_cases h8 : F x = U x
        · left
          rw [h8]
          rcases h4 h6 with h | h <;> rw [h] <;> norm_num
        · right
          refine ⟨?_, fun h ↦ h8 ?_⟩
          · rcases h3 h7 with h | h <;> rcases h4 h6 with h' | h' <;> rw [h, h'] at h8 ⊢ <;>
              first | exact absurd rfl h8 | norm_num
          · obtain ⟨-, -, h9, h10⟩ := hpZ x h hxP (by rintro rfl; exact h7 hyc)
            unfold valueAt at h9 h10
            split_ifs at h9 h10 <;> omega
  rcases hside with h | ⟨h, hxp⟩
  · right
    refine deletable_unit hunit hG h5 hg0 hgs h (fun y hy ↦ ?_) hgS2
    have h1 : y ≠ u := fun h ↦ hxu (h ▸ hy)
    have h2 : y ≠ v := fun h ↦ hxv (h ▸ hy)
    rw [hdg]
    simp [h1, h2]
  · left
    refine deletable_unit hunit hG h5 hf0 hfs h (fun y hy ↦ ?_) hfS2
    have h1 : y ≠ u := fun h ↦ hxu (h ▸ hy)
    have h2 : y ≠ v := fun h ↦ hxv (h ▸ hy)
    have h3 : y ≠ p := fun h ↦ hxp (h ▸ hy)
    rw [hdf]
    simp [h1, h2, h3]

end Oc
end FrankNonStrong
end GraphPuzzles
