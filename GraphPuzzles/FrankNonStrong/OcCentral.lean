module

public import GraphPuzzles.FrankNonStrong.OcPair

@[expose] public section

/-! # Section 4, Lemma 4.3: a critical edge gives a central pair -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- A cyclic direction of an even edge set with a prescribed direction of one edge. -/
theorem exists_dir (hs : G.IsSimple) {S : Finset E} (hS : ∀ x, G.degreeIn S x % 2 = 0) {a : E}
    (ha : a ∈ S) {x : V} (hax : AtVertex G a x) {t : ℤ} (ht : t = 1 ∨ t = -1) :
    ∃ U : E → ℤ, IsSigns S U ∧ (∀ y, divergence G U y = 0) ∧ valueAt G U a x = t := by
  obtain ⟨U, hU, -, hd⟩ := FColour.directionStatement V E G S
  have h1 := abs_valueAt (h := U) hax
  have h2 : valueAt G U a x = 1 ∨ valueAt G U a x = -1 := by
    rcases hU.2 a ha with h2 | h2 <;> rw [h2] at h1 <;> exact eq_or_eq_neg_of_abs_eq h1
  by_cases h : valueAt G U a x = t
  · exact ⟨U, hU, fun y ↦ hd y (hS y), h⟩
  · refine ⟨fun e ↦ -U e, ⟨fun e he ↦ by simp [hU.1 e he], fun e he ↦ ?_⟩, fun y ↦ ?_, ?_⟩
    · rcases hU.2 e he with h3 | h3 <;> simp [h3]
    · rw [div_neg hs (k := U) fun _ _ ↦ rfl, hd y (hS y), neg_zero]
    · rw [valueAt_neg (k := U) rfl]; omega

/-- The same for two edges on different components. -/
theorem exists_dir_two (hs : G.IsSimple) {S : Finset E} (hS : ∀ x, G.degreeIn S x % 2 = 0)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) {x y : V} (hax : AtVertex G a x) (hby : AtVertex G b y)
    (hxy : ¬ FConn G S x y) {t t' : ℤ} (ht : t = 1 ∨ t = -1) (ht' : t' = 1 ∨ t' = -1) :
    ∃ U : E → ℤ, IsSigns S U ∧ (∀ y, divergence G U y = 0) ∧ valueAt G U a x = t ∧
      valueAt G U b y = t' := by
  obtain ⟨U, hU, hd, h1⟩ := exists_dir hs hS hb hby ht'
  have h2 := abs_valueAt (h := U) hax
  have h3 : valueAt G U a x = 1 ∨ valueAt G U a x = -1 := by
    rcases hU.2 a ha with h3 | h3 <;> rw [h3] at h2 <;> exact eq_or_eq_neg_of_abs_eq h2
  by_cases h : valueAt G U a x = t
  · exact ⟨U, hU, hd, h, h1⟩
  -- reverse the component of `x`
  have hin : ∀ e ∈ S, ∀ z, AtVertex G e z → (G.endAt e 0 ∈ comp G S x ↔ z ∈ comp G S x) := by
    intro e he z hz
    have h4 := Iso.not_crosses_comp (G := G) x he
    unfold Crosses at h4
    rcases at_iff.1 hz with h5 | h5 <;> rw [← h5]
    tauto
  let U' : E → ℤ := fun e ↦ if G.endAt e 0 ∈ comp G S x then -U e else U e
  have hneg : ∀ z ∈ comp G S x, ∀ e, AtVertex G e z → U' e = -U e := by
    intro z hz e he
    by_cases heS : e ∈ S
    · have := (hin e heS z he).2 hz
      simp only [U', this, ↓reduceIte]
    · simp [U', hU.1 e heS]
  have hpos : ∀ z, z ∉ comp G S x → ∀ e, AtVertex G e z → U' e = U e := by
    intro z hz e he
    by_cases heS : e ∈ S
    · have := (hin e heS z he).not.2 hz
      simp only [U', this, ↓reduceIte]
    · simp [U', hU.1 e heS]
  have hyx : y ∉ comp G S x := fun h ↦ hxy (Iso.mem_comp.1 h)
  refine ⟨U', ⟨fun e he ↦ by simp [U', hU.1 e he], fun e he ↦ ?_⟩, fun z ↦ ?_, ?_, ?_⟩
  · simp only [U']
    rcases hU.2 e he with h4 | h4 <;> rw [h4] <;> split_ifs <;> simp
  · by_cases hz : z ∈ comp G S x
    · rw [div_neg hs (hneg z hz), hd, neg_zero]
    · rw [div_congr hs (hpos z hz), hd]
  · rw [valueAt_neg (hneg x (Iso.mem_comp.2 .refl) a hax)]; omega
  · rw [valueAt_congr (hpos y hyx b hby), h1]

/-- Every colour occurs at a vertex. -/
theorem exists_colour (hG : IsSnark G) {c : E → Fin 3} {x : V}
    (hc : ∀ f g, f ≠ g → AtVertex G f x → AtVertex G g x → c f ≠ c g) (k : Fin 3) :
    ∃ f, AtVertex G f x ∧ c f = k := by
  have h : ((inc G x).image c).card = 3 := by
    rw [Finset.card_image_of_injOn, card_inc hG.simple, hG.cubic]
    intro f hf g hg h
    by_contra hne
    exact hc f g hne (mem_inc.1 hf) (mem_inc.1 hg) h
  have h2 : (inc G x).image c = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, h, Fintype.card_fin]
  have h3 := Finset.mem_univ k
  rw [← h2] at h3
  obtain ⟨f, hf, hf'⟩ := Finset.mem_image.1 h3
  exact ⟨f, mem_inc.1 hf, hf'⟩

/-- In `G - uv` the edges of two of the three colours, one of them missing at `u` and present twice
at `v`, form a 2-factor of `G - u`. -/
theorem two_colours (hG : IsSnark G) {e : E} {u v p q r s : V} {eP eQ eR eS : E}
    (hN : EdgeNbhd G e u v p q r s eP eQ eR eS) (heu : e ≠ eP ∧ e ≠ eQ ∧ eP ≠ eQ)
    (hev : e ≠ eR ∧ e ≠ eS ∧ eR ≠ eS) {c : E → Fin 3} {X : Fin 3}
    (hc : ∀ x, x ≠ u → x ≠ v → ∀ f g, f ≠ g → AtVertex G f x → AtVertex G g x → c f ≠ c g)
    (hP : c eP = X) (hQ : c eQ = X) (hR : c eR ≠ X) (hS : c eS ≠ X) :
    G.degreeIn (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ X) u = 0 ∧
      ∀ x, x ≠ u → G.degreeIn (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ X) x = 2 := by
  have hs := hG.simple
  have hiu := inc_eq hs (hG.cubic u) (joins_at hN.mid).1 (joins_at hN.up).1 (joins_at hN.uq).1
    heu.1 heu.2.1 heu.2.2
  have hiv := inc_eq hs (hG.cubic v) (joins_at hN.mid).2 (joins_at hN.vr).1 (joins_at hN.vs).1
    hev.1 hev.2.1 hev.2.2
  constructor
  · rw [degreeIn_eq hs, hiu, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with ⟨⟨h1, h2⟩, rfl | rfl | rfl⟩
    · exact h1 rfl
    · exact h2 hP
    · exact h2 hQ
  · intro x hxu
    rw [degreeIn_eq hs]
    by_cases hxv : x = v
    · subst hxv
      rw [hiv]
      have : (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ X) ∩ {e, eR, eS} = {eR, eS} := by
        ext f
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, -⟩, h2 | h2⟩
          · exact absurd h2 h1
          · exact h2
        · rintro (rfl | rfl)
          · exact ⟨⟨hev.1.symm, hR⟩, by simp⟩
          · exact ⟨⟨hev.2.1.symm, hS⟩, by simp⟩
      rw [this, Finset.card_pair hev.2.2]
    · obtain ⟨f, hf, hfX⟩ := exists_colour hG (hc x hxu hxv) X
      have : (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ X) ∩ inc G x = (inc G x).erase f := by
        ext g
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, mem_inc]
        constructor
        · rintro ⟨⟨-, h2⟩, h3⟩
          exact ⟨fun h ↦ h2 (h ▸ hfX), h3⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨?_, fun h ↦ hc x hxu hxv g f h1 h2 hf (h.trans hfX.symm)⟩, h2⟩
          rintro rfl
          rcases joins_at_cases hN.mid h2 with h | h
          · exact hxu h
          · exact hxv h
      rw [this, Finset.card_erase_of_mem (mem_inc.2 hf), card_inc hs, hG.cubic]

/-- A 2-factor of `G - u` in which a matching `M` covers all vertices but `v`, and the neighbours of
`u` are on the circuit of `v`, gives a central pair. -/
theorem central_of (hs : G.IsSimple) {Φ M : Finset E} {u v : V} (huv : u ≠ v)
    (h0 : G.degreeIn Φ u = 0) (h2 : ∀ x, x ≠ u → G.degreeIn Φ x = 2) (hM : M ⊆ Φ)
    (hZv : G.degreeIn M v = 0) (hZdeg : ∀ x, x ≠ u → x ≠ v → G.degreeIn M x = 1)
    (hanc : ∀ e a, G.Joins e u a → FConn G Φ v a) : IsCentralPair G u Φ (comp G Φ v) := by
  -- the component of `u` is `{u}`
  have hu0 : ∀ f, f ∈ Φ → ¬ AtVertex G f u := by
    intro f hf hfu
    have h := h0
    rw [degreeIn_eq hs, Finset.card_eq_zero] at h
    have : f ∈ Φ ∩ inc G u := Finset.mem_inter.2 ⟨hf, mem_inc.2 hfu⟩
    rw [h] at this
    simp at this
  have hcu : comp G Φ u = {u} := by
    ext x
    rw [Iso.mem_comp, Finset.mem_singleton]
    constructor
    · intro h
      rcases Relation.ReflTransGen.cases_head h with h | ⟨z, ⟨f, hf, hz⟩, -⟩
      · exact h.symm
      · exact absurd (joins_at hz).1 (hu0 f hf)
    · rintro rfl; exact .refl
  have huR : u ∉ comp G Φ v := fun h ↦ by
    have h1 := Iso.comp_eq_of_mem h
    rw [hcu] at h1
    have h2 : v ∈ comp G Φ v := Iso.mem_comp.2 .refl
    rw [← h1, Finset.mem_singleton] at h2
    exact huv h2.symm
  have hZeven : ∀ x, Even (∑ y ∈ comp G Φ x, G.degreeIn M y) := fun x ↦
    even_sum_degreeIn _ _ fun f hf ↦ Iso.not_crosses_comp x (hM hf)
  have hRodd : Odd (comp G Φ v).card := by
    have hvv : v ∈ comp G Φ v := Iso.mem_comp.2 .refl
    have h := hZeven v
    rw [← Finset.add_sum_erase _ _ hvv, hZv, zero_add, Finset.sum_congr rfl fun y hy ↦
      hZdeg y (fun h ↦ huR (h ▸ Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hvv] at h
    have hpos : 0 < (comp G Φ v).card := Finset.card_pos.2 ⟨v, hvv⟩
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by omega⟩
  refine ⟨h0, h2, ?_, huR, fun f a hf ↦ Iso.mem_comp.2 (hanc f a hf)⟩
  · ext K
    simp only [oddComponents, comps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, rfl⟩, hodd⟩
      by_cases hxu : u ∈ comp G Φ x
      · left; rw [← Iso.comp_eq_of_mem hxu, hcu]
      · by_cases hxv : v ∈ comp G Φ x
        · right; rw [← Iso.comp_eq_of_mem hxv]
        · have h := hZeven x
          rw [Finset.sum_congr rfl fun y hy ↦ hZdeg y (fun h ↦ hxu (h ▸ hy)) (fun h ↦ hxv (h ▸ hy)),
            Finset.sum_const, smul_eq_mul, mul_one] at h
          exact absurd hodd (Nat.not_odd_iff_even.2 h)
    · rintro (rfl | rfl)
      · exact ⟨⟨u, hcu⟩, by simp⟩
      · exact ⟨⟨v, rfl⟩, hRodd⟩

/-- **Lemma 4.3** (`oc:three`). -/
theorem threeNeighbours (hbasic : SnarkBasicStatement.{u, v}) (hcrit : CriticalEdgeStatement.{u, v})
    (hdir : DirectionPairStatement.{u, v}) : ThreeNeighboursStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hnp e u v hj hce
  have hs := hG.simple
  obtain ⟨p, q, r, s, eP, eQ, eR, eS, hN, hatu, hatv⟩ := ((hbasic V E G).2 hG).2.2.2.1 e u v hj
  obtain ⟨⟨hnd1, hnd2, -⟩, hC⟩ := hcrit V E G hG e u v p q r s eP eQ eR eS hN
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd1 hnd2
  obtain ⟨⟨huv, hup, huq, hur, hus⟩, ⟨hvp, hvq, hvr, hvs⟩, ⟨hpq, hpr, hps⟩, ⟨hqr, hqs⟩, hrs⟩ := hnd1
  obtain ⟨⟨heP, heQ, heR, heS⟩, ⟨hPQ, hPR, hPS⟩, ⟨hQR, hQS⟩, hRS⟩ := hnd2
  obtain ⟨heP, heQ, heR, heS, hPQ, hRS⟩ : e ≠ eP ∧ e ≠ eQ ∧ e ≠ eR ∧ e ≠ eS ∧ eP ≠ eQ ∧ eR ≠ eS :=
    ⟨heP, heQ, heR, heS, hPQ, hRS⟩
  obtain ⟨c, hc, hcP, hcQ, hcR, hcS⟩ := ((hC hce).2 0 1 (by decide)).2
  have hcol : ∀ x, x ≠ u → x ≠ v → ∀ f g, f ≠ g → AtVertex G f x → AtVertex G g x → c f ≠ c g :=
    fun x h1 h2 f g hfg hf hg ↦ hc.1 x (by simp [h1, h2]) f g hfg hf hg
  -- the 2-factors of the colours `Y, Z` and `X, Z`
  have hΦ := two_colours hG hN ⟨heP, heQ, hPQ⟩ ⟨heR, heS, hRS⟩ (X := 0) hcol hcP hcQ
    (by rw [hcR]; decide) (by rw [hcS]; decide)
  have hN' : EdgeNbhd G e v u r s p q eR eS eP eQ :=
    ⟨joins_symm hN.mid, hN.vr, hN.vs, hN.up, hN.uq, hN.neR, hN.neS, hN.neP, hN.neQ, hN.neRS,
      hN.nePQ⟩
  have hΨ := two_colours hG hN' ⟨heR, heS, hRS⟩ ⟨heP, heQ, hPQ⟩ (X := 1)
    (fun x h1 h2 ↦ hcol x h2 h1) hcR hcS (by rw [hcP]; decide) (by rw [hcQ]; decide)
  generalize hΦd : (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ 0) = Φ at hΦ
  generalize hΨd : (Finset.univ.filter fun f ↦ f ≠ e ∧ c f ≠ 1) = Ψ at hΨ
  have hmΦ : ∀ f, f ∈ Φ ↔ f ≠ e ∧ c f ≠ 0 := fun f ↦ by rw [← hΦd]; simp
  have hmΨ : ∀ f, f ∈ Ψ ↔ f ≠ e ∧ c f ≠ 1 := fun f ↦ by rw [← hΨd]; simp
  have hΦe : ∀ x, G.degreeIn Φ x % 2 = 0 := fun x ↦ by
    by_cases h : x = u
    · rw [h, hΦ.1]
    · rw [hΦ.2 x h]
  have hΨe : ∀ x, G.degreeIn Ψ x % 2 = 0 := fun x ↦ by
    by_cases h : x = v
    · rw [h, hΨ.1]
    · rw [hΨ.2 x h]
  have hee : ∀ {x}, x ≠ u → x ≠ v → ¬ AtVertex G e x := fun h1 h2 h ↦ by
    rcases joins_at_cases hN.mid h with h | h
    · exact h1 h
    · exact h2 h
  -- `(p', r')` is in `𝒜` for the end `(x, a)` of the edge `a = v r'`; and in `ℬ`
  let A : V → V → E → Prop := fun p' r' a ↦ ∃ U : E → ℤ, IsSigns Φ U ∧ (∀ x, divergence G U x = 0) ∧
    valueAt G U a r' = 1 ∧ ∃ f, AtVertex G f p' ∧ c f = 1 ∧ valueAt G U f p' = -1
  let B : V → E → Prop := fun r' a ↦ ∃ F : E → ℤ, IsSigns Ψ F ∧ (∀ x, divergence G F x = 0) ∧
    valueAt G F a u = 1 ∧ ∃ f, AtVertex G f r' ∧ c f = 0 ∧ valueAt G F f r' = 1
  -- by Lemma 4.2 no pair is in both
  have hdisj : ∀ {p' q' r' s' a b a' b'}, EdgeNbhd G e u v p' q' r' s' a b a' b' → c a = 0 →
      c b = 0 → c a' = 1 → c b' = 1 → A p' r' a' → B r' a → False := by
    rintro p' q' r' s' a b a' b' hN h1 h2 h3 h4 ⟨U, hU, hUd, hUv, hUp⟩ ⟨F, hF, hFd, hFv, hFr⟩
    refine hnp (hdir V E G hG h5 e u v p' q' r' s' a b a' b' hN 0 1 c (by decide) hc h1 h2 h3 h4 F U
      ⟨?_, ?_, hFd, hUd, hFv, hUv⟩ hUp hFr)
    · rwa [← hΨd] at hF
    · rwa [← hΦd] at hU
  have hpm : ∀ {S : Finset E} {U : E → ℤ} {f x}, IsSigns S U → f ∈ S → AtVertex G f x →
      valueAt G U f x = 1 ∨ valueAt G U f x = -1 := fun {S U f x} hU hf hx ↦ by
    have h1 := abs_valueAt (h := U) hx
    rcases hU.2 f hf with h2 | h2 <;> rw [h2] at h1 <;> exact eq_or_eq_neg_of_abs_eq h1
  have hRΦ : eR ∈ Φ := (hmΦ _).2 ⟨heR.symm, by rw [hcR]; decide⟩
  have hSΦ : eS ∈ Φ := (hmΦ _).2 ⟨heS.symm, by rw [hcS]; decide⟩
  have hPΨ : eP ∈ Ψ := (hmΨ _).2 ⟨heP.symm, by rw [hcP]; decide⟩
  -- for each `p'` some `r'` gives a pair in `𝒜`
  have hA : ∀ p', p' ≠ u → p' ≠ v → A p' r eR ∨ A p' s eS := by
    intro p' h1 h2
    obtain ⟨f, hf, hfc⟩ := exists_colour hG (hcol p' h1 h2) 1
    have hfe : f ≠ e := by rintro rfl; exact hee h1 h2 hf
    obtain ⟨U, hU, hd, hv⟩ := exists_dir hs hΦe ((hmΦ f).2 ⟨hfe, by rw [hfc]; decide⟩) hf
      (t := -1) (.inr rfl)
    have h3 := div_three hs (hG.cubic v) (joins_at hN.mid).2 (joins_at hN.vr).1 (joins_at hN.vs).1
      heR heS hRS U
    rw [hd, valueAt_zero (hU.1 e fun h ↦ ((hmΦ e).1 h).1 rfl)] at h3
    rcases hpm hU hRΦ (joins_at hN.vr).1 with h4 | h4
    · exact .inr ⟨U, hU, hd, by rw [valueAt_joins hs U hN.vs]; omega, f, hf, hfc, hv⟩
    · exact .inl ⟨U, hU, hd, by rw [valueAt_joins hs U hN.vr]; omega, f, hf, hfc, hv⟩
  -- for each `r'` some `p'` gives a pair in `ℬ`
  have hB : ∀ r', r' ≠ u → r' ≠ v → B r' eP ∨ B r' eQ := by
    intro r' h1 h2
    obtain ⟨f, hf, hfc⟩ := exists_colour hG (hcol r' h1 h2) 0
    have hfe : f ≠ e := by rintro rfl; exact hee h1 h2 hf
    obtain ⟨F, hF, hd, hv⟩ := exists_dir hs hΨe ((hmΨ f).2 ⟨hfe, by rw [hfc]; decide⟩) hf
      (t := 1) (.inl rfl)
    have h3 := div_three hs (hG.cubic u) (joins_at hN.mid).1 (joins_at hN.up).1 (joins_at hN.uq).1
      heP heQ hPQ F
    rw [hd, valueAt_zero (hF.1 e fun h ↦ ((hmΨ e).1 h).1 rfl)] at h3
    rcases hpm hF hPΨ (joins_at hN.up).1 with h4 | h4
    · exact .inl ⟨F, hF, hd, h4, f, hf, hfc, hv⟩
    · exact .inr ⟨F, hF, hd, by omega, f, hf, hfc, hv⟩
  -- if `p'` is on another circuit than `v`, both choices of `r'` give a pair in `𝒜`
  have hA2 : ∀ p', p' ≠ u → p' ≠ v → ¬ FConn G Φ v p' → A p' r eR ∧ A p' s eS := by
    intro p' h1 h2 hno
    obtain ⟨f, hf, hfc⟩ := exists_colour hG (hcol p' h1 h2) 1
    have hfe : f ≠ e := by rintro rfl; exact hee h1 h2 hf
    have hno' : ∀ {r' a}, G.Joins a v r' → a ∈ Φ → ¬ FConn G Φ p' r' := fun hja ha h ↦
      hno (.trans (.single ⟨_, ha, hja⟩) (Iso.FConn.symm h))
    have hfΦ := (hmΦ f).2 ⟨hfe, by rw [hfc]; decide⟩
    obtain ⟨U, hU, hd, h3, h4⟩ := exists_dir_two hs hΦe hfΦ hRΦ hf (joins_at hN.vr).2
      (hno' hN.vr hRΦ) (t := -1) (t' := 1) (.inr rfl) (.inl rfl)
    obtain ⟨U', hU', hd', h3', h4'⟩ := exists_dir_two hs hΦe hfΦ hSΦ hf (joins_at hN.vs).2
      (hno' hN.vs hSΦ) (t := -1) (t' := 1) (.inr rfl) (.inl rfl)
    exact ⟨⟨U, hU, hd, h4, f, hf, hfc, h3⟩, U', hU', hd', h4', f, hf, hfc, h3'⟩
  -- the four pairs
  have hpr' : A p r eR → B r eP → False := hdisj hN hcP hcQ hcR hcS
  have hps' : A p s eS → B s eP → False := hdisj (q' := q) (s' := r) (b := eQ) (b' := eR)
    ⟨hN.mid, hN.up, hN.uq, hN.vs, hN.vr, hN.neP, hN.neQ, hN.neS, hN.neR, hN.nePQ, hN.neRS.symm⟩
    hcP hcQ hcS hcR
  have hqr' : A q r eR → B r eQ → False := hdisj (q' := p) (s' := s) (b := eP) (b' := eS)
    ⟨hN.mid, hN.uq, hN.up, hN.vr, hN.vs, hN.neQ, hN.neP, hN.neR, hN.neS, hN.nePQ.symm, hN.neRS⟩
    hcQ hcP hcR hcS
  have hqs' : A q s eS → B s eQ → False := hdisj (q' := p) (s' := r) (b := eP) (b' := eR)
    ⟨hN.mid, hN.uq, hN.up, hN.vs, hN.vr, hN.neQ, hN.neP, hN.neS, hN.neR, hN.nePQ.symm,
      hN.neRS.symm⟩ hcQ hcP hcS hcR
  have hBr := hB r (Ne.symm hur) (Ne.symm hvr)
  have hBs := hB s (Ne.symm hus) (Ne.symm hvs)
  have hpv : FConn G Φ v p := by
    by_contra hno
    have h1 := hA2 p (Ne.symm hup) (Ne.symm hvp) hno
    have h2 := hA q (Ne.symm huq) (Ne.symm hvq)
    exact h2.elim (fun h ↦ hBr.elim (hpr' h1.1) (hqr' h)) fun h ↦ hBs.elim (hps' h1.2) (hqs' h)
  have hqv : FConn G Φ v q := by
    by_contra hno
    have h1 := hA2 q (Ne.symm huq) (Ne.symm hvq) hno
    have h2 := hA p (Ne.symm hup) (Ne.symm hvp)
    exact h2.elim (fun h ↦ hBr.elim (hpr' h) (hqr' h1.1)) fun h ↦ hBs.elim (hps' h) (hqs' h1.2)
  -- parity of the components, by the edges of colour `Z`
  have hZdeg : ∀ x, x ≠ u → x ≠ v →
      G.degreeIn (Finset.univ.filter fun f ↦ f ≠ e ∧ c f = 2) x = 1 := by
    intro x h1 h2
    obtain ⟨f, hf, hfc⟩ := exists_colour hG (hcol x h1 h2) 2
    rw [degreeIn_eq hs, Finset.card_eq_one]
    refine ⟨f, ?_⟩
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, mem_inc,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, h3⟩, h4⟩
      by_contra hne
      exact hcol x h1 h2 g f hne h4 hf (h3.trans hfc.symm)
    · rintro rfl
      exact ⟨⟨by rintro rfl; exact hee h1 h2 hf, hfc⟩, hf⟩
  have hZv : G.degreeIn (Finset.univ.filter fun f ↦ f ≠ e ∧ c f = 2) v = 0 := by
    rw [degreeIn_eq hs, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, mem_inc] at hf
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf
    rcases (hatv f).1 h3 with rfl | rfl | rfl
    · exact h1 rfl
    · rw [hcR] at h2; revert h2; decide
    · rw [hcS] at h2; revert h2; decide
  refine ⟨Φ, comp G Φ v, central_of hs huv hΦ.1 hΦ.2 (fun f hf ↦ (hmΦ f).2 ?_) hZv hZdeg
    fun f a hf ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨hf.1, by rw [hf.2]; decide⟩
  · rcases (hatu f).1 (joins_at hf).1 with rfl | rfl | rfl
    · rw [joins_other hf hN.mid]; exact .refl
    · rw [joins_other hf hN.up]; exact hpv
    · rw [joins_other hf hN.uq]; exact hqv

end Oc
end FrankNonStrong
end GraphPuzzles
