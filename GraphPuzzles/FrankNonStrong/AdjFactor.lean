module

public import GraphPuzzles.FrankNonStrong.AdjCriterion
public import GraphPuzzles.FiveFlowOddness.IsoBasic

@[expose] public section

/-!
# Section 7: colourings from 2-factors

A circuit of an edge set is coloured alternately along a reading (`circuit_colour`), and a 2-factor
of a shore gives a colouring of the shore, if every odd circuit has a deleted vertex
(`factor_colouring`).
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Adj

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation FrankPermutation.FMarks

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem at_of_mem_comp {Φ : Finset E} {f : E} (hf : f ∈ Φ) {w : V} (hw : AtVertex G f w) :
    comp G Φ (G.endAt f 0) = comp G Φ w := by
  refine Iso.comp_eq_of_mem (Iso.mem_comp.2 ?_)
  rcases at_iff.1 hw with h | h
  · rw [h]; exact .refl
  · exact .single ⟨f, hf, .inr ⟨rfl, h⟩⟩

theorem self_mem_comp (Φ : Finset E) (w : V) : w ∈ comp G Φ w := Iso.mem_comp.2 .refl

theorem comp_mem (Φ : Finset E) (w : V) : comp G Φ w ∈ comps G Φ :=
  Finset.mem_image_of_mem _ (Finset.mem_univ w)

theorem comp_of_mem {Φ : Finset E} {K : Finset V} (hK : K ∈ comps G Φ) {w : V} (hw : w ∈ K) :
    K = comp G Φ w := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
  exact (Iso.comp_eq_of_mem hw).symm

/-- The edges of a circuit are coloured alternately, beginning at `m`; at `m` itself the two colours
are different if the circuit is even. -/
theorem circuit_colour (hRd : ReadingStatement.{u, v}) (hs : G.IsSimple) {Φ : Finset E}
    {R : Finset V} (hR : R ∈ comps G Φ) (h2 : ∀ w ∈ R, G.degreeIn Φ w = 2) {m : V} (hm : m ∈ R) :
    ∃ κ : E → Bool, ∀ w ∈ R, (w ≠ m ∨ Even R.card) → ∀ f ∈ Φ, ∀ g ∈ Φ, f ≠ g →
      AtVertex G f w → AtVertex G g w → κ f ≠ κ g := by
  classical
  obtain ⟨h3, hex, hall⟩ := hRd V E G Φ R hs hR h2
  obtain ⟨f0, hf0, i0, hi0⟩ := (Iso.degreeIn_pos G (S := Φ) (w := m)).1 (by rw [h2 m hm]; norm_num)
  obtain ⟨x0, hx0⟩ := joins_of_at (G := G) ⟨i0, hi0⟩
  obtain ⟨r, hr, hr0, -⟩ := hex m hm f0 hf0 x0 hx0
  obtain ⟨hinj, -, -, -, hnext⟩ := hall r hr
  have key : ∀ j < R.card, ∀ f, G.Joins f (r j) (r (j + 1)) →
      ((∃ i < R.card, Even i ∧ G.Joins f (r i) (r (i + 1))) ↔ Even j) := by
    intro j hj f hf
    constructor
    · rintro ⟨i, hi, hev, hf'⟩
      have h4 := (at_joins hf').1 (at_left hf)
      rcases h4 with h4 | h4
      · rw [hinj, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at h4
        rwa [h4]
      · exfalso
        have h5 : r i = r (j + 1) := by
          rcases (at_joins hf).1 (at_left hf') with h5 | h5
          · exact absurd (h5.trans h4) (joins_ne hs hf')
          · exact h5
        rw [hinj] at h4 h5
        have h6 : j ≡ j + 2 [MOD R.card] :=
          Nat.ModEq.trans h4 (Nat.ModEq.add_right 1 h5)
        have h7 := (Nat.modEq_iff_dvd' (by omega)).1 h6
        have := Nat.le_of_dvd (by omega) h7
        omega
    · exact fun h ↦ ⟨j, hj, h, hf⟩
  refine ⟨fun f ↦ decide (∃ i < R.card, Even i ∧ G.Joins f (r i) (r (i + 1))), ?_⟩
  intro w hw hwm f hf g hg hfg hfw hgw
  rw [← hr.image, Finset.mem_image] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  rw [Finset.mem_range] at hj
  -- the index before `j`
  obtain ⟨j', hj', hjj, hpar⟩ : ∃ j' < R.card, (j + (R.card - 1)) % R.card = j' ∧
      (Even j' ↔ ¬ Even j) ∧ r (j' + 1) = r j := by
    by_cases h0 : j = 0
    · subst h0
      have hev : Even R.card := hwm.resolve_left fun h ↦ h hr0
      refine ⟨R.card - 1, by omega, by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega), ?_, ?_⟩
      · rw [Nat.even_iff] at *; rw [Nat.even_iff]; omega
      · rw [hinj, Nat.sub_add_cancel (by omega)]; simp
    · refine ⟨j - 1, by omega, ?_, ?_, by rw [Nat.sub_add_cancel (by omega)]⟩
      · rw [show j + (R.card - 1) = (j - 1) + R.card by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.even_iff, Nat.even_iff]; omega
  obtain ⟨hpar, hback⟩ := hpar
  have hprev : r (j + (R.card - 1)) = r j' := by
    rw [hinj, hjj, Nat.mod_eq_of_lt hj']
  have hcase : ∀ f ∈ Φ, AtVertex G f (r j) →
      G.Joins f (r j) (r (j + 1)) ∨ G.Joins f (r j') (r (j' + 1)) := by
    intro f hf hfw
    obtain ⟨x, hx⟩ := joins_of_at hfw
    rcases hnext j f hf x hx with h | h
    · exact .inl (h ▸ hx)
    · rw [hprev] at h
      right
      rw [hback, ← h]
      exact joins_symm hx
  have hne : ∀ {f g}, G.Joins f (r j) (r (j + 1)) → G.Joins g (r j') (r (j' + 1)) →
      decide (∃ i < R.card, Even i ∧ G.Joins f (r i) (r (i + 1))) ≠
        decide (∃ i < R.card, Even i ∧ G.Joins g (r i) (r (i + 1))) := by
    intro f g h1 h2 h3
    rw [decide_eq_decide, key j hj f h1, key j' hj' g h2, hpar] at h3
    exact iff_not_self h3
  rcases hcase f hf hfw with h1 | h1 <;> rcases hcase g hg hgw with h2 | h2
  · exact absurd (joins_inj hs h1 h2) hfg
  · exact hne h1 h2
  · exact (hne h2 h1).symm
  · exact absurd (joins_inj hs h1 h2) hfg

/-- An edge set of degree two outside `T`, whose odd circuits meet `T`, gives a colouring of
`G - T`. -/
theorem factor_colouring (hRd : ReadingStatement.{u, v}) (hG : IsSnark G) {Φ : Finset E}
    {T : Finset V} (h2 : ∀ w, w ∉ T → G.degreeIn Φ w = 2)
    (hK : ∀ K ∈ comps G Φ, ((∀ w ∈ K, G.degreeIn Φ w = 2) ∧ (Odd K.card → ∃ t ∈ K, t ∈ T)) ∨
      K ⊆ T) : ∃ c, IsShoreColouring G Tᶜ c := by
  classical
  have hs := hG.simple
  have h : ∀ K : Finset V, ∃ κ : E → Bool, K ∈ comps G Φ → ∀ w ∈ K, w ∉ T → ∀ f ∈ Φ, ∀ g ∈ Φ,
      f ≠ g → AtVertex G f w → AtVertex G g w → κ f ≠ κ g := by
    intro K
    by_cases hKc : K ∈ comps G Φ
    · rcases hK K hKc with ⟨h3, h4⟩ | h3
      · by_cases hodd : Odd K.card
        · obtain ⟨t, htK, htT⟩ := h4 hodd
          obtain ⟨κ, hκ⟩ := circuit_colour hRd hs hKc h3 htK
          exact ⟨κ, fun _ w hw hwT ↦ hκ w hw (.inl fun h ↦ hwT (h ▸ htT))⟩
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hKc
          obtain ⟨κ, hκ⟩ := circuit_colour hRd hs hKc h3 (self_mem_comp Φ a)
          exact ⟨κ, fun _ w hw _ ↦ hκ w hw (.inr (Nat.not_odd_iff_even.1 hodd))⟩
      · exact ⟨fun _ ↦ true, fun _ w hw hwT ↦ absurd (h3 hw) hwT⟩
    · exact ⟨fun _ ↦ true, fun h ↦ absurd h hKc⟩
  choose κ hκ using h
  let c : E → Fin 3 := fun f ↦ if Meets G Tᶜ f ∧ f ∈ Φ then
    (if κ (comp G Φ (G.endAt f 0)) f = true then 1 else 2) else 0
  refine ⟨c, fun w hw f g hfg hf hg ↦ ?_, fun f hf ↦ by simp [c, hf]⟩
  have hwT : w ∉ T := Finset.mem_compl.1 hw
  have hfm : Meets G Tᶜ f := meets_of_at hf hw
  have hgm : Meets G Tᶜ g := meets_of_at hg hw
  by_cases hfΦ : f ∈ Φ <;> by_cases hgΦ : g ∈ Φ
  · have h3 := hκ _ (comp_mem Φ w) w (self_mem_comp Φ w) hwT f hfΦ g hgΦ hfg hf hg
    simp only [c, hfm, hgm, hfΦ, hgΦ, and_self, ↓reduceIte, at_of_mem_comp hfΦ hf,
      at_of_mem_comp hgΦ hg]
    have h4 : ∀ a b : Bool, a ≠ b →
        (if a = true then (1 : Fin 3) else 2) ≠ if b = true then 1 else 2 := by decide
    exact h4 _ _ h3
  · simp only [c, hfm, hfΦ, hgΦ, and_self, and_false, ↓reduceIte]
    split_ifs <;> decide
  · simp only [c, hgm, hfΦ, hgΦ, and_self, and_false, ↓reduceIte]
    split_ifs <;> decide
  · exfalso
    obtain ⟨a, b, d, h⟩ := exists_star hs (hG.cubic w)
    have h3 := h2 w hwT
    rw [h.degreeIn hs] at h3
    rcases h.only f hf with rfl | rfl | rfl <;> rcases h.only g hg with rfl | rfl | rfl <;>
      first
      | exact hfg rfl
      | (simp only [hfΦ, hgΦ, ↓reduceIte] at h3; split_ifs at h3; omega)

/-- One direction of Lemma 7.1. -/
theorem critical_of_factor (hRd : ReadingStatement.{u, v}) (hr : ColourRestrictStatement.{u, v})
    (hG : IsSnark G) {e : E} {F : Finset E} (hF : IsTwoFactor G F) {Cu Cv : Finset V}
    (ho : oddComponents G F = {Cu, Cv}) (hu : G.endAt e 0 ∈ Cu) (hv : G.endAt e 1 ∈ Cv) :
    IsCriticalEdge G e := by
  refine (critical_iff hr hG (.inl ⟨rfl, rfl⟩)).2 (factor_colouring hRd hG (fun w _ ↦ hF w)
    fun K hK ↦ .inl ⟨fun w _ ↦ hF w, fun hodd ↦ ?_⟩)
  have h : K ∈ oddComponents G F := Finset.mem_filter.2 ⟨hK, hodd⟩
  rw [ho, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  exacts [⟨_, hu, by simp⟩, ⟨_, hv, by simp⟩]

/-! ### The 2-factor of a critical edge -/

variable {e : E} {u v p q r s : V} {eP eQ eR eS : E}

/-- The edges of colours `X` and `Y` without `e`. -/
def xyEdges (e : E) (c : E → Fin 3) (X Y : Fin 3) : Finset E :=
  Finset.univ.filter fun f ↦ f ≠ e ∧ (c f = X ∨ c f = Y)

/-- A union of components of the `XY`-edges has an even number of vertices other than `u`, `v`. -/
theorem even_part (hPa : ParityStatement.{u, v}) (hG : IsSnark G)
    (hN : EdgeNbhd G e u v p q r s eP eQ eR eS) {X Y : Fin 3} (hXY : X ≠ Y) {c : E → Fin 3}
    (hc : IsShoreColouring G ({u, v} : Finset V)ᶜ c) (hP : c eP = X) (hQ : c eQ = X)
    (hR : c eR = X) (hS : c eS = X) {K : Finset V}
    (hK : ∀ f ∈ xyEdges e c X Y, ¬ Crosses G K f) : (K \ {u, v}).card % 2 = 0 := by
  have hsub : K \ {u, v} ⊆ ({u, v} : Finset V)ᶜ := fun x hx ↦
    Finset.mem_compl.2 (Finset.mem_sdiff.1 hx).2
  have h := hPa V E G _ _ hG.cubic hG.simple (cutDown_shore hc hsub) Y
  rw [← h, Finset.card_eq_zero.2]
  refine Finset.filter_eq_empty_iff.2 fun f hf hfY ↦ ?_
  have hcr := mem_ports.1 hf
  have hm : Meets G (K \ {u, v}) f := by
    rcases hcr with h | h
    exacts [.inl h.1, .inr h.2]
  rw [cutDown_of c hm] at hfY
  have hne : f ≠ e := by
    rintro rfl
    exact Nbhd.not_meets hN (hm.imp (hsub ·) (hsub ·))
  have hin := Nbhd.inside hG hN hne (by rintro rfl; exact hXY (hP.symm.trans hfY))
    (by rintro rfl; exact hXY (hQ.symm.trans hfY)) (by rintro rfl; exact hXY (hR.symm.trans hfY))
    (by rintro rfl; exact hXY (hS.symm.trans hfY))
  refine hK f (by simp [xyEdges, hne, hfY]) ?_
  have h0 := Finset.mem_compl.1 hin.1
  have h1 := Finset.mem_compl.1 hin.2
  unfold Crosses at hcr ⊢
  simp only [Finset.mem_sdiff, h0, h1, not_false_eq_true, and_true] at hcr
  exact hcr

/-- The component of `u` does not contain `v`. -/
theorem not_conn (hK : KempeStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G)
    (hN : EdgeNbhd G e u v p q r s eP eQ eR eS) (hcrit : IsCriticalEdge G e) {X Y : Fin 3}
    (hXY : X ≠ Y) {c : E → Fin 3} (hc : IsShoreColouring G ({u, v} : Finset V)ᶜ c)
    (hP : c eP = X) : ¬ FConn G (xyEdges e c X Y) u v := by
  have hF := Nbhd.facts hCr hG hN
  obtain ⟨hPQ, hPR, hPS⟩ := pathPQ hK hCr hG hN hcrit hc hXY hP
  have hU := Nbhd.starU hG hN
  have hV := Nbhd.starV hG hN
  have key : ∀ w, FConn G (xyEdges e c X Y) u w → w = u ∨ (w ∈ ({u, v} : Finset V)ᶜ ∧
      ∃ f, (c f = X ∨ c f = Y) ∧ AtVertex G f w ∧
        SameKempe G ({u, v} : Finset V)ᶜ c X Y eP f) := by
    intro w h
    induction h with
    | refl => exact .inl rfl
    | @tail b z _ hbz ih =>
      obtain ⟨g, hg, hj⟩ := hbz
      change G.Joins g b z at hj
      obtain ⟨-, hge, hgc⟩ := Finset.mem_filter.1 hg
      rcases ih with rfl | ⟨hb, f, hf, hfb, hPf⟩
      · right
        rcases hU.only g (at_left hj) with h | h | h
        · exact absurd h hge
        · subst h
          have hz : z = p := ((at_joins hN.up).1 (at_right hj)).resolve_left
            (joins_ne hG.simple hj).symm
          exact ⟨hz ▸ hF.hp, g, hgc, at_right hj, .refl⟩
        · subst h
          have hz : z = q := ((at_joins hN.uq).1 (at_right hj)).resolve_left
            (joins_ne hG.simple hj).symm
          exact ⟨hz ▸ hF.hq, g, hgc, at_right hj, hPQ⟩
      · have hPg : SameKempe G ({u, v} : Finset V)ᶜ c X Y eP g :=
          hPf.tail ⟨hf, hgc, b, hb, hfb, at_left hj⟩
        by_cases hzu : z = u
        · exact .inl hzu
        by_cases hzv : z = v
        · subst hzv
          rcases hV.only g (at_right hj) with h | h | h
          · exact absurd h hge
          · exact absurd (h ▸ hPg) hPR
          · exact absurd (h ▸ hPg) hPS
        · exact .inr ⟨Nbhd.mem_compl.2 ⟨hzu, hzv⟩, g, hgc, at_right hj, hPg⟩
  intro h
  rcases key v h with h | ⟨h, -⟩
  · exact joins_ne hG.simple hN.mid h.symm
  · exact hF.hv h

/-- The other direction of Lemma 7.1. -/
theorem factor_of_critical (hb : SnarkBasicStatement.{u, v}) (hPa : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hCr : CriticalEdgeStatement.{u, v}) (hG : IsSnark G) {e : E}
    (hcrit : IsCriticalEdge G e) : ∃ F : Finset E, IsTwoFactor G F ∧ ∃ Cu Cv : Finset V, Cu ≠ Cv ∧
      oddComponents G F = {Cu, Cv} ∧ G.endAt e 0 ∈ Cu ∧ G.endAt e 1 ∈ Cv := by
  obtain ⟨p, q, r, s, eP, eQ, eR, eS, hN, -⟩ :=
    ((hb V E G).2 hG).2.2.2.1 e (G.endAt e 0) (G.endAt e 1) (.inl ⟨rfl, rfl⟩)
  generalize G.endAt e 0 = u at hN ⊢
  generalize G.endAt e 1 = v at hN ⊢
  have hs := hG.simple
  have huv := joins_ne hs hN.mid
  have hXY : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨c, hc, hP, hQ, hR, hS⟩ :=
    (((hCr V E G hG e u v p q r s eP eQ eR eS hN).2 hcrit).2 0 1 hXY).1
  have hU := Nbhd.starU hG hN
  have hV := Nbhd.starV hG hN
  have hnc := not_conn hK hCr hG hN hcrit hXY hc hP
  set F := xyEdges e c 0 1 with hF
  have hmem : ∀ f, f ∈ F ↔ f ≠ e ∧ (c f = 0 ∨ c f = 1) := fun f ↦ by simp [F, xyEdges]
  have h2 : IsTwoFactor G F := by
    intro w
    by_cases hwu : w = u
    · rw [hwu, hU.degreeIn hs]
      simp [hmem, hN.neP, hN.neQ, hP, hQ]
    by_cases hwv : w = v
    · rw [hwv, hV.degreeIn hs]
      simp [hmem, hN.neR, hN.neS, hR, hS]
    · have hw : w ∈ ({u, v} : Finset V)ᶜ := Nbhd.mem_compl.2 ⟨hwu, hwv⟩
      obtain ⟨a, b, d, h, ha, hb', hd⟩ := cstar hG hc hw hXY
        (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
      have hne : ∀ f, AtVertex G f w → f ≠ e := fun f h h' ↦
        Nbhd.not_meets hN (h' ▸ meets_of_at h hw)
      rw [h.degreeIn hs]
      simp [hmem, hne a h.atA, hne b h.atB, ha, hb', hd]
  have hev : ∀ w, (comp G F w \ {u, v}).card % 2 = 0 := fun w ↦
    even_part hPa hG hN hXY hc hP hQ hR hS fun f hf ↦ Iso.not_crosses_comp w hf
  have hcard : ∀ w, (comp G F w).card =
      (comp G F w \ {u, v}).card + (comp G F w ∩ {u, v}).card := fun w ↦
    (Finset.card_sdiff_add_card_inter _ _).symm
  have hvu : v ∉ comp G F u := fun h ↦ hnc (Iso.mem_comp.1 h)
  have huv' : u ∉ comp G F v := fun h ↦ hnc (Iso.FConn.symm (Iso.mem_comp.1 h))
  have iu : comp G F u ∩ {u, v} = {u} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      exacts [rfl, absurd h hvu]
    · rintro rfl; exact ⟨self_mem_comp F _, .inl rfl⟩
  have iv : comp G F v ∩ {u, v} = {v} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl⟩
      exacts [absurd h huv', rfl]
    · rintro rfl; exact ⟨self_mem_comp F _, .inr rfl⟩
  have ou : Odd (comp G F u).card := by
    rw [Nat.odd_iff, hcard, iu, Finset.card_singleton]; have := hev u; omega
  have ov' : Odd (comp G F v).card := by
    rw [Nat.odd_iff, hcard, iv, Finset.card_singleton]; have := hev v; omega
  refine ⟨F, h2, comp G F u, comp G F v, fun h ↦ hvu (h ▸ self_mem_comp F v), ?_,
    self_mem_comp F u, self_mem_comp F v⟩
  ext K
  simp only [oddComponents, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hK', hodd⟩
    by_cases h1 : u ∈ K
    · exact .inl (comp_of_mem hK' h1)
    by_cases h3 : v ∈ K
    · exact .inr (comp_of_mem hK' h3)
    exfalso
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK'
    have h4 : comp G F a ∩ {u, v} = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      rintro ⟨h, rfl | rfl⟩
      exacts [h1 h, h3 h]
    rw [Nat.odd_iff, hcard, h4, Finset.card_empty] at hodd
    have := hev a
    omega
  · rintro (rfl | rfl)
    exacts [⟨comp_mem F u, ou⟩, ⟨comp_mem F v, ov'⟩]

end Adj
end FrankNonStrong
end GraphPuzzles
