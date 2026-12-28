module

public import GraphPuzzles.FrankNonStrong.OcMark
public import GraphPuzzles.FiveFlowOddness.FrameMain

@[expose] public section

/-! # Section 4, Lemma 4.5: the lengths of the gaps -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V} {T₀ : Finset E}

/-- The perfect matchings of the even circuits exist. -/
theorem exists_even (hG : IsSnark G) (hc : IsCentralPair G w Φ R) :
    ∃ T₀, IsEvenMatching G w Φ R T₀ := by
  have hs := hG.simple
  obtain ⟨N, hN⟩ := Frame.frameExistsStatement V E G hs.loopless Φ fun x ↦ by
    by_cases h : x = w
    · exact .inl (h ▸ hc.zero)
    · exact .inr (hc.two x h)
  have hR : ∀ x ∈ R, comp G Φ x = R := fun x hx ↦ by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (central_mem hc).1
    rw [← hy] at hx ⊢
    exact Iso.comp_eq_of_mem hx
  refine ⟨N.filter fun e ↦ ¬ Meets G R e, fun e he ↦ hN.sub (Finset.mem_filter.1 he).1, ?_, ?_⟩
  · intro x hx
    rw [degreeIn_eq hs, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 he
    refine (Finset.mem_filter.1 h1).2 ?_
    rcases at_iff.1 (mem_inc.1 h2) with h | h
    · exact .inl (h ▸ hx)
    · exact .inr (h ▸ hx)
  · intro x hxR hxw
    have hdeg : ∀ y ∈ comp G Φ x, G.degreeIn (N.filter fun e ↦ ¬ Meets G R e) y =
        G.degreeIn N y := by
      intro y hy
      rw [degreeIn_eq hs, degreeIn_eq hs]
      congr 1
      ext e
      simp only [Finset.mem_inter, Finset.mem_filter, mem_inc]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun hm ↦ hxR ?_⟩, h.2⟩⟩
      have hcomp : comp G Φ y = comp G Φ x := Iso.comp_eq_of_mem hy
      have hz : ∃ z ∈ R, AtVertex G e z := by
        rcases hm with hm | hm
        · exact ⟨_, hm, 0, rfl⟩
        · exact ⟨_, hm, 1, rfl⟩
      obtain ⟨z, hz, hez⟩ := hz
      have h1 : z ∈ comp G Φ y := by
        by_cases hyz : y = z
        · subst hyz; exact Iso.mem_comp.2 .refl
        · exact Iso.mem_comp.2 (.single ⟨e, hN.sub h.1, joins_of_at hyz h.2 hez⟩)
      have h2 := hR z hz
      rw [Iso.comp_eq_of_mem h1, hcomp] at h2
      rw [← h2]
      exact Iso.mem_comp.2 .refl
    rw [hdeg x (Iso.mem_comp.2 .refl)]
    by_contra hne
    have hx0 : G.degreeIn N x = 0 := by have := hN.matching x; omega
    -- the component of `x` is even, but `N` misses only `x` in it
    have heven := even_sum_degreeIn N (comp G Φ x)
      fun e he ↦ Iso.not_crosses_comp x (hN.sub he)
    have hsum : ∑ y ∈ comp G Φ x, G.degreeIn N y = ((comp G Φ x).erase x).card := by
      rw [← Finset.add_sum_erase _ _ (Iso.mem_comp.2 .refl), hx0, zero_add, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hy
      have h3 := hN.matching y
      have h4 : G.degreeIn N y ≠ 0 := fun h4 ↦ h1 (hN.one x y hx0 h4 (Iso.mem_comp.1 h2)).symm
      omega
    rw [hsum, Finset.card_erase_of_mem (Iso.mem_comp.2 .refl)] at heven
    have hpos : 0 < (comp G Φ x).card := Finset.card_pos.2 ⟨x, Iso.mem_comp.2 .refl⟩
    have hodd : comp G Φ x ∈ oddComponents G Φ := by
      simp only [oddComponents, comps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨⟨x, rfl⟩, ?_⟩
      obtain ⟨k, hk⟩ := heven
      exact ⟨k, by omega⟩
    rw [hc.odd, Finset.mem_insert, Finset.mem_singleton] at hodd
    have hxx : x ∈ comp G Φ x := Iso.mem_comp.2 .refl
    rcases hodd with h | h <;> rw [h] at hxx
    · exact hxw (Finset.mem_singleton.1 hxx)
    · exact hxR hxx

/-- The map of `D_0` exists. -/
theorem exists_chordMap (hG : IsSnark G) (hc : IsCentralPair G w Φ R)
    (h0 : IsEvenMatching G w Φ R T₀) : ∃ D : V → V, IsChordMap G w Φ R T₀ D := by
  classical
  have hs := hG.simple
  have key : ∀ x ∈ R, ¬ IsAnchor G w x → ∃ y, y ∈ R ∧ y ≠ x ∧
      FConn G (chordSet G w Φ ∪ T₀) x y := by
    intro x hx hxa
    by_contra hno
    push Not at hno
    have heven := even_sum_degreeIn (chordSet G w Φ ∪ T₀) (comp G (chordSet G w Φ ∪ T₀) x)
      fun e he ↦ Iso.not_crosses_comp x he
    have hdis : Disjoint (chordSet G w Φ) T₀ := by
      rw [Finset.disjoint_left]
      exact fun e h1 h2 ↦ (mem_chord.1 h1).1 (h0.sub h2)
    have h1 : G.degreeIn (chordSet G w Φ ∪ T₀) x = 1 := by
      rw [Iso.degreeIn_union G hdis, deg_chord hG hc (ne_of_mem hc hx) hxa, h0.zero x hx]
    rw [← Finset.add_sum_erase _ _ (Iso.mem_comp.2 .refl), h1, Finset.sum_congr rfl
      (g := fun _ ↦ 2)] at heven
    · rw [Finset.sum_const, smul_eq_mul] at heven
      obtain ⟨k, hk⟩ := heven
      omega
    · intro y hy
      obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hy
      have h3 := Iso.mem_comp.1 h3
      have hyR : y ∉ R := fun h ↦ hno y h h2 h3
      have hya := (conn_nonanchor hG hc h0 h3 h2.symm).2
      have hyw : y ≠ w := by
        rcases Relation.ReflTransGen.cases_tail h3 with h | ⟨z, -, ⟨e, he, hz⟩⟩
        · exact absurd h h2
        · exact (end_chord hG hc h0 he (joins_at hz).2).1
      rw [Iso.degreeIn_union G hdis, deg_chord hG hc hyw hya, h0.one y hyR hyw]
  choose! f hf using key
  refine ⟨fun x ↦ if IsAnchor G w x then x else f x, fun x hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    exact hf x hx h

/-- Two anchors of odd rank with respect to the third anchor give a Frank pair. -/
theorem two_odd (hcon : ContactStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (hc : IsCentralPair G w Φ R) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    (ha : IsAnchor G w (r 0)) {i j : ℕ} (hi : i < R.card) (hj : j < R.card) (hij : i ≠ j)
    (hi' : i % 2 = 1) (hj' : j % 2 = 1) (hai : IsAnchor G w (r i)) (haj : IsAnchor G w (r j))
    (hall : ∀ a, IsAnchor G w a → a = r 0 ∨ a = r i ∨ a = r j) : HasPair G := by
  have h3 := hy.three
  have hodd := hy.odd
  obtain ⟨T₀, h0⟩ := exists_even hG hc
  obtain ⟨D, hD⟩ := exists_chordMap hG hc h0
  obtain ⟨T, hT⟩ := exists_mark hy
  obtain ⟨hTi, hT0, hT0'⟩ := mark_facts hr hy hT
  have hinv := chordMap_inv hG hc h0 hD
  have hmem := reading_mem hr (by omega)
  have hne : r i ≠ r j := fun h ↦ hij (hy.inj hi hj h)
  have hi0 : r i ≠ r 0 := fun h ↦ by have := hy.inj hi (by omega) h; omega
  have hj0 : r j ≠ r 0 := fun h ↦ by have := hy.inj hj (by omega) h; omega
  obtain ⟨hJ, hJ'⟩ := gapMap_inv (A := IsAnchor G w) (hmem i) (hmem j) hne hai haj hinv
  have hJ0 : gapMap D (r i) (r j) (r 0) = r 0 := (hJ' _ (hmem 0)).2 ⟨ha, hi0.symm, hj0.symm⟩
  have hY : ∀ {x}, x ∈ R.erase (r 0) → x ≠ r 0 ∧ x ∈ R := fun h ↦ Finset.mem_erase.1 h
  obtain ⟨τ, hτ0, hτ⟩ := exists_alt_at (Y := R.erase (r 0)) (D := gapMap D (r i) (r j)) (T := T)
    (fun x hx ↦ ⟨Finset.mem_erase.2 ⟨fun h ↦ (hY hx).1 (by
      rw [← (hJ x (hY hx).2).2, h, hJ0]), (hJ x (hY hx).2).1⟩, (hJ x (hY hx).2).2⟩)
    (fun x hx ↦ ⟨Finset.mem_erase.2 ⟨fun h ↦ (hY hx).1 (by
      rw [← (hTi x (hY hx).2).2, h, hT0]), (hTi x (hY hx).2).1⟩, (hTi x (hY hx).2).2⟩)
    (fun x hx h ↦ by
      obtain ⟨h1, h2, h4⟩ := (hJ' x (hY hx).2).1 h
      rcases hall x h1 with h | h | h
      · exact (hY hx).1 h
      · exact h2 h
      · exact h4 h)
    (fun x hx h ↦ (hY hx).1 (hT0' x (hY hx).2 h)) (r (R.card - 1)) false
  let τ' : V → Bool := fun x ↦ if x = r 0 then true else τ x
  have hτ' : ∀ x, x ≠ r 0 → τ' x = τ x := fun x h ↦ by simp [τ', h]
  have hopp : τ (r j) = !τ (r i) := by
    have := (hτ (r i) (Finset.mem_erase.2 ⟨hi0, hmem i⟩)).1
    simpa [gapMap] using this
  have hτD : ∀ x ∈ R, D x ≠ x → τ' (D x) = !τ' x := by
    intro x hx h
    have hxa : ¬ IsAnchor G w x := (hinv x hx).2.2.not.1 h
    have h1 : x ≠ r 0 := fun h ↦ hxa (h ▸ ha)
    have h2 : D x ≠ r 0 := fun h2 ↦ h1 (by
      rw [← (hinv x hx).2.1, h2, (hinv _ (hmem 0)).2.2.2 ha])
    rw [hτ' _ h1, hτ' _ h2, ← (hτ x (Finset.mem_erase.2 ⟨h1, hx⟩)).1,
      gapMap_other D (fun h ↦ hxa (h ▸ hai) : x ≠ r i) (fun h ↦ hxa (h ▸ haj) : x ≠ r j)]
  have hτT : ∀ x ∈ R, T x ≠ x → τ' (T x) = !τ' x := by
    intro x hx h
    have h1 : x ≠ r 0 := fun h1 ↦ h (h1 ▸ hT0)
    have h2 : T x ≠ r 0 := fun h2 ↦ h1 (by rw [← (hTi x hx).2, h2, hT0])
    rw [hτ' _ h1, hτ' _ h2, ← (hτ x (Finset.mem_erase.2 ⟨h1, hx⟩)).2]
  have hlast : τ' (r (R.card - 1)) = false := by
    rw [hτ' _ (fun h ↦ by have := hy.inj (by omega) (by omega) h; omega), hτ0]
  have hm : τ' (r 0) = true := by simp [τ']
  cases h : τ (r i)
  · rw [h] at hopp
    exact contact_R hcon hG h5 hc h0 hD hr hy hT hτD hτT hm hlast hj hj' haj
      (by rw [hτ' _ hj0, hopp]; rfl) (by omega : 0 < R.card) rfl ha hm hai (by rw [hτ' _ hi0, h])
  · rw [h] at hopp
    exact contact_R hcon hG h5 hc h0 hD hr hy hT hτD hτT hm hlast hi hi' hai
      (by rw [hτ' _ hi0, h]) (by omega : 0 < R.card) rfl ha hm haj (by rw [hτ' _ hj0, hopp]; rfl)

/-- A gap of length `l` and two spokes form a circuit of length `l + 2`. -/
theorem gap_length (hbasic : SnarkBasicStatement.{u, v}) (hG : IsSnark G)
    (hc : IsCentralPair G w Φ R) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r) {l : ℕ}
    (hl : l < R.card) (hl0 : 0 < l) (h1 : IsAnchor G w (r 0)) (h2 : IsAnchor G w (r l)) {g : ℕ}
    (hg : GirthAtLeast G g) : g ≤ l + 2 := by
  classical
  have hs := hG.simple
  have hmem := reading_mem hr (by omega)
  obtain ⟨s, hs0⟩ := h1
  obtain ⟨t, ht⟩ := h2
  let S : Finset V := insert w ((Finset.range (l + 1)).image r)
  have hst : s ≠ t := by
    rintro rfl
    have := hy.inj (by omega) hl (joins_other hs0 ht)
    omega
  have hrS : ∀ i ≤ l, r i ∈ S := fun i hi ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hwS : w ∈ S := Finset.mem_insert_self _ _
  have hin : ∀ {e x y}, G.Joins e x y → x ∈ S → y ∈ S → Inside G S e := by
    rintro e x y (⟨h3, h4⟩ | ⟨h3, h4⟩) hx hy' <;> unfold Inside <;> rw [h3, h4] <;>
      constructor <;> assumption
  have hcyc : HasCycle G S := by
    refine FOrient.hasCycle_of_label G S ⟨w, hwS⟩ (fun e ↦ if e = s then w else if e = t then r l
      else if h : ∃ i < l, G.Joins e (r i) (r (i + 1)) then r h.choose else w) ?_
    intro y hyS
    rcases Finset.mem_insert.1 hyS with rfl | hyS
    · exact ⟨s, by simp, hin hs0 hwS (hrS 0 (by omega))⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hyS
      have hi := Finset.mem_range.1 hi
      by_cases hil : i = l
      · subst hil
        exact ⟨t, by simp [hst.symm], hin ht hwS (hrS _ le_rfl)⟩
      · obtain ⟨e, he, hj⟩ := hr.step i
        have hes : e ≠ s := by rintro rfl; exact not_mem_of_at hs hc (joins_at hs0).1 he
        have het : e ≠ t := by rintro rfl; exact not_mem_of_at hs hc (joins_at ht).1 he
        have hex : ∃ i < l, G.Joins e (r i) (r (i + 1)) := ⟨i, by omega, hj⟩
        refine ⟨e, ?_, hin hj (hrS _ (by omega)) (hrS _ (by omega))⟩
        simp only [hes, het, hex, ↓reduceIte, ↓reduceDIte]
        obtain ⟨h3, h4⟩ := hex.choose_spec
        generalize hex.choose = k at h3 h4
        rcases joins_at_cases h4 (joins_at hj).1 with h | h
        · exact h.symm
        · have h5 := hy.inj (by omega) (by omega) h
          rcases joins_at_cases h4 (joins_at hj).2 with h' | h' <;>
            have h6 := hy.inj (by omega) (by omega) h' <;> omega
  have h3 := ((hbasic V E G).2 hG).2.2.2.2.1 g hg S hcyc
  have h4 : S.card ≤ l + 2 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans (by rw [Finset.card_range])))
  omega

/-- **Lemma 4.5** (`oc:gaps`). -/
theorem gaps (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v})
    (hcon : ContactStatement.{u, v}) : GapsStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hnp w Φ R r hc hr ha
  have hy := cyc_of hread hG.simple hc hr
  have h3 := hy.three
  have hodd := hy.odd
  obtain ⟨β, γ, hβ, hβγ, hγ, hall⟩ := exists_ranks hG hc hr hy ha
  have haβ := (hall β (by omega)).2 (by simp)
  have haγ := (hall γ hγ).2 (by simp)
  have hall' : ∀ a, IsAnchor G w a → a = r 0 ∨ a = r β ∨ a = r γ := by
    rintro a ⟨e, he⟩
    obtain ⟨k, hk, rfl⟩ := reading_exists hr (hc.anchors e a he)
    rcases (hall k hk).1 ⟨e, he⟩ with rfl | rfl | rfl <;> simp
  have hrβ := reading_shift hr hy β
  have hrγ := reading_shift hr hy γ
  have hyβ := cyc_of hread hG.simple hc hrβ
  have hyγ := cyc_of hread hG.simple hc hrγ
  have e1 : r (β + (γ - β)) = r γ := by congr 1; omega
  have e2 : r (β + (R.card - β)) = r 0 := by
    rw [show β + (R.card - β) = 0 + R.card by omega, hr.period]
  have e3 : r (γ + (R.card - γ)) = r 0 := by
    rw [show γ + (R.card - γ) = 0 + R.card by omega, hr.period]
  have e4 : r (γ + (R.card - γ + β)) = r β := by
    rw [show γ + (R.card - γ + β) = β + R.card by omega, hr.period]
  have hpar : β % 2 = 1 ∧ (γ - β) % 2 = 1 ∧ (R.card - γ) % 2 = 1 := by
    by_contra hno
    refine hnp ?_
    have hcases : (β % 2 = 1 ∧ γ % 2 = 1) ∨ ((γ - β) % 2 = 1 ∧ (R.card - β) % 2 = 1) ∨
        ((R.card - γ) % 2 = 1 ∧ (R.card - γ + β) % 2 = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact two_odd hcon hG h5 hc hr hy ha (by omega) hγ (by omega) h1 h2 haβ haγ hall'
    · refine two_odd hcon hG h5 hc hrβ hyβ haβ (i := γ - β) (j := R.card - β) (by omega) (by omega)
        (by omega) h1 h2 (by rwa [e1]) (by rwa [e2]) fun a h ↦ ?_
      rw [e1, e2, Nat.add_zero]
      have := hall' a h
      tauto
    · refine two_odd hcon hG h5 hc hrγ hyγ haγ (i := R.card - γ) (j := R.card - γ + β) (by omega)
        (by omega) (by omega) h1 h2 (by rwa [e3]) (by rwa [e4]) fun a h ↦ ?_
      rw [e3, e4, Nat.add_zero]
      have := hall' a h
      tauto
  have hlen : ∀ g, GirthAtLeast G g → g ≤ β + 2 ∧ g ≤ γ - β + 2 ∧ g ≤ R.card - γ + 2 := fun g hg ↦
    ⟨gap_length hbasic hG hc hr hy (by omega) hβ ha haβ hg,
      gap_length hbasic hG hc hrβ hyβ (by omega) (by omega) haβ (by rwa [e1]) hg,
      gap_length hbasic hG hc hrγ hyγ (by omega) (by omega) haγ (by rwa [e3]) hg⟩
  have h6 := hlen 5 hG.girth
  refine ⟨β, γ, ⟨hβ, hβγ, hγ, hall⟩, Nat.odd_iff.2 hpar.1, Nat.odd_iff.2 hpar.2.1,
    Nat.odd_iff.2 hpar.2.2, by omega, by omega, by omega, fun hg ↦ ?_⟩
  have := hlen 6 hg
  omega

end Oc
end FrankNonStrong
end GraphPuzzles
