module

public import GraphPuzzles.FrankNonStrong.RimSeq

@[expose] public section

/-!
# Transitions of a rim

Lemmas 5.3 and 5.4 of *Graph Puzzles IV.10*.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ}

/-- The map of the matching `T_m` for the mark `r 0`. -/
theorem exists_markMap (c : Ctx G w C r n) : ∃ T : V → V, IsMarkMap n r T := by
  classical
  have h : ∀ x, ∃ y, ∀ j < n, r j = x → y = r (rankPartner j) := by
    intro x
    by_cases hx : ∃ j < n, r j = x
    · obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨_, fun i hi hij ↦ by rw [c.injLt hi hj hij]⟩
    · push Not at hx
      exact ⟨x, fun j hj h ↦ absurd h (hx j hj)⟩
  choose T hT using h
  exact ⟨T, fun j hj ↦ hT (r j) j hj rfl⟩

theorem partner_lt (hn : Odd n) {j : ℕ} (hj : j < n) (h0 : j ≠ 0) :
    rankPartner j < n ∧ rankPartner j ≠ 0 ∧ rankPartner (rankPartner j) = j := by
  obtain ⟨m, rfl⟩ := hn
  by_cases h : j % 2 = 1
  · have h1 : rankPartner j = j + 1 := by simp only [rankPartner, h0, h, ↓reduceIte]
    have h2 : rankPartner (j + 1) = j := by
      simp only [rankPartner, show ¬ j + 1 = 0 by omega, show ¬ (j + 1) % 2 = 1 by omega,
        ↓reduceIte, Nat.add_sub_cancel]
    rw [h1, h2]
    omega
  · have h1 : rankPartner j = j - 1 := by simp only [rankPartner, h0, h, ↓reduceIte]
    have h2 : rankPartner (j - 1) = j := by
      simp only [rankPartner, show ¬ j - 1 = 0 by omega, show (j - 1) % 2 = 1 by omega,
        ↓reduceIte, Nat.sub_add_cancel (show 1 ≤ j by omega)]
    rw [h1, h2]
    omega

/-- The edges of the matching `T_m`. -/
theorem mark_edge (c : Ctx G w C r n) {j : ℕ} (hj : j < n) (h0 : j ≠ 0) :
    ∃ e ∈ markMatching G C (Finset.univ.erase w) r, G.Joins e (r j) (r (rankPartner j)) := by
  have hn := c.odd
  obtain ⟨m, hm⟩ := hn
  unfold rankPartner
  by_cases h : j % 2 = 1
  · obtain ⟨e, he, h1⟩ := c.step j
    refine ⟨e, (c.mem_mark he hj h1).2 (Nat.odd_iff.2 h), ?_⟩
    simpa only [h0, h, ↓reduceIte] using h1
  · obtain ⟨e, he, h1⟩ := c.step (j - 1)
    refine ⟨e, (c.mem_mark he (by omega) h1).2 (Nat.odd_iff.2 (by omega)), ?_⟩
    rw [Nat.sub_add_cancel (by omega)] at h1
    simpa only [h0, h, ↓reduceIte] using joins_symm h1

theorem mark_sub {e : E} {Φ : Finset E} {R : Finset V}
    (h : e ∈ markMatching G Φ R r) : e ∈ Φ ∧ ∃ i, 2 * i + 2 < R.card ∧
      G.Joins e (r (2 * i + 1)) (r (2 * i + 2)) := by
  classical
  unfold markMatching at h
  exact Finset.mem_filter.1 h

theorem mem_chord {e : E} : e ∈ chordSet G w C ↔ ∃ x y, G.Joins e x y ∧ IsMate G w C x y ∧
    e ∉ C := by
  unfold chordSet
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨_, _, joins_self e, ⟨h2, h3, e, h1, joins_self e⟩, h1⟩
  · rintro ⟨x, y, h, ⟨h1, h2, -⟩, h3⟩
    refine ⟨Finset.mem_univ e, h3, ?_, ?_⟩
    · rcases h.endAt_mem 0 with h4 | h4 <;> rw [h4] <;> assumption
    · rcases h.endAt_mem 1 with h4 | h4 <;> rw [h4] <;> assumption

theorem mate_chord {x y : V} (h : IsMate G w C x y) : ∃ e ∈ chordSet G w C, G.Joins e x y := by
  obtain ⟨h1, h2, e, he, hj⟩ := h
  exact ⟨e, mem_chord.2 ⟨x, y, hj, ⟨h1, h2, e, he, hj⟩, he⟩, hj⟩

theorem mem_transition {e : E} : e ∈ transition G w C r ↔ e ∈ chordSet G w C ∨
    e ∈ markMatching G C (Finset.univ.erase w) r ∨ (AtVertex G e w ∧ ¬ G.Joins e w (r 0)) := by
  unfold transition
  simp only [Finset.mem_union, Finset.mem_filter, or_assoc, Finset.mem_univ, true_and]

/-- The gap between the first two anchors. -/
theorem gap_of_ranks (c : Ctx G w C r n) {β γ : ℕ} (h : AnchorRanks G w n r β γ) :
    IsGap G w C (Finset.univ.erase w) r β (r γ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨c.reading, h1, by rw [c.ecard]; omega, (h4 0 c.pos).2 (.inl rfl),
    (h4 β (by omega)).2 (.inr (.inl rfl)), fun i hi hi' ↦ ?_, (h4 γ h3).2 (.inr (.inr rfl)), ?_, ?_⟩
  · rw [h4 i (by omega)]
    omega
  · intro h
    have := c.injLt h3 c.pos h
    omega
  · intro h
    have := c.injLt h3 (by omega) h
    omega

/-- **Lemma 5.3 (i), (ii)** in the form used later: the path `p` of the gap rule for the mark `r 0`,
without its first vertex and with `w` in its place, is a reading of the transition. -/
theorem transition_core (hRule : RimGapRuleStatement.{u, v}) (h5 : NoCyclicCutBelow G 5)
    (hP : ¬ HasPair G) (c : Ctx G w C r n) {β γ : ℕ} (hr : AnchorRanks G w n r β γ) :
    ∃ s : ℕ → V, Ctx G (r 0) (transition G w C r) (fun i ↦ s (i % n)) n ∧ s 0 = w ∧
      s 1 = r β ∧ s (n - 1) = r γ ∧
      markMatching G (transition G w C r) (Finset.univ.erase (r 0)) (fun i ↦ s (i % n)) =
        markMatching G C (Finset.univ.erase w) r ∧
      (∀ l, 0 < l → 2 * l + 1 < n → IsMate G w C (s (2 * l)) (s (2 * l + 1))) ∧
      ∃ t, 0 < 2 * t ∧ 2 * t < n ∧ s (2 * t) = r 1 := by
  have hG := c.snark
  have hs := hG.simple
  have h3 := hG.cubic
  have hn5 := c.five
  obtain ⟨m, hm⟩ := c.odd
  obtain ⟨D, hD⟩ := exists_mateMap hs h3 c.rim
  obtain ⟨T, hT⟩ := exists_markMap c
  have hcard : Fintype.card V - 1 = n := by have := c.card; omega
  have hcard2 : Fintype.card V - 2 = n - 1 := by omega
  obtain ⟨h1, h2, h4, h6⟩ := hr
  have hr : AnchorRanks G w n r β γ := ⟨h1, h2, h4, h6⟩
  have hR := hRule V E G hG h5 hP w C D r β (r γ) c.rim hD (gap_of_ranks c hr) 0 (Nat.zero_le _) T
    (by simpa only [hcard, zero_add] using hT)
  rw [hcard, hcard2] at hR
  obtain ⟨p, hp0, hpa, hpl, -, hpe⟩ := hR
  unfold IsAltPath at hpa
  rw [c.ecard] at hpa
  obtain ⟨him, hpD, hpT⟩ := hpa
  have hne0 : r β ≠ r 0 := fun h ↦ by have := c.injLt (by omega) c.pos h; omega
  have hpinj : ∀ i < n, ∀ j < n, p i = p j → i = j := by
    have h7 : Set.InjOn p (Finset.range n) := by
      rw [← Finset.card_image_iff, him, c.ecard, Finset.card_range]
    exact fun i hi j hj hij ↦ h7 (by simpa using hi) (by simpa using hj) hij
  have hpw : ∀ i < n, p i ≠ w := fun i hi ↦ by
    have h7 : p i ∈ Finset.univ.erase w := him ▸ Finset.mem_image_of_mem _ (by simpa using hi)
    exact Finset.ne_of_mem_erase h7
  have hpsurj : ∀ x, x ≠ w → ∃ i < n, p i = x := fun x hx ↦ by
    have h7 : x ∈ Finset.univ.erase w := by simp [hx]
    rw [← him] at h7
    simpa using h7
  have hp1 : p 1 = r β := by
    have h7 := hpD 0 (by omega)
    rw [mul_zero, hp0] at h7
    simpa [gapMap] using h7.symm
  have hanc0 : IsAnchor G w (r 0) := (h6 0 c.pos).2 (.inl rfl)
  have hancβ : IsAnchor G w (r β) := (h6 β (by omega)).2 (.inr (.inl rfl))
  have hancγ : IsAnchor G w (r γ) := (h6 γ h4).2 (.inr (.inr rfl))
  -- the steps of the path
  have hmate : ∀ l, 0 < l → 2 * l + 1 < n → IsMate G w C (p (2 * l)) (p (2 * l + 1)) := by
    intro l hl hln
    have h7 := hpD l hln
    have h8 : p (2 * l) ≠ r 0 := fun h ↦ by
      have := hpinj _ (by omega) _ (by omega) (h.trans hp0.symm); omega
    have h9 : p (2 * l) ≠ r β := fun h ↦ by
      have := hpinj _ (by omega) _ (by omega) (h.trans hp1.symm); omega
    simp only [gapMap, h8, h9, ↓reduceIte] at h7
    obtain ⟨h10, h11⟩ := hD _ (hpw (2 * l) (by omega))
    by_cases ha : IsAnchor G w (p (2 * l))
    · have := hpinj _ (by omega) _ (by omega) ((h10 ha).symm.trans h7)
      omega
    · rw [← h7]
      exact h11 ha
  have hmark : ∀ l, 2 * l + 2 < n → ∃ e ∈ markMatching G C (Finset.univ.erase w) r,
      G.Joins e (p (2 * l + 1)) (p (2 * l + 2)) := by
    intro l hl
    obtain ⟨j, hj, hjp⟩ := c.surj (hpw (2 * l + 1) (by omega))
    have hj0 : j ≠ 0 := by
      rintro rfl
      have := hpinj _ (by omega) _ (by omega) (hjp.symm.trans hp0.symm)
      omega
    obtain ⟨e, he, h7⟩ := mark_edge c hj hj0
    rw [← hT j hj, hjp, hpT l hl] at h7
    exact ⟨e, he, h7⟩
  have hmark' : ∀ e ∈ markMatching G C (Finset.univ.erase w) r, ∃ l, 2 * l + 2 < n ∧
      G.Joins e (p (2 * l + 1)) (p (2 * l + 2)) := by
    intro e he
    obtain ⟨-, i, hi, h7⟩ := mark_sub he
    rw [c.ecard] at hi
    obtain ⟨k, hk, hkp⟩ := hpsurj _ (c.ne (2 * i + 1))
    have h8 := hT (2 * i + 1) (by omega)
    rw [show rankPartner (2 * i + 1) = 2 * i + 2 by unfold rankPartner; split_ifs <;> omega] at h8
    have hk0 : k ≠ 0 := by
      rintro rfl
      have := c.injLt (by omega) c.pos (hkp.symm.trans hp0)
      omega
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      refine ⟨l, by omega, ?_⟩
      have h9 := hpT l (by omega)
      obtain ⟨j, hj, hjp⟩ := c.surj (hpw (2 * l + 1) (by omega))
      have hj0 : j ≠ 0 := by
        rintro rfl
        have := hpinj _ (by omega) _ (by omega) (hjp.symm.trans hp0.symm)
        omega
      have h10 := partner_lt c.odd hj hj0
      rw [show 2 * l + 2 = 2 * (l + 1) by ring, hkp, ← hjp, hT j hj] at h9
      have h11 := c.injLt h10.1 (by omega) h9
      have h12 : j = 2 * i + 2 := by
        rw [← h10.2.2, h11]
        unfold rankPartner
        split_ifs <;> omega
      rw [show 2 * l + 2 = 2 * (l + 1) by ring, hkp, ← hjp, h12]
      exact joins_symm h7
    · refine ⟨l, by omega, ?_⟩
      rw [← hpT l (by omega), hkp, h8]
      exact h7
  have hchord : ∀ e ∈ chordSet G w C, ∃ l, 0 < l ∧ 2 * l + 1 < n ∧
      G.Joins e (p (2 * l)) (p (2 * l + 1)) := by
    intro e he
    obtain ⟨x, y, hj, hxy, -⟩ := mem_chord.1 he
    have hnx := mate_not_anchor hs h3 c.rim hxy
    obtain ⟨k, hk, rfl⟩ := hpsurj x hxy.1
    have hk0 : k ≠ 0 := by rintro rfl; rw [hp0] at hnx; exact hnx hanc0
    have hk1 : k ≠ 1 := by rintro rfl; rw [hp1] at hnx; exact hnx hancβ
    have hkl : k ≠ n - 1 := by rintro rfl; rw [hpl] at hnx; exact hnx hancγ
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · refine ⟨l, by omega, by omega, ?_⟩
      rwa [mate_unique hs h3 c.rim (hmate l (by omega) (by omega)) hxy]
    · refine ⟨l, by omega, hk, ?_⟩
      rw [mate_unique hs h3 c.rim (mate_symm (hmate l (by omega) hk)) hxy]
      exact joins_symm hj
  -- the cyclic sequence
  let s : ℕ → V := fun i ↦ if i = 0 then w else p i
  have hs0 : s 0 = w := rfl
  have hsp : ∀ i, i ≠ 0 → s i = p i := fun i hi ↦ by simp only [s, hi, ↓reduceIte]
  obtain ⟨eβ, heβ⟩ := hancβ
  obtain ⟨eγ, heγ⟩ := hancγ
  have hspoke : ∀ {e : E} {j : ℕ}, j < n → j ≠ 0 → G.Joins e w (r j) →
      e ∈ transition G w C r := by
    intro e j hj hj0 h
    refine mem_transition.2 (.inr (.inr ⟨at_iff.2 ⟨_, h⟩, fun h' ↦ hj0 ?_⟩))
    exact c.injLt hj c.pos (joins_right hs h h')
  have hctx : Ctx G (r 0) (transition G w C r) (fun i ↦ s (i % n)) n := by
    refine rim_of_seq hG c.card c.odd hn5 ?_ ?_ ?_ ?_
    · ext x
      rw [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        refine ⟨?_, Finset.mem_univ _⟩
        by_cases h0 : i = 0
        · subst h0; exact (c.ne 0).symm
        · rw [hsp i h0, ← hp0]
          exact fun h ↦ h0 (hpinj _ hi _ c.pos h)
      · rintro ⟨hx, -⟩
        by_cases hxw : x = w
        · exact ⟨0, by simp [c.pos], by rw [hs0, hxw]⟩
        · obtain ⟨i, hi, rfl⟩ := hpsurj x hxw
          have h0 : i ≠ 0 := by rintro rfl; exact hx hp0
          exact ⟨i, by simpa using hi, hsp i h0⟩
    · intro i hi
      by_cases h0 : i = 0
      · subst h0
        rw [hs0, hsp _ (by omega), hp1]
        exact ⟨eβ, hspoke (by omega) (by omega) heβ, heβ⟩
      · rw [hsp i h0, hsp _ (by omega)]
        rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
        · obtain ⟨e, he, h7⟩ := mate_chord (hmate l (by omega) hi)
          exact ⟨e, mem_transition.2 (.inl he), h7⟩
        · obtain ⟨e, he, h7⟩ := hmark l hi
          exact ⟨e, mem_transition.2 (.inr (.inl he)), h7⟩
    · rw [hs0, hsp _ (by omega), hpl]
      exact ⟨eγ, hspoke h4 (by omega) heγ, joins_symm heγ⟩
    · intro e he
      rcases mem_transition.1 he with he | he | ⟨he, he'⟩
      · obtain ⟨l, hl, hln, h7⟩ := hchord e he
        exact .inl ⟨2 * l, hln, by rwa [hsp _ (by omega), hsp _ (by omega)]⟩
      · obtain ⟨l, hln, h7⟩ := hmark' e he
        exact .inl ⟨2 * l + 1, hln, by rwa [hsp _ (by omega), hsp _ (by omega)]⟩
      · obtain ⟨x, hx⟩ := at_iff.1 he
        obtain ⟨j, hj, rfl⟩ := c.surj (joins_ne hs hx).symm
        rcases (h6 j hj).1 ⟨e, hx⟩ with rfl | rfl | rfl
        · exact absurd hx he'
        · exact .inl ⟨0, by omega, by rwa [hs0, hsp _ (by omega), zero_add, hp1]⟩
        · right
          rw [hs0, hsp _ (by omega), hpl]
          exact joins_symm hx
  refine ⟨s, hctx, hs0, by rw [hsp 1 (by omega), hp1], by rw [hsp _ (by omega), hpl], ?_, ?_, ?_⟩
  · ext e
    constructor
    · intro he
      obtain ⟨-, i, hi, h7⟩ := mark_sub he
      rw [hctx.ecard] at hi
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hi, hsp _ (by omega),
        hsp _ (by omega)] at h7
      obtain ⟨e', he', h8⟩ := hmark i hi
      rwa [joins_inj hs h7 h8]
    · intro he
      obtain ⟨l, hl, h7⟩ := hmark' e he
      refine (hctx.mem_mark (k := 2 * l + 1) (mem_transition.2 (.inr (.inl he))) (by omega) ?_).2
        ⟨l, rfl⟩
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl, hsp _ (by omega), hsp _ (by omega)]
  · intro l hl hln
    rw [hsp _ (by omega), hsp _ (by omega)]
    exact hmate l hl hln
  · obtain ⟨t, ht, htp⟩ := hpe h1
    have ht0 : 2 * t ≠ 0 := by
      intro h0
      rw [h0, hp0] at htp
      have := c.injLt c.pos (by omega) htp
      omega
    exact ⟨t, by omega, ht, by rw [hsp _ ht0, htp]⟩

/-- The gap lengths of a rim with the parities. -/
theorem gaps (hGap : RimGapsStatement.{u, v}) (h5 : NoCyclicCutBelow G 5) (hP : ¬ HasPair G)
    (c : Ctx G w C r n) (ha : IsAnchor G w (r 0)) :
    ∃ β γ, AnchorRanks G w n r β γ ∧ Odd β ∧ Even γ ∧ 3 ≤ β ∧ 3 ≤ γ - β ∧ 3 ≤ n - γ := by
  have hcard : Fintype.card V - 1 = n := by have := c.card; omega
  obtain ⟨β, γ, h1, h2, h3, -, h4, h6, h7, -⟩ := hGap V E G c.snark h5 hP w C r c.rim c.reading ha
  rw [hcard] at h1 h7
  refine ⟨β, γ, h1, h2, ?_, h4, h6, h7⟩
  have h8 := h1.2.1
  rw [Nat.even_iff]
  rw [Nat.odd_iff] at h2 h3
  omega

/-- **Lemma 5.3, transition.** -/
theorem transition_main (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    TransitionStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hP w C r β γ hC hr hranks
  have c := mkCtx hB hR hG hC hr
  have hn5 := c.five
  have hcard2 : Fintype.card V - 2 = Fintype.card V - 1 - 1 := by omega
  rw [hcard2]
  set n := Fintype.card V - 1 with hn
  obtain ⟨h1, h2, h4, h6⟩ := hranks
  have hranks : AnchorRanks G w n r β γ := ⟨h1, h2, h4, h6⟩
  have ha0 : IsAnchor G w (r 0) := (h6 0 c.pos).2 (.inl rfl)
  obtain ⟨β₁, γ₁, hr1, hβ, hγ, -, -, -⟩ := gaps hGap h5 hP c ha0
  obtain ⟨rfl, rfl⟩ := ranks_unique hranks hr1
  obtain ⟨s, hs, hs0, hs1, hsl, hsm, hsc, t, ht0, htn, ht⟩ := transition_core hRule h5 hP c hranks
  have hmod : ∀ i < n, i % n = i := fun i hi ↦ Nat.mod_eq_of_lt hi
  refine ⟨hs.rim, ⟨fun i ↦ s (i % n), hs.reading, ?_, ?_, ?_, hsm, ?_, ?_⟩, ?_⟩
  · beta_reduce; rw [Nat.zero_mod, hs0]
  · beta_reduce; rw [hmod 1 (by omega), hs1]
  · beta_reduce; rw [hmod _ (by omega), hsl]
  · intro l hl hln
    beta_reduce
    rw [hmod _ (by omega), hmod _ hln]
    exact hsc l hl hln
  · have hw : IsAnchor G (r 0) (s (0 % n)) := by
      rw [Nat.zero_mod, hs0]; exact anchor_symm ha0
    obtain ⟨i, j, hij, hi, hj, -, -, -⟩ := gaps hGap h5 hP hs hw
    refine ⟨i, j, hi, hj, ?_, ?_, hij⟩
    · -- the predecessor of the anchor
      obtain ⟨e, -, he⟩ := c.step (n - 1)
      rw [show n - 1 + 1 = 0 + n by omega, c.per] at he
      obtain ⟨k, hk, hkr⟩ := hs.surj (x := r (n - 1)) fun h ↦ by
        have := c.injLt (by omega) c.pos h; omega
      have h7 : IsAnchor G (r 0) (s (k % n)) := by
        have h8 : s (k % n) = r (n - 1) := hkr
        rw [h8]; exact ⟨e, joins_symm he⟩
      rcases (hij.2.2.2 k hk).1 h7 with rfl | rfl | rfl
      · have h8 : s (0 % n) = r (n - 1) := hkr
        rw [Nat.zero_mod, hs0] at h8
        exact absurd h8.symm (c.ne _)
      · exact hkr
      · exfalso
        have h8 : s (k % n) = r (n - 1) := hkr
        obtain ⟨f, -, hf⟩ := c.step 0
        have h9 : IsAnchor G (r 0) (s (2 * t % n)) := by
          rw [hmod _ htn, ht]; exact ⟨f, hf⟩
        rcases (hij.2.2.2 _ htn).1 h9 with h10 | h10 | h10
        · omega
        · rw [← h10] at hi
          exact (Nat.not_even_iff_odd.2 hi) ⟨t, by omega⟩
        · rw [← h10, hmod _ htn, ht] at h8
          have := c.injLt (by omega) (by omega) h8
          omega
    · obtain ⟨f, -, hf⟩ := c.step 0
      have h9 : IsAnchor G (r 0) (s (2 * t % n)) := by
        rw [hmod _ htn, ht]; exact ⟨f, hf⟩
      rcases (hij.2.2.2 _ htn).1 h9 with h10 | h10 | h10
      · omega
      · rw [← h10] at hi
        exact absurd ⟨t, by omega⟩ (Nat.not_even_iff_odd.2 hi)
      · beta_reduce
        rw [← h10, hmod _ htn, ht]
  · intro e he
    obtain ⟨k, hk, hj⟩ := c.edge he
    have hodd := c.odd
    rw [c.mem_mark he hk hj, c.mem_mark_shift he hk (by omega) hj, c.mem_mark_shift he hk h4 hj]
    simp only [Nat.odd_iff, Nat.even_iff] at *
    omega

/-- **Lemma 5.4.** -/
theorem everyRim_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    EveryRimStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 hN hP w
  obtain ⟨w₀, h0⟩ := hN
  have h1 := (((hB V E G).2 hG).2.2.2.2.2.2.1 w₀).1 h0
  have key : ∀ x y, IsAnchor G x y → (∃ C, IsRim G x C) → ∃ C, IsRim G y C := by
    rintro x y hxy ⟨C, hC⟩
    obtain ⟨e, he⟩ := hxy
    obtain ⟨r, hr0, c⟩ := exists_reading hB hR hG hC (m := y) (joins_ne hG.simple he).symm
    subst hr0
    obtain ⟨β, γ, hr1, -⟩ := gaps hGap h5 hP c ⟨e, he⟩
    obtain ⟨s, hs, -⟩ := transition_core hRule h5 hP c hr1
    exact ⟨_, hs.rim⟩
  have h2 := hG.connected (fun x ↦ decide (∃ C, IsRim G x C)) (fun e ↦ by
    rw [decide_eq_decide]
    exact ⟨key _ _ ⟨e, joins_self e⟩, key _ _ ⟨e, joins_symm (joins_self e)⟩⟩) w₀ w
  exact (decide_eq_decide.1 h2).1 h1

end Rim
end FrankNonStrong
end GraphPuzzles
