module

public import GraphPuzzles.FrankNonStrong.RimCompress

@[expose] public section

/-!
# Shores that are intervals of a rim

Lemma 5.7 of *Graph Puzzles IV.10*.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ}

theorem inner_joins {A : Finset V} {e : E} {x y : V} (h : G.Joins e x y) (hx : x ∈ A)
    (hy : y ∉ A) : e ∈ ports G A ∧ innerEnd G A e = x := by
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ e, (crosses_joins h).2 ⟨fun _ ↦ hy, fun _ ↦ hx⟩⟩, ?_⟩
  unfold innerEnd
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · simp only [h0, hx, ↓reduceIte]
  · simp only [h0, h1, hy, ↓reduceIte]

theorem mem_portEnds {A : Finset V} {x : V} : x ∈ portEnds G A ↔
    x ∈ A ∧ ∃ e y, G.Joins e x y ∧ y ∉ A := by
  unfold portEnds
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    have h1 := Shore.innerEnd_mem he
    refine ⟨h1, e, ?_⟩
    have h2 := (Finset.mem_filter.1 he).2
    unfold Crosses at h2
    unfold innerEnd
    by_cases h0 : G.endAt e 0 ∈ A
    · simp only [h0, ↓reduceIte]
      exact ⟨_, joins_self e, by tauto⟩
    · simp only [h0, ↓reduceIte]
      exact ⟨_, joins_symm (joins_self e), h0⟩
  · rintro ⟨hx, e, y, h, hy⟩
    obtain ⟨h1, h2⟩ := inner_joins h hx hy
    exact ⟨e, h1, h2⟩

/-- An edge of the rim leads to one of the two neighbours on the rim. -/
theorem rim_nbr (c : Ctx G w C r n) {e : E} (he : e ∈ C) {x : ℕ} {y : V}
    (h : G.Joins e (r (x + 1)) y) : y = r (x + 2) ∨ y = r x := by
  obtain ⟨j, -, hj⟩ := c.edge he
  rcases joins_pair h hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h2, c.inj]
    exact Nat.ModEq.add_right 1 ((c.inj _ _).1 h1).symm
  · right
    rw [h2, c.inj]
    exact (Nat.ModEq.add_right_cancel' 1 ((c.inj _ _).1 h1)).symm

theorem mate_ne_self (hs : G.IsSimple) {x : V} : ¬ IsMate G w C x x := by
  rintro ⟨-, -, e, -, he⟩
  exact joins_ne hs he rfl

/-- **Lemma 5.7.** -/
theorem interval_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    IntervalStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 hP A w C r k hA hcard ⟨hC, hr, hwA, hblock, hna⟩
  have hs := hG.simple
  have h3 := hG.cubic
  have c := mkCtx hB hR hG hC hr
  obtain ⟨-, hdist⟩ := ports_core hB V E G hG h5 A hA
  have hk2 : 2 ≤ k := by
    have := ((hB V E G).2 hG).2.2.2.2.1 5 hG.girth A hA.1.1
    omega
  unfold IsBlock at hblock
  rw [hcard] at hblock
  have hrA : ∀ x ∈ Finset.Icc 1 (2 * k + 1), r x ∈ A := fun x hx ↦
    hblock ▸ Finset.mem_image_of_mem r hx
  have hrA' : ∀ v ∈ A, ∃ x ∈ Finset.Icc 1 (2 * k + 1), r x = v := fun v hv ↦ by
    rw [← hblock] at hv
    exact Finset.mem_image.1 hv
  -- the gap
  obtain ⟨ρ, b, γ, s, hg, hsb, cρ, hρ⟩ := exists_gap hGap h5 hP c (L := 2 * k + 2)
    fun i hi hi' h ↦ hna _ h (hrA i (by rw [Finset.mem_Icc]; omega))
  have hbn := hg.lt
  rw [c.ecard] at hbn
  generalize Fintype.card V - 1 = n at *
  obtain ⟨D, hD⟩ := exists_mateMap hs h3 hC
  have hcomp := compress_core hB hR hGap hRule V E G hG h5 hP w C D ρ b γ hC hD hg
  obtain ⟨μ, h, hμ, hμp, hμa⟩ := hcomp (s + 1) k (by omega) (by omega)
  obtain ⟨ν, h', hν, hνp, hνa⟩ := hcomp s (k + 1) (by omega) (by omega)
  have hrinj : ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y ∈ Finset.Icc 1 (2 * k + 1), r x = r y →
      x = y := fun x hx y hy hxy ↦ by
    rw [Finset.mem_Icc] at hx hy
    exact c.injLt (by omega) (by omega) hxy
  have h0A : r 0 ∉ A := fun h ↦ by
    obtain ⟨x, hx, hx0⟩ := hrA' _ h
    rw [Finset.mem_Icc] at hx
    have := c.injLt (by omega) (by omega) hx0
    omega
  have hlA : r (2 * k + 2) ∉ A := fun h ↦ by
    obtain ⟨x, hx, hx0⟩ := hrA' _ h
    rw [Finset.mem_Icc] at hx
    have := c.injLt (by omega) (by omega) hx0
    omega
  -- chords inside `A` are edges of `D_J`
  have hgm : ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y, IsMate G w C (r x) (r y) →
      gapMap D (ρ 0) (ρ b) (r x) = r y := by
    intro x hx y hxy
    have h1 : r x ≠ ρ 0 := fun h ↦ hna _ hg.first (h ▸ hrA x hx)
    have h2 : r x ≠ ρ b := fun h ↦ hna _ hg.last (h ▸ hrA x hx)
    simp only [gapMap, h1, h2, ↓reduceIte]
    exact mate_unique hs h3 hC ((hD _ (c.ne x)).2 fun h ↦ hna _ h (hrA x hx)) hxy
  have hμm : ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y ∈ Finset.Icc 1 (2 * k + 1),
      IsMate G w C (r x) (r y) → μ x = y := by
    intro x hx y hy hxy
    refine (hμa x hx y hy ?_).2
    have hx' := Finset.mem_Icc.1 hx
    have hy' := Finset.mem_Icc.1 hy
    rw [show s + 1 + (x - 1) = s + x by omega, show s + 1 + (y - 1) = s + y by omega, hρ, hρ]
    exact hgm x hx y hxy
  have hνm : ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∀ y ∈ Finset.Icc 1 (2 * k + 1),
      IsMate G w C (r x) (r y) → ν (x + 1) = y + 1 := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.1 hx
    have hy' := Finset.mem_Icc.1 hy
    refine (hνa (x + 1) (by rw [Finset.mem_Icc]; omega) (y + 1) (by rw [Finset.mem_Icc]; omega) ?_).2
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hρ, hρ]
    exact hgm x hx y hxy
  have hmate : ∀ x ∈ Finset.Icc 1 (2 * k + 1), ∃ y, IsMate G w C (r x) y := fun x hx ↦
    exists_mate hs h3 hC (c.ne x) fun h ↦ hna _ h (hrA x hx)
  -- the ports
  let P := (Finset.Icc 1 (2 * k + 1)).filter fun x ↦ r x ∈ portEnds G A
  have hPimg : P.image r = portEnds G A := by
    ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.1 hx).2
    · intro hv
      obtain ⟨x, hx, rfl⟩ := hrA' v (mem_portEnds.1 hv).1
      exact ⟨x, Finset.mem_filter.2 ⟨hx, hv⟩, rfl⟩
  have hP5 : P.card = 5 := by
    have h1 : (portEnds G A).card = 5 := by
      rw [← hA.2]
      exact Finset.card_image_of_injOn fun e he f hf hef ↦ by
        by_contra hne
        exact hdist e he f hf hne hef
    rw [← h1, ← hPimg, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    exact hrinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hxy
  have h1I : 1 ∈ Finset.Icc 1 (2 * k + 1) := by rw [Finset.mem_Icc]; omega
  have hlI : 2 * k + 1 ∈ Finset.Icc 1 (2 * k + 1) := by rw [Finset.mem_Icc]; omega
  obtain ⟨e₀, he₀, hj₀⟩ := c.step 0
  obtain ⟨e₁, he₁, hj₁⟩ := c.step (2 * k + 1)
  have h1P : 1 ∈ P := Finset.mem_filter.2 ⟨h1I, mem_portEnds.2
    ⟨hrA 1 h1I, e₀, r 0, joins_symm hj₀, h0A⟩⟩
  have hlP : 2 * k + 1 ∈ P := Finset.mem_filter.2 ⟨hlI, mem_portEnds.2
    ⟨hrA _ hlI, e₁, _, hj₁, hlA⟩⟩
  let Q := (P.erase 1).erase (2 * k + 1)
  have hQ3 : Q.card = 3 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem h1P, hP5]
    exact Finset.mem_erase.2 ⟨by omega, hlP⟩
  have hQmem : ∀ x, x ∈ Q ↔ x ≠ 2 * k + 1 ∧ x ≠ 1 ∧ x ∈ P := fun x ↦ by
    rw [Finset.mem_erase, Finset.mem_erase]
  have hQI : ∀ x ∈ Q, x ∈ Finset.Icc 1 (2 * k + 1) := fun x hx ↦
    (Finset.mem_filter.1 ((hQmem x).1 hx).2.2).1
  -- the mates of the inner ports are outside `A`
  have hQout : ∀ x ∈ Q, ∀ y ∈ Finset.Icc 1 (2 * k + 1), ¬ IsMate G w C (r x) (r y) := by
    intro x hx y hy hxy
    obtain ⟨h1, h2, h4⟩ := (hQmem x).1 hx
    obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h4
    obtain ⟨-, e, z, he, hz⟩ := mem_portEnds.1 h7
    rw [Finset.mem_Icc] at h6
    obtain ⟨x, rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    have heC : e ∉ C := by
      intro heC
      rcases rim_nbr c heC he with rfl | rfl
      · exact hz (hrA _ (by rw [Finset.mem_Icc]; omega))
      · exact hz (hrA _ (by rw [Finset.mem_Icc]; omega))
    have hzw : z ≠ w := by
      rintro rfl
      exact hna _ ⟨e, joins_symm he⟩ (hrA _ (hQI _ hx))
    have h8 := mate_unique hs h3 hC hxy ⟨c.ne _, hzw, e, heC, he⟩
    exact hz (h8 ▸ hrA y hy)
  -- the other mates are inside
  have hin : ∀ x ∈ Finset.Icc 1 (2 * k + 1), x ∉ Q → μ x ∈ Finset.Icc 1 (2 * k + 1) ∧
      IsMate G w C (r x) (r (μ x)) := by
    intro x hx hxQ
    obtain ⟨y, hy⟩ := hmate x hx
    have hyA : y ∈ A := by
      by_contra hyA
      obtain ⟨-, -, e, heC, he⟩ := hy
      obtain ⟨hp1, hp2⟩ := inner_joins he (hrA x hx) hyA
      have hxP : x ∈ P := Finset.mem_filter.2 ⟨hx, mem_portEnds.2 ⟨hrA x hx, e, y, he, hyA⟩⟩
      have h1 : x = 1 ∨ x = 2 * k + 1 := by
        by_contra h
        push Not at h
        exact hxQ ((hQmem x).2 ⟨h.2, h.1, hxP⟩)
      rcases h1 with rfl | rfl
      · obtain ⟨h4, h6⟩ := inner_joins (joins_symm hj₀) (hrA _ hx) h0A
        exact hdist e hp1 e₀ h4 (fun h ↦ heC (h ▸ he₀)) (hp2.trans h6.symm)
      · obtain ⟨h4, h6⟩ := inner_joins hj₁ (hrA _ hx) hlA
        exact hdist e hp1 e₁ h4 (fun h ↦ heC (h ▸ he₁)) (hp2.trans h6.symm)
    obtain ⟨y, hyI, rfl⟩ := hrA' y hyA
    have h1 := hμm x hx y hyI hy
    rw [h1]
    exact ⟨hyI, hy⟩
  have hhI := hole_mem hμ hμp
  have hhQ : h ∈ Q := by
    by_contra hhQ
    have h1 := (hin h hhI hhQ).2
    rw [(hμ.2 h hhI).2 rfl] at h1
    exact mate_ne_self hs h1
  have hQ2 : (Q.erase h).card = 2 := by rw [Finset.card_erase_of_mem hhQ, hQ3]
  obtain ⟨l, t, hlt, hQe⟩ := Finset.card_eq_two.1 hQ2
  have hQ : ∀ x, x ∈ Q ↔ x = l ∨ x = t ∨ x = h := fun x ↦ by
    have h1 : x ∈ Q.erase h ↔ x = l ∨ x = t := by rw [hQe]; simp
    rw [Finset.mem_erase] at h1
    by_cases hx : x = h
    · simp [hx, hhQ]
    · tauto
  have hlh : l ≠ h := fun h1 ↦ by
    have h2 : l ∈ Q.erase h := by rw [hQe]; simp
    exact (Finset.mem_erase.1 h2).1 h1
  have hth : t ≠ h := fun h1 ↦ by
    have h2 : t ∈ Q.erase h := by rw [hQe]; simp
    exact (Finset.mem_erase.1 h2).1 h1
  have hlQ : l ∈ Q := (hQ l).2 (.inl rfl)
  have htQ : t ∈ Q := (hQ t).2 (.inr (.inl rfl))
  have hμl : μ l = t := by
    have h1 := hμ.1 l (hQI l hlQ)
    have h2 : μ l ∈ Q := by
      by_contra h2
      have h4 := (hin _ h1.1 h2).2
      rw [h1.2] at h4
      exact hQout l hlQ _ h1.1 (mate_symm h4)
    rcases (hQ _).1 h2 with h4 | h4 | h4
    · exact absurd ((hμ.2 l (hQI l hlQ)).1 h4) hlh
    · exact h4
    · exfalso
      have h6 := h1.2
      rw [h4, (hμ.2 h hhI).2 rfl] at h6
      exact hlh h6.symm
  have hheven := hole_even (by omega) hμ hhI hμp
  have hh'I := hole_mem hν hνp
  have hh'even := hole_even (by omega) hν hh'I hνp
  have hq1 : ∀ x ∈ Q, x ≠ 1 ∧ x ≠ 2 * k + 1 := fun x hx ↦
    ⟨((hQmem x).1 hx).2.1, ((hQmem x).1 hx).1⟩
  refine ⟨l, t, h, ?_, hQI l hlQ, hQI t htQ, hhI, ?_, ⟨μ, hμ, hμp, hheven, hμl, hμm, ?_⟩, ?_⟩
  · have h1 := hq1 l hlQ
    have h2 := hq1 t htQ
    have h4 := hq1 h hhQ
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · rw [← hPimg]
    have h1 : P = {1, l, t, h, 2 * k + 1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases h2 : x = 1
        · exact .inl h2
        · by_cases h4 : x = 2 * k + 1
          · simp [h4]
          · have := (hQ x).1 ((hQmem x).2 ⟨h4, h2, hx⟩)
            tauto
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact h1P
        · exact ((hQmem _).1 hlQ).2.2
        · exact ((hQmem _).1 htQ).2.2
        · exact ((hQmem _).1 hhQ).2.2
        · exact hlP
    rw [h1]
    simp only [Finset.image_insert, Finset.image_singleton]
  · intro x hx h1 h2 h4
    exact (hin x hx fun hxQ ↦ by rcases (hQ x).1 hxQ with h | h | h <;> contradiction).2
  · rw [Finset.mem_Icc] at hh'I
    obtain ⟨u, hu⟩ := hh'even
    have htI : h' - 1 ∈ Finset.Icc 1 (2 * k + 1) := by rw [Finset.mem_Icc]; omega
    have htodd : Odd (h' - 1) := ⟨u - 1, by omega⟩
    have hsub : h' - 1 + 1 = h' := by omega
    have h1 : h' - 1 ∈ Q := by
      by_contra h1
      obtain ⟨h2, h4⟩ := hin _ htI h1
      have h6 := hνm _ htI _ h2 h4
      rw [hsub, (hν.2 h' (by rw [Finset.mem_Icc]; omega)).2 rfl] at h6
      rw [show μ (h' - 1) = h' - 1 by omega] at h4
      exact mate_ne_self hs h4
    refine ⟨ν, h' - 1, ?_, htodd, by rwa [hsub], hνp, hνm⟩
    rcases (hQ _).1 h1 with h2 | h2 | h2
    · exact .inl h2
    · exact .inr h2
    · rw [h2] at htodd
      exact absurd hheven (Nat.not_even_iff_odd.2 htodd)

end Rim
end FrankNonStrong
end GraphPuzzles
