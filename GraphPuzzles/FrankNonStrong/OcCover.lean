module

public import GraphPuzzles.FrankNonStrong.OcRule
public import GraphPuzzles.FrankNonStrong.OcGap
public import GraphPuzzles.FrankNonStrong.OcCentral

@[expose] public section

/-! # Section 4, the rim case, and Theorem 4.1 -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V} {T₀ : Finset E}

theorem card_erase_univ (w : V) : (Finset.univ.erase w).card = Fintype.card V - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]

/-- **Lemma 4.5 for a rim**. -/
theorem rimGaps (hbasic : SnarkBasicStatement.{u, v}) (hgaps : GapsStatement.{u, v}) :
    RimGapsStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hnp w C r hC hr ha
  have hc := ((hbasic V E G).2 hG).2.2.2.2.2.2.2 w C hC
  have h := hgaps V E G hG h5 hnp w C (Finset.univ.erase w) r hc hr ha
  rwa [card_erase_univ] at h

/-- **Lemma 4.8 for a rim**. -/
theorem rimGapRule (hbasic : SnarkBasicStatement.{u, v}) (hrule : GapRuleStatement.{u, v}) :
    RimGapRuleStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hnp w C D ρ b γ hC hD hgap i hi T hT
  have hc := ((hbasic V E G).2 hG).2.2.2.2.2.2.2 w C hC
  have h0 : IsEvenMatching G w C (Finset.univ.erase w) ∅ :=
    ⟨Finset.empty_subset _, fun x _ ↦ by simp [degreeIn], fun x hx hxw ↦ absurd (by simp [hxw]) hx⟩
  have hD' : IsChordMap G w C (Finset.univ.erase w) ∅ D := by
    intro x hx
    obtain ⟨h1, h2⟩ := hD x (Finset.ne_of_mem_erase hx)
    refine ⟨h1, fun ha ↦ ?_⟩
    obtain ⟨h3, h4, e, he, hj⟩ := h2 ha
    refine ⟨by simp [h4], (joins_ne hG.simple hj).symm, .single ⟨e, ?_, hj⟩⟩
    refine Finset.mem_union_left _ (mem_chord.2 ⟨he, fun h ↦ ?_⟩)
    rcases joins_at_cases hj h with h | h
    · exact h3 h.symm
    · exact h4 h.symm
  obtain ⟨p, h1, h2, h3, h4⟩ := hrule V E G hG h5 hnp w C (Finset.univ.erase w) ∅ D ρ b γ
    ⟨hc, h0, hD', hgap⟩ i hi T (by rwa [card_erase_univ])
  rw [card_erase_univ] at h3 h4
  exact ⟨p, h1, h2, by rwa [Nat.sub_sub] at h3, h4⟩

omit [DecidableEq E] in
/-- Every vertex is joined to its partner in `T_m` by an edge of `T_m`. -/
theorem mark_conn {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r) {T : V → V}
    (hT : IsMarkMap R.card r T) {x : V} (hx : x ∈ R) :
    FConn G (markMatching G Φ R r) x (T x) := by
  have hodd := hy.odd
  have key : ∀ j, j % 2 = 1 → j < R.card → FConn G (markMatching G Φ R r) (r j) (r (j + 1)) := by
    intro j hj hjn
    obtain ⟨e, he, hje⟩ := hr.step j
    exact .single ⟨e, (mark_iff hy he hje).2 (by rwa [Nat.mod_eq_of_lt hjn]), hje⟩
  obtain ⟨j, hj, rfl⟩ := reading_exists hr hx
  rw [hT j hj]
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · exact .refl
  · rcases Nat.mod_two_eq_zero_or_one j with h | h
    · rw [partner_even (by omega) h]
      have := key (j - 1) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact Iso.FConn.symm this
    · rw [partner_odd h]; exact key j h hj

omit [DecidableEq V] [DecidableEq E] in
theorem fconn_mono {S S' : Finset E} (h : S ⊆ S') {x y : V} (hxy : FConn G S x y) :
    FConn G S' x y :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, hj⟩ ↦ ⟨e, h he, hj⟩) _ _ hxy

/-- **The new central pair in the proof of Theorem 4.1.** The odd circuit `R'` contains `w`, all
vertices of `R` except one, and every vertex outside `R` that is joined to `R` by an edge of
`M_0`. -/
theorem exists_longer (hread : ReadingStatement.{u, v}) (hrule : GapRuleStatement.{u, v})
    (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5) (hnp : ¬ HasPair G)
    (hc : IsCentralPair G w Φ R) : ∃ a Φ' R', IsCentralPair G a Φ' R' ∧ w ∈ R' ∧ a ∈ R ∧
      IsAnchor G w a ∧ (∀ x ∈ R, x ≠ a → x ∈ R') ∧
      ∀ x ∈ R', ∀ e ∈ chordSet G w Φ, ∀ y, G.Joins e x y → y ∈ R' := by
  have hs := hG.simple
  -- a reading that begins at an anchor
  obtain ⟨r, hr, ha⟩ : ∃ r, IsReading G Φ R r ∧ IsAnchor G w (r 0) := by
    obtain ⟨x, _, _, -, -, -, hx⟩ := exists_anchors hG w
    have hxa := (hx x).2 (.inl rfl)
    have hxR : x ∈ R := by obtain ⟨e, he⟩ := hxa; exact hc.anchors e x he
    obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two x (ne_of_mem hc hxR))
    obtain ⟨y, hy⟩ := exists_joins hst.ata
    obtain ⟨r, hr, h0, -⟩ := (hread V E G Φ R hs (central_mem hc).1
      fun v hv ↦ hc.two v (ne_of_mem hc hv)).2.1 x hxR a hst.a_mem y hy
    exact ⟨r, hr, h0 ▸ hxa⟩
  have hy := cyc_of hread hs hc hr
  have h3 := hy.three
  have hodd := hy.odd
  have hmem := reading_mem hr (by omega)
  obtain ⟨β, g, hβ, hβg, hgn, hall⟩ := exists_ranks hG hc hr hy ha
  obtain ⟨T₀, h0⟩ := exists_even hG hc
  obtain ⟨D, hD⟩ := exists_chordMap hG hc h0
  obtain ⟨T, hT⟩ := exists_mark hy
  have haβ := (hall β (by omega)).2 (by simp)
  have hag := (hall g hgn).2 (by simp)
  have hne : ∀ i < R.card, ∀ j < R.card, i ≠ j → r i ≠ r j := fun i hi j hj h h' ↦
    h (hy.inj hi hj h')
  have hS : IsGapSetting G w Φ R T₀ D r β (r g) :=
    ⟨hc, h0, hD, hr, hβ, by omega, ha, haβ, fun i hi hiβ h ↦ by
      have := (hall i (by omega)).1 h; omega, hag, hne _ hgn _ (by omega) (by omega),
      hne _ hgn _ (by omega) (by omega)⟩
  obtain ⟨p, hp0, hp, -, -⟩ := hrule V E G hG h5 hnp w Φ R T₀ D r β (r g) hS 0 (Nat.zero_le _) T
    (by simpa using hT)
  have hp1 : p 1 = r β := by
    have := hp.2.1 0 (by omega)
    rw [Nat.mul_zero, hp0] at this
    rw [← this]
    simp [gapMap]
  obtain ⟨sb, hsb⟩ := haβ
  obtain ⟨sc, hsc⟩ := hag
  have hsbn := not_mem_of_at hs hc (joins_at hsb).1
  have hscn := not_mem_of_at hs hc (joins_at hsc).1
  have hbc : sb ≠ sc := by
    rintro rfl
    exact hne β (by omega) g hgn (by omega) (joins_other hsb hsc)
  have hsub := mark_sub (r := r) h0
  let Φ' : Finset E := (chordSet G w Φ ∪ (T₀ ∪ markMatching G Φ R r)) ∪ {sb, sc}
  have hm : ∀ e, e ∈ Φ' ↔ (e ∈ chordSet G w Φ ∨ e ∈ T₀ ∪ markMatching G Φ R r) ∨ e = sb ∨ e = sc :=
    fun e ↦ by simp only [Φ', Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hTΦ' : T₀ ∪ markMatching G Φ R r ⊆ Φ' := fun e he ↦ (hm e).2 (.inl (.inr he))
  have haw := ne_of_mem hc (hmem 0)
  -- degrees at the vertices other than `w`
  have hdeg : ∀ x, x ≠ w → G.degreeIn (T₀ ∪ markMatching G Φ R r) x = (if x = r 0 then 0 else 1) ∧
      G.degreeIn Φ' x = if x = r 0 then 0 else 2 := by
    intro x hx
    obtain ⟨o, a, b, hst⟩ := exists_star hG (hc.two x hx)
    have hT' := star_T hG hc h0 hr hy hx hst
    have hoT : o ∉ T₀ ∪ markMatching G Φ R r := fun h ↦ hst.o_not (hsub h)
    have hin : ∀ f ∈ Φ, (f ∈ Φ' ↔ f ∈ T₀ ∪ markMatching G Φ R r) := by
      intro f hf
      rw [hm]
      constructor
      · rintro ((h | h) | rfl | rfl)
        · exact absurd hf (mem_chord.1 h).1
        · exact h
        · exact absurd hf hsbn
        · exact absurd hf hscn
      · exact fun h ↦ .inl (.inr h)
    have ho : o ∈ Φ' ↔ x ≠ r 0 := by
      rw [hm]
      constructor
      · rintro ((h | h) | rfl | rfl) rfl
        · exact (star_chord hG hc hx hst).1 h ha
        · exact hoT h
        · rcases joins_at_cases hsb hst.ato with h | h
          · exact hx h
          · exact hne 0 (by omega) β (by omega) (by omega) h
        · rcases joins_at_cases hsc hst.ato with h | h
          · exact hx h
          · exact hne 0 (by omega) g hgn (by omega) h
      · intro hx0
        by_cases hxa : IsAnchor G w x
        · right
          have hos : ∀ s, G.Joins s w x → o = s := fun s hs' ↦ by
            have hsn := not_mem_of_at hs hc (joins_at hs').1
            rcases hst.cases hG (joins_at hs').2 with rfl | rfl | rfl
            · rfl
            · exact absurd hst.a_mem hsn
            · exact absurd hst.b_mem hsn
          obtain ⟨e, he⟩ := hxa
          obtain ⟨k, hk, rfl⟩ := reading_exists hr (hc.anchors e x he)
          rcases (hall k hk).1 ⟨e, he⟩ with rfl | rfl | rfl
          · exact absurd rfl hx0
          · exact .inl (hos _ hsb)
          · exact .inr (hos _ hsc)
        · exact .inl (.inl ((star_chord hG hc hx hst).2 hxa))
    rw [hst.sum_deg hG, hst.sum_deg hG]
    simp only [hoT, ho, hin a hst.a_mem, hin b hst.b_mem, ↓reduceIte]
    by_cases hx0 : x = r 0
    · obtain ⟨h1, h2⟩ := hT'.1 hx0
      simp only [hx0, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, and_self]
    · rcases hT'.2 hx0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [hx0, h1, h2, ne_eq, not_false_eq_true, ↓reduceIte, and_self]
  have hwT : G.degreeIn (T₀ ∪ markMatching G Φ R r) w = 0 := by
    have := Iso.degreeIn_mono G hsub w
    rw [hc.zero] at this
    omega
  have hwΦ' : G.degreeIn Φ' w = 2 := by
    rw [degreeIn_eq hs, Finset.card_eq_two]
    refine ⟨sb, sc, hbc, ?_⟩
    ext e
    rw [Finset.mem_inter, hm, mem_inc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(h | h) | h, h'⟩
      · exact absurd h' (mem_chord.1 h).2
      · exact absurd (hsub h) (not_mem_of_at hs hc h')
      · exact h
    · rintro (rfl | rfl)
      · exact ⟨.inr (.inl rfl), (joins_at hsb).1⟩
      · exact ⟨.inr (.inr rfl), (joins_at hsc).1⟩
  -- all vertices of `R` except `r 0` are on the circuit of `w`
  have hwalk : ∀ k, k + 1 < R.card → FConn G Φ' w (p (k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_add, hp1]
      exact .single ⟨sb, (hm sb).2 (.inr (.inl rfl)), hsb⟩
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have hpk := alt_mem hp (i := k + 1) (by omega)
      rcases Nat.even_or_odd' (k + 1) with ⟨l, hl | hl⟩
      · rw [show k + 1 + 1 = 2 * l + 1 by omega, ← hp.2.1 l (by omega), ← hl]
        rw [gapMap_other D (by
            rw [← hp0]; exact fun h ↦ by have := alt_inj hp (by omega) (by omega) h; omega)
          (by rw [← hp1]; exact fun h ↦ by have := alt_inj hp (by omega) (by omega) h; omega)]
        by_cases hxa : IsAnchor G w (p (k + 1))
        · rw [(hD _ hpk).1 hxa]
        · refine fconn_mono (fun e he ↦ (hm e).2 ?_) ((hD _ hpk).2 hxa).2.2
          rw [Finset.mem_union] at he ⊢
          tauto
      · rw [show k + 1 + 1 = 2 * l + 2 by omega, ← hp.2.2 l (by omega), ← hl]
        exact fconn_mono (fun e he ↦ hTΦ' (Finset.mem_union_right _ he)) (mark_conn hr hy hT hpk)
  have hRR' : ∀ x ∈ R, x ≠ r 0 → FConn G Φ' w x := by
    intro x hx hx0
    obtain ⟨k, hk, rfl⟩ := alt_exists hp hx
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by
      have : k ≠ 0 := by rintro rfl; exact hx0 hp0
      omega⟩
    exact hwalk k hk
  refine ⟨r 0, Φ', comp G Φ' w, central_of hs haw (M := T₀ ∪ markMatching G Φ R r) ?_ ?_ hTΦ' hwT ?_
    ?_, Iso.mem_comp.2 .refl, hmem 0, ha, fun x hx hx0 ↦ Iso.mem_comp.2 (hRR' x hx hx0), ?_⟩
  · rw [(hdeg _ haw).2]; simp
  · intro x hx
    by_cases hxw : x = w
    · rw [hxw, hwΦ']
    · rw [(hdeg x hxw).2]; simp [hx]
  · intro x hx hxw
    rw [(hdeg x hxw).1]; simp [hx]
  · -- the neighbours of `r 0`
    intro e y hj
    obtain ⟨o, a, b, hst, hja, hjb, -, -⟩ := star_rank hG hc h0 hr hy (j := 0) (by omega)
    obtain ⟨s, hs0⟩ := ha
    have hsn := not_mem_of_at hs hc (joins_at hs0).1
    rcases hst.cases hG (joins_at hj).1 with rfl | rfl | rfl
    · rcases hst.cases hG (joins_at hs0).2 with rfl | rfl | rfl
      · rw [joins_other hj (joins_symm hs0)]; exact .refl
      · exact absurd hst.a_mem hsn
      · exact absurd hst.b_mem hsn
    · rw [joins_other hj hja]
      exact hRR' _ (hmem _) (hne _ (by omega) _ (by omega) (by omega))
    · rw [joins_other hj hjb]
      exact hRR' _ (hmem _) (hne _ (by omega) _ (by omega) (by omega))
  · intro x hx e he y hj
    rw [Iso.mem_comp] at hx ⊢
    exact hx.tail ⟨e, (hm e).2 (.inl (.inl he)), hj⟩

/-- **Theorem 4.1** (`thm:onecrit`). -/
theorem oneCrit (hbasic : SnarkBasicStatement.{u, v}) (hread : ReadingStatement.{u, v})
    (hthree : ThreeNeighboursStatement.{u, v}) (hrule : GapRuleStatement.{u, v}) :
    OneCritStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 hns hnp
  have hs := hG.simple
  obtain ⟨e, he⟩ := hns
  obtain ⟨Φ₀, R₀, hc₀⟩ := hthree V E G hG h5 hnp e _ _ (.inl ⟨rfl, rfl⟩) he
  -- a central pair with the longest odd circuit
  obtain ⟨⟨w, Φ, R⟩, hc, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun t : V × Finset E × Finset V ↦ IsCentralPair G t.1 t.2.1 t.2.2)
    (fun t ↦ t.2.2.card) ⟨(_, Φ₀, R₀), by simpa using hc₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmax
  obtain ⟨a, Φ', R', hc', hwR', haR, haa, hRR', hclos⟩ := exists_longer hread hrule hG h5 hnp hc
  have hle := hmax (a, Φ', R') hc'
  simp only at hle
  have hw := hc.notMem
  -- `R` contains all vertices other than `w`
  have hR : R = Finset.univ.erase w := by
    refine Finset.Subset.antisymm (fun x hx ↦ Finset.mem_erase.2 ⟨ne_of_mem hc hx,
      Finset.mem_univ x⟩) fun y hy ↦ ?_
    have hyw := Finset.ne_of_mem_erase hy
    by_contra hyR
    -- an edge that leaves `R ∪ {w}`
    obtain ⟨e, x, z, hj, hx, hz⟩ : ∃ e x z, G.Joins e x z ∧ (x ∈ R ∨ x = w) ∧ ¬ (z ∈ R ∨ z = w) := by
      by_contra hno
      push Not at hno
      have h := hG.connected (fun x ↦ decide (x ∈ R ∨ x = w)) (fun e ↦ by
        rw [decide_eq_decide]
        constructor
        · intro h
          by_contra h'
          have := hno e _ _ (.inl ⟨rfl, rfl⟩) h
          tauto
        · intro h
          by_contra h'
          have := hno e _ _ (.inr ⟨rfl, rfl⟩) h
          tauto) w y
      rw [decide_eq_decide] at h
      have := h.1 (.inr rfl)
      tauto
    rw [not_or] at hz
    have hxR : x ∈ R := by
      rcases hx with hx | rfl
      · exact hx
      · exact absurd (hc.anchors e z hj) hz.1
    have heΦ : e ∉ Φ := by
      intro heΦ
      obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (central_mem hc).1
      refine hz.1 ?_
      rw [← ht, Iso.mem_comp] at hxR ⊢
      exact hxR.tail ⟨e, heΦ, hj⟩
    have hec : e ∈ chordSet G w Φ := mem_chord.2 ⟨heΦ, fun h ↦ by
      rcases joins_at_cases hj h with h | h
      · exact hw (h ▸ hxR)
      · exact hz.2 h.symm⟩
    have hxa : x ≠ a := by
      rintro rfl
      obtain ⟨T₀, h0⟩ := exists_even hG hc
      exact (end_chord hG hc h0 (Finset.mem_union_left _ hec) (joins_at hj).1).2 haa
    have hzR' := hclos x (hRR' x hxR hxa) e hec z hj
    have hsub : insert w (insert z (R.erase a)) ⊆ R' := by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hwR'
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · exact hzR'
        · exact hRR' t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_erase_of_mem haR]
      at hcard
    · have : 0 < R.card := Finset.card_pos.2 ⟨a, haR⟩
      omega
    · exact fun h ↦ hz.1 (Finset.mem_of_mem_erase h)
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hz.2 h.symm
      · exact hw (Finset.mem_of_mem_erase h)
  -- so `Φ` is a rim
  refine ⟨w, ((((hbasic V E G).2 hG).2.2.2.2.2.2.1 w).2 ⟨Φ, hc.zero, hc.two, ?_⟩)⟩
  have hodd : ∀ K ∈ ({{w}, R} : Finset (Finset V)), K ∈ comps G Φ := fun K hK ↦ by
    rw [← hc.odd] at hK
    exact (Finset.mem_filter.1 hK).1
  have hcomp : ∀ K ∈ comps G Φ, ∀ x ∈ K, comp G Φ x = K := fun K hK x hx ↦ by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hK
    exact Iso.comp_eq_of_mem hx
  rw [← hR]
  refine Finset.Subset.antisymm (fun K hK ↦ ?_) hodd
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hK
  by_cases hx : x = w
  · subst hx
    rw [hcomp {x} (hodd _ (by simp)) x (by simp)]; simp
  · rw [hcomp R (hodd _ (by simp)) x (by rw [hR]; simp [hx])]; simp

end Oc
end FrankNonStrong
end GraphPuzzles
