module

public import GraphPuzzles.FrankNonStrong.RimInterval

@[expose] public section

/-!
# Rims on which a shore is an interval; the girth

Lemmas 5.8, 5.9 and 5.10 of *Graph Puzzles IV.10*.

In the proof of 5.8 the paper chooses the anchor `a` by the parities of the two parts of `A` on the
rim. Here it is found by counting: each of the three matchings `T_a`, `T_b`, `T_c` covers every
vertex of `A` once, so it has an odd number of edges in the cut of `A`, and together they have at
most eight; so one of them has exactly one.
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

/-- The matching `T_m` covers every vertex of the rim but the mark once. -/
theorem mark_degree (c : Ctx G w C r n) {x : V} (hx : x ≠ w) (h0 : x ≠ r 0) :
    G.degreeIn (markMatching G C (Finset.univ.erase w) r) x = 1 := by
  have hs := c.snark.simple
  obtain ⟨j, hj, rfl⟩ := c.surj hx
  have hj0 : j ≠ 0 := by rintro rfl; exact h0 rfl
  obtain ⟨e, he, hej⟩ := mark_edge c hj hj0
  rw [degIn_eq hs, Finset.card_eq_one]
  refine ⟨e, ?_⟩
  ext f
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hf, hfj⟩
    obtain ⟨-, i, hi, h⟩ := mark_sub hf
    rw [c.ecard] at hi
    rcases (at_joins h).1 hfj with h1 | h1
    · have h2 := c.injLt hj (by omega) h1
      subst h2
      rw [show rankPartner (2 * i + 1) = 2 * i + 2 by unfold rankPartner; split_ifs <;> omega] at hej
      exact joins_inj hs h hej
    · have h2 := c.injLt hj hi h1
      subst h2
      rw [show rankPartner (2 * i + 2) = 2 * i + 1 by unfold rankPartner; split_ifs <;> omega] at hej
      exact joins_inj hs (joins_symm h) hej
  · rintro rfl
    exact ⟨he, at_iff.2 ⟨_, hej⟩⟩

/-- The matching `T_m` has an odd number of edges in the cut of an odd set that avoids the mark. -/
theorem mark_odd (c : Ctx G w C r n) {A : Finset V} (hodd : Odd A.card) (hw : w ∉ A)
    (h0 : r 0 ∉ A) :
    ((markMatching G C (Finset.univ.erase w) r).filter (Crosses G A)).card % 2 = 1 := by
  rw [cut_parity, Finset.sum_congr rfl fun x hx ↦ mark_degree c (fun h ↦ hw (h ▸ hx))
    (fun h ↦ h0 (h ▸ hx)), Finset.sum_const, smul_eq_mul, mul_one]
  exact Nat.odd_iff.1 hodd

/-- **Lemma 5.8.** -/
theorem passage_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    PassageStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 hN hP A v hA hvA hno
  have hs := hG.simple
  have hodd := (ports_core hB V E G hG h5 A hA).1
  have hAne : A.Nonempty := Finset.card_pos.1 (by obtain ⟨m, hm⟩ := hodd; omega)
  -- vertices near `v`
  have hvv : v ∈ closedNbhd G v := mem_closed.2 (.inl rfl)
  have hnear : ∀ x ∈ closedNbhd G v, x ∉ A := by
    intro x hx hxA
    rcases mem_closed.1 hx with rfl | h
    · exact hvA hxA
    · exact hno v hvv x hxA h
  have hfin : ∀ x ∈ closedNbhd G v, ∀ {C : Finset E} {r : ℕ → V} {n : ℕ}, Ctx G x C r n →
      (∃ y, y ≠ x ∧ y ∉ A) → (C.filter (Crosses G A)).card ≤ 2 →
      ∃ w ∈ closedNbhd G v, ∃ C r, IsRimBlock G A w C r := by
    intro x hx C r n c hy h2
    obtain ⟨s, hsb⟩ := block_of_two c (hnear x hx) hAne hy h2
    exact ⟨x, hx, C, _, c.rim, (c.shift s).reading, hnear x hx, hsb,
      fun a ha haA ↦ hno x hx a haA ha⟩
  obtain ⟨a, ha⟩ := exists_nbr hG v
  have hav : a ≠ v := by obtain ⟨e, he⟩ := ha; exact (joins_ne hs he).symm
  obtain ⟨C, hC⟩ := everyRim_core hB hR hGap hRule V E G hG h5 hN hP v
  obtain ⟨r, hr0, c⟩ := exists_reading hB hR hG hC hav
  subst hr0
  generalize hn : Fintype.card V - 1 = n at c
  have hcut : (C.filter (Crosses G A)).card % 2 = 0 := by
    rw [cut_parity, Finset.sum_congr rfl fun x hx ↦ hC.two x fun h ↦ hvA (h ▸ hx),
      Finset.sum_const, smul_eq_mul]
    omega
  have hall : ((Finset.univ : Finset E).filter (Crosses G A)).card = 5 := hA.2
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset E).filter (Crosses G A)) (fun e ↦ e ∈ C)
  rw [hall, Finset.filter_filter, Finset.filter_filter] at hsplit
  have hCe : (Finset.univ : Finset E).filter (fun e ↦ Crosses G A e ∧ e ∈ C) =
      C.filter (Crosses G A) := by
    ext e; simp [and_comm]
  rw [hCe] at hsplit
  by_cases h2 : (C.filter (Crosses G A)).card ≤ 2
  · exact hfin v hvv c ⟨_, hav, hnear _ (mem_closed.2 (.inr ha))⟩ h2
  · have h4 : (C.filter (Crosses G A)).card = 4 := by omega
    obtain ⟨β, γ, hranks, -⟩ := gaps hGap h5 hP c ha
    have h3 := (transition_main hB hR hGap hRule V E G hG h5 hP v C r β γ hC c.reading
      (by rw [hn]; exact hranks)).2.2
    obtain ⟨h1β, hβγ, hγn, hanc⟩ := hranks
    have aβ : IsAnchor G v (r β) := (hanc β (by omega)).2 (.inr (.inl rfl))
    have aγ : IsAnchor G v (r γ) := (hanc γ hγn).2 (.inr (.inr rfl))
    have hanA : ∀ {x}, IsAnchor G v x → x ∉ A := fun h ↦ hnear _ (mem_closed.2 (.inr h))
    -- a mark whose matching has one edge in the cut
    have key : ∀ t, IsAnchor G v (r (t + 0)) →
        ((markMatching G C (Finset.univ.erase v) (fun i ↦ r (t + i))).filter
          (Crosses G A)).card ≤ 1 →
        ∃ w ∈ closedNbhd G v, ∃ C r, IsRimBlock G A w C r := by
      intro t hat h1
      have ct := c.shift t
      obtain ⟨β', γ', hr', -⟩ := gaps hGap h5 hP ct hat
      obtain ⟨s, hs', -⟩ := transition_core hRule h5 hP ct hr'
      refine hfin _ (mem_closed.2 (.inr hat)) hs' ⟨v, (ct.ne 0).symm, hvA⟩ ?_
      have hsub : (transition G v C (fun i ↦ r (t + i))).filter (Crosses G A) ⊆
          (markMatching G C (Finset.univ.erase v) (fun i ↦ r (t + i))).filter (Crosses G A) ∪
          (Finset.univ : Finset E).filter (fun e ↦ Crosses G A e ∧ ¬ e ∈ C) := by
        intro e he
        obtain ⟨he, hex⟩ := Finset.mem_filter.1 he
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases mem_transition.1 he with h | h | h
        · obtain ⟨-, -, -, -, h⟩ := mem_chord.1 h
          exact .inr ⟨Finset.mem_univ e, hex, h⟩
        · exact .inl ⟨h, hex⟩
        · exact .inr ⟨Finset.mem_univ e, hex, not_mem_of_zero hs hC.zero h.1⟩
      have h6 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have o0 := mark_odd c hodd hvA (hanA ha)
    have oβ := mark_odd (c.shift β) hodd hvA (hanA aβ)
    have oγ := mark_odd (c.shift γ) hodd hvA (hanA aγ)
    have hsum : ((markMatching G C (Finset.univ.erase v) r).filter (Crosses G A)).card +
        ((markMatching G C (Finset.univ.erase v) (fun i ↦ r (β + i))).filter (Crosses G A)).card +
        ((markMatching G C (Finset.univ.erase v) (fun i ↦ r (γ + i))).filter (Crosses G A)).card ≤
        8 := by
      have hcnt : ∀ T : Finset E, T ⊆ C → (T.filter (Crosses G A)).card =
          ∑ e ∈ C.filter (Crosses G A), if e ∈ T then 1 else 0 := by
        intro T hT
        rw [← Finset.card_filter, Finset.filter_filter]
        congr 1
        ext e
        rw [Finset.mem_filter, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hT h.1, h.2, h.1⟩, fun h ↦ ⟨h.2.2, h.2.1⟩⟩
      rw [hcnt _ fun e he ↦ (mark_sub he).1, hcnt _ fun e he ↦ (mark_sub he).1,
        hcnt _ fun e he ↦ (mark_sub he).1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum (g := fun _ ↦ 2) fun e he ↦ ?_).trans ?_
      · have h6 := (h3 e (Finset.mem_filter.1 he).1).2
        split_ifs <;> first | omega | (exfalso; exact h6 ⟨‹_›, ‹_›, ‹_›⟩)
      · rw [Finset.sum_const, h4]; decide
    by_cases h1 : ((markMatching G C (Finset.univ.erase v) r).filter (Crosses G A)).card ≤ 1
    · exact key 0 (by simpa using ha) (by simpa using h1)
    · by_cases h1' : ((markMatching G C (Finset.univ.erase v) (fun i ↦ r (β + i))).filter
          (Crosses G A)).card ≤ 1
      · exact key β aβ h1'
      · exact key γ aγ (by omega)

/-- The neighbours of a vertex. -/
noncomputable def nbrs (G : LoopMultigraph V E) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ IsNbr G x y

theorem mem_nbrs {x y : V} : y ∈ nbrs G x ↔ IsNbr G x y := by
  classical
  simp [nbrs]

theorem card_nbrs (hG : IsSnark G) (x : V) : (nbrs G x).card ≤ 3 := by
  have h1 : (Finset.univ.filter fun e ↦ AtVertex G e x).card = 3 := by
    rw [← degIn_eq hG.simple, ← hG.cubic x]
    exact Fintype.card_subtype (fun h : E × Fin 2 ↦ G.endAt h.1 h.2 = x) |>.symm
  rw [← h1]
  refine (Finset.card_le_card (t := (Finset.univ.filter fun e ↦ AtVertex G e x).image
    fun e ↦ if G.endAt e 0 = x then G.endAt e 1 else G.endAt e 0) ?_).trans Finset.card_image_le
  intro y hy
  obtain ⟨e, he⟩ := mem_nbrs.1 hy
  refine Finset.mem_image.2 ⟨e, by simp [at_iff.2 ⟨_, he⟩], ?_⟩
  have h2 := joins_ne hG.simple he
  rcases he with ⟨h0, h3⟩ | ⟨h0, h3⟩
  · simp only [h0, h3, ↓reduceIte]
  · simp only [h0, h2.symm, ↓reduceIte]

/-- **Lemma 5.9.** -/
theorem reach_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hOrd : OrderStatement.{u, v}) : ReachStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG A hA hcard
  have hN := hOrd V E G hG
  -- the outer ends of the cut
  let O : Finset V := Finset.univ.filter fun x ↦ x ∉ A ∧ ∃ y ∈ A, IsNbr G x y
  have hO : O.card ≤ 5 := by
    rw [← hA.2]
    refine (Finset.card_le_card (t := (ports G A).image
      fun e ↦ if G.endAt e 0 ∈ A then G.endAt e 1 else G.endAt e 0) ?_).trans Finset.card_image_le
    intro x hx
    obtain ⟨-, hxA, y, hy, e, he⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_image.2 ⟨e, (inner_joins (joins_symm he) hy hxA).1, ?_⟩
    rcases he with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [h0, hxA, ↓reduceIte]
    · simp only [h0, h1, hy, ↓reduceIte]
  let B : Finset V := O ∪ O.biUnion fun x ↦ nbrs G x \ A
  have hBc : B.card ≤ 15 := by
    have h1 : (O.biUnion fun x ↦ nbrs G x \ A).card ≤ O.card * 2 := by
      refine Finset.card_biUnion_le_card_mul _ _ _ fun x hx ↦ ?_
      obtain ⟨-, -, y, hy, hxy⟩ := Finset.mem_filter.1 hx
      have h2 := card_nbrs hG.snark x
      have h3 : nbrs G x \ A ⊂ nbrs G x := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun h ↦ ?_⟩
        have h4 := mem_nbrs.2 hxy
        rw [← h] at h4
        exact (Finset.mem_sdiff.1 h4).2 hy
      have := Finset.card_lt_card h3
      omega
    have := Finset.card_union_le O (O.biUnion fun x ↦ nbrs G x \ A)
    change (O ∪ O.biUnion fun x ↦ nbrs G x \ A).card ≤ 15
    omega
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A ∪ B := by
    by_contra h
    push Not at h
    have h1 : A ∪ B = Finset.univ := Finset.eq_univ_of_forall h
    have h2 := Finset.card_union_le A B
    rw [h1, Finset.card_univ] at h2
    omega
  rw [Finset.mem_union, not_or] at hv
  obtain ⟨hvA, hvB⟩ := hv
  have hvO : v ∉ O := fun h ↦ hvB (Finset.mem_union_left _ h)
  have hOm : ∀ x, x ∉ A → ∀ y ∈ A, IsNbr G x y → x ∈ O := fun x hx y hy h ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ x, hx, y, hy, h⟩
  obtain ⟨w, -, C, r, h⟩ := passage_core hB hR hGap hRule V E G hG.snark hG.five hG.near
    hG.noPair A v hA hvA (by
      intro x hx y hy hxy
      rcases mem_closed.1 hx with rfl | hvx
      · exact hvO (hOm _ hvA y hy hxy)
      · by_cases hxA : x ∈ A
        · exact hvO (hOm v hvA x hxA hvx)
        · refine hvB (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hOm x hxA y hy hxy, ?_⟩))
          exact Finset.mem_sdiff.2 ⟨mem_nbrs.2 (anchor_symm hvx), hvA⟩)
  exact ⟨w, C, r, h⟩

/-- **Lemma 5.10.** -/
theorem girthSix_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v})
    (hOrd : OrderStatement.{u, v}) : GirthSixStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG Q
  have hN := hOrd V E G hG
  have h5 := hG.snark.girth Q
  by_contra hlt
  have hQ : Q.edges.card = 5 := by omega
  set A := G.edgeSupport Q.edges with hAdef
  have hdeg : ∀ x, x ∉ A → G.degreeIn Q.edges x = 0 := fun x hx ↦ by
    by_contra h
    exact hx ((G.degreeIn_pos_iff_mem_edgeSupport _ _).1 (by omega))
  have hAc : A.card = 5 := by
    have h1 := G.sum_degreeIn Q.edges
    have h2 : ∑ x ∈ A, G.degreeIn Q.edges x = ∑ x, G.degreeIn Q.edges x :=
      Finset.sum_subset (Finset.subset_univ A) fun x _ hx ↦ hdeg x hx
    have h3 : ∑ x ∈ A, G.degreeIn Q.edges x = ∑ _x ∈ A, 2 :=
      Finset.sum_congr rfl fun x hx ↦ Q.twoRegular x hx
    have h4 : ∑ _x ∈ A, 2 = A.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hin : ∀ e ∈ Q.edges, Inside G A e := fun e he ↦
    ⟨(G.mem_edgeSupport_iff).2 ⟨e, he, 0, rfl⟩, (G.mem_edgeSupport_iff).2 ⟨e, he, 1, rfl⟩⟩
  have hcyc : HasCycle G A := by
    refine ⟨Q.edges, Q.nonempty, Finset.subset_univ _, ?_, hin⟩
    rw [G.isEvenEdgeSet_iff_even_degree]
    intro x
    by_cases hx : x ∈ A
    · rw [Q.twoRegular x hx]; exact even_two
    · rw [hdeg x hx]; exact Even.zero
  have hcut : cutCard G A ≤ 5 := by
    have h1 := Forest.cutCountStatement V E G hG.snark.cubic A
    have h2 : Q.edges.card ≤ insideCard G Finset.univ A :=
      Finset.card_le_card fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ e, hin e he⟩
    omega
  have hcomp : Aᶜ.card = Fintype.card V - 5 := by rw [Finset.card_compl, hAc]
  have hcyc' : HasCycle G Aᶜ := by
    by_contra h
    have h1 := Forest.forestStatement V E G hG.snark.cubic Aᶜ (Finset.card_pos.1 (by omega)) h
    rw [Shore.cutCard_compl] at h1
    omega
  have hA : IsShore G A 5 := ⟨⟨hcyc, hcyc'⟩, le_antisymm hcut (hG.five A ⟨hcyc, hcyc'⟩)⟩
  obtain ⟨w, C, r, hb⟩ := reach_core hB hR hGap hRule hOrd V E G hG A hA (by omega)
  obtain ⟨l, s, h, hnd, hl, hs, hh, -, ⟨μ, hμ, hμp, hhe, hμl, -, -⟩, -⟩ :=
    interval_core hB hR hGap hRule V E G hG.snark hG.five hG.noPair A w C r 2 hA hAc hb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rw [Nat.even_iff] at hhe
  have hl' := Finset.mem_Icc.1 hl
  have hs' := Finset.mem_Icc.1 hs
  have hh' := Finset.mem_Icc.1 hh
  by_cases h2 : h = 2
  · refine no_common ⟨h, hμ⟩ hμp (j := 5) (x := l) (by simp) rfl hl (by omega) ?_
    rw [hμl]
    unfold ivPartner
    split_ifs <;> omega
  · refine no_common ⟨h, hμ⟩ hμp (j := 1) (x := l) (by simp) rfl hl (by omega) ?_
    rw [hμl]
    unfold ivPartner
    split_ifs <;> omega

end Rim
end FrankNonStrong
end GraphPuzzles
