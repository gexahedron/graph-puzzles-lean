module

public import GraphPuzzles.FiveFlowOddness.ForestMain

@[expose] public section

/-!
# Shores of smallest cyclic cuts, and the girth

* `threeConnStatement`: without cyclic cuts of fewer than three edges a cubic graph is
  3-edge-connected;
* `goodShoreStatement`: the shores of a smallest cyclic cut of three to five edges are connected,
  have no bridge, and the cut edges have different ends in them;
* `girthStatement`: without cyclic cuts of fewer than six edges a cubic graph of order at least
  nine has girth at least six.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Shore

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- The two shores of a cut have the same cut edges. -/
theorem cutCard_compl (G : LoopMultigraph V E) (X : Finset V) :
    cutCard G Xᶜ = cutCard G X := by
  unfold cutCard
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Crosses, Finset.mem_compl]
  tauto

omit [DecidableEq E] in
/-- A cycle in a vertex set lies in every larger one. -/
theorem HasCycle.mono {G : LoopMultigraph V E} {X Y : Finset V} (h : HasCycle G X)
    (hXY : X ⊆ Y) : HasCycle G Y := by
  obtain ⟨C, hne, hs, hev, hin⟩ := h
  exact ⟨C, hne, hs, hev, fun e he ↦ ⟨hXY (hin e he).1, hXY (hin e he).2⟩⟩

omit [DecidableEq E] in
/-- The condition on cyclic cuts weakens when the bound decreases. -/
theorem NoCyclicCutBelow.mono {G : LoopMultigraph V E} {c d : ℕ} (h : NoCyclicCutBelow G d)
    (hcd : c ≤ d) : NoCyclicCutBelow G c := fun X hX ↦ hcd.trans (h X hX)

theorem threeConnStatement : ThreeConnStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg _ _ hno X hX ⟨w, hw⟩
  by_cases h1 : HasCycle G X
  · by_cases h2 : HasCycle G Xᶜ
    · exact hno X ⟨h1, h2⟩
    · have := Forest.forestStatement V E G hdeg Xᶜ ⟨w, Finset.mem_compl.mpr hw⟩ h2
      have := Finset.card_pos.mpr ⟨w, Finset.mem_compl.mpr hw⟩
      rw [← cutCard_compl]
      omega
  · have := Forest.forestStatement V E G hdeg X hX h1
    have := Finset.card_pos.mpr hX
    omega

/-- The cuts of the two colour classes of `X`: an edge of `S` between the classes is counted
twice in addition to the cut of `X`. -/
theorem cutCard_split (G : LoopMultigraph V E) (X : Finset V) (c : V → Bool) (S : Finset E)
    (hS : ∀ f, f ∉ S → Inside G X f → c (G.endAt f 0) = c (G.endAt f 1)) :
    cutCard G (X.filter fun w ↦ c w = true) + cutCard G (X.filter fun w ↦ c w = false) ≤
      cutCard G X + 2 * S.card := by
  have hcard : 2 * S.card = ∑ f, if f ∈ S then 2 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcard]
  unfold cutCard
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have h := hS f
  unfold Inside at h
  unfold Crosses
  simp only [Finset.mem_filter]
  by_cases hf : f ∈ S <;> by_cases h0 : G.endAt f 0 ∈ X <;> by_cases h1 : G.endAt f 1 ∈ X <;>
    cases hc0 : c (G.endAt f 0) <;> cases hc1 : c (G.endAt f 1) <;> simp_all

omit [DecidableEq E] in
/-- An even edge set that does not cross `Y` and has an edge inside `Y` gives a cycle in `Y`. -/
theorem hasCycle_of_not_crosses (G : LoopMultigraph V E) (Y : Finset V) (C : Finset E)
    (hC : G.IsEvenEdgeSet C) (hY : ∀ f ∈ C, ¬ Crosses G Y f) {f : E} (hf : f ∈ C)
    (hfY : Inside G Y f) : HasCycle G Y := by
  refine ⟨C.filter (Inside G Y), ⟨f, Finset.mem_filter.mpr ⟨hf, hfY⟩⟩, Finset.subset_univ _, ?_,
    fun e he ↦ (Finset.mem_filter.mp he).2⟩
  intro w
  change G.boundary (C.filter (Inside G Y)) w = 0
  by_cases hw : w ∈ Y
  · have h : G.boundary C w = 0 := hC w
    rw [← h]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hne ↦ ?_
    have hcr := hY e he
    have hni : ¬ Inside G Y e := fun h ↦ hne (Finset.mem_filter.mpr ⟨he, h⟩)
    unfold Crosses at hcr
    unfold Inside at hni
    have h0 : G.endAt e 0 ≠ w := by rintro rfl; tauto
    have h1 : G.endAt e 1 ≠ w := by rintro rfl; tauto
    simp [edgeIncidence_eq_ite, h0, h1]
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    have hi := (Finset.mem_filter.mp he).2
    have h0 : G.endAt e 0 ≠ w := fun h ↦ hw (h ▸ hi.1)
    have h1 : G.endAt e 1 ≠ w := fun h ↦ hw (h ▸ hi.2)
    simp [edgeIncidence_eq_ite, h0, h1]

omit [DecidableEq E] in
theorem innerEnd_mem {G : LoopMultigraph V E} {X : Finset V} {e : E} (he : e ∈ ports G X) :
    innerEnd G X e ∈ X := by
  have h := (Finset.mem_filter.mp he).2
  unfold Crosses at h
  unfold innerEnd
  split_ifs with h0
  · exact h0
  · tauto

/-- The number of ends of `e` at `w`. -/
def inc (G : LoopMultigraph V E) (w : V) (e : E) : ℕ :=
  (if G.endAt e 0 = w then 1 else 0) + (if G.endAt e 1 = w then 1 else 0)

omit [DecidableEq E] in
theorem inc_pos_of_innerEnd {G : LoopMultigraph V E} {X : Finset V} {e : E} {w : V}
    (h : innerEnd G X e = w) : 1 ≤ inc G w e := by
  unfold innerEnd at h
  unfold inc
  split_ifs at h with h0 <;> simp [h]

/-- If two cut edges of `X` meet at `w ∈ X`, at most one edge inside `X` has an end at `w`. -/
theorem card_inside_at_le (G : LoopMultigraph V E) (hdeg : ∀ w, G.degree w = 3) (X : Finset V)
    {e e' : E} (he : e ∈ ports G X) (he' : e' ∈ ports G X) (hne : e ≠ e') {w : V}
    (hw : innerEnd G X e = w) (hw' : innerEnd G X e' = w) :
    (Finset.univ.filter fun f ↦ Inside G X f ∧ 1 ≤ inc G w f).card ≤ 1 := by
  set T := Finset.univ.filter fun f ↦ Inside G X f ∧ 1 ≤ inc G w f with hT
  have hout : ∀ f ∈ ports G X, f ∉ T := by
    intro f hf hfT
    have h1 := (Finset.mem_filter.mp hf).2
    have h2 := (Finset.mem_filter.mp hfT).2.1
    unfold Crosses at h1
    unfold Inside at h2
    tauto
  have hc : (insert e (insert e' T)).card = T.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hout e he]),
      Finset.card_insert_of_notMem (hout e' he')]
  have hsum : ∑ f, inc G w f = 3 := (Forest.degree_eq_sum G w).symm.trans (hdeg w)
  have h1 : (insert e (insert e' T)).card ≤ ∑ f ∈ insert e (insert e' T), inc G w f := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact inc_pos_of_innerEnd hw
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact inc_pos_of_innerEnd hw'
    · exact (Finset.mem_filter.mp hf).2.2
  have h2 : ∑ f ∈ insert e (insert e' T), inc G w f ≤ ∑ f, inc G w f :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- The cut edges of a smallest cyclic cut have different ends in the shore. -/
theorem innerEnd_ne (G : LoopMultigraph V E) (hdeg : ∀ w, G.degree w = 3) (hB : G.IsBridgeless)
    (X : Finset V) (hno : NoCyclicCutBelow G (cutCard G X)) (hcyc : IsCyclicCut G X)
    {e e' : E} (he : e ∈ ports G X) (he' : e' ∈ ports G X) (hne : e ≠ e') :
    innerEnd G X e ≠ innerEnd G X e' := by
  intro heq
  have hloop := Forest.looplessStatement V E G hB hdeg
  set w := innerEnd G X e' with hw
  have hwX : w ∈ X := innerEnd_mem he'
  set T := Finset.univ.filter fun f ↦ Inside G X f ∧ 1 ≤ inc G w f with hT
  have hT1 : T.card ≤ 1 := card_inside_at_le G hdeg X he he' hne heq rfl
  have hmem : ∀ f, Inside G X f → f ∉ T → Inside G (X.erase w) f := by
    intro f hf hfT
    have h : ¬ 1 ≤ inc G w f := fun h ↦ hfT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, h⟩)
    unfold inc at h
    refine ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ h (by simp [h0]), hf.1⟩,
      Finset.mem_erase.mpr ⟨fun h0 ↦ h (by simp [h0]), hf.2⟩⟩
  -- the cut of `X \ {w}` is smaller
  have hin : insideCard G Finset.univ X ≤ insideCard G Finset.univ (X.erase w) + T.card := by
    refine (Finset.card_le_card fun f hf ↦ ?_).trans (Finset.card_union_le _ _)
    have hf := (Finset.mem_filter.mp hf).2
    by_cases hfT : f ∈ T
    · exact Finset.mem_union_right _ hfT
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem f hf hfT⟩)
  have hc1 := Forest.cutCountStatement V E G hdeg X
  have hc2 := Forest.cutCountStatement V E G hdeg (X.erase w)
  have hc3 := Finset.card_erase_add_one hwX
  -- a cycle in `X` avoids `w`
  obtain ⟨⟨C, hCne, -, hCev, hCin⟩, hcyc'⟩ := hcyc
  have hav : ∀ f ∈ C, f ∉ T := by
    have hev := Forest.factorPortsEvenStatement V E G C {w} hCev
    have hsub : C ∩ T ⊆ (ports G {w}).filter fun f ↦ f ∈ C := by
      intro f hf
      obtain ⟨hfC, hfT⟩ := Finset.mem_inter.mp hf
      have h := (Finset.mem_filter.mp hfT).2.2
      have hl := hloop f
      unfold inc at h
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfC⟩
      unfold Crosses
      simp only [Finset.mem_singleton]
      by_cases h0 : G.endAt f 0 = w <;> by_cases h1 : G.endAt f 1 = w <;> simp_all
    have hsup : ((ports G {w}).filter fun f ↦ f ∈ C) ⊆ T := by
      intro f hf
      obtain ⟨hfp, hfC⟩ := Finset.mem_filter.mp hf
      have h := (Finset.mem_filter.mp hfp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCin f hfC, ?_⟩
      unfold Crosses at h
      simp only [Finset.mem_singleton] at h
      unfold inc
      rcases h with h | h <;> simp [h]
    have hle := Finset.card_le_card hsup
    obtain ⟨k, hk⟩ := hev
    have h0 : ((ports G {w}).filter fun f ↦ f ∈ C) = ∅ := Finset.card_eq_zero.mp (by omega)
    intro f hfC hfT
    have := hsub (Finset.mem_inter.mpr ⟨hfC, hfT⟩)
    rw [h0] at this
    simp at this
  have hfin := hno (X.erase w)
    ⟨⟨C, hCne, Finset.subset_univ _, hCev, fun f hf ↦ hmem f (hCin f hf) (hav f hf)⟩,
      HasCycle.mono hcyc' (Finset.compl_subset_compl.mpr (Finset.erase_subset _ _))⟩
  omega

/-- Two colours on a shore of a cut with at most five edges are joined by an edge. -/
theorem connectedOn (G : LoopMultigraph V E) (h3 : IsThreeEdgeConnected G) (X : Finset V)
    (hX : cutCard G X ≤ 5) : G.IsConnectedOn X := by
  intro c hc
  have key : ∀ a ∈ X, ∀ b ∈ X, c a = true → c b = false → False := by
    intro a ha b hb hca hcb
    have hs := cutCard_split G X c ∅ fun f _ hf ↦ hc f hf.1 hf.2
    have h1 := h3 (X.filter fun w ↦ c w = true) ⟨a, by simp [ha, hca]⟩ ⟨b, by simp [hcb]⟩
    have h2 := h3 (X.filter fun w ↦ c w = false) ⟨b, by simp [hb, hcb]⟩ ⟨a, by simp [hca]⟩
    simp only [Finset.card_empty] at hs
    omega
  intro a ha b hb
  cases hca : c a <;> cases hcb : c b
  · rfl
  · exact (key b hb a ha hcb hca).elim
  · exact (key a ha b hb hca hcb).elim
  · rfl

/-- A shore of a smallest cyclic cut has no bridge. -/
theorem noBridge (G : LoopMultigraph V E) (h3 : IsThreeEdgeConnected G)
    (X : Finset V) (hno : NoCyclicCutBelow G (cutCard G X)) (hcyc : IsCyclicCut G X) (e : E)
    (he : Inside G X e) (c : V → Bool)
    (hc : ∀ f, f ≠ e → Inside G X f → c (G.endAt f 0) = c (G.endAt f 1)) :
    c (G.endAt e 0) = c (G.endAt e 1) := by
  by_contra hne
  have hs := cutCard_split G X c {e} fun f hf ↦ hc f (by simpa using hf)
  rw [Finset.card_singleton] at hs
  -- both colours occur in `X`
  have hex : ∀ b : Bool, ∃ w ∈ X, c w = b := by
    intro b
    by_cases h : c (G.endAt e 0) = b
    · exact ⟨_, he.1, h⟩
    · refine ⟨_, he.2, ?_⟩
      revert h hne
      cases c (G.endAt e 0) <;> cases c (G.endAt e 1) <;> cases b <;> simp
  obtain ⟨a, haX, ha⟩ := hex true
  obtain ⟨b, hbX, hb⟩ := hex false
  have h1 := h3 (X.filter fun w ↦ c w = true) ⟨a, by simp [haX, ha]⟩ ⟨b, by simp [hb]⟩
  have h2 := h3 (X.filter fun w ↦ c w = false) ⟨b, by simp [hbX, hb]⟩ ⟨a, by simp [ha]⟩
  have hac : ∀ t : Bool, ¬ HasCycle G (X.filter fun w ↦ c w = t) := by
    intro t ht
    have := hno _ ⟨ht, HasCycle.mono hcyc.2
      (Finset.compl_subset_compl.mpr (Finset.filter_subset _ _))⟩
    cases t <;> omega
  obtain ⟨C, ⟨f, hf⟩, -, hCev, hCin⟩ := hcyc.1
  -- the cycle does not cross the colour classes
  have hcross : ∀ t : Bool, ∀ g ∈ C, ¬ Crosses G (X.filter fun w ↦ c w = t) g := by
    intro t
    have hev := Forest.factorPortsEvenStatement V E G C (X.filter fun w ↦ c w = t) hCev
    have hsub : ((ports G (X.filter fun w ↦ c w = t)).filter fun g ↦ g ∈ C) ⊆ {e} := by
      intro g hg
      obtain ⟨hgp, hgC⟩ := Finset.mem_filter.mp hg
      have h := (Finset.mem_filter.mp hgp).2
      by_contra hge
      have hcg := hc g (by simpa using hge) (hCin g hgC)
      have hi := hCin g hgC
      unfold Crosses at h
      unfold Inside at hi
      simp only [Finset.mem_filter, hi.1, hi.2, true_and, hcg] at h
      tauto
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    obtain ⟨k, hk⟩ := hev
    have h0 := Finset.card_eq_zero.mp
      (show ((ports G (X.filter fun w ↦ c w = t)).filter fun g ↦ g ∈ C).card = 0 by omega)
    intro g hg hgc
    have : g ∈ (ports G (X.filter fun w ↦ c w = t)).filter fun g ↦ g ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgc⟩, hg⟩
    rw [h0] at this
    simp at this
  have hfX := hCin f hf
  have hfc := hcross (c (G.endAt f 0)) f hf
  refine hac (c (G.endAt f 0)) (hasCycle_of_not_crosses G _ C hCev (hcross _) hf ?_)
  have h0 : G.endAt f 0 ∈ X.filter fun w ↦ c w = c (G.endAt f 0) :=
    Finset.mem_filter.mpr ⟨hfX.1, rfl⟩
  refine ⟨h0, ?_⟩
  by_contra h
  exact hfc (Or.inl ⟨h0, h⟩)

theorem goodShoreStatement : GoodShoreStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg hB hG d X hd3 hd5 hno hcyc hcut
  subst hcut
  have h3 := threeConnStatement V E G hdeg hB hG (NoCyclicCutBelow.mono hno hd3)
  have hdist : ∀ e ∈ ports G X, ∀ e' ∈ ports G X, e ≠ e' →
      innerEnd G X e ≠ innerEnd G X e' :=
    fun e he e' he' hne ↦ innerEnd_ne G hdeg hB X hno hcyc he he' hne
  refine ⟨connectedOn G h3 X hd5, noBridge G h3 X hno hcyc, hdist, ?_⟩
  refine Finset.card_le_card_of_injOn (innerEnd G X) (fun e he ↦ innerEnd_mem he) ?_
  intro e he e' he' h
  by_contra hne
  exact hdist e he e' he' hne h

omit [DecidableEq E] in
/-- An even edge set lies inside a vertex set with at most as many vertices. -/
theorem exists_support (G : LoopMultigraph V E) (C : Finset E) (hC : G.IsEvenEdgeSet C) :
    ∃ X : Finset V, (∀ e ∈ C, Inside G X e) ∧ X.card ≤ C.card := by
  set X := Finset.univ.filter fun w ↦ ∃ e ∈ C, 1 ≤ inc G w e with hX
  refine ⟨X, fun e he ↦ ⟨?_, ?_⟩, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, by simp [inc]⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, by simp [inc]⟩
  have hlow : ∀ w ∈ X, 2 ≤ ∑ e ∈ C, inc G w e := by
    intro w hw
    obtain ⟨e, he, h1⟩ := (Finset.mem_filter.mp hw).2
    have h2 := h1.trans (Finset.single_le_sum (f := inc G w) (fun _ _ ↦ Nat.zero_le _) he)
    have h3 : ((∑ e ∈ C, inc G w e : ℕ) : ZMod 2) = 0 := by
      have h : G.boundary C w = 0 := hC w
      rw [← h, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp [inc, edgeIncidence_eq_ite]
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff_even).mp h3
    omega
  have hup : ∑ w ∈ X, ∑ e ∈ C, inc G w e ≤ ∑ e ∈ C, 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    unfold inc
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    split_ifs <;> omega
  have h := (Finset.sum_le_sum hlow).trans hup
  simp only [Finset.sum_const, smul_eq_mul] at h
  omega

theorem girthStatement : GirthStatement.{u, v} := by
  intro V E _ _ _ _ G hdeg _ _ hno hcard C hne hev
  by_contra hlt
  obtain ⟨X, hin, hXC⟩ := exists_support G C hev
  have h1 := Forest.cutCountStatement V E G hdeg X
  have h2 : C.card ≤ insideCard G Finset.univ X :=
    Finset.card_le_card fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin e he⟩
  have h3 := Finset.card_add_card_compl X
  rcases Finset.eq_empty_or_nonempty Xᶜ with h0 | h0
  · rw [h0, Finset.card_empty] at h3
    omega
  · have hac : ¬ HasCycle G Xᶜ := fun h ↦ by
      have := hno X ⟨⟨C, hne, Finset.subset_univ _, hev, hin⟩, h⟩
      omega
    have h4 := Forest.forestStatement V E G hdeg Xᶜ h0 hac
    rw [cutCard_compl] at h4
    omega

end Shore
end FiveFlowOddness
end GraphPuzzles
