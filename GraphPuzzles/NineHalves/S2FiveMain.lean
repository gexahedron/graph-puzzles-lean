module

public import GraphPuzzles.NineHalves.S2CutBasic
public import GraphPuzzles.NineHalves.S2RunBasic
public import GraphPuzzles.NineHalves.S2RimMain
public import GraphPuzzles.FiveFlowOddness.ShoreMain

@[expose] public section

/-! # The shape of a cyclic five-cut -/

namespace GraphPuzzles
namespace NineHalves
namespace S2Five

open LoopMultigraph SixFlow FiveFlowOddness

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- An end in `X` of an edge of the cut is its inner end. -/
theorem innerEnd_eq {G : LoopMultigraph V E} {X : Finset V} {e : E} (h : Crosses G X e)
    {i : Fin 2} (hi : G.endAt e i ∈ X) : innerEnd G X e = G.endAt e i := by
  unfold innerEnd
  unfold Crosses at h
  fin_cases i
  · have h0 : G.endAt e 0 ∈ X := hi
    simp [h0]
  · have h1 : G.endAt e 1 ∈ X := hi
    have h0 : G.endAt e 0 ∉ X := by tauto
    simp [h0]

/-- The edges of a smallest cyclic cut of a bridgeless cubic graph have no common ends. -/
theorem ends_ne [DecidableEq E] {G : LoopMultigraph V E} (hdeg : ∀ w, G.degree w = 3)
    (hB : G.IsBridgeless) {X : Finset V} (hno : NoCyclicCutBelow G (cutCard G X))
    (hX : IsCyclicCut G X) {e e' : E} (he : Crosses G X e) (he' : Crosses G X e')
    (hne : e ≠ e') (i j : Fin 2) : G.endAt e i ≠ G.endAt e' j := by
  intro h
  by_cases hi : G.endAt e i ∈ X
  · refine Shore.innerEnd_ne G hdeg hB X hno hX (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, he'⟩) hne ?_
    rw [innerEnd_eq he hi, innerEnd_eq he' (h ▸ hi), h]
  · have hc : ∀ f, Crosses G X f → Crosses G Xᶜ f := fun f hf ↦ by
      unfold Crosses at hf ⊢
      simp only [Finset.mem_compl]
      tauto
    have hi' : G.endAt e i ∈ Xᶜ := Finset.mem_compl.2 hi
    refine Shore.innerEnd_ne G hdeg hB Xᶜ (by rwa [Shore.cutCard_compl])
      ⟨hX.2, by rw [compl_compl]; exact hX.1⟩
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc e he⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc e' he'⟩) hne ?_
    rw [innerEnd_eq (hc e he) hi', innerEnd_eq (hc e' he') (h ▸ hi'), h]

end General

variable {n : ℕ} [NeZero n]

/-- The graph of a frame with at least two labels is bridgeless. -/
theorem graph_isBridgeless (F : Frame n) (hn : 2 ≤ n) : F.graph.IsBridgeless := by
  rintro (⟨d, u⟩ | u) a h
  · -- a set of labels that is left by a rim edge is entered by another one
    change a (d, u) = a (d, F.succ d u)
    have h1 : ∀ w, w ≠ u → a (d, w) = a (d, F.succ d w) := fun w hw ↦
      h (.inl (d, w)) (by simpa using hw)
    by_contra hne
    set K : Finset (Fin n) := Finset.univ.filter fun w ↦ a (d, w) = true with hK
    have hmem : ∀ w, w ∈ K ↔ a (d, w) = true := fun w ↦ by simp [hK]
    have hc := S2Cut.card_enter F d K
    unfold Frame.runs at hc
    by_cases hu : a (d, u) = true
    · have h2 : (Finset.univ.filter fun w ↦ w ∉ K ∧ F.succ d w ∈ K) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun w _ hw ↦ ?_
        rw [hmem, hmem] at hw
        by_cases hwu : w = u
        · exact hw.1 (hwu ▸ hu)
        · exact hw.1 ((h1 w hwu).trans hw.2)
      have h3 : u ∈ Finset.univ.filter fun w ↦ w ∈ K ∧ F.succ d w ∉ K := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem u).2 hu, fun h4 ↦ hne ?_⟩
        rw [hu, (hmem _).1 h4]
      rw [h2, Finset.card_empty] at hc
      have := Finset.card_pos.2 ⟨u, h3⟩
      omega
    · have h2 : (Finset.univ.filter fun w ↦ w ∈ K ∧ F.succ d w ∉ K) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun w _ hw ↦ ?_
        rw [hmem, hmem] at hw
        by_cases hwu : w = u
        · exact hu (hwu ▸ hw.1)
        · exact hw.2 ((h1 w hwu).symm.trans hw.1)
      have h3 : u ∈ Finset.univ.filter fun w ↦ w ∉ K ∧ F.succ d w ∈ K := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h4 ↦ hu ((hmem u).1 h4), ?_⟩
        rw [hmem]
        by_contra h4
        exact hne (by rw [Bool.not_eq_true] at hu h4; rw [hu, h4])
      rw [h2, Finset.card_empty] at hc
      have := Finset.card_pos.2 ⟨u, h3⟩
      omega
  · change a (false, u) = a (true, u)
    -- each rim has one colour, and there is another spoke
    have h1 : ∀ d v w, a (d, v) = a (d, w) := fun d v w ↦ by
      have key : ∀ i, a (d, F.fwd d v i) = a (d, v) := fun i ↦ by
        induction i with
        | zero => rw [S2Dist.fwd_zero]
        | succ i ih =>
          rw [← S2Dist.succ_fwd, ← ih]
          exact (h (.inl (d, F.fwd d v i)) (by simp)).symm
      rw [← S2Dist.fwd_dist F d v w, key]
    have h2 : a (false, F.succ false u) = a (true, F.succ false u) :=
      h (.inr (F.succ false u)) fun h3 ↦ S2Dist.succ_ne F false hn u (Sum.inr.inj h3)
    rw [h1 false u (F.succ false u), h2, h1 true (F.succ false u) u]

omit [NeZero n] in
theorem card_lift (K : Finset (Fin n)) : (Frame.lift K).card = 2 * K.card := by
  have h : Frame.lift K = (Finset.univ : Finset Bool) ×ˢ K := by
    ext v; simp [Frame.lift]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_bool]

omit [NeZero n] in
/-- The sets of labels of the two paths of a shore with the split label `t`. -/
theorem onRim_of_isLongPath {X : Finset (Frame.Vertex n)} {c : Bool} {t : Fin n}
    (h : Frame.IsLongPath X c t) :
    t ∉ Frame.fullLabels X ∧ Frame.onRim c X = insert t (Frame.fullLabels X) ∧
      Frame.onRim (!c) X = Frame.fullLabels X := by
  obtain ⟨hs, ht⟩ := h
  have h1 := (hs t).2 rfl
  have h2 : ∀ u, u ≠ t → ((false, u) ∈ X ↔ (true, u) ∈ X) := fun u hu ↦
    not_not.1 fun h ↦ hu ((hs u).1 h)
  unfold Frame.IsSplit at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [S2Cut.mem_fullLabels]; tauto
  · ext u
    rw [Finset.mem_insert, S2Cut.mem_onRim, S2Cut.mem_fullLabels]
    by_cases hu : u = t
    · subst hu; simp [ht]
    · have := h2 u hu
      cases c <;> tauto
  · ext u
    rw [S2Cut.mem_onRim, S2Cut.mem_fullLabels]
    by_cases hu : u = t
    · subst hu; cases c <;> simp only [Bool.not_false, Bool.not_true] <;> tauto
    · have := h2 u hu
      cases c <;> simp only [Bool.not_false, Bool.not_true] <;> tauto

/-- **v1 Lemma 2.5** (`pre:fivecut`). -/
theorem preFivecutStatement : PreFivecutStatement := by
  intro n _ F hcyc hn X hX h5
  have hends : ∀ e e', Crosses F.graph X e → Crosses F.graph X e' → e ≠ e' →
      ∀ i j, F.graph.endAt e i ≠ F.graph.endAt e' j := fun e e' he he' hne i j ↦
    ends_ne (S2Num.degree_graph F) (graph_isBridgeless F (by omega)) (by rwa [h5]) hX he he' hne i j
  have hsum := S2Cut.cutCard_eq F X
  have hrun := fun c ↦ S2Cut.rimCut_eq_runs F c X
  have hcount : (∀ c, F.rimCut c X = 2) ∧ F.spokeCut X = 1 := by
    have r0 := hrun false
    have r1 := hrun true
    rcases S2Rim.preRimCutStatement n F (by omega) X hX with h | ⟨h, h'⟩
    · have h0 := h false
      have h1 := h true
      refine ⟨fun c ↦ ?_, by omega⟩
      cases c <;> omega
    · have h0 := h false
      have h1 := h true
      omega
  have hint : ∀ c, F.IsInterval c (Frame.onRim c X) := fun c ↦ by
    have h1 := hrun c
    have h2 := hcount.1 c
    exact (S2Run.isInterval_iff_runs F c).2 (by omega)
  refine ⟨hends, hcount, fun c ↦ ⟨hint c, ?_⟩, ?_⟩
  · rw [S2Cut.onRim_compl]
    exact (S2Run.isInterval_compl F c).2 (hint c)
  -- the split label and the rim of the long path
  have hsp := hcount.2
  rw [S2Cut.spokeCut_eq_card_split] at hsp
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hsp
  have hs : ∀ u, Frame.IsSplit X u ↔ u = t := fun u ↦ by
    have h := Finset.ext_iff.1 ht u
    simpa using h
  obtain ⟨c, hc⟩ : ∃ c, (c, t) ∈ X := by
    have h := (hs t).2 rfl
    unfold Frame.IsSplit at h
    by_cases h0 : (false, t) ∈ X
    · exact ⟨false, h0⟩
    · exact ⟨true, by tauto⟩
  have hlong : Frame.IsLongPath X c t := ⟨hs, hc⟩
  obtain ⟨h1, h2, h3⟩ := onRim_of_isLongPath hlong
  have hspoke : Crosses F.graph X (.inr t) := (S2Cut.crosses_inr_iff_isSplit F).2 ((hs t).2 rfl)
  obtain ⟨i, hi⟩ : ∃ i, F.graph.endAt (.inr t) i = (c, t) := by
    cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hfull : ∀ u, u ≠ t → (c, u) ∈ X → u ∈ Frame.fullLabels X := fun u hu h ↦ by
    have h4 : u ∈ Frame.onRim c X := S2Cut.mem_onRim.2 h
    rw [h2] at h4
    exact (Finset.mem_insert.1 h4).resolve_left hu
  have hsucc : F.succ c t ∈ Frame.fullLabels X := by
    refine hfull _ (S2Dist.succ_ne F c (by omega) t) ?_
    by_contra h
    refine hends (.inr t) (.inl (c, t)) hspoke ((S2Cut.crosses_inl F).2 (by tauto)) (by simp) i 0 ?_
    rw [hi]; rfl
  have hpred : F.pred c t ∈ Frame.fullLabels X := by
    refine hfull _ (S2Dist.pred_ne F c (by omega) t) ?_
    by_contra h
    refine hends (.inr t) (.inl (c, F.pred c t)) hspoke
      ((S2Cut.crosses_inl F).2 (by rw [S2Dist.succ_pred]; tauto)) (by simp) i 1 ?_
    rw [hi]
    change (c, t) = (c, F.succ c (F.pred c t))
    rw [S2Dist.succ_pred]
  exact ⟨c, t, hlong, h1, h2, h3, hsucc, hpred, Finset.one_lt_card.2
    ⟨_, hsucc, _, hpred, S2Dist.succ_ne_pred F c (by omega) t⟩⟩

/-- The long path of the other shore, and the sizes of the shores (after v1 Lemma 2.5). -/
theorem preLongPathStatement : PreLongPathStatement := by
  intro n _ X c t h
  obtain ⟨h1, h2, h3⟩ := onRim_of_isLongPath h
  have h4 : (!c, t) ∉ X := fun h4 ↦ h1 (h3 ▸ S2Cut.mem_onRim.2 h4)
  have hs : ∀ u, Frame.IsSplit Xᶜ u ↔ u = t := fun u ↦ by
    rw [← h.1 u]
    unfold Frame.IsSplit
    simp only [Finset.mem_compl]
    tauto
  have hX : X = insert (c, t) (Frame.lift (Frame.fullLabels X)) := by
    ext ⟨d, u⟩
    rw [Finset.mem_insert, S2Cut.mem_lift, ← S2Cut.mem_onRim]
    by_cases hd : d = c
    · subst hd
      rw [h2, Finset.mem_insert]
      simp
    · obtain rfl : d = !c := by cases c <;> cases d <;> simp_all
      rw [h3]
      simp
  refine ⟨⟨hs, Finset.mem_compl.2 h4⟩, ?_, h1, ?_, hX⟩
  · rw [← h2]
    ext u
    have h5 := Finset.ext_iff.1 h2 u
    have h6 := Finset.ext_iff.1 h3 u
    rw [Finset.mem_insert, S2Cut.mem_onRim] at h5
    rw [S2Cut.mem_onRim] at h6
    rw [S2Cut.mem_fullLabels, Finset.mem_compl, Finset.mem_compl, Finset.mem_compl,
      S2Cut.mem_onRim]
    cases c <;> simp only [Bool.not_false, Bool.not_true] at h6 <;> tauto
  · conv_lhs => rw [hX]
    rw [Finset.card_insert_of_notMem (by rwa [S2Cut.mem_lift]), card_lift]

end S2Five
end NineHalves
end GraphPuzzles
