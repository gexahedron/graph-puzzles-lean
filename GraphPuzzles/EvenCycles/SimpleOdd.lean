module

public import GraphPuzzles.EvenCycles.SplitId

@[expose] public section

/-!
# Lemma 4.2 (`lem:simple-odd`), the reductions

* `reduce_unmarked`: an unmarked edge `e = uv` with `z_u = 0` or with `u` incident with a
  marked edge is removed (`S = K - e`, Lemma 2.4), and `p_u`, `p_v` are identified again.
* `no_marks`: if no such edge exists and some edge is unmarked, then no edge is marked and
  `z_v = 1` for every vertex.
* `no_parallel`: a `3`-edge-connected cubic frame with more than two vertices has no parallel
  edges; `theta_hasECD`: the frame with two vertices and three parallel unmarked edges
  (`H = L(K)` is a cyclic chain of three digons, Lemma 2.3).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

theorem sgn_map_emap {α β : Type*} (f : α → β) (K : SGraph α) : sgn (K.map (emap f)) = sgn K := by
  simp only [sgn, Multiset.map_map]
  rfl

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

open Frame

/-- **Lemma 4.2, first part**: removing an unmarked edge `e = uv` with `z_u = 0` or with `u`
incident with a marked edge. -/
theorem reduce_unmarked [Infinite N] {n : ℕ} (hIH : Thm22Below V N n) (F : Frame V)
    (P : Pres V N) (hcub : F.Cubic) (h3 : F.ThreeEC) (hn : F.vs.card = n) (hP : WF F P)
    (hs : sgn (HH F P) = 0) {d : Dart V} (hdv : d.1 ∈ F.vs) (hd : F.mkd d = false)
    (hz : z P d.1 = 0 ∨ ∃ i, F.mkd (d.1, i) = true) : HasECD (HH F P) := by
  obtain ⟨w, hw⟩ := exists_fresh F P
  set S := F.cutEdge d hcub hd
  set Q := splitPres F P d w
  have hQ : WF S Q := wf_splitPres hcub hd hP hdv hw
  have hmap := HH_splitPres_map hcub hd hP hdv hw
  have hnd : F.mate d ≠ d := hcub d hdv
  have hsQ : sgn (HH S Q) = 0 := by
    rw [← sgn_map_emap (fun y ↦ if y = w then P.ν d else y), hmap, hs]
  have hdec : HasECD (HH S Q) := by
    refine lemma_2_4 hIH n S Q hn (cutEdge_connected hcub hd h3 ⟨_, hdv⟩)
      (cutEdge_bridgeless hcub hd h3) ?_ hQ hsQ
    have h1 := Finset.card_le_card (cutEdge_deg3 hcub hd hdv)
    have h2 := Finset.card_erase_of_mem hdv
    have : 0 < F.vs.card := Finset.card_pos.mpr ⟨_, hdv⟩
    exact lt_of_le_of_lt h1 (by omega)
  have hz' : z Q d.1 = 0 ∨ S.mkd (d.1, d.2 + 1) = true ∨ S.mkd (d.1, d.2 + 2) = true := by
    rcases hz with hz | ⟨i, hi⟩
    · exact Or.inl hz
    · right
      have hid : i ≠ d.2 := by
        rintro rfl; rw [show ((d.1, d.2) : Dart V) = d from rfl, hd] at hi
        exact absurd hi (by decide)
      rcases fin3_cases d.2 i with h' | h' | h'
      · exact absurd h' hid
      · left; rw [← h']; exact hi
      · right; rw [← h']; exact hi
  have := hasECD_identify_at hQ (u := d.1) (k := d.2) hdv (cutEdge_mate_d hcub hd)
    (e := F.mate d) (F.mate_vs _ hdv) (cutEdge_mate_d' hcub hd) (F.loopless d hdv hnd) hz' hdec
  rw [splitPres_ν_d', show ((d.1, d.2) : Dart V) = d from rfl,
    splitPres_ν_of_ne (Ne.symm hnd), hmap] at this
  exact this

/-- **Lemma 4.2, second part**: if no unmarked edge can be removed and some edge is unmarked,
then no edge is marked and every triangle is odd. -/
theorem no_marks (F : Frame V) (P : Pres V N) (hcon : F.Connected)
    (hred : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false →
      z P d.1 ≠ 0 ∧ ∀ i, F.mkd (d.1, i) = false)
    {d₀ : Dart V} (hd₀ : d₀.1 ∈ F.vs) (hd₀m : F.mkd d₀ = false) :
    (∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) ∧ ∀ v ∈ F.vs, z P v = 1 := by
  classical
  set Y := F.vs.filter fun v ↦ ∃ i, F.mkd (v, i) = true
  have hY : Y = ∅ := by
    by_contra hne
    have hYne : Y.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
    have hYv : Y ≠ F.vs := by
      intro e
      have : d₀.1 ∈ Y := e ▸ hd₀
      obtain ⟨-, i, hi⟩ := Finset.mem_filter.mp this
      rw [(hred d₀ hd₀ hd₀m).2 i] at hi
      exact absurd hi (by decide)
    obtain ⟨x, hx⟩ := hcon.2 Y (Finset.filter_subset _ _) hYne hYv
    obtain ⟨hxY, hnx, hout⟩ := (mem_cut F).mp hx
    obtain ⟨hxv, i, hi⟩ := Finset.mem_filter.mp hxY
    by_cases hxm : F.mkd x = true
    · apply hout
      refine Finset.mem_filter.mpr ⟨F.mate_vs x hxv, (F.mate x).2, ?_⟩
      rw [show ((F.mate x).1, (F.mate x).2) = F.mate x from rfl, F.mkd_mate]
      exact hxm
    · have hxf : F.mkd x = false := by simpa using hxm
      rw [(hred x hxv hxf).2 i] at hi
      exact absurd hi (by decide)
  have hnone : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false := by
    intro d hd
    by_contra hc
    have : d.1 ∈ Y := Finset.mem_filter.mpr ⟨hd, d.2, by simpa using hc⟩
    rw [hY] at this
    exact Finset.notMem_empty _ this
  refine ⟨hnone, fun v hv ↦ ?_⟩
  have := (hred (v, 0) hv (hnone _ hv)).1
  exact F₂_eq_add_one_of_ne _ _ this |>.trans (by decide)

/-- **Lemma 4.2, last part**: a `3`-edge-connected cubic frame with more than two vertices has
no two parallel edges. -/
theorem no_parallel (F : Frame V) (hcub : F.Cubic) (h3 : F.ThreeEC) (hn : 2 < F.vs.card)
    {v : V} (hv : v ∈ F.vs) {i j : Fin 3} (hij : i ≠ j) :
    (F.mate (v, i)).1 ≠ (F.mate (v, j)).1 := by
  intro he
  set u := (F.mate (v, i)).1
  have hu : u ∈ F.vs := F.mate_vs _ hv
  have huv : u ≠ v := F.loopless _ hv (hcub _ hv)
  set a := (F.mate (v, i)).2
  set b := (F.mate (v, j)).2
  have hab : a ≠ b := by
    intro e
    have : F.mate (v, i) = F.mate (v, j) := Prod.ext he e
    exact hij (congrArg Prod.snd (F.mate_injective this))
  obtain ⟨l₃, hl1, hl2, -⟩ := Pres.fin3_third i j hij
  obtain ⟨c, hc1, hc2, -⟩ := Pres.fin3_third a b hab
  have hsub : F.cut {v, u} ⊆ {(v, l₃), (u, c)} := by
    intro x hx
    obtain ⟨hxY, -, hout⟩ := (mem_cut F).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxY hout ⊢
    rcases hxY with hxv | hxu
    · left
      refine Prod.ext hxv ?_
      refine Pres.fin3_pigeon _ _ i j hij (fun e ↦ hout (Or.inr ?_)) (fun e ↦ hout (Or.inr ?_))
        hl1 hl2
      · rw [show x = (v, i) from Prod.ext hxv e]
      · rw [show x = (v, j) from Prod.ext hxv e]; exact he.symm
    · right
      refine Prod.ext hxu ?_
      refine Pres.fin3_pigeon _ _ a b hab (fun e ↦ hout (Or.inl ?_)) (fun e ↦ hout (Or.inl ?_))
        hc1 hc2
      · rw [show x = F.mate (v, i) from Prod.ext hxu e, F.mate_mate]
      · rw [show x = F.mate (v, j) from Prod.ext (hxu.trans he) e, F.mate_mate]
  have hY : ({v, u} : Finset V) ⊆ F.vs := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hYv : ({v, u} : Finset V) ≠ F.vs := by
    intro e
    have := Finset.card_le_two (a := v) (b := u)
    rw [e] at this; omega
  have := h3 {v, u} hY ⟨v, by simp⟩ hYv
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

theorem fin3_perm_cases : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by decide

/-- **Lemma 4.2, the theta graph**: two vertices joined by three unmarked edges; `H = L(K)` is a
cyclic chain of three digons (Lemma 2.3). -/
theorem theta_hasECD (F : Frame V) (P : Pres V N) (hcub : F.Cubic) (hP : WF F P)
    {u v : V} (huv : u ≠ v) (hvs : F.vs = {u, v})
    (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = false) (hs : sgn (HH F P) = 0) :
    HasECD (HH F P) := by
  have hu : u ∈ F.vs := by rw [hvs]; simp
  have hv : v ∈ F.vs := by rw [hvs]; simp
  have hmate : ∀ i : Fin 3, (F.mate (u, i)).1 = v := by
    intro i
    have h1 : (F.mate (u, i)).1 ∈ F.vs := F.mate_vs _ hu
    have h2 : (F.mate (u, i)).1 ≠ u := F.loopless _ hu (hcub _ hu)
    rw [hvs] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    exact h1.resolve_left h2
  set π : Fin 3 → Fin 3 := fun i ↦ (F.mate (u, i)).2
  have hπ : ∀ i, F.mate (u, i) = (v, π i) := fun i ↦ Prod.ext (hmate i) rfl
  have hπinj : ∀ i j, i ≠ j → π i ≠ π j := by
    intro i j hij he
    have : F.mate (u, i) = F.mate (u, j) := by rw [hπ, hπ, he]
    exact hij (congrArg Prod.snd (F.mate_injective this))
  set x : Fin 3 → N := fun i ↦ P.ν (u, i)
  have hxv : ∀ i, P.ν (v, π i) = x i := by
    intro i
    have := (hP.ν_eq (u, i) (F.mate (u, i)) hu (F.mate_vs _ hu)).mpr
      (Or.inr ⟨rfl, hcub _ hu, hM _ hu⟩)
    rw [hπ] at this
    exact this.symm
  have hxinj : ∀ i j, i ≠ j → x i ≠ x j := by
    intro i j hij he
    rcases ν_eq_imp hP hu hu he with h | h
    · exact hij (congrArg Prod.snd h).symm
    · rw [hπ] at h; exact huv (congrArg Prod.fst h)
  have hblock : ∀ w ∈ F.vs, block F P w = tri P w := by
    intro w hw
    simp [block, hm_of_not_mk P (hM (w, 0) hw), hm_of_not_mk P (hM (w, 1) hw),
      hm_of_not_mk P (hM (w, 2) hw)]
  have hHH : HH F P = tri P u + tri P v := by
    rw [HH, hvs, Finset.sum_pair huv, hblock u hu, hblock v hv]
  have htv : tri P v = (s(x 1, x 2), P.τ v (π 0)) ::ₘ (s(x 0, x 2), P.τ v (π 1)) ::ₘ
      (s(x 0, x 1), P.τ v (π 2)) ::ₘ 0 := by
    rw [tri_rot P v (π 0)]
    rcases fin3_perm_cases (π 0) (π 1) (π 2) (hπinj 0 1 (by decide)) (hπinj 0 2 (by decide))
      (hπinj 1 2 (by decide)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hxv, hxv, hxv]
    · rw [← h1, ← h2, hxv, hxv, hxv, Sym2.eq_swap (a := x 2)]
      rw [Multiset.cons_swap (s(x 0, x 2), _)]
  have htu : tri P u = (s(x 1, x 2), P.τ u 0) ::ₘ (s(x 0, x 2), P.τ u 1) ::ₘ
      (s(x 0, x 1), P.τ u 2) ::ₘ 0 := rfl
  set L : List (F₂ × F₂ × N) := [(P.τ u 2, P.τ v (π 2), x 1), (P.τ u 0, P.τ v (π 0), x 2),
    (P.τ u 1, P.τ v (π 1), x 0)]
  have hchain : HH F P = chainFrom (x 0) L := by
    rw [hHH, htu, htv]
    simp only [L, chainFrom, digon, add_zero, Sym2.eq_swap (a := x 2) (b := x 0)]
    mabel
  rw [hchain] at hs ⊢
  refine hasECD_cyclic_chain (by simp [L]) (by simp [L, chainEnd]) ?_ ?_
  · simp only [L, chainTail, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hxinj 1 2 (by decide), hxinj 1 0 (by decide)⟩, hxinj 2 0 (by decide), not_false⟩
  · rwa [sgn_chainFrom] at hs

end Pres

end GraphPuzzles.EvenCycles
