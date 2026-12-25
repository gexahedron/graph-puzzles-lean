module

public import GraphPuzzles.EvenCycles.AllMarked4

@[expose] public section

/-!
# Lemma 4.1 (`lem:all-marked`), assembly

`Pres.lemma_4_1`: if every edge of a connected bridgeless cubic frame is marked and `σ(H) = 0`,
then `H` has an even-cycle decomposition.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

theorem F₂_cases : ∀ x : F₂, x = 0 ∨ x = 1 := by decide

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}

open Frame

variable (hP : WF F P) (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true)

include hP hM in
/-- The two complementary paths through a mark make up the mark. -/
theorem markPart_pair (e : F.EK) (β : F₂) :
    P.markPart e β 0 + P.markPart e (β + 1) 1 = hm F P e.1 + hm F P (F.mate e.1) := by
  have he := e.2.1
  have hk := hP.kp_mate e.1 he (hM _ he)
  have hm1 := hM _ he
  have hm2 := hM _ (F.mate_vs _ he)
  have h11 : (1 : F₂) + 1 = 0 := rfl
  by_cases hk0 : P.kp e.1 = 0
  · have hμ := hP.μ_mate e.1 he hm1 hk0
    simp only [markPart, hm, hk0, hm1, hm2, hk, hμ, ite_true, digon]
    rw [Sym2.eq_swap (a := P.ν (F.mate e.1)) (b := P.μ e.1)]
    rcases F₂_cases β with rfl | rfl
    · simp only [zero_add]
      mabel
    · rw [h11]
      mabel
  · have hk1 : P.kp e.1 = 1 := (F₂_cases _).resolve_left hk0
    have hε := hP.ε_mate e.1 he hm1 hk1
    have hε' : P.ε (F.mate e.1) = P.ε e.1 + 1 := by linear_combination (norm := f2norm) hε
    simp only [markPart, hm, hk0, hm1, hm2, hk, ite_false, ite_true, F.mate_mate, hε']
    rw [Sym2.eq_swap (a := P.ν (F.mate e.1)) (b := P.ν e.1)]
    rcases F₂_cases β with rfl | rfl
    · simp only [add_zero, zero_add]
    · rw [h11, add_zero]
      mabel

section

variable {L : List F.toLMG.OrdinaryCircuit} (hL : ∀ e : F.EK, (idx L e).card = 2)
  (hcub : F.Cubic)

theorem role_jA (e : F.EK) : role hL (jA hL e) e = 0 := by simp [role]

theorem role_jB (e : F.EK) : role hL (jB hL e) e = 1 := by
  simp [role, (jA_ne_jB hL e).symm]

/-- The lifted cycles, with the set `β` of exchanged digons. -/
noncomputable def cyc (β : F.EK → F₂) (j : Fin L.length) : SCycle N :=
  lift hcub hP hM (L.get j).eulerTour (fun e ↦ β e + role hL j e) (fun e ↦ role hL j e)

theorem cyc_edges (β : F.EK → F₂) (j : Fin L.length) :
    (cyc hP hM hL hcub β j).edges =
      ∑ e ∈ (L.get j).edges, P.markPart e (β e + role hL j e) (role hL j e) +
        ∑ w ∈ F.toLMG.edgeSupport (L.get j).edges, (P.triE w.1 (kC (L.get j).edges w) ::ₘ 0) :=
  lift_edges' hcub _ hP hM _ _

include hcub in
theorem HH_split : HH F P = ∑ w : F.VK, tri P w.1 + ∑ e : F.EK, (hm F P e.1 + hm F P (F.mate e.1)) := by
  have h1 : HH F P = ∑ v ∈ F.vs, tri P v + ∑ v ∈ F.vs, ∑ i : Fin 3, hm F P (v, i) := by
    rw [HH, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [block, Fin.sum_univ_three]
    abel
  rw [h1, Finset.sum_coe_sort F.vs (fun v ↦ tri P v)]
  congr 1
  rw [← Finset.sum_product']
  have h2 : ∑ e : F.EK, (hm F P e.1 + hm F P (F.mate e.1)) =
      ∑ x : F.EK × Fin 2, hm F P (F.ed x.1 x.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fin.sum_univ_two, ed_zero, ed_one]
  rw [h2]
  symm
  refine Finset.sum_bij (fun x _ ↦ F.ed x.1 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x _
    exact Finset.mem_product.mpr ⟨F.ed_vs _ _, Finset.mem_univ _⟩
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := ed_injective hcub h
    exact Prod.ext h1 h2
  · intro d hd
    have hdv := (Finset.mem_product.mp hd).1
    exact ⟨edgeOf d hdv, Finset.mem_univ _, ed_edgeOf d hdv⟩

include hcub in
theorem sum_edges (β : F.EK → F₂) :
    ∑ j, (cyc hP hM hL hcub β j).edges = HH F P := by
  classical
  simp only [cyc_edges, Finset.sum_add_distrib]
  have hmark : ∑ j : Fin L.length, ∑ e ∈ (L.get j).edges,
      P.markPart e (β e + role hL j e) (role hL j e) =
        ∑ e : F.EK, (hm F P e.1 + hm F P (F.mate e.1)) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e ↦ idx L e)]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [idx_eq hL e, Finset.sum_pair (jA_ne_jB hL e), role_jA, role_jB, add_zero]
      exact markPart_pair hP hM e (β e)
    · intro j e
      simp [mem_idx]
  have htri : ∑ j : Fin L.length, ∑ w ∈ F.toLMG.edgeSupport (L.get j).edges,
      (P.triE w.1 (kC (L.get j).edges w) ::ₘ 0 : SGraph N) = ∑ w : F.VK, tri P w.1 := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun w ↦ idxV L w)]
    · exact Finset.sum_congr rfl fun w _ ↦ tri_cover hL hcub w
    · intro j w
      simp [mem_idxV]
  rw [hmark, htri, HH_split hcub, add_comm]

theorem sgn_cyc (β : F.EK → F₂) (j : Fin L.length) :
    sgn (cyc hP hM hL hcub β j).edges =
      ∑ e ∈ (L.get j).edges, β e + sgn (cyc hP hM hL hcub 0 j).edges := by
  simp only [cyc_edges, sgn_add, sgn_finset_sum]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sgn_markPart, sgn_markPart, Pi.zero_apply]
  split_ifs <;> ring

/-- The graph `Γ` on the entries of the cover, with one edge for each edge of `K`. -/
noncomputable def Γ : LoopMultigraph (Fin L.length) F.EK where
  endAt e := ![jA hL e, jB hL e]

theorem Γ_edgeIncidence (j : Fin L.length) (e : F.EK) :
    (Γ hL).edgeIncidence j e = if e ∈ (L.get j).edges then 1 else 0 := by
  classical
  have hne := jA_ne_jB hL e
  simp only [LoopMultigraph.edgeIncidence, Γ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  by_cases h : e ∈ (L.get j).edges
  · rcases (mem_idx_iff hL).mp ((mem_idx L).mpr h) with rfl | rfl
    · simp only [List.get_eq_getElem] at h
      simp [h, hne.symm]
    · simp only [List.get_eq_getElem] at h
      simp [h, hne]
  · have h' := fun h'' ↦ h ((mem_idx L).mp ((mem_idx_iff hL).mpr h''))
    have hA : jA hL e ≠ j := fun h'' ↦ h' (Or.inl h''.symm)
    have hB : jB hL e ≠ j := fun h'' ↦ h' (Or.inr h''.symm)
    simp only [List.get_eq_getElem] at h
    simp [h, hA, hB]

include hcub in
theorem const_on_entries (hcon : F.Connected) (c : Fin L.length → F₂)
    (hc : ∀ e, c (jA hL e) = c (jB hL e)) (j j' : Fin L.length) : c j = c j' := by
  have hV : ∀ w : F.VK, ∀ j ∈ idxV L w, ∀ j' ∈ idxV L w, c j = c j' := by
    intro w j hj j' hj'
    obtain ⟨k, hk, hk'⟩ := fin3_two_two _ _ (card_dartsIn_supp hcub _ ((mem_idxV L).mp hj))
      (card_dartsIn_supp hcub _ ((mem_idxV L).mp hj'))
    have h1 : j ∈ idx L (edgeOf (w.1, k) w.2).1 := (mem_idx L).mpr (mem_dartsIn.mp hk)
    have h2 : j' ∈ idx L (edgeOf (w.1, k) w.2).1 := (mem_idx L).mpr (mem_dartsIn.mp hk')
    rcases (mem_idx_iff hL).mp h1 with rfl | rfl <;> rcases (mem_idx_iff hL).mp h2 with rfl | rfl
    · rfl
    · exact hc _
    · exact (hc _).symm
    · rfl
  have hne : ∀ w : F.VK, (idxV L w).Nonempty := fun w ↦
    Finset.card_pos.mp (by rw [card_idxV hL hcub]; norm_num)
  let g : F.VK → F₂ := fun w ↦ c ((idxV L w).min' (hne w))
  have hg : ∀ w, ∀ j ∈ idxV L w, g w = c j := fun w j hj ↦
    hV w _ (Finset.min'_mem _ _) j hj
  have hgc : ∀ e : F.EK, g (F.toLMG.endAt e 0) = g (F.toLMG.endAt e 1) := by
    intro e
    have hjA : e ∈ (L.get (jA hL e)).edges := (mem_idx L).mp (Finset.min'_mem _ _)
    rw [hg _ (jA hL e) ((mem_idxV L).mpr
        (F.toLMG.mem_edgeSupport_iff.mpr ⟨e, hjA, 0, rfl⟩)),
      hg _ (jA hL e) ((mem_idxV L).mpr
        (F.toLMG.mem_edgeSupport_iff.mpr ⟨e, hjA, 1, rfl⟩))]
  have hj : ∀ j : Fin L.length, ∃ w, j ∈ idxV L w := by
    intro j
    obtain ⟨e, he⟩ := (L.get j).nonempty
    exact ⟨F.toLMG.endAt e 0,
      (mem_idxV L).mpr (F.toLMG.mem_edgeSupport_iff.mpr ⟨e, he, 0, rfl⟩)⟩
  obtain ⟨w, hw⟩ := hj j
  obtain ⟨w', hw'⟩ := hj j'
  rw [← hg w j hw, ← hg w' j' hw', const_of_edges hcub hcon g hgc w w']

end

/-- **Lemma 4.1** (`lem:all-marked`). Let `K` be a connected bridgeless cubic graph in which
every edge is marked (the paper assumes `K` `3`-edge-connected), and let `H` be a signed marked
line graph over `K` with `σ(H) = 0`. Then `H` has an even-cycle decomposition. -/
theorem lemma_4_1 (F : Frame V) (P : Pres V N) (hcub : F.Cubic) (hcon : F.Connected)
    (hbr : F.Bridgeless) (hP : WF F P) (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true)
    (hs : sgn (HH F P) = 0) : HasECD (HH F P) := by
  classical
  obtain ⟨D⟩ := LoopMultigraph.exists_ordinaryCycleDoubleCover (toLMG_bridgeless hcub hbr)
  set L := D.circuits
  have hL : ∀ e, (idx L e).card = 2 := by
    intro e
    have := D.coveredTwice e
    rw [← card_filter_get] at this
    convert this using 2
    ext j
    rw [mem_idx]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  set d : Fin L.length → F₂ := fun j ↦ sgn (cyc hP hM hL hcub 0 j).edges
  have hsum0 : ∑ j, d j = 0 := by
    simp only [d]
    rw [← sgn_finset_sum, sum_edges hP hM hL hcub, hs]
  obtain ⟨J, -, hJ⟩ := (Γ hL).exists_boundary_eq Finset.univ d (by
    intro c hc
    have hc' : ∀ e, c (jA hL e) = c (jB hL e) := fun e ↦ hc e (Finset.mem_univ _)
    rcases isEmpty_or_nonempty (Fin L.length) with hE | ⟨⟨j0⟩⟩
    · simp
    · have : ∀ j, c j = c j0 := fun j ↦ const_on_entries hL hcub hcon c hc' j j0
      simp only [this]
      rw [← Finset.mul_sum, hsum0, mul_zero])
  set β : F.EK → F₂ := fun e ↦ if e ∈ J then 1 else 0
  refine ⟨List.ofFn (cyc hP hM hL hcub β), ?_, ?_⟩
  · show ((List.ofFn _).map SCycle.edges).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    exact sum_edges hP hM hL hcub β
  · intro c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    rw [← SCycle.sgn_edges, sgn_cyc]
    have hb : ∑ e ∈ (L.get j).edges, β e = d j := by
      rw [← hJ j, LoopMultigraph.boundary]
      simp only [Γ_edgeIncidence, β]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_comm]
    rw [hb]
    show d j + d j = 0
    exact CharTwo.add_self_eq_zero _

end Pres

end GraphPuzzles.EvenCycles
