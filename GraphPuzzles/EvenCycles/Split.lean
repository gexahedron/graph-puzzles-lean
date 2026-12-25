module

public import GraphPuzzles.EvenCycles.TwoCut5

@[expose] public section

/-!
# Lemma 4.2: deleting an unmarked edge

For an unmarked edge `e = uv` of a cubic frame, `cutEdge` is the graph `S = K - e`, in which
the two darts of `e` dangle, and `splitPres` splits the vertex `x_e` of `H` into the private
vertices `p_u = (u, e)` (which keeps the name `x_e`) and `p_v = (v, e)` (which gets a new
name `w`). The signed graph `H_S` has the edges and signs of `H`; identifying `w` with `x_e`
restores `H` (`HH_splitPres_map`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- The graph `K - e` for the edge `e` of the dart `d`. -/
def cutEdge (F : Frame V) (d : Dart V) (hcub : F.Cubic) (hd : F.mkd d = false) : Frame V where
  vs := F.vs
  mate x := if x = d ∨ x = F.mate d then x else F.mate x
  mate_mate x := by
    by_cases hx : x = d ∨ x = F.mate d
    · simp only [hx, ite_true]
    · have h1 : ¬ (F.mate x = d ∨ F.mate x = F.mate d) := by
        rintro (h | h)
        · exact hx (Or.inr (by rw [← h, F.mate_mate]))
        · exact hx (Or.inl (F.mate_injective h))
      simp only [hx, h1, ite_false, F.mate_mate]
  mate_vs x hx := by
    by_cases h : x = d ∨ x = F.mate d
    · simp only [h, ite_true]; exact hx
    · simp only [h, ite_false]; exact F.mate_vs x hx
  loopless x hx hnx := by
    by_cases h : x = d ∨ x = F.mate d
    · simp only [h, ite_true] at hnx; exact absurd rfl hnx
    · simp only [h, ite_false] at hnx ⊢; exact F.loopless x hx hnx
  one_dangling v hv i j hi hj := by
    have key : ∀ k : Fin 3, (if (v, k) = d ∨ (v, k) = F.mate d then (v, k) else F.mate (v, k)) =
        (v, k) → (v, k) = d ∨ (v, k) = F.mate d := by
      intro k hk
      by_contra hc
      rw [ite_eq_right hc] at hk
      exact hcub _ hv hk
    have hdv : d.1 ∈ F.vs → (F.mate d).1 ≠ d.1 := fun h ↦ F.loopless d h (hcub d h)
    rcases key i hi with h1 | h1 <;> rcases key j hj with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · exfalso
      have : d.1 = v := by rw [← h1]
      exact hdv (this ▸ hv) (by rw [← h2, ← h1])
    · exfalso
      have : d.1 = v := by rw [← h2]
      exact hdv (this ▸ hv) (by rw [← h1, ← h2])
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
  mkd := F.mkd
  mkd_mate x := by
    by_cases h : x = d ∨ x = F.mate d
    · simp only [h, ite_true]
    · simp only [h, ite_false, F.mkd_mate]
  mkd_dangling x hx := by
    have hx' : ¬ (x = d ∨ x = F.mate d) := by
      rintro (rfl | rfl)
      · rw [hd] at hx; exact absurd hx (by decide)
      · rw [F.mkd_mate, hd] at hx; exact absurd hx (by decide)
    simp only [hx', ite_false]
    exact F.mkd_dangling x hx

variable {d : Dart V} (hcub : F.Cubic) (hd : F.mkd d = false)

@[simp] theorem cutEdge_vs : (F.cutEdge d hcub hd).vs = F.vs := rfl
@[simp] theorem cutEdge_mkd : (F.cutEdge d hcub hd).mkd = F.mkd := rfl

theorem cutEdge_mate_d : (F.cutEdge d hcub hd).mate d = d := by simp [cutEdge]
theorem cutEdge_mate_d' : (F.cutEdge d hcub hd).mate (F.mate d) = F.mate d := by simp [cutEdge]
theorem cutEdge_mate_of_ne {x : Dart V} (h1 : x ≠ d) (h2 : x ≠ F.mate d) :
    (F.cutEdge d hcub hd).mate x = F.mate x := by simp [cutEdge, h1, h2]

theorem mem_cut_cutEdge {Y : Finset V} {x : Dart V} :
    x ∈ (F.cutEdge d hcub hd).cut Y ↔ x ∈ F.cut Y ∧ x ≠ d ∧ x ≠ F.mate d := by
  simp only [mem_cut]
  by_cases h : x = d ∨ x = F.mate d
  · have hm : (F.cutEdge d hcub hd).mate x = x := by simp [cutEdge, h]
    rw [hm]
    simp only [ne_eq, not_true_eq_false, false_and, and_false, false_iff, not_and, not_not]
    intro _ hne
    rcases h with h | h
    · exact absurd h hne
    · exact h
  · push Not at h
    rw [cutEdge_mate_of_ne hcub hd h.1 h.2]
    tauto

include hd in
theorem cutEdge_connected (h3 : F.ThreeEC) (hne : F.vs.Nonempty) :
    (F.cutEdge d hcub hd).Connected := by
  refine ⟨hne, fun Y hY hYne hYv ↦ ?_⟩
  have h3' := h3 Y hY hYne hYv
  by_contra hc
  rw [Finset.not_nonempty_iff_eq_empty] at hc
  have hsub : F.cut Y ⊆ {d, F.mate d} := by
    intro x hx
    by_contra hx'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    have : x ∈ (F.cutEdge d hcub hd).cut Y := (mem_cut_cutEdge hcub hd).mpr ⟨hx, hx'⟩
    rw [hc] at this; exact Finset.notMem_empty _ this
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  simp at this
  omega

include hd in
theorem cutEdge_bridgeless (h3 : F.ThreeEC) : (F.cutEdge d hcub hd).Bridgeless := by
  intro Y hY h1
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
  have hYne : Y.Nonempty := by
    have : g ∈ (F.cutEdge d hcub hd).cut Y := by rw [hg]; simp
    exact ⟨g.1, ((mem_cut _).mp this).1⟩
  have hYv : Y ≠ F.vs := by
    rintro rfl
    have : g ∈ (F.cutEdge d hcub hd).cut F.vs := by rw [hg]; simp
    exact ((mem_cut _).mp this).2.2 ((F.cutEdge d hcub hd).mate_vs _ ((mem_cut _).mp this).1)
  have h3' := h3 Y hY hYne hYv
  -- at most one of `d`, `mate d` leaves `Y`
  have hsub : F.cut Y ⊆ {g, d, F.mate d} := by
    intro x hx
    by_cases hx' : x = d ∨ x = F.mate d
    · rcases hx' with rfl | rfl <;> simp
    · push Not at hx'
      have : x ∈ (F.cutEdge d hcub hd).cut Y := (mem_cut_cutEdge hcub hd).mpr ⟨hx, hx'⟩
      rw [hg] at this
      simp [Finset.mem_singleton.mp this]
  have hnot : ¬ (d ∈ F.cut Y ∧ F.mate d ∈ F.cut Y) := by
    rintro ⟨h1, h2⟩
    rw [mem_cut] at h1 h2
    exact h1.2.2 h2.1
  have hsub' : F.cut Y ⊆ ({g, d, F.mate d} : Finset (Dart V)).filter (· ∈ F.cut Y) := by
    intro x hx; exact Finset.mem_filter.mpr ⟨hsub hx, hx⟩
  have hcard : (({g, d, F.mate d} : Finset (Dart V)).filter (· ∈ F.cut Y)).card ≤ 2 := by
    by_cases hdY : d ∈ F.cut Y
    · have hm : F.mate d ∉ F.cut Y := fun h ↦ hnot ⟨hdY, h⟩
      calc _ ≤ ({g, d} : Finset (Dart V)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨rfl | rfl | rfl, h⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd h hm
        _ ≤ 2 := Finset.card_le_two
    · calc _ ≤ ({g, F.mate d} : Finset (Dart V)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨rfl | rfl | rfl, h⟩
            · exact Or.inl rfl
            · exact absurd h hdY
            · exact Or.inr rfl
        _ ≤ 2 := Finset.card_le_two
  have := Finset.card_le_card hsub'
  omega

theorem cutEdge_deg3 (_hdv : d.1 ∈ F.vs) : (F.cutEdge d hcub hd).deg3 ⊆ F.vs.erase d.1 := by
  intro v hv
  simp only [deg3, Finset.mem_filter, cutEdge_vs] at hv
  refine Finset.mem_erase.mpr ⟨fun e ↦ ?_, hv.1⟩
  have := hv.2 d.2
  rw [show ((v, d.2) : Dart V) = d by rw [e]] at this
  exact this (cutEdge_mate_d hcub hd)

end Frame

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

open Frame

/-- The split presentation: the dart `mate d` gets the new name `w`. -/
def splitPres (F : Frame V) (P : Pres V N) (d : Dart V) (w : N) : Pres V N :=
  { P with ν := fun x ↦ if x = F.mate d then w else P.ν x }

variable {F : Frame V} {P : Pres V N} {d : Dart V} {w : N}

theorem splitPres_ν_of_ne {x : Dart V} (h : x ≠ F.mate d) : (splitPres F P d w).ν x = P.ν x := by
  simp [splitPres, h]

theorem splitPres_ν_d' : (splitPres F P d w).ν (F.mate d) = w := by simp [splitPres]

variable (hcub : F.Cubic) (hd : F.mkd d = false)

theorem wf_splitPres (hP : WF F P) (hdv : d.1 ∈ F.vs)
    (hw : ∀ x : Dart V, x.1 ∈ F.vs → w ≠ P.ν x ∧ w ≠ P.μ x) :
    WF (F.cutEdge d hcub hd) (splitPres F P d w) where
  ν_eq x y hx hy := by
    simp only [cutEdge_vs] at hx hy
    have hnd : F.mate d ≠ d := hcub d hdv
    by_cases hxd : x = F.mate d <;> by_cases hyd : y = F.mate d
    · subst hxd; subst hyd; simp
    · subst hxd
      rw [splitPres_ν_d', splitPres_ν_of_ne hyd, cutEdge_mate_d' hcub hd]
      simp only [ne_eq, not_true_eq_false, false_and, and_false, or_false]
      exact ⟨fun h ↦ absurd h (hw y hy).1, fun h ↦ absurd h.symm hyd⟩
    · subst hyd
      rw [splitPres_ν_d', splitPres_ν_of_ne hxd]
      refine ⟨fun h ↦ absurd h.symm (hw x hx).1, ?_⟩
      rintro (h | ⟨h, h', -⟩)
      · exact absurd h hxd
      · exfalso
        by_cases hx' : x = d
        · subst hx'; rw [cutEdge_mate_d hcub hd] at h'; exact h' rfl
        · rw [cutEdge_mate_of_ne hcub hd hx' hxd] at h
          exact hx' (F.mate_injective h).symm
    · rw [splitPres_ν_of_ne hxd, splitPres_ν_of_ne hyd, hP.ν_eq x y hx hy]
      by_cases hx' : x = d
      · subst hx'
        rw [cutEdge_mate_d hcub hd]
        simp only [ne_eq, not_true_eq_false, false_and, and_false, or_false]
        exact ⟨fun h ↦ h.resolve_right (fun h' ↦ hyd h'.1), Or.inl⟩
      · rw [cutEdge_mate_of_ne hcub hd hx' hxd, cutEdge_mkd]
  kp_mate x hx hm := by
    have hx' : x ≠ d := by rintro rfl; rw [cutEdge_mkd, hd] at hm; exact absurd hm (by decide)
    have hxd : x ≠ F.mate d := by
      rintro rfl; rw [cutEdge_mkd, F.mkd_mate, hd] at hm; exact absurd hm (by decide)
    rw [cutEdge_mate_of_ne hcub hd hx' hxd]
    exact hP.kp_mate x hx hm
  μ_mate x hx hm hk := by
    have hx' : x ≠ d := by rintro rfl; rw [cutEdge_mkd, hd] at hm; exact absurd hm (by decide)
    have hxd : x ≠ F.mate d := by
      rintro rfl; rw [cutEdge_mkd, F.mkd_mate, hd] at hm; exact absurd hm (by decide)
    rw [cutEdge_mate_of_ne hcub hd hx' hxd]
    exact hP.μ_mate x hx hm hk
  μ_eq x y hx hy hm hm' hk hk' he := by
    have hx' : x ≠ d := by rintro rfl; rw [cutEdge_mkd, hd] at hm; exact absurd hm (by decide)
    have hxd : x ≠ F.mate d := by
      rintro rfl; rw [cutEdge_mkd, F.mkd_mate, hd] at hm; exact absurd hm (by decide)
    rw [cutEdge_mate_of_ne hcub hd hx' hxd]
    exact hP.μ_eq x y hx hy hm hm' hk hk' he
  μ_ne_ν x y hx hy hm hk := by
    by_cases hyd : y = F.mate d
    · subst hyd; rw [splitPres_ν_d']
      exact fun h ↦ (hw x hx).2 h.symm
    · rw [splitPres_ν_of_ne hyd]
      exact hP.μ_ne_ν x y hx hy hm hk
  ε_mate x hx hm hk := by
    have hx' : x ≠ d := by rintro rfl; rw [cutEdge_mkd, hd] at hm; exact absurd hm (by decide)
    have hxd : x ≠ F.mate d := by
      rintro rfl; rw [cutEdge_mkd, F.mkd_mate, hd] at hm; exact absurd hm (by decide)
    rw [cutEdge_mate_of_ne hcub hd hx' hxd]
    exact hP.ε_mate x hx hm hk

omit [DecidableEq V] in
theorem emap_id_of_not_mem {f : N → N} {e : SEdge N} (hf : ∀ y ∈ e.1, f y = y) :
    emap f e = e := by
  obtain ⟨⟨a, b⟩, t⟩ := e
  simp only [emap, Sym2.map_mk]
  congr 2
  · exact hf a (Sym2.mem_mk_left _ _)
  · exact hf b (Sym2.mem_mk_right _ _)

omit [DecidableEq V] in
theorem map_emap_of_not_vmem {f : N → N} {K : SGraph N} (hf : ∀ y, VMem y K → f y = y) :
    K.map (emap f) = K := by
  conv_rhs => rw [← Multiset.map_id K]
  refine Multiset.map_congr rfl fun e he ↦ ?_
  exact emap_id_of_not_mem fun y hy ↦ hf y ⟨e, he, hy⟩

/-- **Identifying `p_v` with `p_u` restores `H`.** -/
theorem HH_splitPres_map (hP : WF F P) (hdv : d.1 ∈ F.vs)
    (hw : ∀ x : Dart V, x.1 ∈ F.vs → w ≠ P.ν x ∧ w ≠ P.μ x) :
    (HH (F.cutEdge d hcub hd) (splitPres F P d w)).map
      (emap fun y ↦ if y = w then P.ν d else y) = HH F P := by
  have hnd : F.mate d ≠ d := hcub d hdv
  have hνd : P.ν (F.mate d) = P.ν d :=
    ((hP.ν_eq d (F.mate d) hdv (F.mate_vs _ hdv)).mpr (Or.inr ⟨rfl, hnd, hd⟩)).symm
  simp only [HH, cutEdge_vs]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Multiset.coe_mapAddMonoidHom]
  have hfix : ∀ x : Dart V, x.1 ∈ F.vs → (if (splitPres F P d w).ν x = w then P.ν d
      else (splitPres F P d w).ν x) = P.ν x := by
    intro x hx
    by_cases hxd : x = F.mate d
    · subst hxd; simp [splitPres_ν_d', hνd]
    · rw [splitPres_ν_of_ne hxd, ite_eq_right (hw x hx).1.symm]
  have hhm : ∀ i : Fin 3, hm (F.cutEdge d hcub hd) (splitPres F P d w) (v, i) = hm F P (v, i) ∧
      ∀ y, VMem y (hm F P (v, i)) → (if y = w then P.ν d else y) = y := by
    intro i
    by_cases hmk : F.mkd (v, i) = true
    · have h1 : (v, i) ≠ d := by rintro rfl; rw [hd] at hmk; exact absurd hmk (by decide)
      have h2 : (v, i) ≠ F.mate d := by
        rintro e; rw [e, F.mkd_mate, hd] at hmk; exact absurd hmk (by decide)
      have h3 : F.mate (v, i) ≠ F.mate d := fun e ↦ h1 (F.mate_injective e)
      refine ⟨hm_congr rfl (splitPres_ν_of_ne h2) rfl rfl rfl ?_, fun y hy ↦ ?_⟩
      · rw [cutEdge_mate_of_ne hcub hd h1 h2, splitPres_ν_of_ne h3]
      · rw [ite_eq_right]
        rintro rfl
        rcases owns_of_vmem_hm hy with h | ⟨-, -, h⟩ | ⟨-, h⟩
        · exact (hw _ hv).1 h
        · exact (hw _ hv).2 h
        · exact (hw _ (F.mate_vs _ hv)).1 h
    · have hf : F.mkd (v, i) = false := by simpa using hmk
      refine ⟨by rw [hm_of_not_mk _ (by simpa using hf), hm_of_not_mk _ hf], fun y hy ↦ ?_⟩
      rw [hm_of_not_mk _ hf] at hy; exact absurd hy not_vmem_zero
  simp only [block, Multiset.map_add, (hhm 0).1, (hhm 1).1, (hhm 2).1]
  rw [map_emap_of_not_vmem (hhm 0).2, map_emap_of_not_vmem (hhm 1).2,
    map_emap_of_not_vmem (hhm 2).2]
  congr 3
  simp only [tri, Multiset.map_cons, Multiset.map_zero, emap, Sym2.map_mk, hfix (v, 0) hv,
    hfix (v, 1) hv, hfix (v, 2) hv]
  rfl

end Pres

end GraphPuzzles.EvenCycles
