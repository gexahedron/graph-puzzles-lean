module

public import GraphPuzzles.EvenCycles.AlgoStepCap5
public import GraphPuzzles.EvenCycles.AlgoStepCap6
public import GraphPuzzles.EvenCycles.AlgoStepCap8
public import GraphPuzzles.EvenCycles.Cap11

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 9: the plan is correct

`plan_ok`: for an instance of the case `cap` and the induced cycle `Z` of Lemma 5.1, the plan
either decomposes `H` with no recursive call (Case 1, `|A| = 2`, `|V(O)| = 1`: Lemma 2.3 for
`D_L + T_u`), or names one valid smaller instance (`S` of Case 2 or Case 3, §6) such that the
restoration turns every even-cycle decomposition of it into one of `H`: undo the
identification of Case 2 with `D_L` even (`unsplitOut`), put back the arcs of `L_2`
(`replOut`), and add the even cycle `L_1`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Frame

open scoped BigOperators

/-- **What the plan guarantees.** -/
def PlanOK (I : Inst) (pl : Plan) : Prop :=
  (pl.sub = none ∧ OutECD (HHI I) (restore pl pl.pre) ∧ outSize pl.pre ≤ 5) ∨
    ∃ y, pl.sub = some y ∧ ValidI y ∧ μI y < μI I ∧ nmI y ≤ nmI I ∧
      ∀ o, OutECD (HHI y) o → OutECD (HHI I) (restore pl o)

theorem μI_of_cubic {I : Inst} (h : (frameI I).Cubic) : μI I = 2 * (frameI I).vs.card := by
  have : (frameI I).deg3 = (frameI I).vs :=
    Finset.filter_true_of_mem fun v hv i ↦ h (v, i) hv
  unfold μI; rw [this]; ring

theorem oList_length {I : Inst} (hF : FrameOK I) (zs : List ℕ) :
    (oList I zs).length = ((frameI I).vs \ zs.toFinset).card := by
  have hnd : (oList I zs).Nodup := hF.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  rw [List.mem_toFinset, mem_oList_iff hF]

theorem outSize_pre1 (xa xb xk : ℕ) (s t τa τb τk : F₂) :
    outSize (pre1 xa xb xk s t τa τb τk) = 5 := by
  unfold pre1; split_ifs <;> rfl

theorem restore_eq (pl : Plan) (o : Out) :
    restore pl o = pl.L1 :: replAll pl.reps (unsplitOpt pl.un o) := rfl

/-- **The plan is correct** (§6). -/
theorem plan_ok {I : Inst} {zs : List ℕ} (hF : FrameOK I) (hP : WF (frameI I) (presI I))
    (hsg : sgn (HHI I) = 0) (hcub : (frameI I).Cubic) (h3 : (frameI I).ThreeEC)
    (hs : (frameI I).Simple)
    (hM0 : ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = false)
    (hz : ∀ v ∈ (frameI I).vs, z (presI I) v = 1) (hnd : zs.Nodup)
    (hZv : zs.toFinset ⊆ (frameI I).vs) (hZc : (frameI I).ICyc zs.toFinset)
    (hOne : ((frameI I).vs \ zs.toFinset).Nonempty)
    (hOc : (frameI I).RConn ((frameI I).vs \ zs.toFinset))
    (hno : ∀ X₁ X₂ X₃, (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X₁ →
      (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X₂ →
      (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X₃ →
      Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False) :
    PlanOK I (plan I zs) := by
  classical
  obtain ⟨T⟩ : Nonempty (circOf hcub hZv hZc).restricted.EulerTour :=
    ⟨(circOf hcub hZv hZc).eulerTour⟩
  obtain ⟨pa, pb, hpa, hpb, hab, hsep⟩ := findPair_spec hF T h3 hOc hno
  obtain ⟨D, hD⟩ := exists_dir T pa
  have hZ3 := three_le_Z hcub hs hZv hZc
  have hzZ : ∀ v ∈ zs.toFinset, z (presI I) v = 1 := fun v hv ↦ hz v (hZv hv)
  obtain ⟨hAnd, hAZ, hA0, hAb, hAlen, hL1, hAform⟩ :=
    pA_spec hF hnd hP hM0 D hpa hpb hD hab hzZ hZ3
  have hcard := card_pos_eq T
  have hOZ := Finset.card_sdiff_add_card_eq_card hZv
  have hμ := μI_of_cubic hcub
  set HO := ∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u with hHO
  set L2 := Lof I (walkT D pa) (pA I zs) true with hL2
  -- `L_1`
  have hpL1 : pL1 I zs = Lof I (walkT D pa) (pA I zs) false := by
    unfold pL1; rw [pW_eq hF hnd D hpa hD]
  let L1c : SCycle ℕ := ⟨Lof I (walkT D pa) (pA I zs) false,
    by have := length_Lof D pa (pA I zs) false; omega, Lof_nodup hP hM0 D pa _ _⟩
  have hHH : HHI I = (cycEdges (Lof I (walkT D pa) (pA I zs) false) : SGraph ℕ) +
      ((cycEdges L2 : SGraph ℕ) + HO) := by
    unfold HHI
    rw [HH_split_Z (P := presI I) hM0 hZv, ← Lof_add hP hM0 D pa (pA I zs), add_assoc]
  have hpar : par L2 + sgn HO = 0 := by
    have := hsg
    rw [hHH, sgn_add, sgn_add, sgn_cycEdges, sgn_cycEdges, hL1, zero_add] at this
    exact this
  have hfin : ∀ o, OutECD ((cycEdges L2 : SGraph ℕ) + HO) o →
      OutECD (HHI I) (pL1 I zs :: o) := by
    intro o h
    rw [hHH, hpL1]
    exact h.cons L1c hL1
  have hLplan : ∀ pl : Plan, pl.L1 = pL1 I zs → ∀ o o',
      OutECD ((cycEdges L2 : SGraph ℕ) + HO) o' → replAll pl.reps (unsplitOpt pl.un o) = o' →
      OutECD (HHI I) (restore pl o) := by
    intro pl h1 o o' h h'
    rw [restore_eq, h1, h']
    exact hfin o' h
  have hνa : nuI I (tA T pa) = nK pa := ν_tA T hP hM0 pa
  have hνb : nuI I (tA T pb) = nK pb := ν_tA T hP hM0 pb
  have hda := pda_eq hF hpa
  have hdb := pdb_eq hF hpb
  have hOlt : ((frameI I).vs \ zs.toFinset).card < (frameI I).vs.card := by omega
  rcases hAform with hA2 | ⟨zc, hA3⟩
  · ------------------------------------------------------------------ `|A| = 2`
    obtain ⟨σ₀, σ₁, c, r, hc1, hc2, hy0, hy1, hndc, hfr, hedge⟩ :=
      arcs2 hF hnd hP hM0 D hpa hpb hD hab hA2
    have hparL2 : par L2 = par (pc1 I zs).1 + par (pc1 I zs).2 := by
      rw [hc1, hc2]; exact sgn_split2 hedge
    -- the two arcs
    have hrest2 : ∀ o, OutECD (digon (nK pa) (nK pb) (par (pc1 I zs).1) (par (pc1 I zs).2) +
        HO) o → OutECD ((cycEdges L2 : SGraph ℕ) + HO) (replAll (reps2 I zs) o) := by
      intro o h
      rw [hc1, hc2] at h
      have := restore2 hndc hfr h
      have hr : reps2 I zs = [(nK pa, nK pb, par ((nK pa, σ₀) :: c), (nK pa, σ₀) :: c),
          (nK pb, nK pa, par ((nK pb, σ₁) :: r), (nK pb, σ₁) :: r)] := by
        unfold reps2; rw [hy0, hy1, hc1, hc2]
      rw [hr]
      refine this.congr ?_
      rw [hedge]
      abel
    have hlen : (pA I zs).length = 2 := by rw [hA2]; rfl
    by_cases hO1 : (oList I zs).length = 1
    · ---------------------------------------------------------------- Case 1
      left
      have hplan : plan I zs = plan1 I zs := by
        unfold plan; rw [ite_eq_left hlen, ite_eq_left hO1]
      rw [hplan]
      refine ⟨rfl, ?_, by unfold plan1; exact (outSize_pre1 _ _ _ _ _ _ _ _).le⟩
      rw [oList_length hF] at hO1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hO1
      have hall : ∀ q, (tA T q).1 = u := fun q ↦ by
        have := tA_mem_O T q; rw [hu] at this; simpa using this
      have huv : u ∈ (frameI I).vs := (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).1
      have hka : (tA T pa).2 ≠ (tA T pb).2 := fun h ↦
        hab (tA_injective T (Prod.ext ((hall pa).trans (hall pb).symm) h))
      have hHOu : HO = tri (presI I) u := by rw [hHO, hu, Finset.sum_singleton]
      have hst : par (pc1 I zs).1 + par (pc1 I zs).2 = 1 := by
        rw [← hparL2]
        rw [hHOu, sgn_tri, hz u huv] at hpar
        linear_combination (norm := f2norm) hpar
      have hzu := z_three (presI I) u hka
      rw [hz u huv] at hzu
      have hxa : nuI I (u, (tA T pa).2) = nK pa := by rw [← hall pa, ← hνa]
      have hxb : nuI I (u, (tA T pb).2) = nK pb := by rw [← hall pb, ← hνb]
      have hpre := outECD_pre1 (ν_ne_same hcub hP huv hka)
        (ν_ne_same hcub hP huv (fin3_ne_third _ _ hka))
        (ν_ne_same hcub hP huv (Ne.symm (fin3_ne_third' _ _ hka))) hst hzu.symm
      rw [← tri_three (presI I) u hka] at hpre
      refine hLplan (plan1 I zs) rfl _ _ (hrest2 _ ?_) rfl
      unfold plan1
      simp only
      rw [hda, hdb, hy0, hy1, hall pa, ← hxa, ← hxb, hHOu]
      exact hpre
    have hO2 : 2 ≤ ((frameI I).vs \ zs.toFinset).card := by
      rw [oList_length hF] at hO1
      have := hOne.card_pos; omega
    by_cases hst : par (pc1 I zs).1 + par (pc1 I zs).2 = 1
    · ---------------------------------------------------------------- Case 2, `D_L` odd
      right
      have hplan : plan I zs = plan2o I zs := by
        unfold plan; rw [ite_eq_left hlen, ite_eq_right hO1, ite_eq_left hst]
      rw [hplan]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rw [hda, hdb]
        refine validI_inst2o hF T hOc hO2 hsep hab hM0 hP hst ?_
        rw [← hHO]
        rw [hparL2] at hpar
        linear_combination (norm := f2norm) hpar
      · rw [hda, hdb]
        have := μI_inst2 hF T (pa := pa) (pb := pb) true (par (pc1 I zs).1) (par (pc1 I zs).2)
          (nuI I (tA T pb)) 0
        omega
      · rw [hda, hdb]
        exact nmI_inst2 hF T true _ _ (nuI_lt (tA_vsI hF T pb)) 0
      · intro o h
        rw [hda, hdb, HHI_inst2o hF T hOc hO2 hsep hab hM0, hνa, hνb, add_comm] at h
        exact hLplan (plan2o I zs) rfl o _ (hrest2 o h) rfl
    · ---------------------------------------------------------------- Case 2, `D_L` even
      right
      have hplan : plan I zs = plan2e I zs := by
        unfold plan; rw [ite_eq_left hlen, ite_eq_right hO1, ite_eq_right hst]
      rw [hplan]
      have hts : par (pc1 I zs).2 = par (pc1 I zs).1 := by
        have := F₂_eq_add_one_of_ne _ _ hst
        linear_combination (norm := f2norm) this
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rw [hda, hdb]
        refine validI_inst2e hF T hOc hO2 hsep hab hM0 hP _ ?_
        rw [← hHO]
        rw [hparL2, hts] at hpar
        linear_combination (norm := f2norm) hpar
      · rw [hda, hdb]
        have := μI_inst2 hF T (pa := pa) (pb := pb) false 0 0 (nuI I (tA T pa))
          (par (pc1 I zs).1)
        omega
      · rw [hda, hdb]
        exact nmI_inst2 hF T false _ _ (nuI_lt (tA_vsI hF T pa)) _
      · intro o h
        rw [hda, hdb] at h
        have h' := restore_inst2e hF T hOc hO2 hsep hab hM0 hP _ h
        rw [hνa, hνb, add_comm] at h'
        refine hLplan (plan2e I zs) rfl o _ (hrest2 _ (by rw [hts]; exact h')) ?_
        unfold plan2e un2 unsplitOpt
        simp only
        rw [hy0, hy1, hda, hdb]
  · ------------------------------------------------------------------ `|A| = 3`: Case 3
    right
    have hzc : zc ∈ zs.toFinset := hAZ zc (by rw [hA3]; simp)
    obtain ⟨q₁, q₂, σ₀, σ₁, σ₂, c₁, c₂, c₃, hc1, hc21, hc22, hy0, hy1, hy2, hq₁, hq₂, h01, h02,
      h12, hndc, hfr, hedge⟩ := arcs3 hF hnd hP hM0 D hpa hpb hD hab hAnd hA3 hzc
    have hlen : (pA I zs).length ≠ 2 := by rw [hA3]; simp
    have hplan : plan I zs = plan3 I zs := by unfold plan; rw [ite_eq_right hlen]
    rw [hplan]
    have hparL2 : par L2 = par (pc1 I zs).1 + par (pc2 I zs).1 + par (pc2 I zs).2 := by
      have := congrArg sgn hedge
      rw [sgn_cycEdges, sgn_add, sgn_add, sgn_pathEdges, sgn_pathEdges, sgn_pathEdges] at this
      rw [hc1, hc21, hc22]; exact this
    obtain ⟨tj, htj0, htj1, htj2⟩ : ∃ tj : Fin 3 → T.Pos, tj 0 = pa ∧ tj 1 = q₁ ∧ tj 2 = q₂ :=
      ⟨![pa, q₁, q₂], rfl, rfl, rfl⟩
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have htj : Function.Injective tj := by
      intro i j h
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        simp only [htj0, htj1, htj2] at h <;>
        first
        | rfl
        | exact absurd h h01 | exact absurd h h02 | exact absurd h h12
        | exact absurd h.symm h01 | exact absurd h.symm h02 | exact absurd h.symm h12
    obtain ⟨Apos, hApos⟩ : ∃ A : Finset T.Pos, A = Finset.univ.filter fun q ↦ wp T q ∈ pA I zs :=
      ⟨_, rfl⟩
    have hmemA : ∀ q, q ∈ Apos ↔ wp T q ∈ pA I zs := fun q ↦ by rw [hApos]; simp
    have hA : ∀ j, tj j ∈ Apos := by
      intro j
      rcases hfin3 j with rfl | rfl | rfl
      · rw [htj0, hmemA]; exact hA0
      · rw [htj1, hmemA]; exact hq₁
      · rw [htj2, hmemA]; exact hq₂
    have hAc : Apos.card = 3 := by
      rw [hApos, card_Apos hAnd hAZ, hA3]; rfl
    have hpaA : pa ∈ Apos := (hmemA pa).mpr hA0
    have hpbA : pb ∈ Apos := (hmemA pb).mpr hAb
    have hinact : ∀ p q, p ∉ Apos → q ∉ Apos → (tA T p).1 = (tA T q).1 → p = q := by
      by_cases hO1 : ((frameI I).vs \ zs.toFinset).card = 1
      · intro p q hp _ _
        exfalso
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hO1
        have hall : ∀ r, (tA T r).1 = u := fun r ↦ by
          have := tA_mem_O T r; rw [hu] at this; simpa using this
        have hinj : Function.Injective fun r ↦ (tA T r).2 := fun r r' h ↦
          tA_injective T (Prod.ext ((hall r).trans (hall r').symm) h)
        have hcP := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fin, Fintype.card_fin] at hcP
        have hAu : Apos = Finset.univ := Finset.eq_univ_of_card Apos (by
          rw [Fintype.card_fin]; omega)
        exact hp (hAu ▸ Finset.mem_univ p)
      · have hO2 : 2 ≤ ((frameI I).vs \ zs.toFinset).card := by
          have := hOne.card_pos; omega
        exact fun p q hp hq hpq ↦ inactive_unique T hOc hO2 hsep hpaA hpbA hp hq hpq
    have hw : wp T pa ∈ zs.toFinset := wp_mem T pa
    have hsub : (plan3 I zs).sub = some (inst3 I zs (wp T pa) (tA T (tj 0)) (tA T (tj 1))
        (tA T (tj 2)) (par (pc2 I zs).1) (par (pc2 I zs).2) (par (pc1 I zs).1)) := by
      unfold plan3
      simp only
      rw [hy1, hy2, zOfName_eq hF hP hM0 hAZ hq₁, zOfName_eq hF hP hM0 hAZ hq₂,
        attO_eq hF T, attO_eq hF T, hda, ← hpa, htj0, htj1, htj2]
    refine ⟨_, hsub, ?_, ?_, ?_, ?_⟩
    · refine validI_inst3 hF T hM0 hP (wp T pa) hw tj htj hA hAc hinact hOc hpaA hpbA hsep ?_
      rw [← hHO]
      rw [hparL2] at hpar
      linear_combination (norm := f2norm) hpar
    · have := μI_inst3 hF T hM0 (wp T pa) hw tj htj hA hAc hinact (par (pc2 I zs).1)
        (par (pc2 I zs).2) (par (pc1 I zs).1)
      omega
    · exact nmI_inst3 hF T (wp T pa) hw tj _ _ _
    · intro o h
      rw [HHI_inst3 hF T hM0 (wp T pa) hw tj htj hA hAc hinact] at h
      have e0 : nuI I (tA T (tj 0)) = nK pa := by rw [htj0]; exact ν_tA T hP hM0 pa
      have e1 : nuI I (tA T (tj 1)) = nK q₁ := by rw [htj1]; exact ν_tA T hP hM0 q₁
      have e2 : nuI I (tA T (tj 2)) = nK q₂ := by rw [htj2]; exact ν_tA T hP hM0 q₂
      rw [e0, e1, e2, hc1, hc21, hc22] at h
      have := restore3 hndc hfr h
      refine hLplan (plan3 I zs) rfl o _ (this.congr ?_) ?_
      · rw [hedge]; abel
      · unfold plan3 unsplitOpt
        simp only
        rw [hy0, hy1, hy2, hc1, hc21, hc22]

end GraphPuzzles.EvenCycles.Algo.StepCap
