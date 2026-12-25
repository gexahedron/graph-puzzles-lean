module

public import GraphPuzzles.EvenCycles.AlgoStepAll4

@[expose] public section

/-!
# Theorem 1.3, step `allMk`, part 5: the computed cycles are lifted cycles

The steps `cycV I cds ms c j` computed by the program for entry `j` are the steps of the
lifted cycle `Pres.lift` of the existing proof (`AllMarked2`) along the Euler tour of the walk,
with the signs `bD`, `rD` in the marks (`cycV_eq_lift`). The program fixes the path through a
mark relative to the canonical dart of the edge, while `Pres.lift` works relative to the
representative dart of `F.EK`; `bD`, `rD` translate. The two entries through an edge take
complementary paths through its mark (`pair_bD`), and the exchange bits change the parity
of a lifted cycle by their sum over its edges (`sgn_bD`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Pres GraphPuzzles.EvenCycles.Frame

open scoped BigOperators

/-- The sign `b` (digon at `ν` of the representative dart `x`) of entry `j`. -/
def bD (I : Inst) (c j : ℕ) (x : Dart ℕ) : F₂ :=
  if canonV I x then bitF (c.testBit (eidV I (cdsV I) x)) + roleV (msV I) j (eidV I (cdsV I) x)
  else if kpI I x = 0 then roleV (msV I) j (eidV I (cdsV I) x)
  else 1 + bitF (c.testBit (eidV I (cdsV I) x)) + roleV (msV I) j (eidV I (cdsV I) x)

/-- The sign `r` (digon at `ν (mate x)`) of entry `j`. -/
def rD (I : Inst) (c j : ℕ) (x : Dart ℕ) : F₂ :=
  if canonV I x then roleV (msV I) j (eidV I (cdsV I) x)
  else bitF (c.testBit (eidV I (cdsV I) x)) + roleV (msV I) j (eidV I (cdsV I) x)

variable {I : Inst} (hF : FrameOK I) (hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d)
  (hP : WF (mkFrame I hF) (presI I))
  (hM : ∀ d : Dart ℕ, d.1 ∈ (mkFrame I hF).vs → (mkFrame I hF).mkd d = true)

include hP hM in
theorem eps_mate (x : Dart ℕ) (hx : x.1 ∈ vsI I) (hk : kpI I x ≠ 0) :
    epI I (mateI I x) = epI I x + 1 := by
  have hk1 : kpI I x = 1 := (F₂_cases _).resolve_left hk
  have h := hP.ε_mate x hx (hM x hx) hk1
  change epI I x + epI I (mateI I x) = 1 at h
  linear_combination (norm := f2norm) h

theorem mk_mate : (mkFrame I hF).mate = mateI I := rfl

include hc hP hM in
/-- **One segment**: the program's segment along the dart `F.ed x s` is the segment of the
lifted cycle, for any transition sign `t`. -/
theorem segW_eq_seg (x : (mkFrame I hF).EK) (s : Fin 2) (c j : ℕ) (t : F₂) :
    segW I (cdsV I) (msV I) c j ((mkFrame I hF).ed x s) t =
      (presI I).seg x s (bD I c j x.1) (rD I c j x.1) t := by
  have hx : x.1.1 ∈ vsI I := x.2.1
  have hk := hP.kp_mate x.1 hx (hM _ hx)
  change kpI I (mateI I x.1) = kpI I x.1 at hk
  have hcm := canonV_mate hF hc hx
  have hrm := repV_mate hF hc hx
  have hem := eidV_mate hF hc hx
  have hmm : mateI I (mateI I x.1) = x.1 := hF.mate_mate _
  rcases fin2_cases s with rfl | rfl
  · rw [Frame.ed_zero]
    by_cases hk0 : kpI I x.1 = 0
    · cases hcx : canonV I x.1 <;>
        simp [segW, Pres.seg, presI, bD, rD, hk0, hcx, mk_mate]
    · have he := eps_mate hF hP hM x.1 hx hk0
      cases hcx : canonV I x.1
      · have hr : repV I x.1 = mateI I x.1 := by simp [repV, hcx]
        simp only [segW, Pres.seg, presI, bD, rD, hk0, hcx, hr, he, ite_true, ite_false,
          Bool.false_eq_true, mk_mate, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
        ring
      · have hr : repV I x.1 = x.1 := by simp [repV, hcx]
        simp only [segW, Pres.seg, presI, bD, rD, hk0, hcx, hr, ite_true, ite_false, mk_mate,
          List.cons.injEq, Prod.mk.injEq, and_true, true_and]
        ring
  · rw [Frame.ed_one, mk_mate]
    by_cases hk0 : kpI I x.1 = 0
    · have hmu := hP.μ_mate x.1 hx (hM _ hx) hk0
      change midI I (mateI I x.1) = midI I x.1 at hmu
      cases hcx : canonV I x.1 <;>
        simp [segW, Pres.seg, presI, bD, rD, hk0, hk, hcx, hcm, hem, hmu, hmm, mk_mate]
    · have he := eps_mate hF hP hM x.1 hx hk0
      have hk0' : kpI I (mateI I x.1) ≠ 0 := by rw [hk]; exact hk0
      cases hcx : canonV I x.1
      · have hr : repV I x.1 = mateI I x.1 := by simp [repV, hcx]
        simp only [segW, Pres.seg, presI, bD, rD, hk0, hk0', hcx, hrm, hr, he, hem, hmm,
          ite_false, Bool.false_eq_true, mk_mate, List.cons.injEq, Prod.mk.injEq,
          and_true, true_and, one_ne_zero]
        ring
      · have hr : repV I x.1 = x.1 := by simp [repV, hcx]
        simp only [segW, Pres.seg, presI, bD, rD, hk0, hk0', hcx, hrm, hr, hem, hmm, ite_true,
          ite_false, mk_mate, List.cons.injEq, Prod.mk.injEq, and_true, true_and, one_ne_zero]
        ring

variable (D : (Kof I hF).OrdinaryCycleDoubleCover)
  (hD : D.circuits.map (·.edges) = (msV I).map (edgeSetOf (cdsV I).length))
  (hcub : (mkFrame I hF).Cubic)

include hP hM hD hcub in
/-- **The segment at a position of the tour** is the segment of the lifted cycle. -/
theorem segV_δP (j : Fin (Lof hF hc D).length) (T : ((Lof hF hc D).get j).restricted.EulerTour)
    (p : T.Pos) (c : ℕ) :
    segV I (cdsV I) (msV I) c j (δP T p) =
      segP (P := presI I) T (fun x => bD I c j x.1) (fun x => rD I c j x.1) p := by
  have h1 : triV I (cdsV I) (msV I) j (δP T p) = tP (P := presI I) T p := by
    unfold triV tP
    rw [αP_eq, δP_next hcub (inSpec_j hF hc D hD j) T p]
    rfl
  unfold segV segP
  rw [h1]
  exact segW_eq_seg hF hc hP hM (eP T p) (T.depart p) c j _

include hP hM hD hcub in
/-- **The computed cycle is the lifted cycle** of the tour of the walk. -/
theorem cycV_eq_lift (j : Fin (Lof hF hc D).length)
    (T : ((Lof hF hc D).get j).restricted.EulerTour)
    (htour : tourV I (cdsV I) ((msV I).getD j 0) = (List.finRange (T.n + 1)).map (δP T))
    (c : ℕ) :
    cycV I (cdsV I) (msV I) c j =
      (lift hcub hP hM T (fun x => bD I c j x.1) (fun x => rD I c j x.1)).steps := by
  unfold cycV
  rw [htour, List.flatMap_map]
  show _ = (List.finRange (T.n + 1)).flatMap _
  congr 1
  funext p
  exact segV_δP hF hc hP hM D hD hcub j T p c

/-! ### Roles, complementary paths, parities -/

omit hP hM hcub in
include hD in
theorem roleV_jA (x : (mkFrame I hF).EK) :
    roleV (msV I) (jA (idx_Lof hF hc D) x) (eidV I (cdsV I) x.1) = 0 := by
  have hL := idx_Lof hF hc D
  have hlen := length_msV hF hc D hD
  set i := jA hL x
  have hi : i.1 < (msV I).length := by rw [hlen]; exact i.2
  have hmem : i ∈ idx (Lof hF hc D) x := Finset.min'_mem _ _
  rw [mem_idx, mem_Lof hF hc D hD, List.getD_eq_getElem _ _ hi] at hmem
  unfold roleV
  rw [ite_eq_left]
  rw [List.findIdx_eq hi]
  refine ⟨hmem, fun j' hj' => ?_⟩
  by_contra hb
  have hb' : (msV I)[j'].testBit (eidV I (cdsV I) x.1) = true := by simpa using hb
  have hj'L : j' < (Lof hF hc D).length := by rw [← hlen]; omega
  have : (⟨j', hj'L⟩ : Fin (Lof hF hc D).length) ∈ idx (Lof hF hc D) x := by
    rw [mem_idx, mem_Lof hF hc D hD, List.getD_eq_getElem _ _ (by omega)]
    exact hb'
  have := Finset.min'_le _ _ this
  change i ≤ _ at this
  rw [Fin.le_def] at this
  simp at this
  omega

omit hP hM hcub in
include hD in
theorem roleV_jB (x : (mkFrame I hF).EK) :
    roleV (msV I) (jB (idx_Lof hF hc D) x) (eidV I (cdsV I) x.1) = 1 := by
  have hL := idx_Lof hF hc D
  have hA := roleV_jA hF hc D hD x
  have hne := jA_ne_jB hL x
  have hA' : (msV I).findIdx (fun M => M.testBit (eidV I (cdsV I) x.1)) = jA hL x := by
    unfold roleV at hA
    by_contra h
    rw [ite_eq_right h] at hA
    exact one_ne_zero hA
  unfold roleV
  rw [ite_eq_right]
  intro h
  apply hne
  ext
  rw [← hA', h]

end GraphPuzzles.EvenCycles.Algo.StepAll
