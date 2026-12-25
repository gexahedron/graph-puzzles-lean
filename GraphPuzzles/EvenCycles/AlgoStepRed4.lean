module

public import GraphPuzzles.EvenCycles.AlgoStepRed3
public import GraphPuzzles.EvenCycles.AlgoRec3

@[expose] public section

/-!
# Step `red` of Theorem 1.3 (Lemma 4.2), IV: the sub-instance `K - e`

For the record `r₀` of the vertex `u` and an unmarked dart `d = (u, i)` with mate `(v', i')`,
the sub-instance `subI I r₀ i w` is the list of records of `S = K - e` with the split
presentation (`Frame.cutEdge`, `Pres.splitPres`): the darts `(u, i)` and `(v', i')` dangle,
and `(v', i')` gets the new name `w` (`p_v`); all other data are unchanged. With
`w = nmI I` (larger than every name of the instance):

* `frameI_subI`, `presI_subI` — it decodes to `F.cutEdge d` and `splitPres F P d w`;
* `validI_subI` — it is valid (the hypotheses of Lemma 2.4 for `S`, as in
  `Pres.reduce_unmarked`);
* `μI_subI_lt`, `nmI_subI_le` — its measure is smaller and its names grow by at most one.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepRed

open GraphPuzzles GraphPuzzles.EvenCycles Pres Frame

open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### The records of `K - e` -/

/-- The new record of dart `j` of the record `r`. -/
def cutDR (u : ℕ) (i : Fin 3) (v' : ℕ) (i' : Fin 3) (w : ℕ) (r : VR) (j : Fin 3) : DR :=
  if r.v = u ∧ j = i then { r.dr j with mv := u, mi := i }
  else if r.v = v' ∧ j = i' then { r.dr j with mv := v', mi := i', nu := w }
  else r.dr j

/-- The new record of the vertex `r.v`. -/
def cutRec (u : ℕ) (i : Fin 3) (v' : ℕ) (i' : Fin 3) (w : ℕ) (r : VR) : VR :=
  { r with d0 := cutDR u i v' i' w r 0, d1 := cutDR u i v' i' w r 1,
           d2 := cutDR u i v' i' w r 2 }

/-- **The sub-instance**: `K - e` for the dart `(r.v, i)`, the mate of the dart named `w`. -/
def subI (I : Inst) (r : VR) (i : Fin 3) (w : ℕ) : Inst :=
  I.map (cutRec r.v i (r.dr i).mv (r.dr i).mi w)

variable {u : ℕ} {i : Fin 3} {v' : ℕ} {i' : Fin 3} {w : ℕ}

theorem cutRec_dr (r : VR) (j : Fin 3) :
    (cutRec u i v' i' w r).dr j = cutDR u i v' i' w r j := by
  fin_cases j <;> rfl

@[simp] theorem cutRec_v (r : VR) : (cutRec u i v' i' w r).v = r.v := rfl

theorem cutRec_tau (r : VR) (j : Fin 3) : (cutRec u i v' i' w r).tau j = r.tau j := by
  fin_cases j <;> rfl

theorem look_map_v {g : VR → VR} (hg : ∀ r, (g r).v = r.v) (I : Inst) (v : ℕ) :
    look (I.map g) v = (look I v).map g := by
  unfold look
  rw [List.find?_map]
  have : ((fun r : VR => r.v == v) ∘ g) = fun r => r.v == v := by
    funext r; simp [Function.comp, hg]
  rw [this]

theorem look_subI (I : Inst) (r₀ : VR) (w : ℕ) (v : ℕ) :
    look (subI I r₀ i w) v = (look I v).map (cutRec r₀.v i (r₀.dr i).mv (r₀.dr i).mi w) :=
  look_map_v (g := cutRec r₀.v i (r₀.dr i).mv (r₀.dr i).mi w) (fun _ => rfl) I v

theorem map_v_subI (I : Inst) (r₀ : VR) (w : ℕ) : (subI I r₀ i w).map VR.v = I.map VR.v := by
  simp [subI, List.map_map, Function.comp_def]

theorem vsI_subI (I : Inst) (r₀ : VR) (w : ℕ) : vsI (subI I r₀ i w) = vsI I := by
  rw [vsI, map_v_subI, vsI]

theorem nuI_subI (I : Inst) (r₀ : VR) (w : ℕ) (x : Dart ℕ) :
    nuI (subI I r₀ i w) x = match look I x.1 with
      | some r => (cutDR r₀.v i (r₀.dr i).mv (r₀.dr i).mi w r x.2).nu
      | none => 0 := by
  unfold nuI; rw [look_subI]; cases look I x.1 <;> simp [cutRec_dr]

theorem midI_subI (I : Inst) (r₀ : VR) (w : ℕ) (x : Dart ℕ) :
    midI (subI I r₀ i w) x = midI I x := by
  unfold midI; rw [look_subI]
  cases look I x.1 with
  | none => rfl
  | some r => simp only [Option.map_some, cutRec_dr, cutDR]; split_ifs <;> rfl

theorem kpI_subI (I : Inst) (r₀ : VR) (w : ℕ) (x : Dart ℕ) :
    kpI (subI I r₀ i w) x = kpI I x := by
  unfold kpI; rw [look_subI]
  cases look I x.1 with
  | none => rfl
  | some r => simp only [Option.map_some, cutRec_dr, cutDR]; split_ifs <;> rfl

theorem epI_subI (I : Inst) (r₀ : VR) (w : ℕ) (x : Dart ℕ) :
    epI (subI I r₀ i w) x = epI I x := by
  unfold epI; rw [look_subI]
  cases look I x.1 with
  | none => rfl
  | some r => simp only [Option.map_some, cutRec_dr, cutDR]; split_ifs <;> rfl

theorem mkI_subI (I : Inst) (r₀ : VR) (w : ℕ) (x : Dart ℕ) :
    mkI (subI I r₀ i w) x = mkI I x := by
  unfold mkI; rw [look_subI]
  cases look I x.1 with
  | none => rfl
  | some r => simp only [Option.map_some, cutRec_dr, cutDR]; split_ifs <;> rfl

theorem tauI_subI (I : Inst) (r₀ : VR) (w : ℕ) (v : ℕ) (j : Fin 3) :
    tauI (subI I r₀ i w) v j = tauI I v j := by
  unfold tauI; rw [look_subI]
  cases look I v with
  | none => rfl
  | some r => simp only [Option.map_some, cutRec_tau]

/-! ### Decoding the sub-instance -/

theorem frame_ext {F G : Frame ℕ} (h1 : F.vs = G.vs) (h2 : F.mate = G.mate) (h3 : F.mkd = G.mkd) :
    F = G := by
  cases F; cases G
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

section Sub

variable {I : Inst} (hF : FrameOK I) {r₀ : VR} (hr₀ : r₀ ∈ I)
  (hcub : (frameI I).Cubic) (hd : (frameI I).mkd (r₀.v, i) = false)
include hF hr₀

theorem mem_vs_r₀ : r₀.v ∈ (frameI I).vs := by
  rw [frameI_vs hF]; exact mem_vsI.mpr ⟨r₀, hr₀, rfl⟩

theorem mate_d : (frameI I).mate (r₀.v, i) = ((r₀.dr i).mv, (r₀.dr i).mi) := by
  rw [frameI_mate hF, mateI_of_mem hF.nodup hr₀]

include hcub in
theorem mv_ne : (r₀.dr i).mv ≠ r₀.v := by
  have hu := mem_vs_r₀ hF hr₀
  have := (frameI I).loopless (r₀.v, i) hu (hcub _ hu)
  rwa [mate_d hF hr₀] at this

include hcub in
theorem mateI_subI (x : Dart ℕ) :
    mateI (subI I r₀ i w) x = ((frameI I).cutEdge (r₀.v, i) hcub hd).mate x := by
  have hne := mv_ne hF hr₀ hcub (i := i)
  simp only [Frame.cutEdge]
  rw [mate_d hF hr₀, frameI_mate hF]
  unfold mateI
  rw [look_subI]
  cases hl : look I x.1 with
  | none =>
    simp only [Option.map_none]
    split_ifs with h
    · rfl
    · rfl
  | some r =>
    obtain ⟨hr, hrv⟩ := (look_eq_some hF.nodup).mp hl
    obtain ⟨xv, xi⟩ := x
    simp only at hrv
    subst hrv
    simp only [Option.map_some, cutRec_dr, cutDR, Prod.mk.injEq]
    by_cases h1 : r.v = r₀.v ∧ xi = i
    · rw [ite_eq_left h1, ite_eq_left (Or.inl h1), h1.1, h1.2]
    · rw [ite_eq_right h1]
      by_cases h2 : r.v = (r₀.dr i).mv ∧ xi = (r₀.dr i).mi
      · rw [ite_eq_left h2, ite_eq_left (Or.inr h2), h2.1, h2.2]
      · rw [ite_eq_right h2, ite_eq_right (by tauto)]

include hcub in
theorem nuI_subI_eq (x : Dart ℕ) :
    nuI (subI I r₀ i w) x = (splitPres (frameI I) (presI I) (r₀.v, i) w).ν x := by
  have hne := mv_ne hF hr₀ hcub (i := i)
  have hmv : (r₀.dr i).mv ∈ vsI I := by
    have := (frameI I).mate_vs (r₀.v, i) (mem_vs_r₀ hF hr₀)
    rwa [mate_d hF hr₀, frameI_vs hF] at this
  rw [nuI_subI]
  simp only [splitPres, mate_d hF hr₀, presI]
  unfold nuI
  cases hl : look I x.1 with
  | none =>
    have hx : x.1 ∉ vsI I := look_eq_none.mp hl
    rw [ite_eq_right]
    rintro rfl
    exact hx hmv
  | some r =>
    obtain ⟨hr, hrv⟩ := (look_eq_some hF.nodup).mp hl
    obtain ⟨xv, xi⟩ := x
    simp only at hrv
    subst hrv
    simp only [cutDR, Prod.mk.injEq]
    by_cases h1 : r.v = r₀.v ∧ xi = i
    · rw [ite_eq_left h1, ite_eq_right]
      rintro ⟨h, -⟩
      exact hne (h.symm.trans h1.1)
    · rw [ite_eq_right h1]
      by_cases h2 : r.v = (r₀.dr i).mv ∧ xi = (r₀.dr i).mi
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]

include hcub hd in
/-- **The sub-instance is a frame.** -/
theorem frameOK_subI : FrameOK (subI I r₀ i w) := by
  set S := (frameI I).cutEdge (r₀.v, i) hcub hd
  have hm : mateI (subI I r₀ i w) = S.mate := funext (mateI_subI hF hr₀ hcub hd)
  have hv : vsI (subI I r₀ i w) = S.vs := by rw [vsI_subI, cutEdge_vs, frameI_vs hF]
  have hk : mkI (subI I r₀ i w) = S.mkd := by
    funext x; rw [mkI_subI, cutEdge_mkd, frameI_mkd hF]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_v_subI]; exact hF.nodup
  · intro x; rw [hm]; exact S.mate_mate x
  · intro x hx; rw [hm]; rw [hv] at hx ⊢; exact S.mate_vs x hx
  · intro x hx hne; rw [hm] at hne ⊢; rw [hv] at hx; exact S.loopless x hx hne
  · intro v hv' a b ha hb; rw [hm] at ha hb; rw [hv] at hv'; exact S.one_dangling v hv' a b ha hb
  · intro x; rw [hm, hk]; exact S.mkd_mate x
  · intro x hx; rw [hm]; rw [hk] at hx; exact S.mkd_dangling x hx

include hcub in
/-- **The sub-instance decodes to `K - e`.** -/
theorem frameI_subI : frameI (subI I r₀ i w) = (frameI I).cutEdge (r₀.v, i) hcub hd := by
  rw [frameI_eq (frameOK_subI hF hr₀ hcub hd)]
  refine frame_ext ?_ (funext (mateI_subI hF hr₀ hcub hd)) ?_
  · show vsI _ = _
    rw [vsI_subI, cutEdge_vs, frameI_vs hF]
  · show mkI _ = _
    funext x; rw [mkI_subI, cutEdge_mkd, frameI_mkd hF]

include hcub in
/-- **The sub-instance has the split presentation.** -/
theorem presI_subI : presI (subI I r₀ i w) = splitPres (frameI I) (presI I) (r₀.v, i) w := by
  show Pres.mk (nuI (subI I r₀ i w)) (midI (subI I r₀ i w)) (tauI (subI I r₀ i w))
      (kpI (subI I r₀ i w)) (epI (subI I r₀ i w)) =
    Pres.mk (splitPres (frameI I) (presI I) (r₀.v, i) w).ν (midI I) (tauI I) (kpI I) (epI I)
  congr 1
  · funext x; exact nuI_subI_eq hF hr₀ hcub x
  · funext x; exact midI_subI I r₀ w x
  · funext v j; exact tauI_subI I r₀ w v j
  · funext x; exact kpI_subI I r₀ w x
  · funext x; exact epI_subI I r₀ w x

end Sub

/-! ### Names and measure -/

theorem drMax_dr_le (r : VR) (j : Fin 3) : VR.drMax (r.dr j) ≤ r.recMax := by
  fin_cases j <;> simp only [VR.recMax, VR.dr] <;> omega

theorem nu_lt_nmI {I : Inst} {r : VR} (hr : r ∈ I) (j : Fin 3) : (r.dr j).nu < nmI I := by
  have h1 := drMax_dr_le r j
  have h2 := recMax_le_nmI hr
  have : (r.dr j).nu + 1 ≤ VR.drMax (r.dr j) := by simp only [VR.drMax]; omega
  omega

theorem mu_lt_nmI {I : Inst} {r : VR} (hr : r ∈ I) (j : Fin 3) : (r.dr j).mu < nmI I := by
  have h1 := drMax_dr_le r j
  have h2 := recMax_le_nmI hr
  have : (r.dr j).mu + 1 ≤ VR.drMax (r.dr j) := by simp only [VR.drMax]; omega
  omega

theorem v_lt_nmI {I : Inst} {r : VR} (hr : r ∈ I) : r.v < nmI I := by
  have h2 := recMax_le_nmI hr
  have : r.v + 1 ≤ r.recMax := by simp only [VR.recMax]; omega
  omega

theorem nmI_le_of {J : Inst} {B : ℕ} (h : ∀ r ∈ J, r.recMax ≤ B) : nmI J ≤ B := by
  induction J with
  | nil => simp [nmI]
  | cons a J ih =>
    simp only [nmI, List.foldr_cons] at ih ⊢
    exact max_le (h a (by simp)) (ih fun r hr => h r (by simp [hr]))

/-- **The names grow by at most one.** -/
theorem nmI_subI_le {I : Inst} (hF : FrameOK I) {r₀ : VR} (hr₀ : r₀ ∈ I) :
    nmI (subI I r₀ i (nmI I)) ≤ nmI I + 1 := by
  have hmv : (r₀.dr i).mv < nmI I := by
    have hm := mateI_of_mem hF.nodup hr₀ i
    have hu : (r₀.v, i).1 ∈ vsI I := mem_vsI.mpr ⟨r₀, hr₀, rfl⟩
    have := hF.mate_vs (r₀.v, i) hu
    rw [hm] at this
    obtain ⟨r', hr', hr'v⟩ := mem_vsI.mp this
    simp only at hr'v
    rw [← hr'v]; exact v_lt_nmI hr'
  apply nmI_le_of
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  have hbase := recMax_le_nmI hr
  have hv := v_lt_nmI hr
  have hdr : ∀ j, VR.drMax (cutDR r₀.v i (r₀.dr i).mv (r₀.dr i).mi (nmI I) r j) ≤ nmI I + 1 := by
    intro j
    have h1 := drMax_dr_le r j
    unfold cutDR
    split_ifs with h1' h2'
    · simp only [VR.drMax] at h1 ⊢; omega
    · simp only [VR.drMax] at h1 ⊢; omega
    · omega
  have h0 := hdr 0; have h1 := hdr 1; have h2 := hdr 2
  simp only [VR.recMax, cutRec] at hv ⊢
  omega

/-- **The measure drops**: the two ends of the cut edge get degree two. -/
theorem μI_subI_lt {I : Inst} (hF : FrameOK I) {r₀ : VR} (hr₀ : r₀ ∈ I)
    (hcub : (frameI I).Cubic) (hd : (frameI I).mkd (r₀.v, i) = false) (w : ℕ) :
    μI (subI I r₀ i w) < μI I := by
  have hu := mem_vs_r₀ hF hr₀
  unfold μI
  rw [frameI_subI hF hr₀ hcub hd, cutEdge_vs]
  have h1 := Finset.card_le_card (cutEdge_deg3 hcub hd (d := (r₀.v, i)) hu)
  simp only at h1
  have h2 := Finset.card_erase_of_mem hu
  have h3 : (frameI I).deg3 = (frameI I).vs := by
    unfold Frame.deg3
    exact Finset.filter_true_of_mem fun v hv j => hcub (v, j) hv
  have : 0 < (frameI I).vs.card := Finset.card_pos.mpr ⟨_, hu⟩
  rw [h3]
  omega

/-- **The sub-instance is valid** (the hypotheses of Lemma 2.4 for `S = K - e`, as in
`Pres.reduce_unmarked`). -/
theorem validI_subI {I : Inst} (hI : ValidI I) {r₀ : VR} (hr₀ : r₀ ∈ I)
    (hcub : (frameI I).Cubic) (h3 : (frameI I).ThreeEC)
    (hd : (frameI I).mkd (r₀.v, i) = false) : ValidI (subI I r₀ i (nmI I)) := by
  obtain ⟨hF, -, -, hP, hs⟩ := hI
  have hu := mem_vs_r₀ hF hr₀
  have hw : ∀ x : Dart ℕ, x.1 ∈ (frameI I).vs → nmI I ≠ (presI I).ν x ∧ nmI I ≠ (presI I).μ x := by
    intro x hx
    rw [frameI_vs hF] at hx
    obtain ⟨r, hr, hrv⟩ := mem_vsI.mp hx
    obtain ⟨xv, xi⟩ := x
    simp only at hrv
    subst hrv
    have h1 : (presI I).ν (r.v, xi) = (r.dr xi).nu := nuI_of_mem hF.nodup hr xi
    have h2 : (presI I).μ (r.v, xi) = (r.dr xi).mu := by
      show midI I (r.v, xi) = _
      simp [midI, look_of_mem hF.nodup hr]
    rw [h1, h2]
    exact ⟨(nu_lt_nmI hr xi).ne', (mu_lt_nmI hr xi).ne'⟩
  refine ⟨frameOK_subI hF hr₀ hcub hd, ?_, ?_, ?_, ?_⟩
  · rw [frameI_subI hF hr₀ hcub hd]
    exact cutEdge_connected hcub hd h3 ⟨_, hu⟩
  · rw [frameI_subI hF hr₀ hcub hd]
    exact cutEdge_bridgeless hcub hd h3
  · rw [frameI_subI hF hr₀ hcub hd, presI_subI hF hr₀ hcub]
    exact wf_splitPres hcub hd hP hu hw
  · unfold HHI
    rw [frameI_subI hF hr₀ hcub hd, presI_subI hF hr₀ hcub,
      ← sgn_map_emap (fun y ↦ if y = nmI I then (presI I).ν (r₀.v, i) else y),
      HH_splitPres_map hcub hd hP hu hw]
    exact hs

end GraphPuzzles.EvenCycles.Algo.StepRed
