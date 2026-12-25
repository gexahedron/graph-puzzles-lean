module

public import GraphPuzzles.EvenCycles.AlgoStepSupp5

@[expose] public section

/-!
# Step `supp`: the sub-instance records

Suppressing a vertex `v` of degree two whose darts `(v, k+1)`, `(v, k+2)` are mates of
`(u, a)`, `(w, b)` (`u ≠ w`): the record of `v` is removed, the darts `(u, a)` and `(w, b)`
become mates (`suppI`), with the new data of case A (`suppAI`: a mark of parity `par`
through `p = ν (v, k)`) or of case B (`suppBI`: unmarked, `ν (w, b) := ν (u, a)`, `τ_v(k)`
added to the two other signs of `T_u`). The decoded frame is `Frame.suppress`
(`frameI_suppI`), the decoded presentation agrees with `presA`/`presB` on the active darts
(`agree_suppAI`, `agree_suppBI`), so the instance is valid with the same signed graph; the
measure drops by one and no new names occur.
-/

namespace GraphPuzzles.EvenCycles.Algo.Supp

open GraphPuzzles.EvenCycles Pres

open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Presentations agreeing on the active darts -/

section Agree

variable {V N : Type*} [DecidableEq V] [DecidableEq N]

/-- Two presentations agree on the active darts and vertices of a frame. -/
structure PAgree (F : Frame V) (P P' : Pres V N) : Prop where
  ν : ∀ d : Dart V, d.1 ∈ F.vs → P'.ν d = P.ν d
  μ : ∀ d : Dart V, d.1 ∈ F.vs → P'.μ d = P.μ d
  kp : ∀ d : Dart V, d.1 ∈ F.vs → P'.kp d = P.kp d
  ε : ∀ d : Dart V, d.1 ∈ F.vs → P'.ε d = P.ε d
  τ : ∀ x ∈ F.vs, P'.τ x = P.τ x

theorem HH_agree {F : Frame V} {P P' : Pres V N} (h : PAgree F P P') : HH F P' = HH F P := by
  unfold HH
  refine Finset.sum_congr rfl fun x hx => ?_
  refine block_congr (fun i => hm_congr rfl (h.ν (x, i) hx) (h.kp (x, i) hx) (h.μ (x, i) hx)
    (h.ε (x, i) hx) (h.ν _ (F.mate_vs (x, i) hx))) (tri_congr (fun i => h.ν (x, i) hx) (h.τ x hx))

theorem WF_agree {F : Frame V} {P P' : Pres V N} (h : PAgree F P P') (hP : WF F P) :
    WF F P' where
  ν_eq d d' hd hd' := by rw [h.ν d hd, h.ν d' hd']; exact hP.ν_eq d d' hd hd'
  kp_mate d hd hm := by rw [h.kp _ (F.mate_vs _ hd), h.kp d hd]; exact hP.kp_mate d hd hm
  μ_mate d hd hm hk := by
    rw [h.μ _ (F.mate_vs _ hd), h.μ d hd]
    exact hP.μ_mate d hd hm (by rwa [h.kp d hd] at hk)
  μ_eq d d' hd hd' hm hm' hk hk' he := hP.μ_eq d d' hd hd' hm hm' (by rwa [h.kp d hd] at hk)
    (by rwa [h.kp d' hd'] at hk') (by rwa [h.μ d hd, h.μ d' hd'] at he)
  μ_ne_ν d d' hd hd' hm hk := by
    rw [h.μ d hd, h.ν d' hd']; exact hP.μ_ne_ν d d' hd hd' hm (by rwa [h.kp d hd] at hk)
  ε_mate d hd hm hk := by
    rw [h.ε d hd, h.ε _ (F.mate_vs _ hd)]; exact hP.ε_mate d hd hm (by rwa [h.kp d hd] at hk)

end Agree

/-! ### Editing records -/

/-- Replace the record of dart `i`. -/
def setD (r : VR) (i : Fin 3) (d : DR) : VR :=
  if i = 0 then { r with d0 := d } else if i = 1 then { r with d1 := d } else { r with d2 := d }

/-- Add `c` to the two signs of the triangle other than `τ i`. -/
def addT (r : VR) (i : Fin 3) (c : F₂) : VR :=
  { r with t0 := if i = 0 then r.t0 else r.t0 + c,
           t1 := if i = 1 then r.t1 else r.t1 + c,
           t2 := if i = 2 then r.t2 else r.t2 + c }

@[simp] theorem setD_v (r : VR) (i : Fin 3) (d : DR) : (setD r i d).v = r.v := by
  unfold setD; split_ifs <;> rfl

theorem setD_dr (r : VR) (i : Fin 3) (d : DR) (j : Fin 3) :
    (setD r i d).dr j = if j = i then d else r.dr j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem setD_tau (r : VR) (i : Fin 3) (d : DR) : (setD r i d).tau = r.tau := by
  unfold setD; split_ifs <;> rfl

@[simp] theorem addT_v (r : VR) (i : Fin 3) (c : F₂) : (addT r i c).v = r.v := rfl

theorem addT_dr (r : VR) (i : Fin 3) (c : F₂) : (addT r i c).dr = r.dr := rfl

theorem addT_tau (r : VR) (i : Fin 3) (c : F₂) (j : Fin 3) :
    (addT r i c).tau j = if j ≠ i then r.tau j + c else r.tau j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The new record of a vertex. -/
def suppF (u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (fu fw : DR → DR) (c : F₂) (r : VR) : VR :=
  if r.v = u then addT (setD r a (fu (r.dr a))) a c
  else if r.v = w then setD r b (fw (r.dr b)) else r

/-- **The sub-instance** of a suppression: the record of `v` is removed, dart `a` of `u` and
dart `b` of `w` are edited by `fu`, `fw`, and `c` is added to two signs of `T_u`. -/
def suppI (I : Inst) (v u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (fu fw : DR → DR) (c : F₂) :
    Inst :=
  (I.filter fun r => r.v != v).map (suppF u a w b fu fw c)

@[simp] theorem suppF_v (u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (fu fw : DR → DR) (c : F₂)
    (r : VR) : (suppF u a w b fu fw c r).v = r.v := by
  unfold suppF; split_ifs <;> simp

/-! ### Looking up records -/

theorem look_v {I : Inst} {x : ℕ} {r : VR} (h : look I x = some r) : r.v = x := by
  have := List.find?_some h
  simpa using this

theorem look_map_v {g : VR → VR} (hg : ∀ r, (g r).v = r.v) (I : Inst) (x : ℕ) :
    look (I.map g) x = (look I x).map g := by
  unfold look
  rw [List.find?_map]
  congr 1
  simp only [Function.comp_def, hg]

theorem look_filter_ne (I : Inst) {v x : ℕ} (hx : x ≠ v) :
    look (I.filter fun r => r.v != v) x = look I x := by
  induction I with
  | nil => rfl
  | cons r I ih =>
    unfold look at ih ⊢
    by_cases hr : r.v = v
    · have h1 : (v == x) = false := by simp [Ne.symm hx]
      simp [hr, h1, ih]
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, hr, not_false_eq_true,
        ite_true, List.find?_cons]
      split <;> simp_all

theorem look_filter_eq (I : Inst) (v : ℕ) : look (I.filter fun r => r.v != v) v = none := by
  rw [look_eq_none, mem_vsI]
  rintro ⟨r, hr, hrv⟩
  simp [List.mem_filter, hrv] at hr

theorem look_suppI (I : Inst) (v u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (fu fw : DR → DR)
    (c : F₂) (x : ℕ) :
    look (suppI I v u a w b fu fw c) x =
      if x = v then none else (look I x).map (suppF u a w b fu fw c) := by
  unfold suppI
  rw [look_map_v (suppF_v u a w b fu fw c)]
  split_ifs with hx
  · subst hx; rw [look_filter_eq]; rfl
  · rw [look_filter_ne I hx]

theorem map_v_suppI (I : Inst) (v u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (fu fw : DR → DR)
    (c : F₂) : (suppI I v u a w b fu fw c).map VR.v = (I.filter fun r => r.v != v).map VR.v := by
  unfold suppI
  rw [List.map_map]
  congr 1
  funext r
  simp

theorem nodup_suppI {I : Inst} (hnd : (I.map VR.v).Nodup) (v u : ℕ) (a : Fin 3) (w : ℕ)
    (b : Fin 3) (fu fw : DR → DR) (c : F₂) : ((suppI I v u a w b fu fw c).map VR.v).Nodup := by
  rw [map_v_suppI]
  exact hnd.sublist ((List.filter_sublist).map _)

theorem vsI_suppI (I : Inst) (v u : ℕ) (a : Fin 3) (w : ℕ) (b : Fin 3) (fu fw : DR → DR)
    (c : F₂) : vsI (suppI I v u a w b fu fw c) = (vsI I).erase v := by
  ext x
  simp only [vsI, map_v_suppI, List.mem_toFinset, List.mem_map, List.mem_filter,
    Finset.mem_erase, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨r, ⟨hr, hrv⟩, rfl⟩; exact ⟨hrv, r, hr, rfl⟩
  · rintro ⟨hx, r, hr, rfl⟩; exact ⟨r, ⟨hr, hx⟩, rfl⟩

/-! ### Decoding through the dart records -/

/-- The record of a dart. -/
def drI (I : Inst) (d : Dart ℕ) : Option DR := (look I d.1).map fun r => r.dr d.2

theorem mateI_def (I : Inst) (d : Dart ℕ) :
    mateI I d = (drI I d).elim d fun e => (e.mv, e.mi) := by
  unfold mateI drI; cases look I d.1 <;> rfl

theorem mkI_def (I : Inst) (d : Dart ℕ) : mkI I d = (drI I d).elim false fun e => e.mark := by
  unfold mkI drI; cases look I d.1 <;> rfl

theorem nuI_def (I : Inst) (d : Dart ℕ) : nuI I d = (drI I d).elim 0 fun e => e.nu := by
  unfold nuI drI; cases look I d.1 <;> rfl

theorem midI_def (I : Inst) (d : Dart ℕ) : midI I d = (drI I d).elim 0 fun e => e.mu := by
  unfold midI drI; cases look I d.1 <;> rfl

theorem kpI_def (I : Inst) (d : Dart ℕ) : kpI I d = (drI I d).elim 0 fun e => e.kp := by
  unfold kpI drI; cases look I d.1 <;> rfl

theorem epI_def (I : Inst) (d : Dart ℕ) : epI I d = (drI I d).elim 0 fun e => e.ep := by
  unfold epI drI; cases look I d.1 <;> rfl

theorem drI_suppI (I : Inst) {v u : ℕ} {a : Fin 3} {w : ℕ} {b : Fin 3} (fu fw : DR → DR)
    (c : F₂) (huw : u ≠ w) (d : Dart ℕ) :
    drI (suppI I v u a w b fu fw c) d =
      if d.1 = v then none else if d = (u, a) then (drI I d).map fu
      else if d = (w, b) then (drI I d).map fw else drI I d := by
  unfold drI
  rw [look_suppI]
  by_cases hv : d.1 = v
  · simp [hv]
  rw [ite_eq_right hv, ite_eq_right hv]
  cases hl : look I d.1 with
  | none => simp
  | some r =>
    have hrv := look_v hl
    simp only [Option.map_some]
    by_cases h1 : d = (u, a)
    · subst h1
      simp only at hrv
      simp [suppF, hrv, addT_dr, setD_dr]
    · rw [ite_eq_right h1]
      by_cases h2 : d = (w, b)
      · subst h2
        simp only at hrv
        simp [suppF, hrv, Ne.symm huw, setD_dr]
      · rw [ite_eq_right h2]
        congr 1
        unfold suppF
        by_cases hu : r.v = u
        · rw [ite_eq_left hu, addT_dr, setD_dr, ite_eq_right]
          intro he; exact h1 (Prod.ext (hrv.symm.trans hu) he)
        · rw [ite_eq_right hu]
          by_cases hw : r.v = w
          · rw [ite_eq_left hw, setD_dr, ite_eq_right]
            intro he; exact h2 (Prod.ext (hrv.symm.trans hw) he)
          · rw [ite_eq_right hw]

theorem drI_of_mem {I : Inst} (hnd : (I.map VR.v).Nodup) {r : VR} (hr : r ∈ I) (i : Fin 3) :
    drI I (r.v, i) = some (r.dr i) := by
  simp [drI, look_of_mem hnd hr]

theorem exists_drI {I : Inst} (hnd : (I.map VR.v).Nodup) {x : ℕ} (hx : x ∈ vsI I) (i : Fin 3) :
    ∃ e, drI I (x, i) = some e := by
  obtain ⟨r, hr, rfl⟩ := mem_vsI.mp hx
  exact ⟨_, drI_of_mem hnd hr i⟩

theorem tauI_suppI {I : Inst} {v u : ℕ} {a : Fin 3} {w : ℕ} {b : Fin 3} (fu fw : DR → DR)
    (c : F₂) (huw : u ≠ w) (hu : u ∈ vsI I) (x : ℕ) (i : Fin 3) :
    tauI (suppI I v u a w b fu fw c) x i =
      if x = v then 0 else if x = u ∧ i ≠ a then tauI I x i + c else tauI I x i := by
  unfold tauI
  rw [look_suppI]
  by_cases hv : x = v
  · simp [hv]
  rw [ite_eq_right hv, ite_eq_right hv]
  cases hl : look I x with
  | none =>
    have : x ≠ u := by
      rintro rfl
      exact (look_eq_none.mp hl) hu
    simp [this]
  | some r =>
    have hrv := look_v hl
    simp only [Option.map_some]
    unfold suppF
    by_cases hu' : r.v = u
    · rw [ite_eq_left hu', addT_tau, setD_tau]
      have hxu : x = u := hrv.symm.trans hu'
      by_cases hi : i ≠ a
      · rw [ite_eq_left hi, ite_eq_left ⟨hxu, hi⟩]
      · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.2)]
    · have hxu : ¬ (x = u ∧ i ≠ a) := fun h => hu' (hrv.trans h.1)
      rw [ite_eq_right hu', ite_eq_right hxu]
      by_cases hw : r.v = w
      · rw [ite_eq_left hw, setD_tau]
      · rw [ite_eq_right hw]

/-! ### Frames from records -/

theorem frame_ext' {F G : Frame ℕ} (h1 : F.vs = G.vs) (h2 : F.mate = G.mate)
    (h3 : F.mkd = G.mkd) : F = G := by
  cases F; cases G
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem frameOK_of_eq {I : Inst} {G : Frame ℕ} (hnd : (I.map VR.v).Nodup) (hvs : vsI I = G.vs)
    (hm : mateI I = G.mate) (hk : mkI I = G.mkd) : FrameOK I where
  nodup := hnd
  mate_mate := by rw [hm]; exact G.mate_mate
  mate_vs := by rw [hm, hvs]; exact G.mate_vs
  loopless := by rw [hm, hvs]; exact G.loopless
  one_dangling := by rw [hm, hvs]; exact G.one_dangling
  mkd_mate := by rw [hm, hk]; exact G.mkd_mate
  mkd_dangling := by rw [hm, hk]; exact G.mkd_dangling

theorem frameI_of_eq {I : Inst} {G : Frame ℕ} (hnd : (I.map VR.v).Nodup) (hvs : vsI I = G.vs)
    (hm : mateI I = G.mate) (hk : mkI I = G.mkd) : frameI I = G := by
  rw [frameI_eq (frameOK_of_eq hnd hvs hm hk)]
  exact frame_ext' hvs hm hk

/-! ### The suppressed frame -/

section Supp

variable {I : Inst} (hF : FrameOK I) {v u w : ℕ} {k a b : Fin 3}
  (h : (frameI I).SuppHyp v k (u, a) (w, b))
  {fu fw : DR → DR} {bm : Bool} {c : F₂}
  (hfu : ∀ e, (fu e).mv = w ∧ (fu e).mi = b ∧ (fu e).mark = bm)
  (hfw : ∀ e, (fw e).mv = u ∧ (fw e).mi = a ∧ (fw e).mark = bm)
include hF h

theorem hu_vsI : u ∈ vsI I := by rw [← frameI_vs hF]; exact h.m₁_vs

theorem hw_vsI : w ∈ vsI I := by rw [← frameI_vs hF]; exact h.m₂_vs

include hfu hfw in
theorem mateI_suppI :
    mateI (suppI I v u a w b fu fw c) = Frame.supMate (frameI I) v (u, a) (w, b) := by
  funext d
  have huw : u ≠ w := h.huw
  rw [mateI_def, drI_suppI I fu fw c huw, Frame.supMate, frameI_mate hF]
  by_cases hv : d.1 = v
  · rw [ite_eq_left hv, ite_eq_left hv]; rfl
  rw [ite_eq_right hv, ite_eq_right hv]
  by_cases h1 : d = (u, a)
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨e, he⟩ := exists_drI hF.nodup (hu_vsI hF h) a
    rw [he]
    obtain ⟨h1, h2, -⟩ := hfu e
    simp [h1, h2]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : d = (w, b)
  · subst h2
    rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨e, he⟩ := exists_drI hF.nodup (hw_vsI hF h) b
    rw [he]
    obtain ⟨h1, h2, -⟩ := hfw e
    simp [h1, h2]
  rw [ite_eq_right h2, ite_eq_right h2, mateI_def]

include hfu hfw in
theorem mkI_suppI : mkI (suppI I v u a w b fu fw c) = ((frameI I).suppress h bm).mkd := by
  funext d
  have huw : u ≠ w := h.huw
  rw [mkI_def, drI_suppI I fu fw c huw, Frame.suppress_mkd, frameI_mkd hF]
  by_cases hv : d.1 = v
  · rw [ite_eq_left hv, ite_eq_left hv]; rfl
  rw [ite_eq_right hv, ite_eq_right hv]
  by_cases h1 : d = (u, a)
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left (Or.inl rfl)]
    obtain ⟨e, he⟩ := exists_drI hF.nodup (hu_vsI hF h) a
    rw [he]
    exact (hfu e).2.2
  rw [ite_eq_right h1]
  by_cases h2 : d = (w, b)
  · subst h2
    rw [ite_eq_left rfl, ite_eq_left (Or.inr rfl)]
    obtain ⟨e, he⟩ := exists_drI hF.nodup (hw_vsI hF h) b
    rw [he]
    exact (hfw e).2.2
  rw [ite_eq_right h2, ite_eq_right (by tauto), mkI_def]

include hfu hfw in
/-- **The decoded frame of the sub-instance is the suppressed frame.** -/
theorem frameI_suppI : frameI (suppI I v u a w b fu fw c) = (frameI I).suppress h bm :=
  frameI_of_eq (nodup_suppI hF.nodup _ _ _ _ _ _ _ _)
    (by rw [vsI_suppI, Frame.suppress_vs, frameI_vs hF])
    (by rw [mateI_suppI hF h hfu hfw]; rfl) (mkI_suppI hF h hfu hfw)

include hfu hfw in
theorem frameOK_suppI : FrameOK (suppI I v u a w b fu fw c) :=
  frameOK_of_eq (G := (frameI I).suppress h bm) (nodup_suppI hF.nodup _ _ _ _ _ _ _ _)
    (by rw [vsI_suppI, Frame.suppress_vs, frameI_vs hF])
    (by rw [mateI_suppI hF h hfu hfw]; rfl) (mkI_suppI hF h hfu hfw)

/-- An active dart of the suppressed frame. -/
theorem active_supp {bm : Bool} {d : Dart ℕ} (hd : d.1 ∈ ((frameI I).suppress h bm).vs) :
    d.1 ≠ v ∧ d.1 ∈ vsI I := by
  rw [Frame.suppress_vs, frameI_vs hF, Finset.mem_erase] at hd
  exact hd

theorem v_not_deg3 : v ∉ (frameI I).deg3 := by
  simp only [Frame.deg3, Finset.mem_filter, not_and, not_forall, not_not]
  exact fun _ => ⟨k, h.hk⟩

include hfu hfw in
/-- **The measure drops by one.** -/
theorem μI_suppI : μI (suppI I v u a w b fu fw c) + 1 = μI I := by
  unfold μI
  rw [frameI_suppI hF h hfu hfw, Frame.suppress_vs, Frame.suppress_deg3 h bm (v_not_deg3 hF h),
    Finset.card_erase_of_mem h.hv]
  have : 0 < (frameI I).vs.card := Finset.card_pos.mpr ⟨v, h.hv⟩
  omega

theorem one_le_μI : 1 ≤ μI I := by
  have : 0 < (frameI I).vs.card := Finset.card_pos.mpr ⟨v, h.hv⟩
  unfold μI; omega

end Supp

/-! ### Names -/

theorem drMax_dr_le' (r : VR) (j : Fin 3) : VR.drMax (r.dr j) ≤ r.recMax := by
  fin_cases j <;> simp only [VR.recMax, VR.dr] <;> omega

theorem nmI_le_of' {J : Inst} {B : ℕ} (h : ∀ r ∈ J, r.recMax ≤ B) : nmI J ≤ B := by
  induction J with
  | nil => simp [nmI]
  | cons a J ih =>
    simp only [nmI, List.foldr_cons] at ih ⊢
    exact max_le (h a (by simp)) (ih fun r hr => h r (by simp [hr]))

theorem recMax_setD {r : VR} {i : Fin 3} {d : DR} {B : ℕ} (hr : r.recMax ≤ B)
    (hd : VR.drMax d ≤ B) : (setD r i d).recMax ≤ B := by
  have h0 := drMax_dr_le' r 0; have h1 := drMax_dr_le' r 1; have h2 := drMax_dr_le' r 2
  have hv : r.v + 1 ≤ r.recMax := by simp only [VR.recMax]; omega
  simp only [VR.dr_zero, VR.dr_one, VR.dr_two] at h0 h1 h2
  unfold setD
  split_ifs <;> simp only [VR.recMax] at h0 h1 h2 hv hr ⊢ <;> omega

/-- **No new names**: the edited dart records use names of the instance. -/
theorem nmI_suppI_le {I : Inst} {v u : ℕ} {a : Fin 3} {w : ℕ} {b : Fin 3} {fu fw : DR → DR}
    {c : F₂} (hfu : ∀ r ∈ I, VR.drMax (fu (r.dr a)) ≤ nmI I)
    (hfw : ∀ r ∈ I, VR.drMax (fw (r.dr b)) ≤ nmI I) :
    nmI (suppI I v u a w b fu fw c) ≤ nmI I := by
  apply nmI_le_of'
  intro r' hr'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
  have hr₀ := List.mem_of_mem_filter hr
  have hbase := recMax_le_nmI hr₀
  unfold suppF
  split_ifs
  · exact recMax_setD (r := r) hbase (hfu r hr₀)
  · exact recMax_setD hbase (hfw r hr₀)
  · exact hbase

theorem v_lt_nmI' {I : Inst} {r : VR} (hr : r ∈ I) : r.v < nmI I := by
  have h2 := recMax_le_nmI hr
  have : r.v + 1 ≤ r.recMax := by simp only [VR.recMax]; omega
  omega

theorem nu_lt_nmI' {I : Inst} {r : VR} (hr : r ∈ I) (j : Fin 3) : (r.dr j).nu < nmI I := by
  have h1 := drMax_dr_le' r j
  have h2 := recMax_le_nmI hr
  have : (r.dr j).nu + 1 ≤ VR.drMax (r.dr j) := by simp only [VR.drMax]; omega
  omega

theorem lt_nmI_of_vsI {I : Inst} {x : ℕ} (hx : x ∈ vsI I) : x < nmI I := by
  obtain ⟨r, hr, rfl⟩ := mem_vsI.mp hx
  exact v_lt_nmI' hr

theorem nuI_lt_nmI {I : Inst} (hnd : (I.map VR.v).Nodup) {d : Dart ℕ} (hd : d.1 ∈ vsI I) :
    nuI I d < nmI I := by
  obtain ⟨r, hr, hrv⟩ := mem_vsI.mp hd
  obtain ⟨x, i⟩ := d
  simp only at hrv
  subst hrv
  rw [nuI_of_mem hnd hr]
  exact nu_lt_nmI' hr i

end GraphPuzzles.EvenCycles.Algo.Supp
