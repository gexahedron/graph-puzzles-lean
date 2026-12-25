module

public import GraphPuzzles.EvenCycles.AlgoStepCut4
public import GraphPuzzles.EvenCycles.TwoCut5

@[expose] public section

/-!
# Lemma 3.1 step, part 5: the instances `B_i` and `K_i`

For a part `p = (M, a, b)` the records of the vertices of the part are copied:

* `openI I p` (the graph `B_i`, `openPart`): the darts `a`, `b` become dangling and unmarked;
* `closedI I p s w` (the graph `K_i`, `closedPart` with `closedPres P a b s w`): the darts
  `a`, `b` are joined by the new marked edge `f_i` of parity `s` with middle vertex `w`.

We prove that their frames are `openPart`/`closedPart` and that their presentations agree with
`presI I`/`closedPres` on the part; validity; the measures; `sgnPart` = `σ(H_i)`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame Pres

open scoped BigOperators

/-! ### Congruence of `HH` and `WF` -/

section Congr

variable {V N : Type*} [DecidableEq V] {F : Frame V} {P P' : Pres V N}

/-- Two presentations agreeing on the darts of the active vertices. -/
structure PresEq (F : Frame V) (P P' : Pres V N) : Prop where
  ν : ∀ d : Dart V, d.1 ∈ F.vs → P'.ν d = P.ν d
  μ : ∀ d : Dart V, d.1 ∈ F.vs → P'.μ d = P.μ d
  kp : ∀ d : Dart V, d.1 ∈ F.vs → P'.kp d = P.kp d
  ε : ∀ d : Dart V, d.1 ∈ F.vs → P'.ε d = P.ε d
  τ : ∀ v ∈ F.vs, P'.τ v = P.τ v

theorem HH_congr [DecidableEq N] (h : PresEq F P P') : HH F P' = HH F P :=
  Finset.sum_congr rfl fun v hv => block_congr
    (fun _ => hm_congr rfl (h.ν _ hv) (h.kp _ hv) (h.μ _ hv) (h.ε _ hv)
      (h.ν _ (F.mate_vs _ hv)))
    (tri_congr (fun _ => h.ν _ hv) (h.τ v hv))

omit [DecidableEq V] in
theorem wf_congr (hP : WF F P) (h : PresEq F P P') : WF F P' where
  ν_eq d d' hd hd' := by rw [h.ν d hd, h.ν d' hd']; exact hP.ν_eq d d' hd hd'
  kp_mate d hd hm := by rw [h.kp _ (F.mate_vs _ hd), h.kp d hd]; exact hP.kp_mate d hd hm
  μ_mate d hd hm hk := by
    rw [h.kp d hd] at hk; rw [h.μ _ (F.mate_vs _ hd), h.μ d hd]; exact hP.μ_mate d hd hm hk
  μ_eq d d' hd hd' hm hm' hk hk' he := by
    rw [h.kp d hd] at hk; rw [h.kp d' hd'] at hk'; rw [h.μ d hd, h.μ d' hd'] at he
    exact hP.μ_eq d d' hd hd' hm hm' hk hk' he
  μ_ne_ν d d' hd hd' hm hk := by
    rw [h.kp d hd] at hk; rw [h.μ d hd, h.ν d' hd']; exact hP.μ_ne_ν d d' hd hd' hm hk
  ε_mate d hd hm hk := by
    rw [h.kp d hd] at hk; rw [h.ε d hd, h.ε _ (F.mate_vs _ hd)]; exact hP.ε_mate d hd hm hk

theorem sgn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SGraph N) :
    sgn (∑ x ∈ s, f x) = ∑ x ∈ s, sgn (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, sgn_add, ih]

omit [DecidableEq V] in
theorem sgn_hm (d : Dart V) :
    sgn (hm F P d) = if F.mkd d = true then (if P.kp d = 0 then 1 else P.ε d) else 0 := by
  unfold hm
  split_ifs <;> simp [digon, sgn]

omit [DecidableEq V] in
theorem sgn_tri (v : V) : sgn (tri P v) = P.τ v 0 + P.τ v 1 + P.τ v 2 := by
  simp [tri, sgn, add_assoc]

end Congr

theorem frame_ext' {F G : Frame ℕ} (h1 : F.vs = G.vs) (h2 : F.mate = G.mate)
    (h3 : F.mkd = G.mkd) : F = G := by
  cases F; cases G; simp only at h1 h2 h3; subst h1 h2 h3; rfl

/-! ### Copied records -/

/-- Change the dart records of a vertex record. -/
def modRec (f : Dart ℕ → DR → DR) (r : VR) : VR :=
  { r with d0 := f (r.v, 0) r.d0, d1 := f (r.v, 1) r.d1, d2 := f (r.v, 2) r.d2 }

@[simp] theorem modRec_v (f : Dart ℕ → DR → DR) (r : VR) : (modRec f r).v = r.v := rfl

theorem modRec_dr (f : Dart ℕ → DR → DR) (r : VR) (i : Fin 3) :
    (modRec f r).dr i = f (r.v, i) (r.dr i) := by
  fin_cases i <;> rfl

theorem modRec_tau (f : Dart ℕ → DR → DR) (r : VR) (i : Fin 3) : (modRec f r).tau i = r.tau i := by
  fin_cases i <;> rfl

/-- The copied records of the vertices of the mask `M`. -/
def subI (I : Inst) (M : ℕ) (f : Dart ℕ → DR → DR) : Inst :=
  (I.filter fun r => M.testBit r.v).map (modRec f)

theorem look_subI (I : Inst) (M : ℕ) (f : Dart ℕ → DR → DR) (v : ℕ) :
    look (subI I M f) v = if M.testBit v = true then (look I v).map (modRec f) else none := by
  unfold look subI
  rw [List.find?_map, List.find?_filter]
  split_ifs with hv
  · congr 1
    congr 1
    funext r
    by_cases hr : r.v = v
    · simp [hr, hv]
    · simp [hr]
  · rw [List.find?_eq_none.mpr]
    · rfl
    intro r _
    by_cases hr : r.v = v
    · simp [hr, hv]
    · simp [hr]

theorem look_v {I : Inst} {v : ℕ} {r : VR} (h : look I v = some r) : r.v = v := by
  have := List.find?_some h; simpa using this

theorem vsI_subI (I : Inst) (M : ℕ) (f : Dart ℕ → DR → DR) :
    vsI (subI I M f) = (vsI I).filter fun v => M.testBit v = true := by
  ext v
  simp only [vsI, subI, List.map_map, List.mem_toFinset, List.mem_map, List.mem_filter,
    Finset.mem_filter, Function.comp, modRec_v]
  constructor
  · rintro ⟨r, ⟨hr, hb⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, hb⟩
  · rintro ⟨⟨r, hr, rfl⟩, hb⟩; exact ⟨r, ⟨hr, hb⟩, rfl⟩

theorem nodup_subI {I : Inst} (h : (I.map VR.v).Nodup) (M : ℕ) (f : Dart ℕ → DR → DR) :
    ((subI I M f).map VR.v).Nodup := by
  unfold subI
  rw [List.map_map]
  have : (VR.v ∘ modRec f) = VR.v := rfl
  rw [this]
  exact h.sublist (List.Sublist.map _ List.filter_sublist)

theorem look_subI_some {I : Inst} {M : ℕ} (f : Dart ℕ → DR → DR) {v : ℕ} {r : VR}
    (hl : look I v = some r) (hM : M.testBit v = true) : look (subI I M f) v = some (modRec f r) := by
  rw [look_subI, ite_eq_left hM, hl]; rfl

theorem look_subI_none {I : Inst} {M : ℕ} (f : Dart ℕ → DR → DR) {v : ℕ}
    (hX : ¬ (v ∈ vsI I ∧ M.testBit v = true)) : look (subI I M f) v = none := by
  rw [look_subI]
  split_ifs with hM
  · have : v ∉ vsI I := fun h => hX ⟨h, hM⟩
    rw [look_eq_none.mpr this]; rfl
  · rfl

theorem modRec_dr' (f : Dart ℕ → DR → DR) {I : Inst} {d : Dart ℕ} {r : VR}
    (hl : look I d.1 = some r) : (modRec f r).dr d.2 = f d (r.dr d.2) := by
  rw [modRec_dr, look_v hl]

theorem tauI_subI (I : Inst) (M : ℕ) (f : Dart ℕ → DR → DR) (v : ℕ) (i : Fin 3) :
    tauI (subI I M f) v i = if M.testBit v = true then tauI I v i else 0 := by
  unfold tauI
  rw [look_subI]
  split_ifs
  · cases look I v with
    | none => rfl
    | some r => simp [modRec_tau]
  · rfl

/-! ### The two record transformations -/

/-- `B_i`: the darts `a`, `b` become dangling and unmarked. -/
def openF (a b : Dart ℕ) (d : Dart ℕ) (x : DR) : DR :=
  if d = a ∨ d = b then { x with mv := d.1, mi := d.2, mark := false } else x

/-- `K_i`: the darts `a`, `b` are joined by the marked edge `f_i`. -/
def closedF (a b : Dart ℕ) (s : F₂) (w : ℕ) (d : Dart ℕ) (x : DR) : DR :=
  if d = a then { x with mv := b.1, mi := b.2, mark := true, mu := w, kp := s, ep := 0 }
  else if d = b then { x with mv := a.1, mi := a.2, mark := true, mu := w, kp := s, ep := 1 }
  else x

/-- The vertices of a part. -/
def pXp (I : Inst) (p : Part) : Finset ℕ := (vsI I).filter fun v => p.1.testBit v

theorem pX_eq (I : Inst) (L : List Part) (k : ℕ) : pX I L k = pXp I (L.getD k dfltP) := rfl

def openI (I : Inst) (p : Part) : Inst := subI I p.1 (openF p.2.1 p.2.2)

def closedI (I : Inst) (p : Part) (s : F₂) (w : ℕ) : Inst := subI I p.1 (closedF p.2.1 p.2.2 s w)

theorem vsI_openI (I : Inst) (p : Part) : vsI (openI I p) = pXp I p := vsI_subI _ _ _

theorem vsI_closedI (I : Inst) (p : Part) (s : F₂) (w : ℕ) : vsI (closedI I p s w) = pXp I p :=
  vsI_subI _ _ _

section Part

variable {I : Inst} (hok : FrameOK I) {p : Part}
  (h : (frameI I).PartHyp (pXp I p) p.2.1 p.2.2)

theorem mem_pXp {v : ℕ} : v ∈ pXp I p ↔ v ∈ vsI I ∧ p.1.testBit v = true := Finset.mem_filter

include hok h in
theorem mateI_openI : mateI (openI I p) = (openPart h).mate := by
  funext d
  have hmate : (frameI I).mate = mateI I := frameI_mate hok
  simp only [openPart]
  by_cases hX : d.1 ∈ vsI I ∧ p.1.testBit d.1 = true
  · obtain ⟨r, hr, -, hrv⟩ := exists_look hX.1
    unfold mateI
    rw [openI, look_subI_some _ hr hX.2]
    simp only [modRec_dr' _ hr]
    by_cases hab : d = p.2.1 ∨ d = p.2.2
    · have hni : ¬ Inner (pXp I p) p.2.1 p.2.2 d := fun hi => by
        rcases hab with e | e
        · exact hi.2.1 e
        · exact hi.2.2 e
      simp only [openF, hab, ite_true, hni, ite_false]
    · have hi : Inner (pXp I p) p.2.1 p.2.2 d :=
        ⟨mem_pXp.mpr hX, fun e => hab (Or.inl e), fun e => hab (Or.inr e)⟩
      simp only [openF, hab, ite_false, hi, ite_true, hmate]
      unfold mateI; rw [hr]
  · unfold mateI
    rw [openI, look_subI_none _ hX]
    have hni : ¬ Inner (pXp I p) p.2.1 p.2.2 d := fun hi => hX (mem_pXp.mp hi.1)
    simp only [hni, ite_false]

include hok h in
theorem mkI_openI : mkI (openI I p) = (openPart h).mkd := by
  funext d
  have hmk : (frameI I).mkd = mkI I := frameI_mkd hok
  simp only [openPart]
  by_cases hX : d.1 ∈ vsI I ∧ p.1.testBit d.1 = true
  · obtain ⟨r, hr, -, hrv⟩ := exists_look hX.1
    unfold mkI
    rw [openI, look_subI_some _ hr hX.2]
    simp only [modRec_dr' _ hr]
    by_cases hab : d = p.2.1 ∨ d = p.2.2
    · have hni : ¬ Inner (pXp I p) p.2.1 p.2.2 d := fun hi => by
        rcases hab with e | e
        · exact hi.2.1 e
        · exact hi.2.2 e
      simp only [openF, hab, ite_true, hni, ite_false]
    · have hi : Inner (pXp I p) p.2.1 p.2.2 d :=
        ⟨mem_pXp.mpr hX, fun e => hab (Or.inl e), fun e => hab (Or.inr e)⟩
      simp only [openF, hab, ite_false, hi, ite_true, hmk]
      unfold mkI; rw [hr]
  · unfold mkI
    rw [openI, look_subI_none _ hX]
    have hni : ¬ Inner (pXp I p) p.2.1 p.2.2 d := fun hi => hX (mem_pXp.mp hi.1)
    simp only [hni, ite_false]

include hok h in
theorem frameOK_openI : FrameOK (openI I p) := by
  have hm := mateI_openI hok h
  have hk := mkI_openI hok h
  have hv := vsI_openI I p
  refine ⟨nodup_subI hok.nodup _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; rw [hm]; exact (openPart h).mate_mate d
  · intro d hd; rw [hm]; rw [hv] at hd ⊢; exact (openPart h).mate_vs d hd
  · intro d hd hnd; rw [hm] at hnd ⊢; rw [hv] at hd; exact (openPart h).loopless d hd hnd
  · intro v hv' i j hi hj; rw [hm] at hi hj; rw [hv] at hv'
    exact (openPart h).one_dangling v hv' i j hi hj
  · intro d; rw [hm, hk]; exact (openPart h).mkd_mate d
  · intro d hd; rw [hk] at hd; rw [hm]; exact (openPart h).mkd_dangling d hd

include hok h in
theorem frameI_openI : frameI (openI I p) = openPart h := by
  rw [frameI_eq (frameOK_openI hok h)]
  exact frame_ext' (vsI_openI I p) (mateI_openI hok h) (mkI_openI hok h)

include h in
theorem presEq_openI : PresEq (openPart h) (presI I) (presI (openI I p)) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun v hv => ?_⟩
  all_goals first
    | (funext i
       simp only [presI, openI]
       rw [tauI_subI, ite_eq_left (mem_pXp.mp hv).2])
    | (have hX := mem_pXp.mp hd
       obtain ⟨r, hr, -, -⟩ := exists_look hX.1
       simp only [presI, nuI, midI, kpI, epI]
       rw [openI, look_subI_some _ hr hX.2, hr]
       simp only [modRec_dr' _ hr, openF]
       split_ifs <;> rfl)


include hok h in
theorem mateI_closedI (s : F₂) (w : ℕ) : mateI (closedI I p s w) = (closedPart h).mate := by
  funext d
  have hmate : (frameI I).mate = mateI I := frameI_mate hok
  simp only [closedPart]
  by_cases hX : d.1 ∈ vsI I ∧ p.1.testBit d.1 = true
  · obtain ⟨r, hr, -, hrv⟩ := exists_look hX.1
    have hdX : d.1 ∈ pXp I p := mem_pXp.mpr hX
    unfold mateI
    rw [closedI, look_subI_some _ hr hX.2]
    simp only [modRec_dr' _ hr, closedF]
    by_cases ha : d = p.2.1
    · simp only [ha, ite_true]
    · by_cases hb : d = p.2.2
      · simp only [hb, ite_true, ite_eq_right (Ne.symm h.ab)]
      · simp only [ha, hb, ite_false, hdX, ite_true, hmate]
        unfold mateI; rw [hr]
  · unfold mateI
    rw [closedI, look_subI_none _ hX]
    have hdX : d.1 ∉ pXp I p := fun hd => hX (mem_pXp.mp hd)
    have ha : d ≠ p.2.1 := fun e => hdX (e ▸ h.a_mem)
    have hb : d ≠ p.2.2 := fun e => hdX (e ▸ h.b_mem)
    simp only [ha, hb, hdX, ite_false]

include hok h in
theorem mkI_closedI (s : F₂) (w : ℕ) : mkI (closedI I p s w) = (closedPart h).mkd := by
  funext d
  have hmk : (frameI I).mkd = mkI I := frameI_mkd hok
  simp only [closedPart]
  by_cases hX : d.1 ∈ vsI I ∧ p.1.testBit d.1 = true
  · obtain ⟨r, hr, -, hrv⟩ := exists_look hX.1
    have hdX : d.1 ∈ pXp I p := mem_pXp.mpr hX
    unfold mkI
    rw [closedI, look_subI_some _ hr hX.2]
    simp only [modRec_dr' _ hr, closedF]
    by_cases ha : d = p.2.1
    · simp only [ha, ite_true, true_or]
    · by_cases hb : d = p.2.2
      · simp only [hb, ite_true, ite_eq_right (Ne.symm h.ab), or_true]
      · simp only [ha, hb, ite_false, hdX, ite_true, hmk, or_self]
        unfold mkI; rw [hr]
  · unfold mkI
    rw [closedI, look_subI_none _ hX]
    have hdX : d.1 ∉ pXp I p := fun hd => hX (mem_pXp.mp hd)
    have ha : d ≠ p.2.1 := fun e => hdX (e ▸ h.a_mem)
    have hb : d ≠ p.2.2 := fun e => hdX (e ▸ h.b_mem)
    simp only [ha, hb, hdX, ite_false, or_self]

include hok h in
theorem frameOK_closedI (s : F₂) (w : ℕ) : FrameOK (closedI I p s w) := by
  have hm := mateI_closedI hok h s w
  have hk := mkI_closedI hok h s w
  have hv := vsI_closedI I p s w
  refine ⟨nodup_subI hok.nodup _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; rw [hm]; exact (closedPart h).mate_mate d
  · intro d hd; rw [hm]; rw [hv] at hd ⊢; exact (closedPart h).mate_vs d hd
  · intro d hd hnd; rw [hm] at hnd ⊢; rw [hv] at hd; exact (closedPart h).loopless d hd hnd
  · intro v hv' i j hi hj; rw [hm] at hi hj; rw [hv] at hv'
    exact (closedPart h).one_dangling v hv' i j hi hj
  · intro d; rw [hm, hk]; exact (closedPart h).mkd_mate d
  · intro d hd; rw [hk] at hd; rw [hm]; exact (closedPart h).mkd_dangling d hd

include hok h in
theorem frameI_closedI (s : F₂) (w : ℕ) : frameI (closedI I p s w) = closedPart h := by
  rw [frameI_eq (frameOK_closedI hok h s w)]
  exact frame_ext' (vsI_closedI I p s w) (mateI_closedI hok h s w) (mkI_closedI hok h s w)

include h in
theorem presEq_closedI (s : F₂) (w : ℕ) :
    PresEq (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s w) (presI (closedI I p s w)) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun v hv => ?_⟩
  all_goals first
    | (funext i
       simp only [presI, closedI, closedPres]
       rw [tauI_subI, ite_eq_left (mem_pXp.mp hv).2])
    | (have hX := mem_pXp.mp hd
       obtain ⟨r, hr, -, -⟩ := exists_look hX.1
       simp only [presI, closedPres, nuI, midI, kpI, epI]
       rw [closedI, look_subI_some _ hr hX.2, hr]
       simp only [modRec_dr' _ hr, closedF]
       by_cases ha : d = p.2.1
       · simp [ha]
       · by_cases hb : d = p.2.2
         · simp [hb, Ne.symm h.ab]
         · simp [ha, hb])

end Part

/-! ### Validity and measures -/

section Valid

variable {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) {p : Part}
  (h : (frameI I).PartHyp (pXp I p) p.2.1 p.2.2)
  (hcon : ∀ Y ⊆ pXp I p, Y.Nonempty → Y ≠ pXp I p →
    ((frameI I).openCut Y p.2.1 p.2.2).Nonempty)
  (hbr : ∀ Y ⊆ pXp I p, ((frameI I).openCut Y p.2.1 p.2.2).card ≠ 1)

include hI h in
theorem HHI_openI : HHI (openI I p) = partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2 := by
  unfold HHI
  rw [frameI_openI hI.1 h, HH_congr (presEq_openI h), HH_openPart h]

include hI h hcon hbr in
theorem valid_openI (hs : sgn (partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2) = 0) :
    ValidI (openI I p) := by
  refine ⟨frameOK_openI hI.1 h, ?_, ?_, ?_, ?_⟩
  · rw [frameI_openI hI.1 h]; exact openPart_connected h hcon
  · rw [frameI_openI hI.1 h]; exact openPart_bridgeless h hbr
  · rw [frameI_openI hI.1 h]
    exact wf_congr (wf_openPart h hI.2.2.2.1) (presEq_openI h)
  · rw [HHI_openI hI h]; exact hs

/-- A name not used by the instance. -/
theorem fresh_nmI (hok : FrameOK I) :
    ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → nmI I ≠ (presI I).ν d ∧ nmI I ≠ (presI I).μ d := by
  intro d hd
  rw [frameI_vs hok] at hd
  obtain ⟨r, hr, hrI, -⟩ := exists_look hd
  have h1 := recMax_le_nmI hrI
  have h2 : ∀ i : Fin 3, VR.drMax (r.dr i) ≤ r.recMax := by
    intro i; unfold VR.recMax
    fin_cases i <;> simp
  have h2 := h2 d.2
  have h3 : (r.dr d.2).nu + 1 ≤ VR.drMax (r.dr d.2) := by unfold VR.drMax; omega
  have h4 : (r.dr d.2).mu + 1 ≤ VR.drMax (r.dr d.2) := by unfold VR.drMax; omega
  simp only [presI, nuI, midI, hr]
  omega

include hI h in
theorem HHI_closedI (s : F₂) :
    HHI (closedI I p s (nmI I)) = HH (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s (nmI I)) := by
  unfold HHI
  rw [frameI_closedI hI.1 h, HH_congr (presEq_closedI h s (nmI I))]

include hI h hcon hbr in
theorem valid_closedI (hs : s = sgn (partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2)) :
    ValidI (closedI I p s (nmI I)) := by
  have hP' := wf_closedPart h hI.2.2.2.1 s (fresh_nmI hI.1)
  refine ⟨frameOK_closedI hI.1 h s _, ?_, ?_, ?_, ?_⟩
  · rw [frameI_closedI hI.1 h]; exact closedPart_connected h hcon
  · rw [frameI_closedI hI.1 h]; exact closedPart_bridgeless h hcon hbr
  · rw [frameI_closedI hI.1 h]; exact wf_congr hP' (presEq_closedI h s _)
  · rw [HHI_closedI hI h, HH_closedPart h s, HH_openPart h]
    have ha : p.2.1.1 ∈ (closedPart h).vs := h.a_mem
    have hb : p.2.2.1 ∈ (closedPart h).vs := h.b_mem
    have hs1 : sgn (hm (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s (nmI I)) p.2.1) =
        if s = 0 then 1 else 0 := by
      rw [sgn_hm, closedPart_mkd_a h]
      simp [closedPres]
    have hs2 : sgn (hm (closedPart h) (closedPres (presI I) p.2.1 p.2.2 s (nmI I)) p.2.2) =
        if s = 0 then 1 else 1 := by
      rw [sgn_hm, closedPart_mkd_b h]
      simp [closedPres, Ne.symm h.ab]
    rw [sgn_add, sgn_add, hs1, hs2, ← hs]
    split_ifs with h0
    · rw [h0]; decide
    · have : s = 1 := (F₂_eq_add_one_of_ne _ _ h0).trans (by decide)
      rw [this]; decide


theorem deg3_cubic {F : Frame ℕ} (h : F.Cubic) : F.deg3 = F.vs :=
  Finset.filter_true_of_mem fun v hv i => h (v, i) hv

theorem μI_cubic {I : Inst} (h : (frameI I).Cubic) : μI I = 2 * (frameI I).vs.card := by
  unfold μI; rw [deg3_cubic h]; ring

include hI h in
theorem μI_openI : μI (openI I p) + 1 ≤ 2 * (pXp I p).card := by
  unfold μI
  rw [frameI_openI hI.1 h]
  have h1 := Finset.card_le_card (openPart_deg3 h)
  have h2 := Finset.card_erase_of_mem h.a_mem
  have h3 : 0 < (pXp I p).card := Finset.card_pos.mpr ⟨_, h.a_mem⟩
  simp only [openPart_vs]
  omega

include hI h in
theorem μI_closedI (s : F₂) (w : ℕ) : μI (closedI I p s w) = 2 * (pXp I p).card := by
  rw [μI_cubic (by rw [frameI_closedI hI.1 h]; exact closedPart_cubic h), frameI_closedI hI.1 h]
  rfl

end Valid

/-! ### Name bounds -/

theorem nmI_le {J : Inst} {B : ℕ} (h : ∀ r ∈ J, r.recMax ≤ B) : nmI J ≤ B := by
  induction J with
  | nil => simp [nmI]
  | cons r J ih =>
    simp only [nmI, List.foldr_cons] at ih ⊢
    exact max_le (h r (by simp)) (ih fun r' hr' => h r' (by simp [hr']))

theorem drMax_le_recMax (r : VR) (i : Fin 3) : VR.drMax (r.dr i) ≤ r.recMax := by
  unfold VR.recMax; fin_cases i <;> simp

theorem recMax_modRec_le (f : Dart ℕ → DR → DR) (r : VR) {B : ℕ} (hv : r.v + 1 ≤ B)
    (hd : ∀ i : Fin 3, VR.drMax (f (r.v, i) (r.dr i)) ≤ B) : (modRec f r).recMax ≤ B := by
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  simp only [VR.dr_zero, VR.dr_one, VR.dr_two] at h0 h1 h2
  simp only [VR.recMax, modRec]
  omega

theorem nmI_openI (I : Inst) (p : Part) : nmI (openI I p) ≤ nmI I := by
  apply nmI_le
  intro r' hr'
  simp only [openI, subI, List.mem_map, List.mem_filter] at hr'
  obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hr'
  have hR := recMax_le_nmI hr
  refine recMax_modRec_le _ r (le_trans (le_max_left _ _) hR) fun i => ?_
  have := drMax_le_recMax r i
  have hv : r.v + 1 ≤ r.recMax := le_max_left _ _
  unfold openF
  split_ifs
  · simp only [VR.drMax] at this ⊢; omega
  · omega

theorem nmI_closedI {I : Inst} {p : Part} (ha : p.2.1.1 ∈ vsI I) (hb : p.2.2.1 ∈ vsI I) (s : F₂) :
    nmI (closedI I p s (nmI I)) ≤ nmI I + 1 := by
  apply nmI_le
  intro r' hr'
  simp only [closedI, subI, List.mem_map, List.mem_filter] at hr'
  obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hr'
  have hR := recMax_le_nmI hr
  have hav := lt_nmI_of_mem ha
  have hbv := lt_nmI_of_mem hb
  have hv : r.v + 1 ≤ r.recMax := le_max_left _ _
  refine recMax_modRec_le _ r (by omega) fun i => ?_
  have := drMax_le_recMax r i
  unfold closedF
  split_ifs
  · simp only [VR.drMax] at this ⊢; omega
  · simp only [VR.drMax] at this ⊢; omega
  · omega

/-! ### The parity `s_i = σ(H_i)` -/

/-- The contribution of one record to `σ(H_i)`. -/
def sgnRec (a b : Dart ℕ) (r : VR) : F₂ :=
  r.t0 + r.t1 + r.t2 + (fin3L.map fun i =>
    if (r.v, i) ≠ a ∧ (r.v, i) ≠ b ∧ (r.dr i).mark = true then
      (if (r.dr i).kp = 0 then 1 else (r.dr i).ep) else 0).sum

/-- **`σ(H_i)`**, computed from the records. -/
def sgnPart (I : Inst) (p : Part) : F₂ :=
  ((I.filter fun r => p.1.testBit r.v).map (sgnRec p.2.1 p.2.2)).sum

theorem pXp_eq (I : Inst) (p : Part) :
    pXp I p = ((I.filter fun r => p.1.testBit r.v).map VR.v).toFinset := by
  ext v
  simp only [pXp, Finset.mem_filter, vsI, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hb⟩; exact ⟨r, ⟨hr, hb⟩, rfl⟩
  · rintro ⟨r, ⟨hr, hb⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, hb⟩

theorem sgnPart_eq {I : Inst} (hok : FrameOK I) (p : Part) :
    sgnPart I p = sgn (partH (frameI I) (presI I) (pXp I p) p.2.1 p.2.2) := by
  have hnd := hok.nodup
  have hnd' : ((I.filter fun r => p.1.testBit r.v).map VR.v).Nodup :=
    hnd.sublist (List.Sublist.map _ List.filter_sublist)
  unfold partH
  rw [sgn_finset_sum]
  rw [Finset.sum_congr (pXp_eq I p) (fun _ _ => rfl), List.sum_toFinset _ hnd', List.map_map]
  unfold sgnPart
  congr 1
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨hrI, hb⟩ := List.mem_filter.mp hr
  have hl : look I r.v = some r := (look_eq_some hnd).mpr ⟨hrI, rfl⟩
  have hX : r.v ∈ pXp I p := mem_pXp.mpr ⟨mem_vsI.mpr ⟨r, hrI, rfl⟩, hb⟩
  simp only [Function.comp, sgn_add, sgn_tri, Fin.sum_univ_three]
  have hmk : (frameI I).mkd = mkI I := frameI_mkd hok
  have key : ∀ i : Fin 3, sgn (if Inner (pXp I p) p.2.1 p.2.2 (r.v, i) then
      hm (frameI I) (presI I) (r.v, i) else 0) =
      if (r.v, i) ≠ p.2.1 ∧ (r.v, i) ≠ p.2.2 ∧ (r.dr i).mark = true then
        (if (r.dr i).kp = 0 then 1 else (r.dr i).ep) else 0 := by
    intro i
    have hmk' : (frameI I).mkd (r.v, i) = (r.dr i).mark := by rw [hmk]; unfold mkI; rw [hl]
    have hkp : (presI I).kp (r.v, i) = (r.dr i).kp := by simp only [presI, kpI, hl]
    have hep : (presI I).ε (r.v, i) = (r.dr i).ep := by simp only [presI, epI, hl]
    by_cases hi : (r.v, i) ≠ p.2.1 ∧ (r.v, i) ≠ p.2.2
    · have hin : Inner (pXp I p) p.2.1 p.2.2 (r.v, i) := ⟨hX, hi.1, hi.2⟩
      rw [ite_eq_left hin, sgn_hm, hmk', hkp, hep]
      by_cases hm' : (r.dr i).mark = true
      · simp [hm', hi.1, hi.2]
      · simp [hm']
    · have hin : ¬ Inner (pXp I p) p.2.1 p.2.2 (r.v, i) := fun h' => hi ⟨h'.2.1, h'.2.2⟩
      rw [ite_eq_right hin, sgn_zero, ite_eq_right (fun h' => hi ⟨h'.1, h'.2.1⟩)]
  rw [key 0, key 1, key 2]
  simp only [sgnRec, fin3L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    presI, tauI, hl, VR.tau_zero, VR.tau_one, VR.tau_two]
  ring

end GraphPuzzles.EvenCycles.Algo.StepCut
