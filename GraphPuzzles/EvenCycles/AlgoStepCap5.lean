module

public import GraphPuzzles.EvenCycles.AlgoStepCap2

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 5: the sub-instance of Case 2

Case 2 of §6 (`sec:cap`, `|A| = 2`, `|V(O)| ≥ 2`; the existential proof is the `|A| = 2`
branch of `Pres.lemma_cap`, Cap11): the graph `S = O + f` is `O = G − V(C)` with the active
attachment edges `e_a`, `e_b` joined to the new edge `f` and the inactive attachment edges
dangling (`Pres.S2`, Cap7). The program writes it as the instance `inst2` (AlgoStepCap2): the
records of the vertices of `O`, with the attachment darts changed by `dr2` and, in the even
case, the signs of `T_{u_a}` changed by `shiftT`.

* `frameI_inst2`: the instance decodes to the frame `S2 … mk` (`frameI_of_eq`): its vertices
  are `V(O)`, its mate is `capMate F Z (swap2 (tA pa) (tA pb))` (`capFrame_mate`; in `dr2` the
  test `zs.contains x.mv` is `IsD`), its marks are `(capData2 … mk).mkf` (all marks of `I`
  are `false`).
* `D_L` odd (`mk = true`, signs `s`, `t`, the name at `tA pb` unchanged): the decoded
  presentation agrees with `pres2odd` (Cap7) on the active darts (`PresAgree`), so
  `HHI = H_O + D_L` (`HH_pres2odd`) and the instance is valid (`wf_pres2odd`, `S2_connected`,
  `S2_bridgeless`).
* `D_L` even (`mk = false`, the name at `tA pb` is `x_{e_a}`, the signs of `T_{u_a}` at
  `x_{e_a}` shifted by `ε`): the decoded presentation agrees with `pres2even` (Cap8), the
  instance is valid (`wf_pres2even`, `sgn_pres2even`), and an even-cycle decomposition of
  `HHI` gives one of `H_O + D_L` by `unsplitOut` (`OutECD.unsplit`, with the name facts of
  `Pres.case2_even_restore`).
* `μI_inst2`, `nmI_inst2`: the measure is at most `2 |V(O)|`, and the new records use only
  numbers of `I` (and `nuB`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Frame

open scoped BigOperators

/-! ### Records -/

namespace Case2

theorem contains_iff {zs : List ℕ} {x : ℕ} : zs.contains x = true ↔ x ∈ zs.toFinset := by
  rw [List.contains_iff_mem, List.mem_toFinset]

theorem mapDR_dr (f : Fin 3 → DR → DR) (r : VR) (i : Fin 3) :
    (mapDR f r).dr i = f i (r.dr i) := by
  fin_cases i <;> rfl

theorem mapDR_tau (f : Fin 3 → DR → DR) (r : VR) (j : Fin 3) : (mapDR f r).tau j = r.tau j := by
  fin_cases j <;> rfl

theorem shiftT_dr (j₀ : Fin 3) (ε : F₂) (r : VR) (i : Fin 3) : (shiftT j₀ ε r).dr i = r.dr i := by
  fin_cases i <;> rfl

theorem shiftT_tau (j₀ : Fin 3) (ε : F₂) (r : VR) (j : Fin 3) :
    (shiftT j₀ ε r).tau j = if j = j₀ then r.tau j else r.tau j + ε := by
  fin_cases j <;> fin_cases j₀ <;> rfl

/-- The vertices of the decoded frame are among the vertices of the records. -/
theorem frameI_vs_sub (y : Inst) : (frameI y).vs ⊆ vsI y := by
  by_cases h : FrameOK y
  · intro v hv; rwa [frameI_vs h] at hv
  · unfold frameI; rw [dite_eq_right h]; exact Finset.empty_subset _

/-- A list of records mapped by a function keeping the vertex numbers. -/
theorem map_v_filterMap_sublist (I : Inst) (g : VR → Option VR)
    (hg : ∀ r r', g r = some r' → r'.v = r.v) :
    ((I.filterMap g).map VR.v).Sublist (I.map VR.v) := by
  induction I with
  | nil => simp
  | cons r I ih =>
    rw [List.filterMap_cons]
    cases h : g r with
    | none => simp only; exact ih.cons _
    | some r' =>
      simp only [List.map_cons, hg r r' h]
      exact ih.cons_cons _

end Case2

open Case2

variable {zs : List ℕ} {da db : Dart ℕ} {mk : Bool} {sa sb : F₂} {nuB : ℕ} {sh : F₂}

theorem rec2_v (r : VR) : (rec2 zs da db mk sa sb nuB sh r).v = r.v := by
  unfold rec2; split_ifs <;> rfl

theorem rec2_dr (r : VR) (i : Fin 3) :
    (rec2 zs da db mk sa sb nuB sh r).dr i = dr2 zs da db mk sa sb nuB r.v i (r.dr i) := by
  unfold rec2; split_ifs <;> simp only [shiftT_dr, mapDR_dr]

theorem rec2_d (r : VR) : (rec2 zs da db mk sa sb nuB sh r).d0 = dr2 zs da db mk sa sb nuB r.v 0 r.d0 ∧
    (rec2 zs da db mk sa sb nuB sh r).d1 = dr2 zs da db mk sa sb nuB r.v 1 r.d1 ∧
    (rec2 zs da db mk sa sb nuB sh r).d2 = dr2 zs da db mk sa sb nuB r.v 2 r.d2 := by
  unfold rec2; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem rec2_tau (r : VR) (j : Fin 3) :
    (rec2 zs da db mk sa sb nuB sh r).tau j =
      if r.v = da.1 then (if j = da.2 then r.tau j else r.tau j + sh) else r.tau j := by
  unfold rec2
  by_cases h : r.v = da.1
  · simp only [ite_eq_left h, shiftT_tau, mapDR_tau]
  · simp only [ite_eq_right h, mapDR_tau]

/-! ### The dart records of `dr2` -/

section DR2

variable (v : ℕ) (i : Fin 3) (x : DR)

theorem dr2_mate :
    ((dr2 zs da db mk sa sb nuB v i x).mv, (dr2 zs da db mk sa sb nuB v i x).mi) =
      if x.mv ∈ zs.toFinset then (if (v, i) = da then db else if (v, i) = db then da else (v, i))
      else (x.mv, x.mi) := by
  unfold dr2
  by_cases h : x.mv ∈ zs.toFinset
  · rw [ite_eq_left (contains_iff.mpr h), ite_eq_left h]; split_ifs <;> rfl
  · rw [ite_eq_right (mt contains_iff.mp h), ite_eq_right h]

theorem dr2_mark :
    (dr2 zs da db mk sa sb nuB v i x).mark =
      if x.mv ∈ zs.toFinset then (if (v, i) = da then mk else if (v, i) = db then mk else false)
      else x.mark := by
  unfold dr2
  by_cases h : x.mv ∈ zs.toFinset
  · rw [ite_eq_left (contains_iff.mpr h), ite_eq_left h]; split_ifs <;> rfl
  · rw [ite_eq_right (mt contains_iff.mp h), ite_eq_right h]

theorem dr2_nu :
    (dr2 zs da db mk sa sb nuB v i x).nu =
      if x.mv ∈ zs.toFinset then (if (v, i) = da then x.nu else if (v, i) = db then nuB else x.nu)
      else x.nu := by
  unfold dr2
  by_cases h : x.mv ∈ zs.toFinset
  · rw [ite_eq_left (contains_iff.mpr h), ite_eq_left h]; split_ifs <;> rfl
  · rw [ite_eq_right (mt contains_iff.mp h), ite_eq_right h]

theorem dr2_mu : (dr2 zs da db mk sa sb nuB v i x).mu = x.mu := by
  unfold dr2; split_ifs <;> rfl

theorem dr2_kp :
    (dr2 zs da db mk sa sb nuB v i x).kp =
      if x.mv ∈ zs.toFinset then (if (v, i) = da then 1 else if (v, i) = db then 1 else x.kp)
      else x.kp := by
  unfold dr2
  by_cases h : x.mv ∈ zs.toFinset
  · rw [ite_eq_left (contains_iff.mpr h), ite_eq_left h]; split_ifs <;> rfl
  · rw [ite_eq_right (mt contains_iff.mp h), ite_eq_right h]

theorem dr2_ep :
    (dr2 zs da db mk sa sb nuB v i x).ep =
      if x.mv ∈ zs.toFinset then (if (v, i) = da then sa else if (v, i) = db then sb else x.ep)
      else x.ep := by
  unfold dr2
  by_cases h : x.mv ∈ zs.toFinset
  · rw [ite_eq_left (contains_iff.mpr h), ite_eq_left h]; split_ifs <;> rfl
  · rw [ite_eq_right (mt contains_iff.mp h), ite_eq_right h]

theorem drMax_dr2 {B : ℕ} (hx : VR.drMax x ≤ B) (hv : v + 1 ≤ B) (ha : da.1 + 1 ≤ B)
    (hb : db.1 + 1 ≤ B) (hn : nuB + 1 ≤ B) : VR.drMax (dr2 zs da db mk sa sb nuB v i x) ≤ B := by
  rw [drMax_le_iff] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hx
  unfold dr2
  split_ifs <;> (try simp only) <;> omega

end DR2

/-! ### Decoding `inst2` -/

theorem vsI_inst2 (I : Inst) :
    vsI (inst2 I zs da db mk sa sb nuB sh) = vsI I \ zs.toFinset := by
  ext v
  simp only [Finset.mem_sdiff, mem_vsI, inst2, List.mem_filterMap]
  constructor
  · rintro ⟨r', ⟨r, hr, hg⟩, rfl⟩
    by_cases hc : zs.contains r.v = true
    · rw [ite_eq_left hc] at hg; cases hg
    · rw [ite_eq_right hc] at hg
      cases hg
      refine ⟨⟨r, hr, (rec2_v r).symm⟩, ?_⟩
      rw [rec2_v]; exact fun h => hc (contains_iff.mpr h)
  · rintro ⟨⟨r, hr, rfl⟩, hz⟩
    refine ⟨rec2 zs da db mk sa sb nuB sh r, ⟨r, hr, ?_⟩, rec2_v r⟩
    rw [ite_eq_right (fun h => hz (contains_iff.mp h))]

section Decode

variable {I : Inst} (hnd : (I.map VR.v).Nodup)
include hnd

theorem nodup_inst2 : ((inst2 I zs da db mk sa sb nuB sh).map VR.v).Nodup :=
  List.Nodup.sublist (map_v_filterMap_sublist I _ (fun r r' h => by
    by_cases hc : zs.contains r.v = true
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; cases h; exact rec2_v r)) hnd

theorem look_inst2 (v : ℕ) : look (inst2 I zs da db mk sa sb nuB sh) v =
    (look I v).bind fun r =>
      if zs.contains r.v then none else some (rec2 zs da db mk sa sb nuB sh r) :=
  look_filterMap hnd
    (fun r => if zs.contains r.v then none else some (rec2 zs da db mk sa sb nuB sh r))
    (fun r r' h => by
      by_cases hc : zs.contains r.v = true
      · rw [ite_eq_left hc] at h; cases h
      · rw [ite_eq_right hc] at h; cases h; exact rec2_v r) v

theorem look_inst2_some {v : ℕ} (hv : v ∈ vsI I) (hvZ : v ∉ zs.toFinset) :
    ∃ r, look I v = some r ∧ r ∈ I ∧ r.v = v ∧
      look (inst2 I zs da db mk sa sb nuB sh) v = some (rec2 zs da db mk sa sb nuB sh r) := by
  obtain ⟨r, hr, hrI, hrv⟩ := exists_look hv
  refine ⟨r, hr, hrI, hrv, ?_⟩
  have hc : ¬ zs.contains r.v = true := by rw [contains_iff, hrv]; exact hvZ
  rw [look_inst2 hnd, hr]
  show (if zs.contains r.v = true then none else some _) = _
  rw [ite_eq_right hc]

theorem look_inst2_none {v : ℕ} (h : v ∉ vsI I ∨ v ∈ zs.toFinset) :
    look (inst2 I zs da db mk sa sb nuB sh) v = none := by
  rw [look_inst2 hnd]
  cases hl : look I v with
  | none => rfl
  | some r =>
    have hrv : r.v = v := ((look_eq_some hnd).mp hl).2
    rcases h with h | h
    · rw [look_eq_none.mpr h] at hl; cases hl
    · have hc : zs.contains r.v = true := by rw [contains_iff, hrv]; exact h
      show (if zs.contains r.v = true then none else some _) = none
      rw [ite_eq_left hc]

variable {d : Dart ℕ} (hd : d.1 ∈ vsI I) (hdZ : d.1 ∉ zs.toFinset)
include hd hdZ

theorem mateI_inst2 :
    mateI (inst2 I zs da db mk sa sb nuB sh) d =
      if (mateI I d).1 ∈ zs.toFinset then (if d = da then db else if d = db then da else d)
      else mateI I d := by
  obtain ⟨r, hr, -, hrv, hy⟩ := look_inst2_some (da := da) (db := db) (mk := mk) (sa := sa)
    (sb := sb) (nuB := nuB) (sh := sh) hnd hd hdZ
  have hI : mateI I d = ((r.dr d.2).mv, (r.dr d.2).mi) := by simp only [mateI, hr]
  have hY : mateI (inst2 I zs da db mk sa sb nuB sh) d =
      ((dr2 zs da db mk sa sb nuB d.1 d.2 (r.dr d.2)).mv,
        (dr2 zs da db mk sa sb nuB d.1 d.2 (r.dr d.2)).mi) := by
    simp only [mateI, hy, rec2_dr, hrv]
  rw [hI, hY, dr2_mate, Prod.mk.eta]

theorem mkI_inst2 :
    mkI (inst2 I zs da db mk sa sb nuB sh) d =
      if (mateI I d).1 ∈ zs.toFinset then (if d = da then mk else if d = db then mk else false)
      else mkI I d := by
  obtain ⟨r, hr, -, hrv, hy⟩ := look_inst2_some (da := da) (db := db) (mk := mk) (sa := sa)
    (sb := sb) (nuB := nuB) (sh := sh) hnd hd hdZ
  have hI : mateI I d = ((r.dr d.2).mv, (r.dr d.2).mi) := by simp only [mateI, hr]
  have hI' : mkI I d = (r.dr d.2).mark := by simp only [mkI, hr]
  have hY : mkI (inst2 I zs da db mk sa sb nuB sh) d =
      (dr2 zs da db mk sa sb nuB d.1 d.2 (r.dr d.2)).mark := by
    simp only [mkI, hy, rec2_dr, hrv]
  rw [hI, hI', hY, dr2_mark, Prod.mk.eta]

theorem nuI_inst2 :
    nuI (inst2 I zs da db mk sa sb nuB sh) d =
      if (mateI I d).1 ∈ zs.toFinset then
        (if d = da then nuI I d else if d = db then nuB else nuI I d)
      else nuI I d := by
  obtain ⟨r, hr, -, hrv, hy⟩ := look_inst2_some (da := da) (db := db) (mk := mk) (sa := sa)
    (sb := sb) (nuB := nuB) (sh := sh) hnd hd hdZ
  have hI : mateI I d = ((r.dr d.2).mv, (r.dr d.2).mi) := by simp only [mateI, hr]
  have hI' : nuI I d = (r.dr d.2).nu := by simp only [nuI, hr]
  have hY : nuI (inst2 I zs da db mk sa sb nuB sh) d =
      (dr2 zs da db mk sa sb nuB d.1 d.2 (r.dr d.2)).nu := by
    simp only [nuI, hy, rec2_dr, hrv]
  rw [hI, hI', hY, dr2_nu, Prod.mk.eta]

theorem midI_inst2 : midI (inst2 I zs da db mk sa sb nuB sh) d = midI I d := by
  obtain ⟨r, hr, -, hrv, hy⟩ := look_inst2_some (da := da) (db := db) (mk := mk) (sa := sa)
    (sb := sb) (nuB := nuB) (sh := sh) hnd hd hdZ
  have hI' : midI I d = (r.dr d.2).mu := by simp only [midI, hr]
  have hY : midI (inst2 I zs da db mk sa sb nuB sh) d =
      (dr2 zs da db mk sa sb nuB d.1 d.2 (r.dr d.2)).mu := by
    simp only [midI, hy, rec2_dr, hrv]
  rw [hI', hY, dr2_mu]

theorem kpI_inst2 :
    kpI (inst2 I zs da db mk sa sb nuB sh) d =
      if (mateI I d).1 ∈ zs.toFinset then (if d = da then 1 else if d = db then 1 else kpI I d)
      else kpI I d := by
  obtain ⟨r, hr, -, hrv, hy⟩ := look_inst2_some (da := da) (db := db) (mk := mk) (sa := sa)
    (sb := sb) (nuB := nuB) (sh := sh) hnd hd hdZ
  have hI : mateI I d = ((r.dr d.2).mv, (r.dr d.2).mi) := by simp only [mateI, hr]
  have hI' : kpI I d = (r.dr d.2).kp := by simp only [kpI, hr]
  have hY : kpI (inst2 I zs da db mk sa sb nuB sh) d =
      (dr2 zs da db mk sa sb nuB d.1 d.2 (r.dr d.2)).kp := by
    simp only [kpI, hy, rec2_dr, hrv]
  rw [hI, hI', hY, dr2_kp, Prod.mk.eta]

theorem epI_inst2 :
    epI (inst2 I zs da db mk sa sb nuB sh) d =
      if (mateI I d).1 ∈ zs.toFinset then (if d = da then sa else if d = db then sb else epI I d)
      else epI I d := by
  obtain ⟨r, hr, -, hrv, hy⟩ := look_inst2_some (da := da) (db := db) (mk := mk) (sa := sa)
    (sb := sb) (nuB := nuB) (sh := sh) hnd hd hdZ
  have hI : mateI I d = ((r.dr d.2).mv, (r.dr d.2).mi) := by simp only [mateI, hr]
  have hI' : epI I d = (r.dr d.2).ep := by simp only [epI, hr]
  have hY : epI (inst2 I zs da db mk sa sb nuB sh) d =
      (dr2 zs da db mk sa sb nuB d.1 d.2 (r.dr d.2)).ep := by
    simp only [epI, hy, rec2_dr, hrv]
  rw [hI, hI', hY, dr2_ep, Prod.mk.eta]

omit hd hdZ in
theorem tauI_inst2 {v : ℕ} (hv : v ∈ vsI I) (hvZ : v ∉ zs.toFinset) (j : Fin 3) :
    tauI (inst2 I zs da db mk sa sb nuB sh) v j =
      if v = da.1 then (if j = da.2 then tauI I v j else tauI I v j + sh) else tauI I v j := by
  obtain ⟨r, hr, -, hrv, hy⟩ := look_inst2_some (da := da) (db := db) (mk := mk) (sa := sa)
    (sb := sb) (nuB := nuB) (sh := sh) hnd hv hvZ
  have hI : tauI I v j = r.tau j := by simp only [tauI, hr]
  have hY : tauI (inst2 I zs da db mk sa sb nuB sh) v j =
      (rec2 zs da db mk sa sb nuB sh r).tau j := by
    simp only [tauI, hy]
  rw [hI, hY, rec2_tau, hrv]

omit hd hdZ in
theorem mateI_inst2_out (h : d.1 ∉ vsI I ∨ d.1 ∈ zs.toFinset) :
    mateI (inst2 I zs da db mk sa sb nuB sh) d = d := by
  simp only [mateI, look_inst2_none hnd h]

omit hd hdZ in
theorem mkI_inst2_out (h : d.1 ∉ vsI I ∨ d.1 ∈ zs.toFinset) :
    mkI (inst2 I zs da db mk sa sb nuB sh) d = false := by
  simp only [mkI, look_inst2_none hnd h]

end Decode

/-! ### The frame `S` of Case 2 -/

section Main

variable {I : Inst} (hF : FrameOK I) {zs : List ℕ}
  {hcub : (frameI I).Cubic} {hZv : zs.toFinset ⊆ (frameI I).vs}
  {hZc : (frameI I).ICyc zs.toFinset}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)
  (hOc : (frameI I).RConn ((frameI I).vs \ zs.toFinset))
  (hO2 : 2 ≤ ((frameI I).vs \ zs.toFinset).card) {pa pb : T.Pos}
  (hsep : ∀ X, (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X →
    ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X)) (hab : pa ≠ pb)
  (hM0 : ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = false)
  (hP : WF (frameI I) (presI I))

include hF in
theorem tA_vsI (p : T.Pos) : (tA T p).1 ∈ vsI I := by
  rw [← frameI_vs hF]; exact tA_vs T p

include hF in
theorem mateI_tA_mem (p : T.Pos) : (mateI I (tA T p)).1 ∈ zs.toFinset := by
  rw [← frameI_mate hF, mate_tA]; exact att_mem T p

include hF in
theorem vsI_inst2_S2 (mk : Bool) (sa sb : F₂) (nuB : ℕ) (sh : F₂) :
    vsI (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh) = (S2 T hOc hO2 hsep hab mk).vs := by
  rw [vsI_inst2, capFrame_vs, frameI_vs hF]

include hF in
theorem mateI_inst2_S2 (mk : Bool) (sa sb : F₂) (nuB : ℕ) (sh : F₂) (d : Dart ℕ) :
    mateI (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh) d =
      (S2 T hOc hO2 hsep hab mk).mate d := by
  rw [capFrame_mate]
  by_cases hd : d.1 ∈ vsI I
  · by_cases hdZ : d.1 ∈ zs.toFinset
    · rw [mateI_inst2_out hF.nodup (Or.inr hdZ),
        ite_eq_left (show (frameI I).IsD zs.toFinset d from Or.inl hdZ)]
      have h1 : d ≠ tA T pa := fun h => tA_not_mem T pa (h ▸ hdZ)
      have h2 : d ≠ tA T pb := fun h => tA_not_mem T pb (h ▸ hdZ)
      show d = swap2 (tA T pa) (tA T pb) d
      rw [swap2, ite_eq_right h1, ite_eq_right h2]
    · rw [mateI_inst2 hF.nodup hd hdZ]
      have hiff : (frameI I).IsD zs.toFinset d ↔ (mateI I d).1 ∈ zs.toFinset := by
        unfold Frame.IsD; rw [frameI_mate hF]; exact ⟨fun h => h.resolve_left hdZ, Or.inr⟩
      by_cases hm : (mateI I d).1 ∈ zs.toFinset
      · rw [ite_eq_left hm, ite_eq_left (hiff.mpr hm)]; rfl
      · rw [ite_eq_right hm, ite_eq_right (mt hiff.mp hm), frameI_mate hF]
  · have hdZ : d.1 ∉ zs.toFinset := fun h => hd (frameI_vs hF ▸ hZv h)
    have hm : mateI I d = d := by simp only [mateI, look_eq_none.mpr hd]
    rw [mateI_inst2_out hF.nodup (Or.inl hd)]
    have hD : ¬ (frameI I).IsD zs.toFinset d := by
      unfold Frame.IsD; rw [frameI_mate hF, hm]; exact fun h => h.elim hdZ hdZ
    rw [ite_eq_right hD, frameI_mate hF, hm]

include hF hM0 in
theorem mkI_inst2_S2 (mk : Bool) (sa sb : F₂) (nuB : ℕ) (sh : F₂) (d : Dart ℕ) :
    mkI (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh) d =
      (S2 T hOc hO2 hsep hab mk).mkd d := by
  rw [capFrame_mkd]
  show _ = (mk && decide (d = tA T pa ∨ d = tA T pb))
  have hba := Ne.symm (tA_ne T hab)
  by_cases hd : d.1 ∈ vsI I
  · by_cases hdZ : d.1 ∈ zs.toFinset
    · rw [mkI_inst2_out hF.nodup (Or.inr hdZ)]
      have h1 : d ≠ tA T pa := fun h => tA_not_mem T pa (h ▸ hdZ)
      have h2 : d ≠ tA T pb := fun h => tA_not_mem T pb (h ▸ hdZ)
      simp [h1, h2]
    · rw [mkI_inst2 hF.nodup hd hdZ]
      by_cases hm : (mateI I d).1 ∈ zs.toFinset
      · rw [ite_eq_left hm]
        by_cases h1 : d = tA T pa
        · subst h1; simp
        · by_cases h2 : d = tA T pb
          · subst h2; simp [hba]
          · simp [h1, h2]
      · rw [ite_eq_right hm]
        have h1 : d ≠ tA T pa := by rintro rfl; exact hm (mateI_tA_mem hF T pa)
        have h2 : d ≠ tA T pb := by rintro rfl; exact hm (mateI_tA_mem hF T pb)
        have h3 : mkI I d = false := by
          rw [← frameI_mkd hF]; exact hM0 d (by rw [frameI_vs hF]; exact hd)
        simp [h1, h2, h3]
  · rw [mkI_inst2_out hF.nodup (Or.inl hd)]
    have h1 : d ≠ tA T pa := by rintro rfl; exact hd (tA_vsI hF T pa)
    have h2 : d ≠ tA T pb := by rintro rfl; exact hd (tA_vsI hF T pb)
    simp [h1, h2]

include hF hOc hO2 hsep hab hM0 in
theorem frameOK_inst2 (mk : Bool) (sa sb : F₂) (nuB : ℕ) (sh : F₂) :
    FrameOK (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh) :=
  frameOK_of_eq (S2 T hOc hO2 hsep hab mk) (nodup_inst2 hF.nodup)
    (vsI_inst2_S2 hF T hOc hO2 hsep hab mk sa sb nuB sh)
    (mateI_inst2_S2 hF T hOc hO2 hsep hab mk sa sb nuB sh)
    (mkI_inst2_S2 hF T hOc hO2 hsep hab hM0 mk sa sb nuB sh)

include hF hM0 in
/-- **The sub-instance of Case 2 decodes to the frame `S = O + f`.** -/
theorem frameI_inst2 (mk : Bool) (sa sb : F₂) (nuB : ℕ) (sh : F₂) :
    frameI (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh) = S2 T hOc hO2 hsep hab mk :=
  frameI_of_eq (S2 T hOc hO2 hsep hab mk) (nodup_inst2 hF.nodup)
    (vsI_inst2_S2 hF T hOc hO2 hsep hab mk sa sb nuB sh)
    (mateI_inst2_S2 hF T hOc hO2 hsep hab mk sa sb nuB sh)
    (mkI_inst2_S2 hF T hOc hO2 hsep hab hM0 mk sa sb nuB sh)

/-! ### The presentations -/

/-- Agreement is symmetric. -/
theorem presAgree_symm {F : Frame ℕ} {Q Q' : Pres ℕ ℕ} (h : PresAgree F Q Q') :
    PresAgree F Q' Q where
  ν d hd := (h.ν d hd).symm
  τ v hv i := (h.τ v hv i).symm
  kp d hd hm := (h.kp d hd hm).symm
  μ d hd hm := (h.μ d hd hm).symm
  ε d hd hm := (h.ε d hd hm).symm

include hF in
/-- `D_L` odd: the decoded presentation is `pres2odd` on the active darts. -/
theorem agree_inst2o (s t : F₂) :
    PresAgree (S2 T hOc hO2 hsep hab true)
      (presI (inst2 I zs (tA T pa) (tA T pb) true s t (nuI I (tA T pb)) 0))
      (pres2odd T (pa := pa) (presI I) s t) where
  ν d hd := by
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.mp hd
    rw [frameI_vs hF] at hd1
    show nuI _ d = nuI I d
    rw [nuI_inst2 hF.nodup hd1 hd2]
    by_cases hb : d = tA T pb
    · subst hb; split_ifs <;> rfl
    · split_ifs <;> rfl
  τ v hv i := by
    obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
    rw [frameI_vs hF] at hv1
    show tauI _ v i = tauI I v i
    rw [tauI_inst2 hF.nodup hv1 hv2]
    simp only [add_zero, ite_self]
  kp d hd hmk := by
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.mp hd
    rw [frameI_vs hF] at hd1
    have hmk' : d = tA T pa ∨ d = tA T pb := by
      have : (true && decide (d = tA T pa ∨ d = tA T pb)) = true := hmk
      simpa using this
    show kpI _ d = 1
    rw [kpI_inst2 hF.nodup hd1 hd2]
    rcases hmk' with rfl | rfl
    · simp [mateI_tA_mem hF T pa]
    · simp [mateI_tA_mem hF T pb]
  μ d hd _ := by
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.mp hd
    rw [frameI_vs hF] at hd1
    exact midI_inst2 hF.nodup hd1 hd2
  ε d hd hmk := by
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.mp hd
    rw [frameI_vs hF] at hd1
    have hmk' : d = tA T pa ∨ d = tA T pb := by
      have : (true && decide (d = tA T pa ∨ d = tA T pb)) = true := hmk
      simpa using this
    show epI _ d = if d = tA T pa then s else t
    rw [epI_inst2 hF.nodup hd1 hd2]
    rcases hmk' with rfl | rfl
    · simp [mateI_tA_mem hF T pa]
    · simp [mateI_tA_mem hF T pb, Ne.symm (tA_ne T hab)]

include hF in
/-- `D_L` even: the decoded presentation is `pres2even` on the active darts. -/
theorem agree_inst2e (ε : F₂) :
    PresAgree (S2 T hOc hO2 hsep hab false)
      (presI (inst2 I zs (tA T pa) (tA T pb) false 0 0 (nuI I (tA T pa)) ε))
      (pres2even T (pa := pa) (pb := pb) (presI I) ε) :=
  PresAgree.of_unmarked (fun d _ => S2_mkd_false T hOc hO2 hsep hab d)
    (fun d hd => by
      obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.mp hd
      rw [frameI_vs hF] at hd1
      show nuI _ d = if d = tA T pb then nuI I (tA T pa) else nuI I d
      rw [nuI_inst2 hF.nodup hd1 hd2]
      by_cases hb : d = tA T pb
      · subst hb
        simp [mateI_tA_mem hF T pb, Ne.symm (tA_ne T hab)]
      · rw [ite_eq_right hb]; split_ifs <;> rfl)
    (fun v hv j => by
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
      rw [frameI_vs hF] at hv1
      show tauI _ v j = if v = (tA T pa).1 ∧ j ≠ (tA T pa).2 then tauI I v j + ε else tauI I v j
      rw [tauI_inst2 hF.nodup hv1 hv2]
      by_cases h1 : v = (tA T pa).1 <;> by_cases h2 : j = (tA T pa).2 <;> simp [h1, h2])

/-! ### Case 2, `D_L` odd -/

include hF hOc hO2 hsep hab hM0 in
/-- **`D_L` odd**: the signed graph of the sub-instance is `H_O + D_L`. -/
theorem HHI_inst2o (s t : F₂) :
    HHI (inst2 I zs (tA T pa) (tA T pb) true s t (nuI I (tA T pb)) 0) =
      ∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u +
        digon (nuI I (tA T pa)) (nuI I (tA T pb)) s t := by
  unfold HHI
  rw [frameI_inst2 hF T hOc hO2 hsep hab hM0, HH_congr (agree_inst2o hF T hOc hO2 hsep hab s t),
    HH_pres2odd]
  rfl

include hF hOc hO2 hsep hab hM0 hP in
/-- **`D_L` odd**: the sub-instance is valid. -/
theorem validI_inst2o {s t : F₂} (hst : s + t = 1)
    (hsg : sgn (∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u) + s + t = 0) :
    ValidI (inst2 I zs (tA T pa) (tA T pb) true s t (nuI I (tA T pb)) 0) := by
  have hOne : ((frameI I).vs \ zs.toFinset).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨frameOK_inst2 hF T hOc hO2 hsep hab hM0 _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [frameI_inst2 hF T hOc hO2 hsep hab hM0]; exact S2_connected T hOc hO2 hsep hab hOne true
  · rw [frameI_inst2 hF T hOc hO2 hsep hab hM0]; exact S2_bridgeless T hOc hO2 hsep hab true
  · rw [frameI_inst2 hF T hOc hO2 hsep hab hM0]
    exact wf_congr (wf_pres2odd T hOc hO2 hsep hab hP hM0 hst)
      (presAgree_symm (agree_inst2o hF T hOc hO2 hsep hab s t))
  · rw [HHI_inst2o hF T hOc hO2 hsep hab hM0, sgn_add, sgn_digon, ← add_assoc]; exact hsg

/-! ### Case 2, `D_L` even -/

include hF hOc hO2 hsep hab hM0 hP in
/-- **`D_L` even**: the sub-instance is valid. -/
theorem validI_inst2e (ε : F₂)
    (hsg : sgn (∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u) = 0) :
    ValidI (inst2 I zs (tA T pa) (tA T pb) false 0 0 (nuI I (tA T pa)) ε) := by
  have hOne : ((frameI I).vs \ zs.toFinset).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨frameOK_inst2 hF T hOc hO2 hsep hab hM0 _ _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [frameI_inst2 hF T hOc hO2 hsep hab hM0]; exact S2_connected T hOc hO2 hsep hab hOne false
  · rw [frameI_inst2 hF T hOc hO2 hsep hab hM0]; exact S2_bridgeless T hOc hO2 hsep hab false
  · rw [frameI_inst2 hF T hOc hO2 hsep hab hM0]
    exact wf_congr (wf_pres2even T hOc hO2 hsep hab hP hM0 ε)
      (presAgree_symm (agree_inst2e hF T hOc hO2 hsep hab ε))
  · unfold HHI
    rw [frameI_inst2 hF T hOc hO2 hsep hab hM0, HH_congr (agree_inst2e hF T hOc hO2 hsep hab ε),
      sgn_pres2even T hOc hO2 hsep hab]
    exact hsg

include hF hOc hO2 hsep hab hM0 hP in
/-- **`D_L` even, the restoration**: undoing the identification of `x_{e_b}` with `x_{e_a}`
(`unsplitOut`) turns an even-cycle decomposition of the sub-instance into one of
`H_O + D_L` (`Pres.case2_even_restore`). -/
theorem restore_inst2e (ε : F₂) {o : Out}
    (h : OutECD (HHI (inst2 I zs (tA T pa) (tA T pb) false 0 0 (nuI I (tA T pa)) ε)) o) :
    OutECD (∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u +
        digon (nuI I (tA T pa)) (nuI I (tA T pb)) ε ε)
      (unsplitOut (nuI I (tA T pa)) (nuI I (tA T pb))
        (nuI I ((tA T pa).1, (tA T pa).2 + 2)) (nuI I ((tA T pa).1, (tA T pa).2 + 1))
        (nuI I ((tA T pb).1, (tA T pb).2 + 2)) (nuI I ((tA T pb).1, (tA T pb).2 + 1))
        (tauI I (tA T pa).1 ((tA T pa).2 + 1)) (tauI I (tA T pa).1 ((tA T pa).2 + 2))
        (tauI I (tA T pb).1 ((tA T pb).2 + 1)) (tauI I (tA T pb).1 ((tA T pb).2 + 2)) ε o) := by
  have hH : HHI (inst2 I zs (tA T pa) (tA T pb) false 0 0 (nuI I (tA T pa)) ε) =
      HH (S2 T hOc hO2 hsep hab false) (pres2even T (pa := pa) (pb := pb) (presI I) ε) := by
    unfold HHI
    rw [frameI_inst2 hF T hOc hO2 hsep hab hM0, HH_congr (agree_inst2e hF T hOc hO2 hsep hab ε)]
  rw [hH, HH_pres2even T hOc hO2 hsep hab] at h
  have hne := tA_fst_ne T hOc hO2 hsep hab
  have hua := tA_mem_O T pa
  have hub := tA_mem_O T pb
  have hta := tA_ne T hab
  have hRa := not_vmem_rest2 T hP hM0 (p := pa) (ne_tA_of_snd T (fin3_ne1 _))
    (ne_tA_of_snd T (fin3_ne2 _)) (ne_tA_of_fst T (Ne.symm hne)) (ne_tA_of_fst T (Ne.symm hne))
    (Or.inl rfl)
  have hRb := not_vmem_rest2 T hP hM0 (p := pb) (ne_tA_of_fst T hne) (ne_tA_of_fst T hne)
    (ne_tA_of_snd T (fin3_ne1 _)) (ne_tA_of_snd T (fin3_ne2 _)) (Or.inr rfl)
  have hYx : (presI I).ν (tA T pb) ≠ (presI I).ν (tA T pa) :=
    ν_ne_tA T hP hM0 hub (Ne.symm hta)
  have h' := OutECD.unsplit (Y := (presI I).ν (tA T pb)) h hRa hRb hYx
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 2)) hua (ne_tA_of_snd T (fin3_ne2 _)))
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 1)) hua (ne_tA_of_snd T (fin3_ne1 _)))
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 2)) hub (ne_tA_of_fst T (Ne.symm hne)))
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 1)) hub (ne_tA_of_fst T (Ne.symm hne)))
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 2)) hua (ne_tA_of_fst T hne)).symm
    (ν_ne_tA T hP hM0 (d := ((tA T pa).1, (tA T pa).2 + 1)) hua (ne_tA_of_fst T hne)).symm
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 2)) hub
      (ne_tA_of_snd T (fin3_ne2 _))).symm
    (ν_ne_tA T hP hM0 (d := ((tA T pb).1, (tA T pb).2 + 1)) hub
      (ne_tA_of_snd T (fin3_ne1 _))).symm
  refine OutECD.congr h' ?_
  show _ = ∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u +
    digon ((presI I).ν (tA T pa)) ((presI I).ν (tA T pb)) ε ε
  rw [sum_O_split T hOc hO2 hsep hab, tri_tA, tri_tA, rest2]
  mabel

/-! ### The measure and the name bound -/

include hF in
/-- **The measure** of the sub-instance is at most `2 |V(O)|`. -/
theorem μI_inst2 (mk : Bool) (sa sb : F₂) (nuB : ℕ) (sh : F₂) :
    μI (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh) ≤
      2 * ((frameI I).vs \ zs.toFinset).card := by
  have h1 := μI_le (I := inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh)
  have h2 := Finset.card_le_card
    (frameI_vs_sub (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh))
  rw [vsI_inst2] at h2
  rw [frameI_vs hF]
  omega

include hF in
/-- **No new names**: the records of the sub-instance use numbers of `I` and `nuB`. -/
theorem nmI_inst2 (mk : Bool) (sa sb : F₂) {nuB : ℕ} (hnuB : nuB + 1 ≤ nmI I) (sh : F₂) :
    nmI (inst2 I zs (tA T pa) (tA T pb) mk sa sb nuB sh) ≤ nmI I := by
  apply nmI_le_of
  intro r' hr'
  simp only [inst2, List.mem_filterMap] at hr'
  obtain ⟨r, hr, hg⟩ := hr'
  by_cases hc : zs.contains r.v = true
  · rw [ite_eq_left hc] at hg; cases hg
  · rw [ite_eq_right hc] at hg
    cases hg
    have hrB := recMax_le_nmI hr
    have h := recMax_le_iff.mp hrB
    have ha := v_lt (tA_vsI hF T pa)
    have hb := v_lt (tA_vsI hF T pb)
    obtain ⟨e0, e1, e2⟩ := rec2_d (zs := zs) (da := tA T pa) (db := tA T pb) (mk := mk) (sa := sa)
      (sb := sb) (nuB := nuB) (sh := sh) r
    rw [recMax_le_iff, rec2_v, e0, e1, e2]
    exact ⟨h.1, drMax_dr2 _ _ _ h.2.1 (by omega) ha hb hnuB,
      drMax_dr2 _ _ _ h.2.2.1 (by omega) ha hb hnuB, drMax_dr2 _ _ _ h.2.2.2 (by omega) ha hb hnuB⟩

end Main

end GraphPuzzles.EvenCycles.Algo.StepCap
