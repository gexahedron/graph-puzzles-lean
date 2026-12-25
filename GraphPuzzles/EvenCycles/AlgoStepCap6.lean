module

public import GraphPuzzles.EvenCycles.AlgoStepCap2

@[expose] public section

/-!
# Step `cap` of Theorem 1.3, part 6: the sub-instance of Case 3

In Case 3 of §6 (`|A| = 3`) the program `plan3` (AlgoStepCap2) calls the recursion on the
instance `inst3 I zs w t₀ t₁ t₂ s₀ s₁ s₂`: the records of the vertices of `Z` are deleted, the
record of `w` (a vertex of `Z`) is replaced by `recW`, whose dart `j` goes to the active
attachment dart `t_j` in `O` and carries its name `x_{e_j} = ν(t_j)`, with the triangle signs
`s₀, s₁, s₂`; at the vertices of `O` the darts `t_j` go to `(w, j)`, the other attachment
darts dangle (`dr3`), everything else is kept.

This file proves that, for the active attachment darts `t_j = tA T (tj j)` of the existential
proof (Cap5, Cap9), this instance decodes to the frame `S = O + w` of Case 3 (`Pres.S3`,
Cap9: `frameOK_inst3`, `frameI_inst3`), that its decoded presentation agrees with the
presentation `Pres.pres3` of Cap9 on the active darts (`presAgree_inst3`), so that its signed
graph is `T_w + H_O` (`HHI_inst3`, from `Pres.HH_pres3`), and that it is valid
(`validI_inst3`, from `S3_connected`, `S3_bridgeless`, `wf_pres3`), as used in the proof of
`Pres.lemma_cap` (Cap11). The measure is at most `2 (|V(O)| + 1)` (`μI_inst3`) and no new
numbers appear (`nmI_inst3`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Frame

open scoped BigOperators

/-! ### The records of `inst3` -/

section Records

private theorem contains_iff_toFinset {zs : List ℕ} {x : ℕ} :
    zs.contains x = true ↔ x ∈ zs.toFinset := by
  simp

private theorem mapDR_dr (f : Fin 3 → DR → DR) (r : VR) (i : Fin 3) :
    (mapDR f r).dr i = f i (r.dr i) := by
  fin_cases i <;> rfl

@[simp] private theorem mapDR_v (f : Fin 3 → DR → DR) (r : VR) : (mapDR f r).v = r.v := rfl

private theorem mapDR_tau (f : Fin 3 → DR → DR) (r : VR) (i : Fin 3) :
    (mapDR f r).tau i = r.tau i := by
  fin_cases i <;> rfl

variable (w : ℕ) (t₀ t₁ t₂ : Dart ℕ) (n₀ n₁ n₂ : ℕ) (s₀ s₁ s₂ : F₂)

@[simp] theorem recW_v : (recW w t₀ t₁ t₂ n₀ n₁ n₂ s₀ s₁ s₂).v = w := rfl

theorem recW_dr (i : Fin 3) : (recW w t₀ t₁ t₂ n₀ n₁ n₂ s₀ s₁ s₂).dr i =
    ⟨(![t₀, t₁, t₂] i).1, (![t₀, t₁, t₂] i).2, false, ![n₀, n₁, n₂] i, 0, 0, 0⟩ := by
  fin_cases i <;> rfl

theorem recW_tau (i : Fin 3) : (recW w t₀ t₁ t₂ n₀ n₁ n₂ s₀ s₁ s₂).tau i = ![s₀, s₁, s₂] i := by
  fin_cases i <;> rfl

variable (zs : List ℕ) (v : ℕ) (i : Fin 3) (x : DR)

theorem dr3_nu : (dr3 zs w t₀ t₁ t₂ v i x).nu = x.nu := by
  unfold dr3; split_ifs <;> rfl

theorem dr3_mu : (dr3 zs w t₀ t₁ t₂ v i x).mu = x.mu := by
  unfold dr3; split_ifs <;> rfl

theorem dr3_mark : (dr3 zs w t₀ t₁ t₂ v i x).mark = x.mark := by
  unfold dr3; split_ifs <;> rfl

theorem dr3_mate : ((dr3 zs w t₀ t₁ t₂ v i x).mv, (dr3 zs w t₀ t₁ t₂ v i x).mi) =
    if zs.contains x.mv then
      (if (v, i) = t₀ then (w, 0) else if (v, i) = t₁ then (w, 1)
        else if (v, i) = t₂ then (w, 2) else (v, i))
    else (x.mv, x.mi) := by
  unfold dr3; split_ifs <;> rfl

theorem drMax_dr3_le :
    VR.drMax (dr3 zs w t₀ t₁ t₂ v i x) ≤ max (VR.drMax x) (max (w + 1) (v + 1)) := by
  unfold dr3; split_ifs <;> simp only [VR.drMax] <;> omega

end Records

/-! ### Looking up records of `inst3` -/

section Look

variable (I : Inst) (zs : List ℕ) (w : ℕ) (t₀ t₁ t₂ : Dart ℕ) (s₀ s₁ s₂ : F₂)

/-- The record map of `inst3`. -/
def g3 (r : VR) : Option VR :=
  if r.v = w then some (recW w t₀ t₁ t₂ (nuI I t₀) (nuI I t₁) (nuI I t₂) s₀ s₁ s₂)
  else if zs.contains r.v then none else some (mapDR (dr3 zs w t₀ t₁ t₂ r.v) r)

theorem inst3_eq : inst3 I zs w t₀ t₁ t₂ s₀ s₁ s₂ = I.filterMap (g3 I zs w t₀ t₁ t₂ s₀ s₁ s₂) :=
  rfl

theorem g3_v {r r' : VR} (h : g3 I zs w t₀ t₁ t₂ s₀ s₁ s₂ r = some r') : r'.v = r.v := by
  unfold g3 at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h; exact h1.symm
  · obtain rfl := Option.some.inj h; rfl

variable {I zs w t₀ t₁ t₂ s₀ s₁ s₂}

private theorem sublist_filterMap_v (g : VR → Option VR) (hg : ∀ r r', g r = some r' → r'.v = r.v)
    (l : List VR) : ((l.filterMap g).map VR.v).Sublist (l.map VR.v) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.filterMap_cons]
    cases h : g r with
    | none => exact ih.cons _
    | some r' =>
      simp only [List.map_cons, hg r r' h]
      exact ih.cons_cons _

theorem nodup_inst3 (hnd : (I.map VR.v).Nodup) :
    ((inst3 I zs w t₀ t₁ t₂ s₀ s₁ s₂).map VR.v).Nodup :=
  hnd.sublist (sublist_filterMap_v _ (fun _ _ h ↦ g3_v I zs w t₀ t₁ t₂ s₀ s₁ s₂ h) I)

theorem look_inst3 (hnd : (I.map VR.v).Nodup) (v : ℕ) :
    look (inst3 I zs w t₀ t₁ t₂ s₀ s₁ s₂) v = (look I v).bind (g3 I zs w t₀ t₁ t₂ s₀ s₁ s₂) :=
  look_filterMap hnd _ (fun _ _ h ↦ g3_v I zs w t₀ t₁ t₂ s₀ s₁ s₂ h) v

theorem look_inst3_w (hnd : (I.map VR.v).Nodup) (hw : w ∈ vsI I) :
    look (inst3 I zs w t₀ t₁ t₂ s₀ s₁ s₂) w =
      some (recW w t₀ t₁ t₂ (nuI I t₀) (nuI I t₁) (nuI I t₂) s₀ s₁ s₂) := by
  obtain ⟨r, hr, -, hrv⟩ := exists_look hw
  rw [look_inst3 hnd, hr, Option.bind_some, g3, ite_eq_left hrv]

theorem look_inst3_Z (hnd : (I.map VR.v).Nodup) {v : ℕ} (hvw : v ≠ w) (hvZ : v ∈ zs.toFinset) :
    look (inst3 I zs w t₀ t₁ t₂ s₀ s₁ s₂) v = none := by
  rw [look_inst3 hnd]
  cases hl : look I v with
  | none => rfl
  | some r =>
    have hrv := ((look_eq_some hnd).mp hl).2
    rw [Option.bind_some, g3, ite_eq_right (by rw [hrv]; exact hvw),
      ite_eq_left (by rw [hrv]; exact contains_iff_toFinset.mpr hvZ)]

theorem look_inst3_O (hnd : (I.map VR.v).Nodup) {v : ℕ} (hvw : v ≠ w)
    (hvZ : v ∉ zs.toFinset) :
    look (inst3 I zs w t₀ t₁ t₂ s₀ s₁ s₂) v = (look I v).map (mapDR (dr3 zs w t₀ t₁ t₂ v)) := by
  rw [look_inst3 hnd]
  cases hl : look I v with
  | none => rfl
  | some r =>
    have hrv := ((look_eq_some hnd).mp hl).2
    have hc : zs.contains r.v = false := by
      rw [hrv]; cases h : zs.contains v
      · rfl
      · exact absurd (contains_iff_toFinset.mp h) hvZ
    rw [Option.bind_some, g3, ite_eq_right (by rw [hrv]; exact hvw), hc, Option.map_some, hrv]
    rfl

end Look

/-! ### The frame of Case 3 -/

section Case3

variable {I : Inst} (hF : FrameOK I) {zs : List ℕ}
  {hcub : (frameI I).Cubic} {hZv : zs.toFinset ⊆ (frameI I).vs}
  {hZc : (frameI I).ICyc zs.toFinset}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)
  (hM0 : ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = false)
  (hP : WF (frameI I) (presI I))
variable (w : ℕ) (hw : w ∈ zs.toFinset) (tj : Fin 3 → T.Pos) (htj : Function.Injective tj)
  {A : Finset T.Pos} (hA : ∀ j, tj j ∈ A) (hA3 : A.card = 3)
  (hinact : ∀ p q, p ∉ A → q ∉ A → (tA T p).1 = (tA T q).1 → p = q)

private theorem tA_three (j : Fin 3) :
    ![tA T (tj 0), tA T (tj 1), tA T (tj 2)] j = tA T (tj j) := by
  fin_cases j <;> rfl

include hF in
private theorem tA_fst_vsI (p : T.Pos) : (tA T p).1 ∈ vsI I := frameI_vs hF ▸ tA_vs T p


include hF hw htj in
/-- The mates of `inst3`: those of the cap frame `S3`. -/
theorem mateI_inst3 (s₀ s₁ s₂ : F₂) (d : Dart ℕ) :
    mateI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) d =
      capMate (frameI I) zs.toFinset (π3 T w tj) d := by
  obtain ⟨v, i⟩ := d
  have hnd := hF.nodup
  have hFm := frameI_mate hF
  unfold capMate
  have hwI : w ∈ vsI I := frameI_vs hF ▸ hZv hw
  by_cases hvw : v = w
  · rw [hvw]
    simp only [mateI, look_inst3_w hnd hwI, recW_dr, tA_three]
    rw [ite_eq_left (show (frameI I).IsD zs.toFinset (w, i) from Or.inl hw), π3_w]
  by_cases hvZ : v ∈ zs.toFinset
  · simp only [mateI, look_inst3_Z hnd hvw hvZ]
    rw [ite_eq_left (show (frameI I).IsD zs.toFinset (v, i) from Or.inl hvZ),
      π3_other T w tj (d := (v, i)) hvw]
    rintro ⟨j, hj⟩
    exact tA_not_mem T (tj j) (by rw [hj]; exact hvZ)
  cases hlv : look I v with
  | none =>
    have hm : mateI I (v, i) = (v, i) := by simp [mateI, hlv]
    have hD : ¬ (frameI I).IsD zs.toFinset (v, i) := by
      rintro (h | h)
      · exact hvZ h
      · rw [hFm, hm] at h; exact hvZ h
    rw [ite_eq_right hD, hFm, hm]
    simp [mateI, look_inst3_O hnd hvw hvZ, hlv]
  | some r =>
    have hm : mateI I (v, i) = ((r.dr i).mv, (r.dr i).mi) := by simp [mateI, hlv]
    simp only [mateI, look_inst3_O hnd hvw hvZ, hlv, Option.map_some, mapDR_dr]
    rw [dr3_mate]
    by_cases hc : zs.contains (r.dr i).mv = true
    · have hD : (frameI I).IsD zs.toFinset (v, i) :=
        Or.inr (by rw [hFm, hm]; exact contains_iff_toFinset.mp hc)
      rw [ite_eq_left hc, ite_eq_left hD]
      by_cases h0 : (v, i) = tA T (tj 0)
      · rw [ite_eq_left h0, h0, π3_tA T w hw tj htj 0]
      rw [ite_eq_right h0]
      by_cases h1 : (v, i) = tA T (tj 1)
      · rw [ite_eq_left h1, h1, π3_tA T w hw tj htj 1]
      rw [ite_eq_right h1]
      by_cases h2 : (v, i) = tA T (tj 2)
      · rw [ite_eq_left h2, h2, π3_tA T w hw tj htj 2]
      rw [ite_eq_right h2, π3_other T w tj (d := (v, i)) hvw]
      rintro ⟨j, hj⟩
      fin_cases j
      · exact h0 hj.symm
      · exact h1 hj.symm
      · exact h2 hj.symm
    · have hD : ¬ (frameI I).IsD zs.toFinset (v, i) := by
        rintro (h | h)
        · exact hvZ h
        · rw [hFm, hm] at h; exact hc (contains_iff_toFinset.mpr h)
      rw [ite_eq_right hc, ite_eq_right hD, hFm, hm]

include hF hM0 in
/-- `inst3` has no marks. -/
theorem mkI_inst3 (s₀ s₁ s₂ : F₂) (d : Dart ℕ) :
    mkI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) d = false := by
  obtain ⟨v, i⟩ := d
  have hnd := hF.nodup
  simp only [mkI, look_inst3 hnd]
  cases hl : look I v with
  | none => rfl
  | some r =>
    obtain ⟨hrI, hrv⟩ := (look_eq_some hnd).mp hl
    have hm : (r.dr i).mark = false := by
      have := hM0 (v, i) (by rw [frameI_vs hF]; exact mem_vsI.mpr ⟨r, hrI, hrv⟩)
      rw [frameI_mkd hF] at this
      simpa [mkI, hl] using this
    simp only [Option.bind_some, g3]
    split_ifs <;> simp [recW_dr, mapDR_dr, dr3_mark, hm]

include hF hw in
/-- The vertices of `inst3`: `w` and those of `O`. -/
theorem vsI_inst3 (s₀ s₁ s₂ : F₂) :
    vsI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) =
      insert w ((frameI I).vs \ zs.toFinset) := by
  have hnd := hF.nodup
  have hwI : w ∈ vsI I := frameI_vs hF ▸ hZv hw
  rw [frameI_vs hF]
  ext v
  rw [Finset.mem_insert, Finset.mem_sdiff]
  by_cases hvw : v = w
  · rw [hvw]
    simp only [true_or, iff_true]
    by_contra h
    rw [← look_eq_none, look_inst3_w hnd hwI] at h
    exact absurd h (by simp)
  by_cases hvZ : v ∈ zs.toFinset
  · simp only [hvw, false_or, hvZ, not_true, and_false, iff_false]
    exact look_eq_none.mp (look_inst3_Z hnd hvw hvZ)
  · simp only [hvw, false_or, hvZ, not_false_eq_true, and_true]
    have key : look (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) v = none ↔
        look I v = none := by
      rw [look_inst3_O hnd hvw hvZ]
      cases look I v <;> simp
    rw [← not_iff_not, ← look_eq_none, ← look_eq_none, key]

include hF hw in
theorem nuI_inst3_w (s₀ s₁ s₂ : F₂) (i : Fin 3) :
    nuI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) (w, i) =
      nuI I (tA T (tj i)) := by
  have hwI : w ∈ vsI I := frameI_vs hF ▸ hZv hw
  simp only [nuI, look_inst3_w hF.nodup hwI, recW_dr]
  fin_cases i <;> rfl

include hF in
theorem nuI_inst3_O (s₀ s₁ s₂ : F₂) {v : ℕ} (hvw : v ≠ w) (hvZ : v ∉ zs.toFinset) (i : Fin 3) :
    nuI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) (v, i) =
      nuI I (v, i) := by
  simp only [nuI, look_inst3_O hF.nodup hvw hvZ]
  cases look I v <;> simp [mapDR_dr, dr3_nu]

include hF hw in
theorem tauI_inst3_w (s₀ s₁ s₂ : F₂) (i : Fin 3) :
    tauI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) w i =
      ![s₀, s₁, s₂] i := by
  have hwI : w ∈ vsI I := frameI_vs hF ▸ hZv hw
  simp only [tauI, look_inst3_w hF.nodup hwI, recW_tau]

include hF in
theorem tauI_inst3_O (s₀ s₁ s₂ : F₂) {v : ℕ} (hvw : v ≠ w) (hvZ : v ∉ zs.toFinset) (i : Fin 3) :
    tauI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) v i = tauI I v i := by
  simp only [tauI, look_inst3_O hF.nodup hvw hvZ]
  cases look I v <;> simp [mapDR_tau]

include hF hM0 hw htj hA hA3 hinact in
/-- **The instance of Case 3 is a frame.** -/
theorem frameOK_inst3 (s₀ s₁ s₂ : F₂) :
    FrameOK (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) :=
  frameOK_of_eq (S3 T w hw tj htj hA hA3 hinact) (nodup_inst3 hF.nodup)
    (vsI_inst3 hF T w hw tj s₀ s₁ s₂) (mateI_inst3 hF T w hw tj htj s₀ s₁ s₂)
    (mkI_inst3 hF T hM0 w tj s₀ s₁ s₂)

include hF hM0 in
/-- **The instance of Case 3 decodes to the frame `S = O + w`** of Cap9. -/
theorem frameI_inst3 (s₀ s₁ s₂ : F₂) :
    frameI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) =
      S3 T w hw tj htj hA hA3 hinact :=
  frameI_of_eq (S3 T w hw tj htj hA hA3 hinact) (nodup_inst3 hF.nodup)
    (vsI_inst3 hF T w hw tj s₀ s₁ s₂) (mateI_inst3 hF T w hw tj htj s₀ s₁ s₂)
    (mkI_inst3 hF T hM0 w tj s₀ s₁ s₂)

include hF hw in
/-- **The decoded presentation agrees with `pres3`** (with the signs `s₀, s₁, s₂` of `T_w`). -/
theorem presAgree_inst3 (s₀ s₁ s₂ : F₂) :
    PresAgree (S3 T w hw tj htj hA hA3 hinact) (pres3 T w tj (presI I) ![s₀, s₁, s₂])
      (presI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂)) := by
  refine PresAgree.of_unmarked (fun d _ ↦ S3_mkd_false T w hw tj htj hA hA3 hinact d) ?_ ?_
  · rintro ⟨v, i⟩ hv
    rw [capFrame_vs, Finset.mem_insert, Finset.mem_sdiff] at hv
    show (if v = w then nuI I (tA T (tj i)) else nuI I (v, i)) = nuI _ (v, i)
    by_cases hvw : v = w
    · rw [ite_eq_left hvw, hvw, nuI_inst3_w hF T w hw tj]
    · have hvZ := (hv.resolve_left hvw).2
      rw [ite_eq_right hvw, nuI_inst3_O hF T w tj s₀ s₁ s₂ hvw hvZ]
  · intro v hv i
    rw [capFrame_vs, Finset.mem_insert, Finset.mem_sdiff] at hv
    show (if v = w then ![s₀, s₁, s₂] i else tauI I v i) = tauI _ v i
    by_cases hvw : v = w
    · rw [ite_eq_left hvw, hvw, tauI_inst3_w hF T w hw tj]
    · have hvZ := (hv.resolve_left hvw).2
      rw [ite_eq_right hvw, tauI_inst3_O hF T w tj s₀ s₁ s₂ hvw hvZ]

include hF hM0 hw htj hA hA3 hinact in
/-- **The signed graph of the instance of Case 3**: the triangle `T_w` on the active names, with
the signs `s₀, s₁, s₂`, and `H_O`. -/
theorem HHI_inst3 (s₀ s₁ s₂ : F₂) :
    HHI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) =
      (s(nuI I (tA T (tj 1)), nuI I (tA T (tj 2))), s₀) ::ₘ
      (s(nuI I (tA T (tj 0)), nuI I (tA T (tj 2))), s₁) ::ₘ
      (s(nuI I (tA T (tj 0)), nuI I (tA T (tj 1))), s₂) ::ₘ 0 +
      ∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u := by
  rw [HHI, frameI_inst3 hF T hM0 w hw tj htj hA hA3 hinact,
    ← HH_congr (presAgree_inst3 hF T w hw tj htj hA hA3 hinact s₀ s₁ s₂), HH_pres3]
  rfl

include hF hM0 hP hw htj hA hA3 hinact in
/-- **The instance of Case 3 is valid** (Lemma 2.4 applies to it). -/
theorem validI_inst3 (hOc : (frameI I).RConn ((frameI I).vs \ zs.toFinset)) {pa pb : T.Pos}
    (hpa : pa ∈ A) (hpb : pb ∈ A)
    (hsep : ∀ X, (frameI I).IsSide ((frameI I).vs \ zs.toFinset) X →
      ((tA T pa).1 ∈ X ↔ (tA T pb).1 ∉ X)) {s₀ s₁ s₂ : F₂}
    (hsg : sgn (∑ u ∈ (frameI I).vs \ zs.toFinset, tri (presI I) u) + s₀ + s₁ + s₂ = 0) :
    ValidI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) := by
  have hfr := frameI_inst3 hF T hM0 w hw tj htj hA hA3 hinact s₀ s₁ s₂
  refine ⟨frameOK_inst3 hF T hM0 w hw tj htj hA hA3 hinact s₀ s₁ s₂, ?_, ?_, ?_, ?_⟩
  · rw [hfr]; exact S3_connected T w hw tj htj hA hA3 hinact hOc
  · rw [hfr]; exact S3_bridgeless T w hw tj htj hA hA3 hinact hOc hpa hpb hsep
  · rw [hfr]
    exact wf_congr (wf_pres3 T w hw tj htj hA hA3 hinact hP hM0 _)
      (presAgree_inst3 hF T w hw tj htj hA hA3 hinact s₀ s₁ s₂)
  · rw [HHI_inst3 hF T hM0 w hw tj htj hA hA3 hinact]
    simp only [sgn_add, sgn_cons, sgn_zero]
    linear_combination (norm := f2norm) hsg

include hF hM0 hw htj hA hA3 hinact in
/-- The measure of the instance of Case 3. -/
theorem μI_inst3 (s₀ s₁ s₂ : F₂) :
    μI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) ≤
      2 * ((frameI I).vs \ zs.toFinset).card + 2 := by
  have h := μI_le (I := inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂)
  rw [frameI_inst3 hF T hM0 w hw tj htj hA hA3 hinact, capFrame_vs] at h
  have := Finset.card_insert_le w ((frameI I).vs \ zs.toFinset)
  omega

include hF hw in
/-- No new numbers appear in the instance of Case 3. -/
theorem nmI_inst3 (s₀ s₁ s₂ : F₂) :
    nmI (inst3 I zs w (tA T (tj 0)) (tA T (tj 1)) (tA T (tj 2)) s₀ s₁ s₂) ≤ nmI I := by
  apply nmI_le_of
  intro r' hr'
  rw [inst3_eq, List.mem_filterMap] at hr'
  obtain ⟨r, hr, hg⟩ := hr'
  have hw1 : w + 1 ≤ nmI I := v_lt (frameI_vs hF ▸ hZv hw)
  have hr1 := recMax_le_iff.mp (recMax_le_nmI hr)
  have ht : ∀ j, (tA T (tj j)).1 + 1 ≤ nmI I := fun j ↦ v_lt (tA_fst_vsI hF T _)
  have hn : ∀ j, nuI I (tA T (tj j)) + 1 ≤ nmI I := fun j ↦ nuI_lt (tA_fst_vsI hF T _)
  unfold g3 at hg
  split_ifs at hg with h1 h2
  · obtain rfl := Option.some.inj hg
    refine recMax_le_iff.mpr ⟨hw1, ?_, ?_, ?_⟩
    · exact drMax_le_iff.mpr ⟨ht 0, hn 0, show 0 + 1 ≤ nmI I by omega⟩
    · exact drMax_le_iff.mpr ⟨ht 1, hn 1, show 0 + 1 ≤ nmI I by omega⟩
    · exact drMax_le_iff.mpr ⟨ht 2, hn 2, show 0 + 1 ≤ nmI I by omega⟩
  · obtain rfl := Option.some.inj hg
    obtain ⟨hv, h0, h1', h2'⟩ := hr1
    have hb : max (w + 1) (r.v + 1) ≤ nmI I := max_le hw1 hv
    refine recMax_le_iff.mpr ⟨hv, ?_, ?_, ?_⟩
    · exact (drMax_dr3_le _ _ _ _ _ _ _ _).trans (max_le h0 hb)
    · exact (drMax_dr3_le _ _ _ _ _ _ _ _).trans (max_le h1' hb)
    · exact (drMax_dr3_le _ _ _ _ _ _ _ _).trans (max_le h2' hb)

end Case3

end GraphPuzzles.EvenCycles.Algo.StepCap
