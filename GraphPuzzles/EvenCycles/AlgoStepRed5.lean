module

public import GraphPuzzles.EvenCycles.AlgoStepRed4

@[expose] public section

/-!
# Step `red` of Theorem 1.3 (Lemma 4.2), V: the step and its specification

The case `CaseRed` of the recursion (`AlgoRec3`): the frame is cubic and `3`-edge-connected
and has an unmarked dart `d = (u, i)` with `z_u = 0` or with a marked dart at `u`. The step
`redStep` follows `Pres.reduce_unmarked` (Lemma 4.2, first part):

1. choose `d` by the fixed order (`findRed`: the first record, then its first dart, satisfying
   the test `redOK` of the case);
2. build the sub-instance `S = K - e` with the split presentation, the new name being
   `w = nmI I` (`subI`, `AlgoStepRed4`);
3. one recursive call on it (its measure is smaller, `μI_subI_lt`);
4. undo the split on the returned cycles: identify `p_v = w` with `p_u = ν d` (`undoR`, which is
   `identAt` of `AlgoStepRed3` read off the records, `undoR_eq`).

`redStep_ok`: `StepOK μI nmI ValidI GoodI CaseRed redStep 2000 1`.

**Charges.** `findRed` is charged `|I| + 1` (one pass over the records), building the
sub-instance `3 (|I| + 1)` (computing `nmI I`, one pass of `cutRec`), and the undo
`undoCost I o = 100 (Σ |cycle| + |o| + |I| + 1)`: a fixed number of passes over the returned
cycles (`pickL` with `hasPW`, `hasE`, at most five `delV`/`replE`/`hasE` on single cycles, each
a constant number of passes over that cycle, and the renaming `renS` of all cycles), and one
lookup `nuI I` of a record (`mOfR`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepRed

open GraphPuzzles GraphPuzzles.EvenCycles Pres Frame Timed

open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Choosing the dart -/

/-- The test of the case at dart `j` of the record `r`: unmarked, and `z = 0` or a marked
dart at the vertex. -/
def redOK (r : VR) (j : Fin 3) : Bool :=
  !(r.dr j).mark && (r.t0 + r.t1 + r.t2 == 0 || r.d0.mark || r.d1.mark || r.d2.mark)

/-- **The dart chosen by the fixed order**: the first record, then its first dart. -/
def findRed : Inst → Option (VR × Fin 3)
  | [] => none
  | r :: I =>
    if redOK r 0 then some (r, 0) else if redOK r 1 then some (r, 1)
    else if redOK r 2 then some (r, 2) else findRed I

theorem findRed_some {I : Inst} {r : VR} {i : Fin 3} (h : findRed I = some (r, i)) :
    r ∈ I ∧ redOK r i = true := by
  induction I with
  | nil => simp [findRed] at h
  | cons a I ih =>
    simp only [findRed] at h
    split_ifs at h with h0 h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, h0⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, h1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, h2⟩
    · obtain ⟨h3, h4⟩ := ih h; exact ⟨by simp [h3], h4⟩

theorem findRed_exists {I : Inst} (h : ∃ r ∈ I, ∃ j, redOK r j = true) :
    ∃ r i, findRed I = some (r, i) := by
  induction I with
  | nil => simp at h
  | cons a I ih =>
    simp only [findRed]
    split_ifs with h0 h1 h2
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
    · apply ih
      obtain ⟨r, hr, j, hj⟩ := h
      rcases List.mem_cons.mp hr with rfl | hr
      · exfalso
        fin_cases j
        · exact h0 hj
        · exact h1 hj
        · exact h2 hj
      · exact ⟨r, hr, j, hj⟩

theorem redOK_iff {I : Inst} (hF : FrameOK I) {r : VR} (hr : r ∈ I) (j : Fin 3) :
    redOK r j = true ↔ (frameI I).mkd (r.v, j) = false ∧
      (z (presI I) r.v = 0 ∨ ∃ i, (frameI I).mkd (r.v, i) = true) := by
  rw [frameI_mkd hF, z_presI hF hr]
  simp only [mkI_of_mem hF.nodup hr, redOK, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, beq_iff_eq, fin3_exists, VR.dr_zero, VR.dr_one, VR.dr_two]
  tauto

/-! ### Undoing the split -/

/-- The middle vertex of the first digon of the mark at dart `j` of `r` (`mOf`), from the
records. -/
def mOfR (I : Inst) (r : VR) (j : Fin 3) : ℕ :=
  if (r.dr j).kp = 0 then (r.dr j).mu else nuI I ((r.dr j).mv, (r.dr j).mi)

/-- **The undo of the split** on the returned cycles (`identAt` read off the records). -/
def undoR (I : Inst) (r : VR) (i : Fin 3) (o : Out) : Out :=
  if r.t0 + r.t1 + r.t2 = 0 then
    identOut (r.dr i).nu (nmI I) (r.dr (i + 1)).nu (r.dr (i + 2)).nu (r.tau (i + 2))
      (r.tau (i + 1)) (r.tau i) none o
  else if (r.dr (i + 1)).mark = true then
    identOut (r.dr i).nu (nmI I) (r.dr (i + 1)).nu (r.dr (i + 2)).nu (r.tau (i + 2))
      (r.tau (i + 1)) (r.tau i) (some (mOfR I r (i + 1))) o
  else
    identOut (r.dr i).nu (nmI I) (r.dr (i + 2)).nu (r.dr (i + 1)).nu (r.tau (i + 1))
      (r.tau (i + 2)) (r.tau i) (some (mOfR I r (i + 2))) o

/-- The bulk charge of the undo. -/
def undoCost (I : Inst) (o : Out) : ℕ :=
  100 * ((o.map List.length).sum + o.length + I.length + 1)

/-- **The step `red`** (Lemma 4.2, first part). -/
def redStep (rec : Inst → Timed Out) (I : Inst) : Timed Out :=
  charge (I.length + 1) (findRed I) >>= fun f =>
    match f with
    | none => pure []
    | some (r, i) =>
      charge (3 * (I.length + 1)) (subI I r i (nmI I)) >>= fun J =>
        rec J >>= fun o => charge (undoCost I o) (undoR I r i o)

theorem redStep_some (rec : Inst → Timed Out) {I : Inst} {r : VR} {i : Fin 3}
    (hf : findRed I = some (r, i)) :
    (redStep rec I).val = undoR I r i (rec (subI I r i (nmI I))).val ∧
      (redStep rec I).cost = I.length + 1 + (3 * (I.length + 1) +
        ((rec (subI I r i (nmI I))).cost + undoCost I (rec (subI I r i (nmI I))).val)) := by
  constructor <;> simp only [redStep, val_bind, cost_bind, val_charge, cost_charge, hf]

section Proof

variable {I : Inst} (hF : FrameOK I) {r₀ : VR} (hr₀ : r₀ ∈ I) {i : Fin 3}
  (hcub : (frameI I).Cubic) (hd : (frameI I).mkd (r₀.v, i) = false)
include hF hr₀

theorem fresh_nmI : ∀ x : Dart ℕ, x.1 ∈ (frameI I).vs →
    nmI I ≠ (presI I).ν x ∧ nmI I ≠ (presI I).μ x := by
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

include hcub hd in
/-- **`undoR` is `identAt`** at the darts `(u, i)` and `mate (u, i)` of `K - e`. -/
theorem undoR_eq (o : Out) :
    undoR I r₀ i o = identAt (frameI (subI I r₀ i (nmI I))) (presI (subI I r₀ i (nmI I)))
      r₀.v i ((frameI I).mate (r₀.v, i)) o := by
  have hu := mem_vs_r₀ hF hr₀
  have hne := mv_ne hF hr₀ hcub (i := i)
  have hmd := mate_d hF hr₀ (i := i)
  have hk := fin3_ne i
  rw [frameI_subI hF hr₀ hcub hd, presI_subI hF hr₀ hcub]
  -- the darts at `u` other than `mate d`
  have hoth : ∀ j : Fin 3, (r₀.v, j) ≠ (frameI I).mate (r₀.v, i) := by
    intro j h; rw [hmd] at h; exact hne (congrArg Prod.fst h).symm
  have hν : ∀ j : Fin 3, (splitPres (frameI I) (presI I) (r₀.v, i) (nmI I)).ν (r₀.v, j) =
      (r₀.dr j).nu := fun j => by
    rw [splitPres_ν_of_ne (hoth j)]; exact nuI_of_mem hF.nodup hr₀ j
  have hτ : ∀ j : Fin 3, (splitPres (frameI I) (presI I) (r₀.v, i) (nmI I)).τ r₀.v j =
      r₀.tau j := fun j => tauI_of_mem hF.nodup hr₀ j
  have hz : z (splitPres (frameI I) (presI I) (r₀.v, i) (nmI I)) r₀.v = r₀.t0 + r₀.t1 + r₀.t2 :=
    z_presI hF hr₀
  have hmk : ∀ j : Fin 3, ((frameI I).cutEdge (r₀.v, i) hcub hd).mkd (r₀.v, j) =
      (r₀.dr j).mark := fun j => by
    rw [cutEdge_mkd, frameI_mkd hF, mkI_of_mem hF.nodup hr₀]
  have hm : ∀ j : Fin 3, j ≠ i → mOf ((frameI I).cutEdge (r₀.v, i) hcub hd)
      (splitPres (frameI I) (presI I) (r₀.v, i) (nmI I)) (r₀.v, j) = mOfR I r₀ j := by
    intro j hj
    have hjd : (r₀.v, j) ≠ (r₀.v, i) := fun h => hj (congrArg Prod.snd h)
    have hmj : (frameI I).mate (r₀.v, j) = ((r₀.dr j).mv, (r₀.dr j).mi) := by
      rw [frameI_mate hF, mateI_of_mem hF.nodup hr₀]
    have hS : ((frameI I).cutEdge (r₀.v, i) hcub hd).mate (r₀.v, j) =
        ((r₀.dr j).mv, (r₀.dr j).mi) := by
      rw [cutEdge_mate_of_ne hcub hd hjd (hoth j), hmj]
    have hne' : ((r₀.dr j).mv, (r₀.dr j).mi) ≠ (frameI I).mate (r₀.v, i) := by
      rw [← hmj]; exact fun h => hjd ((frameI I).mate_injective h)
    have hkp : (splitPres (frameI I) (presI I) (r₀.v, i) (nmI I)).kp (r₀.v, j) = (r₀.dr j).kp := by
      show kpI I (r₀.v, j) = _
      simp [kpI, look_of_mem hF.nodup hr₀]
    have hmu : (splitPres (frameI I) (presI I) (r₀.v, i) (nmI I)).μ (r₀.v, j) = (r₀.dr j).mu := by
      show midI I (r₀.v, j) = _
      simp [midI, look_of_mem hF.nodup hr₀]
    unfold mOf mOfR
    rw [hkp, hmu, hS, splitPres_ν_of_ne hne']
    rfl
  unfold identAt undoR
  rw [hz, hν i, hν (i + 1), hν (i + 2), splitPres_ν_d', hτ i, hτ (i + 1), hτ (i + 2), hmk (i + 1),
    hm (i + 1) hk.1, hm (i + 2) hk.2.1]

include hcub hd in
/-- **Correctness of the undo**: from an even-cycle decomposition of `H_S`, one of `H`
(`Pres.reduce_unmarked`). -/
theorem good_undoR (hP : WF (frameI I) (presI I))
    (hz : z (presI I) r₀.v = 0 ∨ ∃ j, (frameI I).mkd (r₀.v, j) = true) {o : Out}
    (ho : GoodI (subI I r₀ i (nmI I)) o) : GoodI I (undoR I r₀ i o) := by
  obtain ⟨cs, hcs, hdec⟩ := ho
  set F := frameI I with hFdef
  set P := presI I with hPdef
  set d : Dart ℕ := (r₀.v, i) with hddef
  have hdv : d.1 ∈ F.vs := mem_vs_r₀ hF hr₀
  have hw := fresh_nmI hF hr₀
  have hmap := HH_splitPres_map hcub hd hP hdv hw
  have hnd : F.mate d ≠ d := hcub d hdv
  have hQ : WF (F.cutEdge d hcub hd) (splitPres F P d (nmI I)) := wf_splitPres hcub hd hP hdv hw
  unfold HHI at hdec
  rw [frameI_subI hF hr₀ hcub hd, presI_subI hF hr₀ hcub] at hdec
  have hz' : z (splitPres F P d (nmI I)) d.1 = 0 ∨ (F.cutEdge d hcub hd).mkd (d.1, d.2 + 1) = true ∨
      (F.cutEdge d hcub hd).mkd (d.1, d.2 + 2) = true := by
    rcases hz with hz | ⟨j, hj⟩
    · exact Or.inl hz
    · right
      have hjd : j ≠ d.2 := by
        rintro rfl; rw [show ((d.1, d.2) : Dart ℕ) = d from rfl, hd] at hj
        exact absurd hj (by decide)
      rcases fin3_cases d.2 j with h' | h' | h'
      · exact absurd h' hjd
      · left; rw [← h']; exact hj
      · right; rw [← h']; exact hj
  obtain ⟨cs', h1, h2⟩ := identAt_spec hQ (u := d.1) (k := d.2) hdv (cutEdge_mate_d hcub hd)
    (e := F.mate d) (F.mate_vs _ hdv) (cutEdge_mate_d' hcub hd) (F.loopless d hdv hnd) hz' hdec
  refine ⟨cs', ?_, ?_⟩
  · rw [h1, hcs, undoR_eq hF hr₀ hcub hd, frameI_subI hF hr₀ hcub hd, presI_subI hF hr₀ hcub]
  · rw [splitPres_ν_d', show ((d.1, d.2) : Dart ℕ) = d from rfl,
      splitPres_ν_of_ne (Ne.symm hnd), hmap] at h2
    exact h2

end Proof

theorem length_le_total {I : Inst} {o : Out} (h : GoodI I o) :
    o.length ≤ (o.map List.length).sum := by
  obtain ⟨cs, rfl, -⟩ := h
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons]
    have := c.two_le
    omega

/-- **The step `red` meets its specification** (Lemma 4.2, first part, as a program). -/
theorem redStep_ok : StepOK μI nmI ValidI GoodI CaseRed redStep 2000 1 := by
  intro I hI hcase
  obtain ⟨hcub, h3, hred⟩ := hcase
  have hF := hI.1
  obtain ⟨r, i, hf⟩ : ∃ r i, findRed I = some (r, i) := by
    apply findRed_exists
    obtain ⟨⟨v, j⟩, hv, hdm, hz⟩ := hred
    rw [frameI_vs hF] at hv
    obtain ⟨r, hr, hrv⟩ := mem_vsI.mp hv
    simp only at hrv
    subst hrv
    exact ⟨r, hr, j, (redOK_iff hF hr j).mpr ⟨hdm, hz⟩⟩
  obtain ⟨hr, hok⟩ := findRed_some hf
  obtain ⟨hd, hz⟩ := (redOK_iff hF hr i).mp hok
  have hlen := length_le_μI hF
  have hμ := μI_subI_lt hF hr hcub hd (nmI I)
  refine ⟨[subI I r i (nmI I)], ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact ⟨validI_subI hI hr hcub h3 hd, hμ, by have := nmI_subI_le hF hr (i := i); omega⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  · simp only [List.length_cons, List.length_nil]
    omega
  · intro rec hrec
    have hgood := hrec _ (List.mem_singleton_self _)
    obtain ⟨hval, hcost⟩ := redStep_some rec hf
    refine ⟨by rw [hval]; exact good_undoR hF hr hcub hd hI.2.2.2.1 hz hgood, ?_⟩
    rw [hcost]
    have ht := hgood.total_le
    have hl := length_le_total hgood
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_one]
    unfold undoCost
    nlinarith

end GraphPuzzles.EvenCycles.Algo.StepRed
