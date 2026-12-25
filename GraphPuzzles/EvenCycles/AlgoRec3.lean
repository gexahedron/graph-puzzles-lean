module

public import GraphPuzzles.EvenCycles.AlgoRec2

@[expose] public section

/-!
# Theorem 1.3: the case distinction of a call, and the theorem from the case specifications

A call of the algorithm on an instance follows the proof of Theorem 2.2 (`Pres.thm22_step`)
and of Lemma 2.4 (`Pres.lemma_2_4`):

1. a vertex of degree `2`: one suppression step of Lemma 2.4 (`SubStep`, `SubCaseA/B`), or the
   base case of the cycle of length two (`base_cycle`, Lemma 2.3) — step `supp`;
2. cubic, not `3`-edge-connected: Lemma 3.1 — step `cut` (with the test `not3EC`);
3. `3`-edge-connected, every edge marked: Lemma 4.1 with Lemma 7.2 — step `allMk`;
4. `3`-edge-connected, an unmarked edge with an end `u` with `z_u = 0` or incident with a mark:
   the first part of Lemma 4.2 — step `red`;
5. no marks, two vertices: the theta graph, Lemma 2.3 (`theta_hasECD`) — step `theta`;
6. otherwise (simple, `3`-edge-connected, `M = ∅`, `z ≡ 1`): §6 with Lemma 7.1 — step `cap`.

`Steps` bundles the six step programs and the test `not3EC`; `StepsOK S C k` bundles their
specifications (`StepOK` of `AlgoRec1` under the case predicates `CaseSupp`, …, `CaseCap`,
which already contain the consequences of the earlier tests that the existential proof
derives: `M = ∅`, `z ≡ 1` and simplicity in the last case). The other tests (`cubicT`,
`allMkT`, `redT`, `card2T`) are implemented and proved here. `solveI_spec`: from `StepsOK`, the
solver `solveI S` computes an even-cycle decomposition of every valid instance, in at most
`((2C + 4) (nm + 5μ + 1)^(k+1) + 1) (μ + 1)²` steps.

`CycleSpec` is the specification of Lemma 7.1 in the predicate of Lemma 5.1 used by §6
(`Frame.lemma_5_1`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles Pres Timed

open scoped BigOperators

/-! ### Decoding at a record -/

section Decode

variable {I : Inst} {r : VR}

theorem look_of_mem (hnd : (I.map VR.v).Nodup) (hr : r ∈ I) : look I r.v = some r :=
  (look_eq_some hnd).mpr ⟨hr, rfl⟩

theorem mateI_of_mem (hnd : (I.map VR.v).Nodup) (hr : r ∈ I) (i : Fin 3) :
    mateI I (r.v, i) = ((r.dr i).mv, (r.dr i).mi) := by
  simp [mateI, look_of_mem hnd hr]

theorem mkI_of_mem (hnd : (I.map VR.v).Nodup) (hr : r ∈ I) (i : Fin 3) :
    mkI I (r.v, i) = (r.dr i).mark := by
  simp [mkI, look_of_mem hnd hr]

theorem tauI_of_mem (hnd : (I.map VR.v).Nodup) (hr : r ∈ I) (i : Fin 3) :
    tauI I r.v i = r.tau i := by
  simp [tauI, look_of_mem hnd hr]

theorem nuI_of_mem (hnd : (I.map VR.v).Nodup) (hr : r ∈ I) (i : Fin 3) :
    nuI I (r.v, i) = (r.dr i).nu := by
  simp [nuI, look_of_mem hnd hr]

theorem forall_active (p : Dart ℕ → Prop) :
    (∀ d : Dart ℕ, d.1 ∈ vsI I → p d) ↔ ∀ r ∈ I, ∀ i : Fin 3, p (r.v, i) := by
  constructor
  · intro h r hr i; exact h (r.v, i) (mem_vsI.mpr ⟨r, hr, rfl⟩)
  · rintro h ⟨v, i⟩ hv
    obtain ⟨r, hr, rfl⟩ := mem_vsI.mp hv
    exact h r hr i

theorem exists_active (p : Dart ℕ → Prop) :
    (∃ d : Dart ℕ, d.1 ∈ vsI I ∧ p d) ↔ ∃ r ∈ I, ∃ i : Fin 3, p (r.v, i) := by
  constructor
  · rintro ⟨⟨v, i⟩, hv, hp⟩
    obtain ⟨r, hr, rfl⟩ := mem_vsI.mp hv
    exact ⟨r, hr, i, hp⟩
  · rintro ⟨r, hr, i, hp⟩
    exact ⟨(r.v, i), mem_vsI.mpr ⟨r, hr, rfl⟩, hp⟩

theorem fin3_forall {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

theorem fin3_exists {p : Fin 3 → Prop} : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 :=
  ⟨fun ⟨i, h⟩ => by fin_cases i <;> simp_all, fun h => by
    rcases h with h | h | h <;> exact ⟨_, h⟩⟩

end Decode

/-! ### The implemented tests -/

/-- Dart `i` of the record `r` is dangling. -/
def VR.dang (r : VR) (i : Fin 3) : Bool := (r.dr i).mv == r.v && (r.dr i).mi == i

theorem VR.dang_iff (r : VR) (i : Fin 3) :
    r.dang i = true ↔ ((r.dr i).mv, (r.dr i).mi) = (r.v, i) := by
  simp [VR.dang, Prod.ext_iff]

/-- **Test: is the frame cubic** (no dangling dart). -/
def cubicT (I : Inst) : Timed Bool :=
  charge (I.length + 1) (I.all fun r => !r.dang 0 && !r.dang 1 && !r.dang 2)

/-- **Test: is every edge marked.** -/
def allMkT (I : Inst) : Timed Bool :=
  charge (I.length + 1) (I.all fun r => r.d0.mark && r.d1.mark && r.d2.mark)

/-- **Test: is there a reducible unmarked edge** (Lemma 4.2, first part): an unmarked dart at a
vertex `u` with `z_u = 0` or with a marked dart. -/
def redT (I : Inst) : Timed Bool :=
  charge (I.length + 1) (I.any fun r => (!r.d0.mark || !r.d1.mark || !r.d2.mark) &&
    (r.t0 + r.t1 + r.t2 == 0 || r.d0.mark || r.d1.mark || r.d2.mark))

/-- **Test: does the frame have two vertices.** -/
def card2T (I : Inst) : Timed Bool := charge (I.length + 1) (I.length == 2)

section Tests

variable {I : Inst} (h : FrameOK I)
include h

theorem cubicT_spec : (cubicT I).val = true ↔ (frameI I).Cubic := by
  unfold Frame.Cubic
  rw [frameI_vs h, frameI_mate h, forall_active]
  simp only [cubicT, val_charge, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  refine forall₂_congr fun r hr => ?_
  rw [fin3_forall]
  simp only [mateI_of_mem h.nodup hr, ne_eq, ← VR.dang_iff, Bool.not_eq_true, and_assoc]

theorem allMkT_spec : (allMkT I).val = true ↔ ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs →
    (frameI I).mkd d = true := by
  rw [frameI_vs h, frameI_mkd h, forall_active]
  simp only [allMkT, val_charge, List.all_eq_true, Bool.and_eq_true]
  refine forall₂_congr fun r hr => ?_
  rw [fin3_forall]
  simp only [mkI_of_mem h.nodup hr, VR.dr_zero, VR.dr_one, VR.dr_two, and_assoc]

theorem z_presI {r : VR} (hr : r ∈ I) : z (presI I) r.v = r.t0 + r.t1 + r.t2 := by
  simp only [z, presI, tauI_of_mem h.nodup hr, VR.tau_zero, VR.tau_one, VR.tau_two]

theorem redT_spec : (redT I).val = true ↔ ∃ d : Dart ℕ, d.1 ∈ (frameI I).vs ∧
    (frameI I).mkd d = false ∧ (z (presI I) d.1 = 0 ∨ ∃ i, (frameI I).mkd (d.1, i) = true) := by
  rw [frameI_vs h, frameI_mkd h, exists_active]
  simp only [redT, val_charge, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [fin3_exists, z_presI h hr]
  simp only [mkI_of_mem h.nodup hr, VR.dr_zero, VR.dr_one, VR.dr_two, fin3_exists]
  tauto

theorem card2T_spec : (card2T I).val = true ↔ (frameI I).vs.card = 2 := by
  rw [frameI_vs h, card_vsI h.nodup]
  simp [card2T]

end Tests

theorem length_le_μI {I : Inst} (h : FrameOK I) : I.length ≤ μI I := by
  have := vs_card_le_μI I
  rwa [frameI_vs h, card_vsI h.nodup] at this

/-! ### The cases -/

section Cases

variable (I : Inst)

/-- Case 1: a vertex of degree `2`. -/
def CaseSupp : Prop := ¬ (frameI I).Cubic

/-- Case 2: cubic with a `2`-edge cut. -/
def CaseCut : Prop := (frameI I).Cubic ∧ ¬ (frameI I).ThreeEC

/-- Case 3: `3`-edge-connected, every edge marked. -/
def CaseAll : Prop := (frameI I).Cubic ∧ (frameI I).ThreeEC ∧
  ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = true

/-- Case 4: `3`-edge-connected with a reducible unmarked edge. -/
def CaseRed : Prop := (frameI I).Cubic ∧ (frameI I).ThreeEC ∧
  ∃ d : Dart ℕ, d.1 ∈ (frameI I).vs ∧ (frameI I).mkd d = false ∧
    (z (presI I) d.1 = 0 ∨ ∃ i, (frameI I).mkd (d.1, i) = true)

/-- Case 5: the theta graph (two vertices, no marks). -/
def CaseTheta : Prop := (frameI I).Cubic ∧ (frameI I).ThreeEC ∧
  (∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = false) ∧ (frameI I).vs.card = 2

/-- Case 6: the hypotheses of §6. -/
def CaseCap : Prop := (frameI I).Cubic ∧ (frameI I).ThreeEC ∧ (frameI I).Simple ∧
  2 < (frameI I).vs.card ∧ (∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = false) ∧
  ∀ v ∈ (frameI I).vs, z (presI I) v = 1

end Cases

/-! ### The steps and their specifications -/

/-- **The programs of the six cases** and the `3`-edge-connectivity test. -/
structure Steps where
  supp : (Inst → Timed Out) → Inst → Timed Out
  cut : (Inst → Timed Out) → Inst → Timed Out
  allMk : (Inst → Timed Out) → Inst → Timed Out
  red : (Inst → Timed Out) → Inst → Timed Out
  theta : (Inst → Timed Out) → Inst → Timed Out
  cap : (Inst → Timed Out) → Inst → Timed Out
  not3EC : Inst → Timed Bool

/-- **The specifications of the six cases** and of the test, with a common bound
`C (μ + nm + 1)ᵏ` for the local costs. -/
structure StepsOK (S : Steps) (C k : ℕ) : Prop where
  supp : StepOK μI nmI ValidI GoodI CaseSupp S.supp C k
  cut : StepOK μI nmI ValidI GoodI CaseCut S.cut C k
  allMk : StepOK μI nmI ValidI GoodI CaseAll S.allMk C k
  red : StepOK μI nmI ValidI GoodI CaseRed S.red C k
  theta : StepOK μI nmI ValidI GoodI CaseTheta S.theta C k
  cap : StepOK μI nmI ValidI GoodI CaseCap S.cap C k
  not3EC : ∀ I, ValidI I → (frameI I).Cubic →
    ((S.not3EC I).val = true ↔ ¬ (frameI I).ThreeEC) ∧
      (S.not3EC I).cost ≤ C * (μI I + nmI I + 1) ^ k

/-- **One call**: the case distinction of `Pres.thm22_step` and `Pres.lemma_2_4`. -/
def dispatch (S : Steps) (rec : Inst → Timed Out) (I : Inst) : Timed Out := do
  let c ← cubicT I
  if c then
    let b ← S.not3EC I
    if b then S.cut rec I else
      let a ← allMkT I
      if a then S.allMk rec I else
        let r ← redT I
        if r then S.red rec I else
          let t ← card2T I
          if t then S.theta rec I else S.cap rec I
  else S.supp rec I

/-- **The algorithm** on an instance: fuel `2 |I| + 1 > μ`. -/
def solveI (S : Steps) (I : Inst) : Timed Out := do
  let n ← tlength I
  solveG (dispatch S) [] (2 * n + 1) I

theorem two_le_card_frameI {I : Inst} (hI : ValidI I) (hc : (frameI I).Cubic) :
    2 ≤ (frameI I).vs.card :=
  two_le_card_of_cubic hc hI.2.1

/-- The local bound of `dispatch`. -/
theorem dispatch_bound (C k X len : ℕ) (hX : len + 1 ≤ X) (e : ℕ) (he : e ≤ 4 * (len + 1) + C * X ^ k) :
    e + C * X ^ k ≤ (2 * C + 4) * X ^ (k + 1) := by
  have h1 : 1 ≤ X := by omega
  have h2 : X ^ k ≤ X ^ (k + 1) := Nat.pow_le_pow_right h1 (by omega)
  have h3 : X ≤ X ^ (k + 1) := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ (k + 1) := Nat.pow_le_pow_right h1 (by omega)
  nlinarith

/-- **The case distinction meets the specification**, given the specifications of the cases. -/
theorem dispatch_ok {S : Steps} {C k : ℕ} (hS : StepsOK S C k) :
    StepOK μI nmI ValidI GoodI (fun _ => True) (dispatch S) (2 * C + 4) (k + 1) := by
  intro I hI _
  have hF := hI.1
  have hlen : I.length + 1 ≤ μI I + nmI I + 1 := by have := length_le_μI hF; omega
  have hc0 : (cubicT I).cost = I.length + 1 := rfl
  have ha0 : (allMkT I).cost = I.length + 1 := rfl
  have hr0 : (redT I).cost = I.length + 1 := rfl
  have ht0 : (card2T I).cost = I.length + 1 := rfl
  by_cases hcub : (frameI I).Cubic
  · have hcv : (cubicT I).val = true := (cubicT_spec hF).mpr hcub
    obtain ⟨h3iff, h3cost⟩ := hS.not3EC I hI hcub
    by_cases h3 : (frameI I).ThreeEC
    · have h3v : (S.not3EC I).val = false := by
        cases hb : (S.not3EC I).val
        · rfl
        · exact absurd h3 (h3iff.mp hb)
      by_cases hall : ∀ d : Dart ℕ, d.1 ∈ (frameI I).vs → (frameI I).mkd d = true
      · have hav : (allMkT I).val = true := (allMkT_spec hF).mpr hall
        refine (hS.allMk I hI ⟨hcub, h3, hall⟩).transfer
          ((cubicT I).cost + (S.not3EC I).cost + (allMkT I).cost) ?_ ?_ ?_
        · intro rec; simp [dispatch, hcv, h3v, hav]
        · intro rec; simp [dispatch, hcv, h3v, hav]; omega
        · exact dispatch_bound C k _ I.length hlen _ (by omega)
      · have hav : (allMkT I).val = false := by
          cases hb : (allMkT I).val
          · rfl
          · exact absurd ((allMkT_spec hF).mp hb) hall
        by_cases hred : ∃ d : Dart ℕ, d.1 ∈ (frameI I).vs ∧ (frameI I).mkd d = false ∧
            (z (presI I) d.1 = 0 ∨ ∃ i, (frameI I).mkd (d.1, i) = true)
        · have hrv : (redT I).val = true := (redT_spec hF).mpr hred
          refine (hS.red I hI ⟨hcub, h3, hred⟩).transfer
            ((cubicT I).cost + (S.not3EC I).cost + (allMkT I).cost + (redT I).cost) ?_ ?_ ?_
          · intro rec; simp [dispatch, hcv, h3v, hav, hrv]
          · intro rec; simp [dispatch, hcv, h3v, hav, hrv]; omega
          · exact dispatch_bound C k _ I.length hlen _ (by omega)
        · have hrv : (redT I).val = false := by
            cases hb : (redT I).val
            · rfl
            · exact absurd ((redT_spec hF).mp hb) hred
          -- the consequences derived in `thm22_step`
          push Not at hall
          obtain ⟨d₀, hd₀, hd₀m⟩ := hall
          replace hd₀m : (frameI I).mkd d₀ = false := by simpa using hd₀m
          obtain ⟨hM0, hz1⟩ := no_marks (frameI I) (presI I) hI.2.1 (fun d hdv hd => by
            push Not at hred
            obtain ⟨h1, h2⟩ := hred d hdv hd
            exact ⟨h1, fun i => by simpa using h2 i⟩) hd₀ hd₀m
          have h2 := two_le_card_frameI hI hcub
          by_cases hv2 : (frameI I).vs.card = 2
          · have htv : (card2T I).val = true := (card2T_spec hF).mpr hv2
            refine (hS.theta I hI ⟨hcub, h3, hM0, hv2⟩).transfer
              ((cubicT I).cost + (S.not3EC I).cost + (allMkT I).cost + (redT I).cost +
                (card2T I).cost) ?_ ?_ ?_
            · intro rec; simp [dispatch, hcv, h3v, hav, hrv, htv]
            · intro rec; simp [dispatch, hcv, h3v, hav, hrv, htv]; omega
            · exact dispatch_bound C k _ I.length hlen _ (by omega)
          · have htv : (card2T I).val = false := by
              cases hb : (card2T I).val
              · rfl
              · exact absurd ((card2T_spec hF).mp hb) hv2
            have hs' : (frameI I).Simple := fun v hv i j hij =>
              no_parallel (frameI I) hcub h3 (by omega) hv hij
            refine (hS.cap I hI ⟨hcub, h3, hs', by omega, hM0, hz1⟩).transfer
              ((cubicT I).cost + (S.not3EC I).cost + (allMkT I).cost + (redT I).cost +
                (card2T I).cost) ?_ ?_ ?_
            · intro rec; simp [dispatch, hcv, h3v, hav, hrv, htv]
            · intro rec; simp [dispatch, hcv, h3v, hav, hrv, htv]; omega
            · exact dispatch_bound C k _ I.length hlen _ (by omega)
    · have h3v : (S.not3EC I).val = true := h3iff.mpr h3
      refine (hS.cut I hI ⟨hcub, h3⟩).transfer ((cubicT I).cost + (S.not3EC I).cost) ?_ ?_ ?_
      · intro rec; simp [dispatch, hcv, h3v]
      · intro rec; simp [dispatch, hcv, h3v]; omega
      · exact dispatch_bound C k _ I.length hlen _ (by omega)
  · have hcv : (cubicT I).val = false := by
      cases hb : (cubicT I).val
      · rfl
      · exact absurd ((cubicT_spec hF).mp hb) hcub
    refine (hS.supp I hI hcub).transfer (cubicT I).cost ?_ ?_ ?_
    · intro rec; simp [dispatch, hcv]
    · intro rec; simp [dispatch, hcv]
    · exact dispatch_bound C k _ I.length hlen _ (by omega)

/-- **Theorem 1.3 for instances, from the specifications of the cases.** For every valid
instance `I` (a signed marked line graph of parity `0` over a connected bridgeless frame with
vertices of degree `2` and `3`, marks of one or two digons), `solveI S I` is an even-cycle
decomposition of `HHI I`, computed in at most
`((2C + 4) (nm + 5μ + 1)^(k+1) + 1) (μ + 1)² + |I| + 1` steps. -/
theorem solveI_spec {S : Steps} {C k : ℕ} (hS : StepsOK S C k) (I : Inst) (hI : ValidI I) :
    GoodI I (solveI S I).val ∧
      (solveI S I).cost ≤
        ((2 * C + 4) * (nmI I + 5 * μI I + 1) ^ (k + 1) + 1) * (μI I + 1) ^ 2 + I.length + 1 := by
  have hlen := length_le_μI hI.1
  have hμ : μI I ≤ 2 * I.length := by
    have := μI_le (I := I); rwa [frameI_vs hI.1, card_vsI hI.1.nodup] at this
  obtain ⟨h1, h2⟩ := solveG_spec μI nmI ValidI GoodI (dispatch_ok hS) [] (2 * I.length + 1) I hI
    (by omega) _ le_rfl
  refine ⟨h1, ?_⟩
  simp only [solveI, cost_bind, val_tlength, cost_tlength]
  omega

/-! ### The specification of Lemma 7.1 -/

/-- **Specification of Lemma 7.1** (`lem:algo-cycle`): for a simple `3`-edge-connected cubic
frame, the program returns the vertex list of an induced cycle `C` with nonempty connected
complement `O` whose bridge-block tree is a path (no three pairwise disjoint sides of bridges
of `O`), the conclusion of Lemma 5.1 in the form `Frame.lemma_5_1`, at a polynomial cost. -/
def CycleSpec (cyc : Inst → Timed (List ℕ)) (C k : ℕ) : Prop :=
  ∀ I, FrameOK I → (frameI I).Cubic → (frameI I).ThreeEC → (frameI I).Simple →
    2 ≤ (frameI I).vs.card →
    ((cyc I).val.toFinset ⊆ (frameI I).vs ∧ (frameI I).ICyc (cyc I).val.toFinset ∧
      ((frameI I).vs \ (cyc I).val.toFinset).Nonempty ∧
      (frameI I).RConn ((frameI I).vs \ (cyc I).val.toFinset) ∧
      ∀ X₁ X₂ X₃, (frameI I).IsSide ((frameI I).vs \ (cyc I).val.toFinset) X₁ →
        (frameI I).IsSide ((frameI I).vs \ (cyc I).val.toFinset) X₂ →
        (frameI I).IsSide ((frameI I).vs \ (cyc I).val.toFinset) X₃ →
        Disjoint X₁ X₂ → Disjoint X₁ X₃ → Disjoint X₂ X₃ → False) ∧
    (cyc I).cost ≤ C * (μI I + nmI I + 1) ^ k

end GraphPuzzles.EvenCycles.Algo
