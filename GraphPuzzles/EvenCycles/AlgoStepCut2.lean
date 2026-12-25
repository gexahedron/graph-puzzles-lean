module

public import GraphPuzzles.EvenCycles.AlgoStepCut1

@[expose] public section

/-!
# Lemma 3.1 step, part 2: the `3`-edge-connectivity test

For a pair of darts `d, d'` of the instance, `cutY I d d'` is the set of vertices reachable
from the first vertex `v0 I` when the edges of `d` and `d'` are deleted (`nmI I` passes of
`closureV`, all names are `< nmI I`); `cutTest` says that it misses a vertex. The test
`not3ECT` tries all pairs of darts (`findCutT`, the paper's `O(n²)` connectivity tests).

* `cutTest_spec`: if the test of `(d, d')` succeeds, the reached set `X = cutX I d d'` is a
  proper nonempty set of vertices whose cut consists of the darts `cutA I d`, `cutA I d'`
  (the dart of the edge of `d`, resp. `d'`, at its end in `X`);
* `exists_cutTest`: a set with at most two edges leaving it makes the test of some pair
  succeed;
* `not3ECT_spec`: the test is correct for every valid instance, at cost
  `≤ 400 (nmI I + 1)⁵`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Pres Timed

open scoped BigOperators

/-- Keep the darts outside the edges of `d` and `d'` (`e` is a dart, `me` its mate). -/
def keep2 (d d' : Dart ℕ) (e me : Dart ℕ) : Bool :=
  !(decide (e = d) || decide (me = d) || decide (e = d') || decide (me = d'))

theorem keep2_iff {d d' e me : Dart ℕ} :
    keep2 d d' e me = true ↔ e ≠ d ∧ me ≠ d ∧ e ≠ d' ∧ me ≠ d' := by
  simp [keep2, and_assoc]

/-- The first vertex. -/
def v0 (I : Inst) : ℕ :=
  match I with
  | [] => 0
  | r :: _ => r.v

theorem v0_mem {I : Inst} (hne : I ≠ []) : v0 I ∈ vsI I := by
  cases I with
  | nil => exact absurd rfl hne
  | cons r I => exact mem_vsI.mpr ⟨r, List.mem_cons_self, rfl⟩

/-- The vertices reached from `v0 I` without the edges of `d` and `d'`. -/
def cutY (I : Inst) (d d' : Dart ℕ) : ℕ := cloV (epairs I (keep2 d d')) (nmI I) (v0 I)

/-- The test of the pair `d, d'`: a vertex is not reached. -/
def cutTest (I : Inst) (d d' : Dart ℕ) : Bool := !(I.all fun r => (cutY I d d').testBit r.v)

/-- The reached set. -/
def cutX (I : Inst) (d d' : Dart ℕ) : Finset ℕ := (vsI I).filter fun v => (cutY I d d').testBit v

/-- The dart of the edge of `d` at its end in the reached set. -/
def cutA (I : Inst) (Y : ℕ) (d : Dart ℕ) : Dart ℕ := if Y.testBit d.1 then d else mateI I d

/-- All ordered pairs of active darts. -/
def pairsI (I : Inst) : List (Dart ℕ × Dart ℕ) :=
  (dartsI I).flatMap fun d => (dartsI I).map fun d' => (d, d')

theorem mem_pairsI {I : Inst} {d d' : Dart ℕ} :
    (d, d') ∈ pairsI I ↔ d.1 ∈ vsI I ∧ d'.1 ∈ vsI I := by
  simp only [pairsI, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_dartsI.symm]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨d, ha, d', hb, rfl, rfl⟩

theorem length_pairsI (I : Inst) : (pairsI I).length = 9 * I.length ^ 2 := by
  unfold pairsI
  rw [List.length_flatMap]
  simp only [List.length_map, length_dartsI, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

section Spec

variable {I : Inst} (h : FrameOK I)
include h

/-- The reached set is closed under the remaining edges. -/
theorem cutY_closed {d d' e : Dart ℕ} (he : e.1 ∈ (frameI I).vs)
    (hk : keep2 d d' e ((frameI I).mate e) = true) (hnd : (frameI I).mate e ≠ e)
    (hx : (cutY I d d').testBit e.1 = true) : (cutY I d d').testBit ((frameI I).mate e).1 = true := by
  have hv0 : v0 I < nmI I := by
    rcases I with _ | ⟨r, I⟩
    · simp [frameI_vs h, vsI] at he
    · exact v_lt_nmI List.mem_cons_self
  exact cloV_closed (epairs_lt I _) hv0
    (Or.inl ((mem_epairs_iff h).mpr ⟨e, he, hk, hnd, rfl, rfl⟩)) hx

/-- The reached set lies in every set through `v0 I` closed under the remaining edges. -/
theorem cutY_sub {d d' : Dart ℕ} {S : Finset ℕ} (hS : v0 I ∈ S)
    (hcl : ∀ e : Dart ℕ, e.1 ∈ (frameI I).vs → keep2 d d' e ((frameI I).mate e) = true →
      (frameI I).mate e ≠ e → (e.1 ∈ S ↔ ((frameI I).mate e).1 ∈ S)) :
    ∀ x, (cutY I d d').testBit x = true → x ∈ S := by
  apply cloV_sub (fun x => x ∈ S) hS
  rintro x y (hxy | hxy)
  · obtain ⟨e, he, hk, hnd, rfl, rfl⟩ := (mem_epairs_iff h).mp hxy
    exact (hcl e he hk hnd).mp
  · obtain ⟨e, he, hk, hnd, rfl, rfl⟩ := (mem_epairs_iff h).mp hxy
    exact (hcl e he hk hnd).mpr

omit h in
theorem mem_cutX {d d' : Dart ℕ} {v : ℕ} :
    v ∈ cutX I d d' ↔ v ∈ vsI I ∧ (cutY I d d').testBit v = true := by
  simp [cutX]

omit h in
theorem cutTest_iff {d d' : Dart ℕ} :
    cutTest I d d' = true ↔ ∃ v ∈ vsI I, (cutY I d d').testBit v = false := by
  simp only [cutTest, Bool.not_eq_true', List.all_eq_false, mem_vsI]
  constructor
  · rintro ⟨r, hr, hb⟩; exact ⟨r.v, ⟨r, hr, rfl⟩, by simpa using hb⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, hb⟩; exact ⟨r, hr, by simp [hb]⟩

/-- **A successful test gives a cut of at most two edges.** -/
theorem cutTest_spec {d d' : Dart ℕ} (hd : d.1 ∈ (frameI I).vs) (hd' : d'.1 ∈ (frameI I).vs)
    (ht : cutTest I d d' = true) :
    cutX I d d' ⊆ (frameI I).vs ∧ v0 I ∈ cutX I d d' ∧ cutX I d d' ≠ (frameI I).vs ∧
      (frameI I).cut (cutX I d d') ⊆ {cutA I (cutY I d d') d, cutA I (cutY I d d') d'} := by
  set F := frameI I
  set Y := cutY I d d'
  have hvs : F.vs = vsI I := frameI_vs h
  have hne : I ≠ [] := by rintro rfl; simp [F, hvs, vsI] at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv; rw [hvs]; exact (mem_cutX.mp hv).1
  · exact mem_cutX.mpr ⟨v0_mem hne, cloV_self⟩
  · intro he
    obtain ⟨v, hv, hb⟩ := cutTest_iff.mp ht
    have : v ∈ cutX I d d' := by rw [he, hvs]; exact hv
    rw [(mem_cutX.mp this).2] at hb
    exact Bool.noConfusion hb
  · intro e he
    obtain ⟨heX, hnd, hout⟩ := (Frame.mem_cut F).mp he
    have hev : e.1 ∈ F.vs := by rw [hvs]; exact (mem_cutX.mp heX).1
    have hmv : (F.mate e).1 ∈ F.vs := F.mate_vs e hev
    have hmate : F.mate = mateI I := frameI_mate h
    -- the edge of `e` was deleted
    have hk : keep2 d d' e (F.mate e) = false := by
      by_contra hk
      have := cutY_closed h hev (by simpa using hk) hnd (mem_cutX.mp heX).2
      exact hout (mem_cutX.mpr ⟨by rw [← hvs]; exact hmv, this⟩)
    have key : ∀ g : Dart ℕ, g.1 ∈ F.vs → (e = g ∨ F.mate e = g) → e = cutA I Y g := by
      intro g hg hor
      unfold cutA
      rcases hor with rfl | hmg
      · rw [ite_eq_left (mem_cutX.mp heX).2]
      · have he' : e = F.mate g := by rw [← hmg, F.mate_mate]
        have hgY : Y.testBit g.1 = false := by
          cases hb : Y.testBit g.1
          · rfl
          · exact absurd (mem_cutX.mpr ⟨by rw [← hvs]; exact hg, hb⟩) (by rw [← hmg]; exact hout)
        rw [ite_eq_right (by simp [hgY]), ← hmate, he']
    simp only [keep2, Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hk with ((h1 | h1) | h1) | h1
    · exact Or.inl (key d hd (Or.inl h1))
    · exact Or.inl (key d hd (Or.inr h1))
    · exact Or.inr (key d' hd' (Or.inl h1))
    · exact Or.inr (key d' hd' (Or.inr h1))

omit h in
theorem card_pair_le {α : Type*} [DecidableEq α] (a b : α) : ({a, b} : Finset α).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

/-- **A set left by at most two edges makes some test succeed.** -/
theorem exists_cutTest {X : Finset ℕ} (hX : X ⊆ (frameI I).vs) (hne : X.Nonempty)
    (hXv : X ≠ (frameI I).vs) (hlt : ((frameI I).cut X).card < 3) :
    ∃ d d' : Dart ℕ, (d, d') ∈ pairsI I ∧ cutTest I d d' = true := by
  set F := frameI I
  have hvs : F.vs = vsI I := frameI_vs h
  have hI : I ≠ [] := by
    rintro rfl
    obtain ⟨x, hx⟩ := hne
    have := hX hx
    simp [F, hvs, vsI] at this
  have hv0 : v0 I ∈ F.vs := by rw [hvs]; exact v0_mem hI
  -- two darts covering the cut
  obtain ⟨d, d', hd, hd', hcov⟩ : ∃ d d' : Dart ℕ, d.1 ∈ F.vs ∧ d'.1 ∈ F.vs ∧
      F.cut X ⊆ {d, d'} := by
    have hsub : ∀ e ∈ F.cut X, e.1 ∈ F.vs := fun e he => hX ((Frame.mem_cut F).mp he).1
    rcases Nat.lt_or_ge (F.cut X).card 1 with h0 | h1
    · refine ⟨(v0 I, 0), (v0 I, 0), hv0, hv0, ?_⟩
      rw [Finset.card_eq_zero.mp (show (F.cut X).card = 0 by omega)]; exact Finset.empty_subset _
    rcases Nat.lt_or_ge (F.cut X).card 2 with h1' | h2
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (show (F.cut X).card = 1 by omega)
      refine ⟨e, e, hsub e (by rw [he]; simp), hsub e (by rw [he]; simp), ?_⟩
      rw [he]; intro x hx; simp at hx; simp [hx]
    · obtain ⟨e, e', -, he⟩ := Finset.card_eq_two.mp (show (F.cut X).card = 2 by omega)
      refine ⟨e, e', hsub e (by rw [he]; simp), hsub e' (by rw [he]; simp), he.le⟩
  refine ⟨d, d', mem_pairsI.mpr ⟨by rw [← hvs]; exact hd, by rw [← hvs]; exact hd'⟩, ?_⟩
  -- the kept edges do not cross `X`
  have hcross : ∀ e : Dart ℕ, e.1 ∈ F.vs → keep2 d d' e (F.mate e) = true → F.mate e ≠ e →
      (e.1 ∈ X ↔ (F.mate e).1 ∈ X) := by
    intro e he hk hnd
    obtain ⟨h1, h2, h3, h4⟩ := keep2_iff.mp hk
    constructor
    · intro hx
      by_contra hc
      have := hcov ((Frame.mem_cut F).mpr ⟨hx, hnd, hc⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    · intro hx
      by_contra hc
      have := hcov ((Frame.mem_cut F).mpr ⟨hx, F.mate_ne_self_of_mate hnd, by rw [F.mate_mate]; exact hc⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
  -- the reached set lies in the side of `v0 I`
  set S := if v0 I ∈ X then X else F.vs \ X with hS
  have hSv : S ≠ F.vs := by
    by_cases h0 : v0 I ∈ X
    · simp only [hS, h0, ite_true]; exact hXv
    · simp only [hS, h0, ite_false]
      intro he
      obtain ⟨x, hx⟩ := hne
      have : x ∈ F.vs \ X := by rw [he]; exact hX hx
      exact (Finset.mem_sdiff.mp this).2 hx
  have hSsub : S ⊆ F.vs := by
    by_cases h0 : v0 I ∈ X
    · simp only [hS, h0, ite_true]; exact hX
    · simp only [hS, h0, ite_false]; exact Finset.sdiff_subset
  have hY := cutY_sub h (d := d) (d' := d') (S := S)
    (by by_cases h0 : v0 I ∈ X
        · simp [hS, h0]
        · simp only [hS, h0, ite_false]; exact Finset.mem_sdiff.mpr ⟨hv0, h0⟩)
    (by
      intro e he hk hnd
      have hmv := F.mate_vs e he
      have := hcross e he hk hnd
      by_cases h0 : v0 I ∈ X
      · simp only [hS, h0, ite_true]; exact this
      · simp only [hS, h0, ite_false]
        rw [Finset.mem_sdiff, Finset.mem_sdiff]
        exact ⟨fun h' => ⟨hmv, fun h3 => h'.2 (this.mpr h3)⟩,
          fun h' => ⟨he, fun h3 => h'.2 (this.mp h3)⟩⟩)
  obtain ⟨v, hv, hvS⟩ : ∃ v ∈ F.vs, v ∉ S := by
    by_contra hc
    push Not at hc
    exact hSv (Finset.Subset.antisymm hSsub hc)
  refine cutTest_iff.mpr ⟨v, by rw [← hvs]; exact hv, ?_⟩
  cases hb : (cutY I d d').testBit v
  · rfl
  · exact absurd (hY v hb) hvS

end Spec

/-! ### The timed test -/

/-- The test of one pair, with `W = nmI I` precomputed. -/
def cutTestT (I : Inst) (W : ℕ) (d d' : Dart ℕ) : Timed Bool := do
  let ps ← charge (4 * I.length + 1) (epairs I (keep2 d d'))
  let Y ← reachFromT ps W (v0 I)
  charge ((I.length + 1) * (W + 1)) (!(I.all fun r => Y.testBit r.v))

theorem val_cutTestT (I : Inst) (d d' : Dart ℕ) : (cutTestT I (nmI I) d d').val = cutTest I d d' := by
  simp only [cutTestT, val_bind, val_charge, val_reachFromT, cutTest, cutY, cloV]

theorem cost_cutTestT_le {I : Inst} (hnd : (I.map VR.v).Nodup) (hI : I ≠ []) (d d' : Dart ℕ) :
    (cutTestT I (nmI I) d d').cost ≤ 30 * (nmI I + 1) ^ 3 := by
  set W := nmI I
  have hv0 : v0 I < W := by
    rcases I with _ | ⟨r, I⟩
    · exact absurd rfl hI
    · exact v_lt_nmI List.mem_cons_self
  have hlen := length_epairs_le I (keep2 d d')
  have hr := cost_reachFromT_le (epairs I (keep2 d d')) W (v0 I) hv0 (epairs_lt I _)
  have hL : I.length ≤ W := length_le_nmI_of_nodup hnd
  simp only [cutTestT, cost_bind, cost_charge, val_charge]
  have h1 : (epairs I (keep2 d d')).length * (8 * W + 1) ≤ 3 * W * (8 * W + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : W * ((epairs I (keep2 d d')).length * (8 * W + 1) + 1) ≤
      W * (3 * W * (8 * W + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (I.length + 1) * (W + 1) ≤ (W + 1) * (W + 1) := Nat.mul_le_mul_right _ (by omega)
  nlinarith


/-! ### The search -/

/-- The first pair of darts whose test succeeds (pure form). -/
def findCut (I : Inst) : Option (Dart ℕ × Dart ℕ) := (pairsI I).find? fun p => cutTest I p.1 p.2

/-- **The search for a `2`-edge cut**: the first pair of darts whose test succeeds. -/
def findCutT (I : Inst) : Timed (Option (Dart ℕ × Dart ℕ)) := do
  let W ← charge (I.length + 1) (nmI I)
  let ps ← charge (9 * I.length ^ 2 + 1) (pairsI I)
  tfirst (fun p => cutTestT I W p.1 p.2) ps

theorem val_findCutT (I : Inst) : (findCutT I).val = findCut I := by
  simp only [findCutT, val_bind, val_charge, val_tfirst, val_cutTestT, findCut]

theorem cost_findCutT_le {I : Inst} (hnd : (I.map VR.v).Nodup) :
    (findCutT I).cost ≤ 300 * (nmI I + 1) ^ 5 := by
  have hL : I.length ≤ nmI I := length_le_nmI_of_nodup hnd
  have ht := cost_tfirst_le (fun p : Dart ℕ × Dart ℕ => cutTestT I (nmI I) p.1 p.2)
    (30 * (nmI I + 1) ^ 3) (pairsI I) (fun p hp => by
      have hI : I ≠ [] := by
        rintro rfl; simp [pairsI, dartsI] at hp
      exact cost_cutTestT_le hnd hI p.1 p.2)
  rw [length_pairsI] at ht
  simp only [findCutT, cost_bind, cost_charge, val_charge]
  generalize nmI I = W at hL ht ⊢
  have h1 : 1 ≤ W + 1 := by omega
  have hL2 : I.length ^ 2 ≤ (W + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (W + 1) ^ 2 ≤ (W + 1) ^ 5 := Nat.pow_le_pow_right h1 (by omega)
  have h3 : 9 * I.length ^ 2 * (30 * (W + 1) ^ 3 + 1) ≤ 9 * (W + 1) ^ 2 * (31 * (W + 1) ^ 3) := by
    have : 30 * (W + 1) ^ 3 + 1 ≤ 31 * (W + 1) ^ 3 := by
      have := Nat.one_le_pow 3 (W + 1) (by omega); omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hL2) this
  have h4 : 9 * (W + 1) ^ 2 * (31 * (W + 1) ^ 3) = 279 * (W + 1) ^ 5 := by ring
  have h5 : W + 1 ≤ (W + 1) ^ 5 := by
    calc W + 1 = (W + 1) ^ 1 := (pow_one _).symm
      _ ≤ (W + 1) ^ 5 := Nat.pow_le_pow_right h1 (by omega)
  omega

/-- **The test `not3EC`**: is there a `2`-edge cut. -/
def not3ECT (I : Inst) : Timed Bool := do
  let r ← findCutT I
  pure r.isSome

theorem findCut_some {I : Inst} {d d' : Dart ℕ} (hf : findCut I = some (d, d')) :
    (d, d') ∈ pairsI I ∧ cutTest I d d' = true := by
  unfold findCut at hf
  exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- A successful test gives a cut of at most two darts. -/
theorem findCut_cut {I : Inst} (h : FrameOK I) {d d' : Dart ℕ} (hf : findCut I = some (d, d')) :
    cutX I d d' ⊆ (frameI I).vs ∧ v0 I ∈ cutX I d d' ∧ cutX I d d' ≠ (frameI I).vs ∧
      (frameI I).cut (cutX I d d') ⊆ {cutA I (cutY I d d') d, cutA I (cutY I d d') d'} := by
  obtain ⟨hp, ht⟩ := findCut_some hf
  obtain ⟨hd, hd'⟩ := mem_pairsI.mp hp
  rw [← frameI_vs h] at hd hd'
  exact cutTest_spec h hd hd' ht

theorem findCut_isSome_iff {I : Inst} (h : FrameOK I) :
    (findCut I).isSome = true ↔ ¬ (frameI I).ThreeEC := by
  constructor
  · intro hs h3
    obtain ⟨⟨d, d'⟩, hf⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hX, hv, hXv, hc⟩ := findCut_cut h hf
    have := h3 _ hX ⟨_, hv⟩ hXv
    have := (Finset.card_le_card hc).trans (card_pair_le _ _)
    omega
  · intro h3
    simp only [Frame.ThreeEC] at h3
    push Not at h3
    obtain ⟨X, hX, hne, hXv, hlt⟩ := h3
    obtain ⟨d, d', hp, ht⟩ := exists_cutTest h hX hne hXv hlt
    unfold findCut
    rw [List.find?_isSome]
    exact ⟨(d, d'), hp, ht⟩

/-- **Specification of `not3EC`** (the field `not3EC` of `StepsOK`), with `C = 300`, `k = 5`. -/
theorem not3ECT_ok (I : Inst) (hI : ValidI I) :
    ((not3ECT I).val = true ↔ ¬ (frameI I).ThreeEC) ∧
      (not3ECT I).cost ≤ 300 * (μI I + nmI I + 1) ^ 5 := by
  refine ⟨?_, ?_⟩
  · simp only [not3ECT, val_bind, val_pure, val_findCutT]
    exact findCut_isSome_iff hI.1
  · simp only [not3ECT, cost_bind, cost_pure, add_zero]
    refine (cost_findCutT_le hI.1.nodup).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_left (by omega) 5

end GraphPuzzles.EvenCycles.Algo.StepCut
