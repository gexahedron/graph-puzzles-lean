module

public import GraphPuzzles.EvenCycles.AlgoStepCap9

@[expose] public section

/-!
# GP III.4, §7: the case step `cap` of Theorem 1.3 (§6, `sec:cap`)

The recursion of §7 (`AlgoRec3`) dispatches a valid cubic, `3`-edge-connected,
simple instance with more than two vertices, no marks and `z_v = 1` everywhere (the case
`CaseCap`) to the step `capStep cyc` (`AlgoStepCap2`), the construction of §6 (the proof of
Theorem 2.2 for a minimum counterexample, `Pres.lemma_cap`, Cap1–Cap11), with at most one
recursive call:

* `cyc` (Lemma 7.1) returns an induced cycle `Z` with `G − V(Z)` connected
  and no three pairwise disjoint sides (`CycleSpec`);
* the pair search (`findPair`, `AlgoStepCapSide.sideOK`) finds two attachment darts separated
  by every bridge of `O = G − V(Z)` (`findPair_spec`, from `BridgePath5.attach_pair`);
* the walk around `Z` is the Euler tour of `Z` (`walk_eq`, `AlgoStepCap3`); along it the lists
  `L_1(A)`, `L_2(A)` of §6 are built (`Lof`), `A = {z_a, z_b}` or one vertex more so that
  `L_1(A)` is even (`chooseA_spec`, `AlgoStepCap4`);
* `L_2(A)` is cut at its active names into two or three arcs (`cut`, `arcs2`, `arcs3`), whose
  suppression gives the digon `D_L` or the triangle `T_w` on the names `x_e`;
* Case 1 (`|A| = 2`, `|V(O)| = 1`): Lemma 2.3 for `D_L + T_u`, no recursive call
  (`outECD_pre1`); Case 2 (`|A| = 2`, `|V(O)| ≥ 2`): one recursive call on `S = O + f`,
  `f` marked if `D_L` is odd (`inst2 … true`, AlgoStepCap5), `x_{e_a}` and `x_{e_b}`
  identified if `D_L` is even (`inst2 … false`, undone by `unsplitOut`); Case 3 (`|A| = 3`):
  one recursive call on `S = O + w` (`inst3`, AlgoStepCap6);
* the restoration puts the arcs back (`replOut`, `restore2`, `restore3`) and adds `L_1`
  (`plan_ok`, AlgoStepCap9).

**Deviation from `CycleSpec`.** `CycleSpec` does not bound the length of the list `cyc I`
(only its set of entries is specified); the walk of the step takes `|cyc I|` steps, and the
costs are bounded through `|cyc I| ≤ |V|`. The step is therefore proved under the extra
hypothesis `CycNodup cyc` (the list has no repetitions). The program `tindCycNamesT`
returns a duplicate-free list, as proved in `AlgoAssemble2` for `cycI`.

`capStep_ok`: `StepOK` with the constants `C₀ + 24900`, `k₀ + 6`, where `C₀`, `k₀` are those
of `CycleSpec` (bulk charges `planCost = 200 (|I| + |Z| + 1)^6` and
`restCost = 100 (|out| + |I| + |Z| + 1)^2`, documented in `AlgoStepCap2`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCap

open GraphPuzzles.EvenCycles Pres Timed

/-- **The adapted hypothesis on the cycle program**: on the instances of `CycleSpec` it returns
a list without repetitions. -/
def CycNodup (cyc : Inst → Timed (List ℕ)) : Prop :=
  ∀ I, FrameOK I → (frameI I).Cubic → (frameI I).ThreeEC → (frameI I).Simple →
    2 ≤ (frameI I).vs.card → (cyc I).val.Nodup

theorem cost_arith {B k₀ C₀ cc L Zl O : ℕ} (hB : 1 ≤ B) (hcc : cc ≤ C₀ * B ^ k₀)
    (hL : L + Zl + 1 ≤ 2 * B) (hO : O + L + Zl + 1 ≤ 11 * B) :
    cc + (200 * (L + Zl + 1) ^ 6 + 100 * (O + L + Zl + 1) ^ 2) ≤
      (C₀ + 24900) * B ^ (k₀ + 6) := by
  have h1 : 200 * (L + Zl + 1) ^ 6 ≤ 12800 * B ^ 6 := by
    calc 200 * (L + Zl + 1) ^ 6 ≤ 200 * (2 * B) ^ 6 := by gcongr
      _ = 12800 * B ^ 6 := by ring
  have h2 : 100 * (O + L + Zl + 1) ^ 2 ≤ 12100 * B ^ 2 := by
    calc 100 * (O + L + Zl + 1) ^ 2 ≤ 100 * (11 * B) ^ 2 := by gcongr
      _ = 12100 * B ^ 2 := by ring
  have h3 : C₀ * B ^ k₀ ≤ C₀ * B ^ (k₀ + 6) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega))
  have h4 : B ^ 6 ≤ B ^ (k₀ + 6) := Nat.pow_le_pow_right hB (by omega)
  have h5 : B ^ 2 ≤ B ^ (k₀ + 6) := Nat.pow_le_pow_right hB (by omega)
  have e : (C₀ + 24900) * B ^ (k₀ + 6) = C₀ * B ^ (k₀ + 6) + 24900 * B ^ (k₀ + 6) := by ring
  omega

section Run

variable (cyc : Inst → Timed (List ℕ)) (rec : Inst → Timed Out) (I : Inst)

theorem val_capStep_none (h : (plan I (cyc I).val).sub = none) :
    (capStep cyc rec I).val = restore (plan I (cyc I).val) (plan I (cyc I).val).pre := by
  simp only [capStep, val_bind, val_charge]
  rw [h]
  rfl

theorem cost_capStep_none (h : (plan I (cyc I).val).sub = none) :
    (capStep cyc rec I).cost = (cyc I).cost + (planCost I (cyc I).val +
      restCost I (cyc I).val (plan I (cyc I).val).pre) := by
  simp only [capStep, cost_bind, cost_charge, val_charge]
  rw [h]
  rfl

theorem val_capStep_some {y : Inst} (h : (plan I (cyc I).val).sub = some y) :
    (capStep cyc rec I).val = restore (plan I (cyc I).val) (rec y).val := by
  simp only [capStep, val_bind, val_charge]
  rw [h]
  rfl

theorem cost_capStep_some {y : Inst} (h : (plan I (cyc I).val).sub = some y) :
    (capStep cyc rec I).cost = (cyc I).cost + (planCost I (cyc I).val +
      ((rec y).cost + restCost I (cyc I).val (rec y).val)) := by
  simp only [capStep, cost_bind, cost_charge, val_charge]
  rw [h]
  rfl

end Run

/-- **§6 as a step of the recursion of §7**: on every valid instance of the case `CaseCap`,
`capStep cyc` makes at most one recursive call, on a valid instance of smaller measure, and
turns every correct answer for it into an even-cycle decomposition of `H`. -/
theorem capStep_ok {cyc : Inst → Timed (List ℕ)} {C₀ k₀ : ℕ} (hcyc : CycleSpec cyc C₀ k₀)
    (hnd : CycNodup cyc) :
    StepOK μI nmI ValidI GoodI CaseCap (capStep cyc) (C₀ + 24900) (k₀ + 6) := by
  intro I hV hC
  obtain ⟨hF, -, -, hP, hsg⟩ := hV
  obtain ⟨hcub, h3, hs, h2, hM0, hz⟩ := hC
  have h2' : 2 ≤ (frameI I).vs.card := by omega
  obtain ⟨⟨hZv, hZc, hOne, hOc, hno⟩, hcost⟩ := hcyc I hF hcub h3 hs h2'
  have hndz := hnd I hF hcub h3 hs h2'
  have hpl := plan_ok hF hP hsg hcub h3 hs hM0 hz hndz hZv hZc hOne hOc hno
  have hIlen : I.length ≤ μI I := length_le_μI hF
  have hzlen : (cyc I).val.length ≤ μI I := by
    rw [← List.toFinset_card_of_nodup hndz]
    exact (Finset.card_le_card hZv).trans (vs_card_le_μI I)
  have hB : 1 ≤ μI I + nmI I + 1 := by omega
  have hL : I.length + (cyc I).val.length + 1 ≤ 2 * (μI I + nmI I + 1) := by omega
  rcases hpl with ⟨hsub, hgood, hpre⟩ | ⟨y, hsub, hVy, hμy, hnmy, hrest⟩
  · ------------------------------------------------------------ no recursive call (Case 1)
    refine ⟨[], by simp, by simp, by simp, fun rec _ ↦ ⟨?_, ?_⟩⟩
    · rw [val_capStep_none cyc rec I hsub]
      exact hgood
    · rw [cost_capStep_none cyc rec I hsub, List.map_nil, List.sum_nil, add_zero]
      exact cost_arith hB hcost hL (by omega)
  · ------------------------------------------------------------ one recursive call
    refine ⟨[y], ?_, ?_, ?_, fun rec hrec ↦ ⟨?_, ?_⟩⟩
    · intro y' hy'
      rw [List.mem_singleton] at hy'
      subst hy'
      exact ⟨hVy, hμy, by omega⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
    · simp only [List.length_cons, List.length_nil]; omega
    · rw [val_capStep_some cyc rec I hsub]
      exact hrest _ (hrec y (List.mem_singleton_self y))
    · have hg := (hrec y (List.mem_singleton_self y)).total_le
      rw [cost_capStep_some cyc rec I hsub, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have := cost_arith (O := outSize (rec y).val) hB hcost hL (by unfold outSize; omega)
      unfold planCost restCost
      omega

end GraphPuzzles.EvenCycles.Algo.StepCap
