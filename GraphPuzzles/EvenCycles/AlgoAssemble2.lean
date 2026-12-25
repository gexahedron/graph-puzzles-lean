module

public import GraphPuzzles.EvenCycles.AlgoAssemble1
public import GraphPuzzles.EvenCycles.AlgoCycleClaims

@[expose] public section

/-!
# Theorem 1.3, assembly II: Lemma 7.1 on the instances of the recursion

The `cap` step (§6) needs the induced cycle of Lemma 5.1, computed by Lemma 7.1
(`AlgoCycleClaims.lemma_7_1_names`). That program reads a frame with named vertices
as the list `vl` of the entries `(v, u₀, u₁, u₂)`, `uᵢ` the far end of the dart `(v, i)`
(`NamesEnc`). On an instance `I` of the recursion (`AlgoRec2`) this list is read off the
records: `cycVL I` = the vertex and the three mate vertices of each record.

* `cycI I` — the program: one pass over the records (charged `|I| + 1`), then
  `tindCycNamesT`;
* `namesEnc_cycVL` — `NamesEnc (frameI I) (cycVL I)` for a well-formed instance (`FrameOK`);
* `cycleSpec_cycI : CycleSpec cycI 901 6` — the specification of Lemma 7.1 used by the `cap`
  step (`AlgoRec3.CycleSpec`), from `lemma_7_1_names` and `|I| ≤ μI I` (`length_le_μI`);
* `cycNodup_cycI : CycNodup cycI` — the output lists no vertex twice, as required by
  `StepCap.capStep_ok`. This also follows from `lemma_7_1_names`.
-/

namespace GraphPuzzles.EvenCycles.Algo.Assemble

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Algo Timed

/-- The input of Lemma 7.1 read off the records: each vertex with the names of the far ends
of its three darts. -/
def cycVL (I : Inst) : List (ℕ × ℕ × ℕ × ℕ) := I.map fun r => (r.v, r.d0.mv, r.d1.mv, r.d2.mv)

/-- **Lemma 7.1 on an instance of the recursion**: one pass over the records, then the
program `tindCycNamesT`. -/
def cycI (I : Inst) : Timed (List ℕ) := do
  let vl ← charge (I.length + 1) (cycVL I)
  tindCycNamesT vl

theorem val_cycI (I : Inst) : (cycI I).val = (tindCycNamesT (cycVL I)).val := rfl

theorem cost_cycI (I : Inst) : (cycI I).cost = I.length + 1 + (tindCycNamesT (cycVL I)).cost :=
  rfl

theorem length_cycVL (I : Inst) : (cycVL I).length = I.length := List.length_map _

theorem namesOf_cycVL (I : Inst) : namesOf (cycVL I) = I.map VR.v := by
  simp [namesOf, cycVL, Function.comp_def]

/-- The records of a well-formed instance encode its frame with named vertices. -/
theorem namesEnc_cycVL {I : Inst} (h : FrameOK I) : NamesEnc (frameI I) (cycVL I) where
  nodup := by rw [namesOf_cycVL]; exact h.nodup
  vs v := by rw [frameI_vs h, namesOf_cycVL, vsI, List.mem_toFinset]
  m0 := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [frameI_mate h, mateI_of_mem h.nodup hs 0]
    rfl
  m1 := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [frameI_mate h, mateI_of_mem h.nodup hs 1]
    rfl
  m2 := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [frameI_mate h, mateI_of_mem h.nodup hs 2]
    rfl

/-- The output of a cycle program lists no vertex twice (on the instances of Lemma 7.1). -/
def CycNodup (cyc : Inst → Timed (List ℕ)) : Prop :=
  ∀ I, FrameOK I → (frameI I).Cubic → (frameI I).ThreeEC → (frameI I).Simple →
    2 ≤ (frameI I).vs.card → (cyc I).val.Nodup

/-- The cost bound: `|I| + 1 + 900 (|I| + 1)⁶ ≤ 901 (μ + nm + 1)⁶`. -/
theorem cycI_bound {L X : ℕ} (hL : L + 1 ≤ X) : L + 1 + 900 * (L + 1) ^ 6 ≤ 901 * X ^ 6 := by
  have h1 : (L + 1) ^ 6 ≤ X ^ 6 := Nat.pow_le_pow_left hL 6
  have h2 : L + 1 ≤ (L + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  omega

/-- **Lemma 7.1 meets the specification `CycleSpec` of the `cap` step.** -/
theorem cycleSpec_cycI : CycleSpec cycI 901 6 := by
  intro I hF hcub h3 hs hn
  obtain ⟨hc, -, hcost⟩ :=
    AlgoCycleClaims.lemma_7_1_names (namesEnc_cycVL hF) hcub hs h3 hn
  refine ⟨by rw [val_cycI]; exact hc, ?_⟩
  rw [cost_cycI]
  rw [length_cycVL] at hcost
  have hL : I.length + 1 ≤ μI I + nmI I + 1 := by have := length_le_μI hF; omega
  have := cycI_bound hL
  omega

/-- **The output of Lemma 7.1 has no repetitions.** -/
theorem cycNodup_cycI : CycNodup cycI := by
  intro I hF hcub h3 hs hn
  rw [val_cycI]
  exact (AlgoCycleClaims.lemma_7_1_names (namesEnc_cycVL hF) hcub hs h3 hn).2.1

end GraphPuzzles.EvenCycles.Algo.Assemble
