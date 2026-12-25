module

public import GraphPuzzles.EvenCycles.AlgoStepCut11

@[expose] public section

/-!
# Lemma 3.1 step, part 12: the step program `cutStep` and its specification

`cutStep rec I`:

1. the parts `L = cutParts I` (`cutPartsT`: the `2`-edge-cut search of `not3EC`, then the
   refinement along bridges of parts);
2. the sub-instances `subsOf I L` (bulk charge `subsCost`: `σ(H_k)` and the mark test of each
   part, one pass over the records each, mask tests of width `nm + 1`; then one pass over the
   records per part to build `B_k` or `K_k`);
3. one recursive call per part (`tmap rec`);
4. the gluing `glue I L outs` (bulk charge `glueCost`: for each part a constant number of
   passes over its returned cycles (`pickE`, `openAt`, `dropLast`, appends), the marks at
   `b_k` (look-ups) and `σ(H_k)`; the parity of the first paths and the first flexible part
   evaluated for every part: at most `100 (|L| + 1)^2 (S + |I| + 1)^2 (nm + 1)` with `S` the
   total size of the returned lists).

`cutStep_ok : StepOK μI nmI ValidI GoodI CaseCut cutStep 50000 6`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame Pres Timed

/-- Bulk charge for the sub-instances. -/
def subsCost (I : Inst) (L : List Part) : ℕ := 10 * (L.length + 1) * (I.length + 1) * (nmI I + 1)

/-- The total size of the returned lists. -/
def outSize (outs : List Out) : ℕ := (outs.map fun o => (o.map List.length).sum + o.length + 1).sum

/-- Bulk charge for the gluing. -/
def glueCost (I : Inst) (L : List Part) (outs : List Out) : ℕ :=
  100 * (L.length + 1) ^ 2 * (outSize outs + I.length + 1) ^ 2 * (nmI I + 1)

/-- **The step of Lemma 3.1** (case `CaseCut`: cubic, not `3`-edge-connected). -/
def cutStep (rec : Inst → Timed Out) (I : Inst) : Timed Out := do
  let L ← cutPartsT I
  let subs ← charge (subsCost I L) (subsOf I L)
  let outs ← tmap rec subs
  charge (glueCost I L outs) (glue I L outs)

theorem cost_tmap_eq {α β : Type} (f : α → Timed β) :
    ∀ l : List α, (tmap f l).cost = l.length + (l.map fun a => (f a).cost).sum
  | [] => rfl
  | a :: l => by
    simp only [tmap, List.length_cons, List.map_cons, List.sum_cons, cost_tmap_eq f l]
    ring

theorem val_cutStep (rec : Inst → Timed Out) (I : Inst) :
    (cutStep rec I).val =
      glue I (cutParts I) ((subsOf I (cutParts I)).map fun y => (rec y).val) := by
  simp only [cutStep, val_bind, val_charge, val_tmap, val_cutPartsT]

theorem cost_cutStep (rec : Inst → Timed Out) (I : Inst) :
    (cutStep rec I).cost = (cutPartsT I).cost + (subsCost I (cutParts I) +
      ((subsOf I (cutParts I)).length +
        ((subsOf I (cutParts I)).map fun y => (rec y).cost).sum +
      glueCost I (cutParts I) ((subsOf I (cutParts I)).map fun y => (rec y).val))) := by
  simp only [cutStep, cost_bind, cost_charge, val_charge, val_tmap, val_cutPartsT, cost_tmap_eq]

/-- A correct output has at most as many cycles as steps. -/
theorem goodI_length_le {I : Inst} {o : Out} (h : GoodI I o) :
    o.length ≤ (o.map List.length).sum := by
  obtain ⟨cs, rfl, -⟩ := h
  clear I
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := c.two_le
    simp only [List.map_cons, List.length_cons, List.sum_cons]
    omega

theorem outSize_le (rec : Inst → Timed Out) :
    ∀ subs : List Inst, (∀ y ∈ subs, GoodI y (rec y).val) →
      outSize (subs.map fun y => (rec y).val) ≤ 18 * (subs.map μI).sum + subs.length
  | [], _ => by simp [outSize]
  | y :: ys, h => by
    have hy := h y List.mem_cons_self
    have ih := outSize_le rec ys fun z hz => h z (List.mem_cons_of_mem _ hz)
    have h1 := hy.total_le
    have h2 := goodI_length_le hy
    simp only [outSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- **The step of Lemma 3.1 meets its specification**: on a valid cubic instance that is not
`3`-edge-connected, `cutStep` calls itself on the parts `B_k` (Case 1) or `K_k` (Case 2) of the
cyclic decomposition along `2`-edge cuts, valid instances of smaller measure, measures adding
up to at most `μ`, names at most one larger, and returns an even-cycle decomposition whenever
the calls do; local cost `≤ 50000 (μ + nm + 1)^6`. -/
theorem cutStep_ok : StepOK μI nmI ValidI GoodI CaseCut cutStep 50000 6 := by
  intro I hI hcase
  obtain ⟨hcub, h3⟩ := hcase
  refine ⟨subsOf I (cutParts I), subs_valid hI hcub h3, subs_sum hI hcub h3,
    subs_len hI hcub h3, fun rec hrec => ⟨?_, ?_⟩⟩
  · rw [val_cutStep]
    exact glue_good hI hcub h3 rec hrec
  · rw [cost_cutStep]
    have hP := cost_cutPartsT_le hI hcub
    have hS := outSize_le rec _ hrec
    have hsum := subs_sum hI hcub h3
    have hlen := subs_len hI hcub h3
    have hIμ : I.length ≤ μI I := length_le_μI hI.1
    have hLI := (inv_bounds hI (inv_cutParts hI hcub h3)).1
    set X := μI I + nmI I + 1 with hX
    set S := outSize ((subsOf I (cutParts I)).map fun y => (rec y).val)
    have hX1 : 1 ≤ X := by omega
    have hW : nmI I + 1 ≤ X := by omega
    have hL : (cutParts I).length + 1 ≤ X := by omega
    have hI' : I.length + 1 ≤ X := by omega
    have hS' : S + I.length + 1 ≤ 20 * X := by omega
    have e1 : (cutPartsT I).cost ≤ 600 * X ^ 6 :=
      hP.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 6))
    have e2 : subsCost I (cutParts I) ≤ 10 * X ^ 6 := by
      unfold subsCost
      calc 10 * ((cutParts I).length + 1) * (I.length + 1) * (nmI I + 1) ≤ 10 * X * X * X := by
            gcongr
        _ = 10 * X ^ 3 := by ring
        _ ≤ 10 * X ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
    have e3 : (subsOf I (cutParts I)).length ≤ X ^ 6 := by
      have : X ^ 1 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by omega)
      simp only [pow_one] at this
      omega
    have e4 : glueCost I (cutParts I) ((subsOf I (cutParts I)).map fun y => (rec y).val) ≤
        40000 * X ^ 6 := by
      unfold glueCost
      calc 100 * ((cutParts I).length + 1) ^ 2 * (S + I.length + 1) ^ 2 * (nmI I + 1) ≤
            100 * X ^ 2 * (20 * X) ^ 2 * X := by gcongr
        _ = 40000 * X ^ 5 := by ring
        _ ≤ 40000 * X ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
    omega

end GraphPuzzles.EvenCycles.Algo.StepCut
