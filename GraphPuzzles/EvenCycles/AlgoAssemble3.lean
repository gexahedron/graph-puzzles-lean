module

public import GraphPuzzles.EvenCycles.AlgoAssemble2
public import GraphPuzzles.EvenCycles.AlgoStepRedClaims

@[expose] public section

/-!
# Theorem 1.3, assembly III: the record of the steps and its specification

`stepsOK_of_le`: the specifications of the six case steps and of the test `not3EC`, each with
its own constants `(Cᵢ, kᵢ)`, give `StepsOK` of the record of the programs for every common
`C ≥ max Cᵢ`, `k ≥ max kᵢ` (monotonicity, `AlgoAssemble1`).

`stepsA supp cut allMk theta capStep not3EC` is the record with the step `red`
(`StepRed.redStep`, constants `2000, 1`) and the step `cap` run on the cycle
program `cycI` of Lemma 7.1 (`AlgoAssemble2`); `stepsOK_stepsA_le` needs the specification of
`capStep cycI` only under `CycleSpec cycI 901 6` and `CycNodup cycI`, which hold
(`cycleSpec_cycI`, `cycNodup_cycI`).
-/

namespace GraphPuzzles.EvenCycles.Algo.Assemble

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Algo Timed

/-- **The specifications of the steps with their own constants give `StepsOK`** for every
common pair of constants at least as large. -/
theorem stepsOK_of_le {supp cut allMk red theta cap : (Inst → Timed Out) → Inst → Timed Out}
    {not3EC : Inst → Timed Bool} {C k C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄ C₅ k₅ C₆ k₆ C₇ k₇ : ℕ}
    (hsupp : StepOK μI nmI ValidI GoodI CaseSupp supp C₁ k₁)
    (hcut : StepOK μI nmI ValidI GoodI CaseCut cut C₂ k₂)
    (hall : StepOK μI nmI ValidI GoodI CaseAll allMk C₃ k₃)
    (hred : StepOK μI nmI ValidI GoodI CaseRed red C₄ k₄)
    (htheta : StepOK μI nmI ValidI GoodI CaseTheta theta C₅ k₅)
    (hcap : StepOK μI nmI ValidI GoodI CaseCap cap C₆ k₆)
    (hnot : Not3ECOK not3EC C₇ k₇)
    (hC : max C₁ (max C₂ (max C₃ (max C₄ (max C₅ (max C₆ C₇))))) ≤ C)
    (hk : max k₁ (max k₂ (max k₃ (max k₄ (max k₅ (max k₆ k₇))))) ≤ k) :
    StepsOK ⟨supp, cut, allMk, red, theta, cap, not3EC⟩ C k := by
  simp only [max_le_iff] at hC hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hC
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hk
  exact
    { supp := hsupp.mono h1 g1
      cut := hcut.mono h2 g2
      allMk := hall.mono h3 g3
      red := hred.mono h4 g4
      theta := htheta.mono h5 g5
      cap := hcap.mono h6 g6
      not3EC := hnot.mono h7 g7 }

/-- **The record of the case steps** of the recursion of §7: the given programs for the
suppression, the `2`-edge cut, the all-marked case, the theta graph and the test `not3EC`;
the step `red` (`StepRed.redStep`, Lemma 4.2); and the step `cap` (§6) run
on the cycle program `cycI` (Lemma 7.1). -/
def stepsA (supp cut allMk theta : (Inst → Timed Out) → Inst → Timed Out)
    (capStep : (Inst → Timed (List ℕ)) → (Inst → Timed Out) → Inst → Timed Out)
    (not3EC : Inst → Timed Bool) : Steps :=
  ⟨supp, cut, allMk, StepRed.redStep, theta, capStep cycI, not3EC⟩

/-- **`StepsOK` of `stepsA`** from the specifications of the individual steps. The `cap` step is
needed only on `cycI`, under the specification of Lemma 7.1 (`CycleSpec cycI 901 6`) and the
absence of repetitions (`CycNodup cycI`); both are proved (`cycleSpec_cycI`, `cycNodup_cycI`). -/
theorem stepsOK_stepsA_le {supp cut allMk theta : (Inst → Timed Out) → Inst → Timed Out}
    {capStep : (Inst → Timed (List ℕ)) → (Inst → Timed Out) → Inst → Timed Out}
    {not3EC : Inst → Timed Bool} {C k C₁ k₁ C₂ k₂ C₃ k₃ C₅ k₅ C₆ k₆ C₇ k₇ : ℕ}
    (hsupp : StepOK μI nmI ValidI GoodI CaseSupp supp C₁ k₁)
    (hcut : StepOK μI nmI ValidI GoodI CaseCut cut C₂ k₂)
    (hall : StepOK μI nmI ValidI GoodI CaseAll allMk C₃ k₃)
    (htheta : StepOK μI nmI ValidI GoodI CaseTheta theta C₅ k₅)
    (hcap : CycleSpec cycI 901 6 → CycNodup cycI →
      StepOK μI nmI ValidI GoodI CaseCap (capStep cycI) C₆ k₆)
    (hnot : Not3ECOK not3EC C₇ k₇)
    (hC : max C₁ (max C₂ (max C₃ (max 2000 (max C₅ (max C₆ C₇))))) ≤ C)
    (hk : max k₁ (max k₂ (max k₃ (max 1 (max k₅ (max k₆ k₇))))) ≤ k) :
    StepsOK (stepsA supp cut allMk theta capStep not3EC) C k :=
  stepsOK_of_le hsupp hcut hall AlgoStepRedClaims.stepOK_red htheta
    (hcap cycleSpec_cycI cycNodup_cycI) hnot hC hk

end GraphPuzzles.EvenCycles.Algo.Assemble
