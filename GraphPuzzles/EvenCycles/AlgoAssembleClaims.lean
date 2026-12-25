module

public import GraphPuzzles.EvenCycles.AlgoAssemble3
public import GraphPuzzles.EvenCycles.AlgoRecClaims

@[expose] public section

/-!
# GP III.4, §7: Theorem 1.3 (`thm:algo`) from the specifications of the case steps

The recursion of §7 (`AlgoRecClaims`) proves Theorem 1.3 for every record of
case steps `S` with `StepsOK S C k`. The steps below have individual cost bounds.

* `red` uses `StepRed.redStep` (Lemma 4.2) with bound `StepOK … 2000 1`.
* `cap` — the program `capStep cycI` of the `cap` step (§6) on the cycle program `cycI`, which
  implements Lemma 7.1 on the records. `cycI` meets the specification
  `CycleSpec cycI 901 6` of the `cap` step and lists no vertex twice (`AlgoAssemble2`);
* `supp`, `cut`, `allMk`, `theta`, `not3EC` — parameters with their specifications
  (`StepOK` resp. `Not3ECOK`, constants `(Cᵢ, kᵢ)`).

`signing_of_stepOKs`, `subdivision_of_stepOKs` give Theorem 1.3 (a) and (b) for any common
constants `C ≥ max Cᵢ`, `k ≥ max kᵢ`; `theorem_1_3_of_stepOKs` states both with `C = max Cᵢ`,
`k = max kᵢ`. `AlgoFinal` substitutes the verified programs and their cost bounds to prove
Theorem 1.3.
-/

namespace GraphPuzzles.EvenCycles.AlgoAssembleClaims

open GraphPuzzles GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Algo
  GraphPuzzles.EvenCycles.Algo.Assemble LoopMultigraph

open scoped BigOperators

variable {supp cut allMk theta : (Inst → Timed Out) → Inst → Timed Out}
  {capStep : (Inst → Timed (List ℕ)) → (Inst → Timed Out) → Inst → Timed Out}
  {not3EC : Inst → Timed Bool} {C k C₁ k₁ C₂ k₂ C₃ k₃ C₅ k₅ C₆ k₆ C₇ k₇ : ℕ}

/-- **Theorem 1.3 (a)** (`thm:algo`) from the specifications of the case steps, for any
common constants `C, k` at least the constants of the steps (`red`: `2000, 1`). -/
theorem signing_of_stepOKs
    (hsupp : StepOK μI nmI ValidI GoodI CaseSupp supp C₁ k₁)
    (hcut : StepOK μI nmI ValidI GoodI CaseCut cut C₂ k₂)
    (hall : StepOK μI nmI ValidI GoodI CaseAll allMk C₃ k₃)
    (htheta : StepOK μI nmI ValidI GoodI CaseTheta theta C₅ k₅)
    (hcap : CycleSpec cycI 901 6 → CycNodup cycI →
      StepOK μI nmI ValidI GoodI CaseCap (capStep cycI) C₆ k₆)
    (hnot : Not3ECOK not3EC C₇ k₇)
    (hC : max C₁ (max C₂ (max C₃ (max 2000 (max C₅ (max C₆ C₇))))) ≤ C)
    (hk : max k₁ (max k₂ (max k₃ (max 1 (max k₅ (max k₆ k₇))))) ≤ k)
    {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) :
    (∃ D : (lineGraph G).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (signingT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
            (signList G hcub σ)).val.map (decodeL G hcub) ∧
        ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0) ∧
      (signingT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
          (signList G hcub σ)).cost ≤ (2 * C + 5) * (20 * (n + 1)) ^ (k + 3) :=
  AlgoRecClaims.theorem_1_3_signing_of_steps
    (stepsOK_stepsA_le hsupp hcut hall htheta hcap hnot hC hk) G hcub hloop hcon hbr σ hσ

/-- **Theorem 1.3 (b)** (`thm:algo`) from the specifications of the case steps, for any
common constants `C, k` at least the constants of the steps (`red`: `2000, 1`). -/
theorem subdivision_of_stepOKs
    (hsupp : StepOK μI nmI ValidI GoodI CaseSupp supp C₁ k₁)
    (hcut : StepOK μI nmI ValidI GoodI CaseCut cut C₂ k₂)
    (hall : StepOK μI nmI ValidI GoodI CaseAll allMk C₃ k₃)
    (htheta : StepOK μI nmI ValidI GoodI CaseTheta theta C₅ k₅)
    (hcap : CycleSpec cycI 901 6 → CycNodup cycI →
      StepOK μI nmI ValidI GoodI CaseCap (capStep cycI) C₆ k₆)
    (hnot : Not3ECOK not3EC C₇ k₇)
    (hC : max C₁ (max C₂ (max C₃ (max 2000 (max C₅ (max C₆ C₇))))) ≤ C)
    (hk : max k₁ (max k₂ (max k₃ (max 1 (max k₅ (max k₆ k₇))))) ≤ k)
    {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hcon : G.IsConnected) (hbr : G.IsBridgeless)
    (ℓ : LEdge G → ℕ) (hℓ : ∀ x, 1 ≤ ℓ x) (hev : Even (∑ x, ℓ x)) :
    (∃ D : (subdivide (lineGraph G) ℓ).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (subdivT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
            (lenList G hcub ℓ)).val.map (decodeH G hcub ℓ) ∧
        ∀ C ∈ D.circuits, Even C.edges.card) ∧
      (subdivT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
          (lenList G hcub ℓ)).cost ≤ (2 * C + 6) * (20 * (∑ x, ℓ x + 1)) ^ (k + 3) :=
  AlgoRecClaims.theorem_1_3_subdivision_of_steps
    (stepsOK_stepsA_le hsupp hcut hall htheta hcap hnot hC hk) G hcub hloop hcon hbr ℓ hℓ hev

/-- **Theorem 1.3** (`thm:algo`), parts (a) and (b), from the specifications of the case
steps `supp`, `cut`, `allMk`, `theta`, `cap` (on the cycle program `cycI` of Lemma 7.1) and the
test `not3EC`, each with its own constants `(Cᵢ, kᵢ)`; the step `red` is `StepRed.redStep`
(constants `2000, 1`). The constants of the bounds are `C = max Cᵢ`, `k = max kᵢ`. -/
theorem theorem_1_3_of_stepOKs
    (hsupp : StepOK μI nmI ValidI GoodI CaseSupp supp C₁ k₁)
    (hcut : StepOK μI nmI ValidI GoodI CaseCut cut C₂ k₂)
    (hall : StepOK μI nmI ValidI GoodI CaseAll allMk C₃ k₃)
    (htheta : StepOK μI nmI ValidI GoodI CaseTheta theta C₅ k₅)
    (hcap : CycleSpec cycI 901 6 → CycNodup cycI →
      StepOK μI nmI ValidI GoodI CaseCap (capStep cycI) C₆ k₆)
    (hnot : Not3ECOK not3EC C₇ k₇) :
    (∀ {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3),
      (∀ e, G.endAt e 0 ≠ G.endAt e 1) → G.IsConnected → G.IsBridgeless →
      ∀ σ : LEdge G → F₂, ∑ q, σ q = 0 →
        (∃ D : (lineGraph G).OrdinaryCircuitDecomposition,
            D.circuits.map (·.edges) =
              (signingT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
                (signList G hcub σ)).val.map (decodeL G hcub) ∧
            ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0) ∧
          (signingT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
              (signList G hcub σ)).cost ≤
            (2 * max C₁ (max C₂ (max C₃ (max 2000 (max C₅ (max C₆ C₇))))) + 5) *
              (20 * (n + 1)) ^ (max k₁ (max k₂ (max k₃ (max 1 (max k₅ (max k₆ k₇))))) + 3)) ∧
    (∀ {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, G.degree v = 3),
      (∀ e, G.endAt e 0 ≠ G.endAt e 1) → G.IsConnected → G.IsBridgeless →
      ∀ ℓ : LEdge G → ℕ, (∀ x, 1 ≤ ℓ x) → Even (∑ x, ℓ x) →
        (∃ D : (subdivide (lineGraph G) ℓ).OrdinaryCircuitDecomposition,
            D.circuits.map (·.edges) =
              (subdivT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
                (lenList G hcub ℓ)).val.map (decodeH G hcub ℓ) ∧
            ∀ C ∈ D.circuits, Even C.edges.card) ∧
          (subdivT (stepsA supp cut allMk theta capStep not3EC) (encode G) n
              (lenList G hcub ℓ)).cost ≤
            (2 * max C₁ (max C₂ (max C₃ (max 2000 (max C₅ (max C₆ C₇))))) + 6) *
              (20 * (∑ x, ℓ x + 1)) ^
                (max k₁ (max k₂ (max k₃ (max 1 (max k₅ (max k₆ k₇))))) + 3)) :=
  ⟨fun G hcub hloop hcon hbr σ hσ =>
      signing_of_stepOKs hsupp hcut hall htheta hcap hnot le_rfl le_rfl G hcub hloop hcon hbr
        σ hσ,
    fun G hcub hloop hcon hbr ℓ hℓ hev =>
      subdivision_of_stepOKs hsupp hcut hall htheta hcap hnot le_rfl le_rfl G hcub hloop hcon
        hbr ℓ hℓ hev⟩

/-- **Lemma 7.1 on the instances of the recursion** (the cycle program of the `cap` step): on
a well-formed instance whose frame is a simple `3`-edge-connected cubic frame with at least two
vertices, `cycI` returns, without repetitions, the vertices of an induced cycle as in Lemma 5.1,
at cost `≤ 901 (μ + nm + 1)⁶`. -/
theorem lemma_7_1_inst : CycleSpec cycI 901 6 ∧ CycNodup cycI :=
  ⟨cycleSpec_cycI, cycNodup_cycI⟩

end GraphPuzzles.EvenCycles.AlgoAssembleClaims
