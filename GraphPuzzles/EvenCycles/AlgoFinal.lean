module

public import GraphPuzzles.EvenCycles.AlgoAssembleClaims
public import GraphPuzzles.EvenCycles.AlgoStepSuppClaims
public import GraphPuzzles.EvenCycles.AlgoStepCutClaims
public import GraphPuzzles.EvenCycles.AlgoStepAllClaims
public import GraphPuzzles.EvenCycles.AlgoStepCapClaims

@[expose] public section

/-!
# GP III.4, Theorem 1.3 (`thm:algo`): the algorithm

`steps` collects the case steps of §7: the reduction of a vertex of degree `2` (Lemma 2.4) and
the two-vertex case (`Supp`), the `2`-edge-cut test and step (Lemma 3.1, `StepCut`), the case
with every edge marked (Lemma 4.1 with the cycle double cover of Lemma 7.2, `StepAll`), the
deletion of an unmarked edge (Lemma 4.2, `StepRed`), and the cap step of §6 on the induced cycle
of Lemma 7.1 (`StepCap` on `Assemble.cycI`). The recursion of §7 (`AlgoRecClaims`) turns these
into the two programs `signingT steps` and `subdivT steps`.

The statements below are Theorem 1.3 (a) and (b) with the hypotheses of the paper only. Time is
the step count of the `Timed` cost model defined in `AlgoCost`.
-/

namespace GraphPuzzles.EvenCycles.AlgoFinal

open GraphPuzzles GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Algo
  GraphPuzzles.EvenCycles.Algo.Assemble LoopMultigraph

open scoped BigOperators

/-- The case steps of the algorithm of §7. -/
def steps : Steps :=
  stepsA Supp.suppStep StepCut.cutStep StepAll.allStep Supp.thetaStep StepCap.capStep
    StepCut.not3ECT

/-- **Theorem 1.3 (a)** (`thm:algo`): for a connected bridgeless loopless cubic multigraph `G`
of order `n` and a signing `σ` of `E(L(G))` with sum `0`, the program `signingT steps` returns
a partition of `E(L(G))` into cycles on each of which `σ` sums to `0`, in at most
`(4·10¹⁶ + 5) (20 (n + 1))¹⁶` steps. -/
theorem theorem_1_3_signing {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m))
    (hcub : ∀ v, G.degree v = 3) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hcon : G.IsConnected) (hbr : G.IsBridgeless) (σ : LEdge G → F₂) (hσ : ∑ q, σ q = 0) :
    (∃ D : (lineGraph G).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (signingT steps (encode G) n (signList G hcub σ)).val.map (decodeL G hcub) ∧
        ∀ C ∈ D.circuits, ∑ x ∈ C.edges, σ x = 0) ∧
      (signingT steps (encode G) n (signList G hcub σ)).cost ≤
        (2 * 20000000000000000 + 5) * (20 * (n + 1)) ^ (13 + 3) :=
  AlgoAssembleClaims.signing_of_stepOKs AlgoStepSuppClaims.stepOK_supp
    AlgoStepCutClaims.stepOK_cut AlgoStepAllClaims.stepOK_all AlgoStepSuppClaims.stepOK_theta
    (fun hc hn => StepCap.capStep_ok hc hn) (fun I hI hc => AlgoStepCutClaims.not3EC_ok I hI hc)
    (by norm_num) (by norm_num) G hcub hloop hcon hbr σ hσ

/-- **Theorem 1.3 (b)** (`thm:algo`): for a connected bridgeless loopless cubic multigraph `G`
and a subdivision `H` of `L(G)` with an even number of edges, given by the lengths `ℓ ≥ 1` of
the paths replacing the edges of `L(G)`, the program `subdivT steps` returns an even-cycle
decomposition of `H` in at most `(4·10¹⁶ + 6) (20 (|E(H)| + 1))¹⁶` steps. -/
theorem theorem_1_3_subdivision {n m : ℕ} (G : LoopMultigraph (Fin n) (Fin m))
    (hcub : ∀ v, G.degree v = 3) (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hcon : G.IsConnected) (hbr : G.IsBridgeless) (ℓ : LEdge G → ℕ) (hℓ : ∀ x, 1 ≤ ℓ x)
    (hev : Even (∑ x, ℓ x)) :
    (∃ D : (subdivide (lineGraph G) ℓ).OrdinaryCircuitDecomposition,
        D.circuits.map (·.edges) =
          (subdivT steps (encode G) n (lenList G hcub ℓ)).val.map (decodeH G hcub ℓ) ∧
        ∀ C ∈ D.circuits, Even C.edges.card) ∧
      (subdivT steps (encode G) n (lenList G hcub ℓ)).cost ≤
        (2 * 20000000000000000 + 6) * (20 * (∑ x, ℓ x + 1)) ^ (13 + 3) :=
  AlgoAssembleClaims.subdivision_of_stepOKs AlgoStepSuppClaims.stepOK_supp
    AlgoStepCutClaims.stepOK_cut AlgoStepAllClaims.stepOK_all AlgoStepSuppClaims.stepOK_theta
    (fun hc hn => StepCap.capStep_ok hc hn) (fun I hI hc => AlgoStepCutClaims.not3EC_ok I hI hc)
    (by norm_num) (by norm_num) G hcub hloop hcon hbr ℓ hℓ hev

end GraphPuzzles.EvenCycles.AlgoFinal
