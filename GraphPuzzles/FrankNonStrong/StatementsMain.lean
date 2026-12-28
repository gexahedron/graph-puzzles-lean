module

public import GraphPuzzles.FrankNonStrong.StatementsAdj
public import GraphPuzzles.FrankNonStrong.StatementsFinite
public import GraphPuzzles.FrankNonStrong.StatementsRepair
public import GraphPuzzles.FrankNonStrong.StatementsCuts
public import GraphPuzzles.FrankNonStrong.StatementsFour
public import GraphPuzzles.FrankNonStrong.IntervalSpec

@[expose] public section

/-!
# Frank number of non-strong snarks: the main statements

Theorem 1.2 and Corollary 1.3 of *Graph Puzzles IV.10*. Their proofs take `GMRCensus` and
`IntervalSpec.check = true` as hypotheses. The unconditional Theorems 3.5, 4.1, 6.1, Lemma 7.1 and
Proposition 4.2 of Nedela and Škoviera are `AdjacentStatement`, `OneCritStatement`,
`FourCutStatement`, `TwoFactorStatement` and `SuppressStatement`; Theorem 5.1 is `NearHamStatement`.
-/

namespace GraphPuzzles
namespace FrankNonStrong

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

/-- **Theorem 1.2** (`thm:main`). -/
def MainStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → IsNonStrong G →
    ¬ Nonempty (EndpointIso G petersen) → FrankNumberEq G 2

/-- **Corollary 1.3** (`cor:classes`), (i), (ii) and (iii). -/
def CorollaryStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → ¬ Nonempty (EndpointIso G petersen) →
    (IsCritical G ∨ IsBicriticalSnark G → FrankNumberEq G 2) ∧
    (IsHypohamiltonian G ∨ HasNearHamiltonCircuit G → FrankNumberEq G 2) ∧
    (HasTwoCircuitFactor G → FrankNumberEq G 2)

/-- **The two definitions of a strong snark** (Section 1): non-strong, that is, with a critical
edge, is the negation of strong in the sense of Jaeger. -/
def JaegerStatement : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E), IsSnark G → (IsNonStrong G ↔ ¬ IsJaegerStrong G)

end FrankNonStrong
end GraphPuzzles
