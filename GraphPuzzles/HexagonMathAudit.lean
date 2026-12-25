module

public import GraphPuzzles.HexagonMathClaims
public import GraphPuzzles.UniversalFlow.Audit
public import GraphPuzzles.GroupColourings.Audit
public import GraphPuzzles.CompatibleDecompositions.Audit
public import GraphPuzzles.EvenCycles.Audit
public import GraphPuzzles.EvenCycles.AlgoAudit
public import GraphPuzzles.EvenCycles.AlgoFinalAudit
public import GraphPuzzles.FlowPolynomial.Audit
public import GraphPuzzles.AK18.Audit
public import GraphPuzzles.FourColour.Audit
public import GraphPuzzles.GoldenIdentity.Audit
public import GraphPuzzles.Planarity.Audit
public import GraphPuzzles.ComplexFlow.Audit
public import GraphPuzzles.SixPoles.Audit
public import GraphPuzzles.EvenCycles.AlgoAssembleAudit
public import GraphPuzzles.EvenCycles.AlgoCycleAudit
public import GraphPuzzles.EvenCycles.AlgoRecAudit
public import GraphPuzzles.EvenCycles.AlgoStepAllAudit
public import GraphPuzzles.EvenCycles.AlgoStepCapAudit
public import GraphPuzzles.EvenCycles.AlgoStepCutAudit
public import GraphPuzzles.EvenCycles.AlgoStepRedAudit
public import GraphPuzzles.EvenCycles.AlgoStepSuppAudit

@[expose] public section

/-! Exact axiom guards for the seven papers collected in `GraphPuzzles.HexagonMathClaims`: each
imported `Audit` module pins every claim of its directory to
`[propext, Classical.choice, Quot.sound]` with `#guard_msgs`. -/
