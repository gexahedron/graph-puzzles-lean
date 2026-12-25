module

public import GraphPuzzles.UniversalFlow.Claims
public import GraphPuzzles.GroupColourings.Claims
public import GraphPuzzles.CompatibleDecompositions.Claims
public import GraphPuzzles.EvenCycles.Claims
public import GraphPuzzles.EvenCycles.AlgoClaims
public import GraphPuzzles.EvenCycles.AlgoFinal
public import GraphPuzzles.FlowPolynomial.Final
public import GraphPuzzles.FourColour.Claims
public import GraphPuzzles.ComplexFlow.Claims
public import GraphPuzzles.SixPoles.Claims

@[expose] public section

/-!
# Checked statements of seven Graph Puzzles papers

One entry point for the formalizations of the following papers; each directory has its own
`Claims.lean` (statements in the paper's numbering), `Audit.lean` (exact axiom guards) and
`README.md` (route, sources, deviations, and what is not formalized).

| Paper | Directory | Headline declarations |
| --- | --- | --- |
| A universal finite set for unit vector flows in `S⁵` | `UniversalFlow/`, `SixFlow/` | `UniversalFlow.Claims.theorem_1_1`, `seymour_six_flow` |
| `ℤ₃ × ℤ₃`-colourings of bridgeless cubic graphs | `GroupColourings/` | `GroupColourings.Claims.theorem_1_1`, `theorem_1_2_*` |
| Compatible circuit decompositions from six spanning trees | `CompatibleDecompositions/` | `CompatibleDecompositions.Claims.theorem_1_1`, `corollary_1_2`, `corollary_1_3` |
| Strong even-cycle decompositions of cubic line graphs | `EvenCycles/` | `EvenCycles.Claims.theorem_1_1`, `corollary_1_2`; Theorem 1.3 `EvenCycles.AlgoFinal.theorem_1_3_signing`, `theorem_1_3_subdivision` |
| Golden inequalities and snark flow polynomials | `FlowPolynomial/`, `GoldenIdentity/`, `Planarity/`, `AK18/` | `FlowPolynomial.Final.theorem_240`, `theorem_golden`, `corollary_conjugate_eq`, `FlowPolynomial.Claims.corollary_336_1680` |
| The complex flow number of the Petersen graph | `ComplexFlow/` | `ComplexFlow.Claims.theorem_1_1_*`, `theorem_6_1`, `corollary_6_2` |
| Non-removable hexagons and the five obstructions (E13) | `SixPoles/` | `SixPoles.Claims.five_obstructions`, `problem79` |

Out of scope: the last sentence of Theorem golden, "the inequality is strict for every snark"
(on the golden-flow-lower page: strict if `G` is not 3-edge-colourable). The paper derives it
from Tait's observation and the four-colour theorem, and given `theorem_golden` it is equivalent
to the four-colour theorem. `FourColour.Claims.golden_strict_of_fourColourMap` proves it from
the four-colour theorem in Gonthier's map form (`FourColourMapStatement`), through Tait's
reduction; the four-colour theorem itself is not formalized here.
-/
