# Graph Puzzles in Lean

This library formalizes results on cubic graphs, snarks, flows, matchings and circuit covers.
Import `GraphPuzzles` for the results or use the individual modules in the
[formalization guide](GraphPuzzles/README.md).

## Paper comparisons

Each paper has a standalone statement, a proved solution and its own Comparator
configuration. The [verification guide](VERIFICATION.md) explains how to check them.
The paper links identify the versions used for the statements.

| Paper | Formalization | Comparison |
| --- | --- | --- |
| [I.2 · Berge–Fulkerson covers of cycle permutation graphs](https://hexagonmath.org/2612.10000v1) | [Proofs](GraphPuzzles/BergeFulkersonPermutation/Claims.lean) | [Statement](Palomar/GP12/Challenge.lean) · [Solution](Palomar/GP12/Solution.lean) · [Scope](Palomar/GP12/formalization.yaml) |
| [II.3 · S⁵-flows on bridgeless graphs](https://hexagonmath.org/2612.04260v2) | [Proofs](GraphPuzzles/UniversalFlow/Claims.lean) | [Statement](Palomar/GP23/Challenge.lean) · [Solution](Palomar/GP23/Solution.lean) · [Scope](Palomar/GP23/formalization.yaml) |
| [III.4 · Strong even-cycle decompositions of cubic line graphs](https://hexagonmath.org/2612.02524v1) | [Proofs](GraphPuzzles/EvenCycles/Claims.lean) | [Statement](Palomar/GP34/Challenge.lean) · [Solution](Palomar/GP34/Solution.lean) · [Scope](Palomar/GP34/formalization.yaml) |
| [III.5 · Compatible circuit decompositions from six spanning trees](https://hexagonmath.org/2612.06116v2) | [Proofs](GraphPuzzles/CompatibleDecompositions/Claims.lean) | [Statement](Palomar/GP35/Challenge.lean) · [Solution](Palomar/GP35/Solution.lean) · [Scope](Palomar/GP35/formalization.yaml) |
| [IV.1 · Factorisations of hypohamiltonian and permutation snarks](https://hexagonmath.org/2610.00370v1) | [Proofs](GraphPuzzles/Claims/SnarkFactorisation.lean) | [Statement](Palomar/GP41/Challenge.lean) · [Solution](Palomar/GP41/Solution.lean) · [Scope](Palomar/GP41/formalization.yaml) |
| [IV.2 · Four perfect matchings for snarks with a two-circuit 2-factor](https://hexagonmath.org/2612.00832v1) | [Proofs](GraphPuzzles/Claims/TwoCircuitFourMatchings.lean) | [Statement](Palomar/GP42/Challenge.lean) · [Solution](Palomar/GP42/Solution.lean) · [Scope](Palomar/GP42/formalization.yaml) |
| [IV.3 · Non-removable hexagons](https://hexagonmath.org/2612.00727v2) | [Proofs](GraphPuzzles/SixPoles/Claims.lean) | [Statement](Palomar/GP43/Challenge.lean) · [Solution](Palomar/GP43/Solution.lean) · [Scope](Palomar/GP43/formalization.yaml) |
| [IV.7 · Removable circuits in cycle permutation graphs and minimal contra pairs](https://hexagonmath.org/2612.09123v1) | [Proofs](GraphPuzzles/RemovableCircuits/Claims.lean) | [Statement](Palomar/GP47/Challenge.lean) · [Solution](Palomar/GP47/Solution.lean) · [Scope](Palomar/GP47/formalization.yaml) |
| [IV.9 · Frank number and bipartizing matchings of cycle permutation graphs](https://hexagonmath.org/2612.10671v1) | [Proofs](GraphPuzzles/FrankPermutation/Claims.lean) | [Statement](Palomar/GP49/Challenge.lean) · [Solution](Palomar/GP49/Solution.lean) · [Scope](Palomar/GP49/formalization.yaml) |
| [V.2 · The complex flow number of the Petersen graph](https://hexagonmath.org/2612.01302v1) | [Proofs](GraphPuzzles/ComplexFlow/Claims.lean) | [Statement](Palomar/GP52/Challenge.lean) · [Solution](Palomar/GP52/Solution.lean) · [Scope](Palomar/GP52/formalization.yaml) |
| [V.3 · ℤ₃ × ℤ₃-colourings of bridgeless cubic graphs](https://hexagonmath.org/2612.03568v1) | [Proofs](GraphPuzzles/GroupColourings/Claims.lean) | [Statement](Palomar/GP53/Challenge.lean) · [Solution](Palomar/GP53/Solution.lean) · [Scope](Palomar/GP53/formalization.yaml) |
| [V.4 · Golden inequalities and snark flow polynomials](https://hexagonmath.org/2612.04783v1) | [Proofs](GraphPuzzles/FlowPolynomial/Final.lean) | [Statement](Palomar/GP54/Challenge.lean) · [Solution](Palomar/GP54/Solution.lean) · [Scope](Palomar/GP54/formalization.yaml) |
| [V.6 · Nowhere-zero 5-flows on cubic graphs of weak oddness at most 4](https://hexagonmath.org/2612.09768v1) | [Proofs](GraphPuzzles/FiveFlowOddness/Claims.lean) | [Statement](Palomar/GP56/Challenge.lean) · [Solution](Palomar/GP56/Solution.lean) · [Scope](Palomar/GP56/formalization.yaml) |
| [V.8 · Nowhere-zero 5-flows on signed permutation snarks](https://hexagonmath.org/2612.10946v1) | [Proofs](GraphPuzzles/SignedPermutationSnarks/Claims.lean) | [Statement](Palomar/GP58/Challenge.lean) · [Solution](Palomar/GP58/Solution.lean) · [Scope](Palomar/GP58/formalization.yaml) |
| [V.9 · Circular flow numbers of permutation snarks, v2](https://hexagonmath.org/2612.11619v2) | [Proofs](GraphPuzzles/NineHalves/Claims.lean) | [Statement](Palomar/GP59/Challenge.lean) · [Solution](Palomar/GP59/Solution.lean) · [Scope](Palomar/GP59/formalization.yaml) |

For V.4 the lower golden inequality and its planar equality criterion are unconditional.
The implication from non-three-edge-colourability to strictness takes the four-colour
theorem as an explicit hypothesis.

## Frank number

[IV.9 · Frank number and bipartizing matchings of cycle permutation graphs](GraphPuzzles/FrankPermutation/README.md)
proves the Frank number and matching results and their joint version for permutation
snarks. The linear running times are proved in the paper only.

[IV.10 · Frank number of non-strong snarks](GraphPuzzles/FrankNonStrong/README.md)
uses the published census through order 36 and one separately evaluated finite
computation. The [Lean driver and C++17 program](papers/gp410/) check the interval lemma.

## Computer-assisted results

[IV.8 · Pfaffian orientations of cycle permutation graphs](GraphPuzzles/PfaffianPermutation/README.md)
proves that every Pfaffian cycle permutation graph is 3-edge-colourable.
The Lean proof takes five finite computations as explicit hypotheses.
[Programs and replay instructions](papers/gp48/README.md) include their compiled Lean
evaluation and the independent C++ and Python checks.

[IV.11 · Orientable 2-bisections of snarks of oddness 2](papers/gp411/)
provides the Python and C++17 programs, instructions and expected counts for all
seven finite checks. No Lean proof is claimed for this paper.

## Signed cubic graphs

[V.7 · Signed cubic graphs with flow number 6 and circular flow number close to 4](GraphPuzzles/SignedFlowSix/README.md)
gives counterexamples to both conjectures of Kompišová and Máčajová.
[The formal statements](GraphPuzzles/SignedFlowSix/Claims.lean) include the large-girth
construction and the count of irreducible examples. Only the upper bound for
the supremum uses the six-flow theorem of Han, Li, Lu and Luo as a premise.

[V.8 · Nowhere-zero 5-flows on signed permutation snarks](GraphPuzzles/SignedPermutationSnarks/README.md)
classifies the exception up to switching and isomorphism. The proof includes both
flow numbers of the exceptional signed Petersen graph and the gap bound for all
flow-admissible signed permutation snarks.

## Circular flow numbers

[V.9 · Circular flow numbers of permutation snarks](GraphPuzzles/NineHalves/README.md)
proves that every cycle permutation graph except the Petersen graph admits a
circular 9/2-flow. The Lean proof also checks an 18-vertex example attaining
the bound and excludes 14/3 as a circular flow number throughout the class.

## Further results

- [Sabidussi’s compatibility conjecture with four colours](papers/sabidussi/sabidussi_proof.pdf)
- [Cycle double covers for bridgeless multigraphs](GraphPuzzles/CycleCovers/General/README.md), using [OpenAI’s proof](https://github.com/openai/cdc-lean)
- [Strong five-cycle double covers](papers/strong-five-cdc/strong_five_cycle_double_covers.pdf)
- [Oriented five-cycle double covers for snarks of colouring defect three](papers/defect-three-oriented-five/defect3_oriented_5cdc.pdf)

The source code is available under the [Apache License 2.0](LICENSE).
