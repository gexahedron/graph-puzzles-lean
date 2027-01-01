# Graph Puzzles in Lean

Lean 4 proofs of results from the [Graph Puzzles](https://gexahedron.github.io/research/)
papers by Nikolay Ulyanov, on cubic graphs, snarks, flows, perfect matchings and circuit covers.

- [Results by paper](#results-by-paper)
- [Conditional results](#conditional-results)
- [Verification programs](#verification-programs)
- [Build and check](#build-and-check)
- [Repository layout](#repository-layout)
- [Related repositories](#related-repositories)

## Results by paper

Results are unconditional unless marked. In the tables:

- **Lean** links a guide that matches the paper's statements to Lean declarations, and the file with the theorems.
- **Independent statement** links a standalone statement of the main results, the solution that
  proves it, and notes on what is covered. The paper version it follows is in brackets.
  *Palomar* links the registry entry, where there is one.

### I. Perfect matchings

| No. | Paper | Result | Lean | Independent statement |
| --- | --- | --- | --- | --- |
| I.2 | [Berge–Fulkerson covers of cycle permutation graphs](https://hexagonmath.org/2612.10000) | Every cycle permutation graph has six perfect matchings covering each edge twice. Version 2 finds a cover with two single-spoke matchings for either chosen odd rim. | [guide](GraphPuzzles/BergeFulkersonPermutation/README.md) · theorems for [v1](GraphPuzzles/BergeFulkersonPermutation/Claims.lean) and [v2](GraphPuzzles/BergeFulkersonPermutation/Unsigned/Claims.lean) | [statement](Palomar/GP12/Challenge.lean) · [solution](Palomar/GP12/Solution.lean) · [scope](Palomar/GP12/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.10000v1)) |

### II. Vector flows

| No. | Paper | Result | Lean | Independent statement |
| --- | --- | --- | --- | --- |
| II.3 | [S⁵-flows on bridgeless graphs](https://hexagonmath.org/2612.04260) | One fixed set of 64 unit vectors in ℝ⁶ gives a flow on every bridgeless graph. Seymour’s six-flow theorem is proved along the way. | [guide](GraphPuzzles/UniversalFlow/README.md) · [theorems](GraphPuzzles/UniversalFlow/Claims.lean) | [statement](Palomar/GP23/Challenge.lean) · [solution](Palomar/GP23/Solution.lean) · [scope](Palomar/GP23/formalization.yaml) ([paper v2](https://hexagonmath.org/2612.04260v2)) · [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2027-01-01-000031&version=1) |

### III. Cycle covers and circuit decompositions

| No. | Paper | Result | Lean | Independent statement |
| --- | --- | --- | --- | --- |
| III.1 | [A Proof of Sabidussi’s Compatibility Conjecture](https://arxiv.org/abs/2607.13225) | Sabidussi’s compatibility conjecture, with four colours. | [guide](GraphPuzzles/README.md#sabidussi-compatibility) · [theorems](GraphPuzzles/Results/Sabidussi.lean) · [PDF](papers/sabidussi/sabidussi_proof.pdf) | [statement](SabidussiChallenge.lean) · [solution](SabidussiSolution.lean) |
| III.2 | [Strong five-cycle double covers](https://hexagonmath.org/2612.04261) | Critical, permutation and colouring-defect-three snarks have five-cycle double covers containing any prescribed circuit, as a whole member or, for defect three, as a component of one. | [guide](papers/strong-five-cdc/README.md) · [theorems](GraphPuzzles/Claims/StrongFiveCycleDoubleCover.lean) | – |
| III.3 | [Oriented five-cycle double covers of snarks with colouring defect three](https://hexagonmath.org/2612.04263) | These snarks have oriented five-cycle double covers containing the hexagonal core of any chosen optimal triple of matchings. | [guide](papers/defect-three-oriented-five/README.md) · [theorems](GraphPuzzles/Claims/OrientedFiveCycleDoubleCover.lean) | – |
| III.4 | [Strong even-cycle decompositions of cubic line graphs](https://hexagonmath.org/2612.02524) | Every subdivision, with an even number of edges, of the line graph of a connected bridgeless loopless cubic graph splits into even cycles. | [guide](GraphPuzzles/EvenCycles/README.md) · [theorems](GraphPuzzles/EvenCycles/Claims.lean) | [statement](Palomar/GP34/Challenge.lean) · [solution](Palomar/GP34/Solution.lean) · [scope](Palomar/GP34/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.02524v1)) · [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2027-01-01-000083&version=1) |
| III.5 | [Compatible circuit decompositions from 6 spanning trees](https://hexagonmath.org/2612.06116) | An Eulerian graph with six edge-disjoint spanning trees has a circuit decomposition avoiding any prescribed transitions. | [guide](GraphPuzzles/CompatibleDecompositions/README.md) · [theorems](GraphPuzzles/CompatibleDecompositions/Claims.lean) | [statement](Palomar/GP35/Challenge.lean) · [solution](Palomar/GP35/Solution.lean) · [scope](Palomar/GP35/formalization.yaml) ([paper v2](https://hexagonmath.org/2612.06116v2)) · [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2027-01-01-000084&version=1) |

### IV. Structure of snarks

| No. | Paper | Result | Lean | Independent statement |
| --- | --- | --- | --- | --- |
| IV.1 | [Factorisations of hypohamiltonian and permutation snarks](https://hexagonmath.org/2610.00370) | Splitting along cycle-separating 4-edge cuts gives a unique multiset of factors in each class and in their intersection. | [guide](papers/factorisations/README.md) · [theorems](GraphPuzzles/Claims/SnarkFactorisation.lean) | [statement](Palomar/GP41/Challenge.lean) · [solution](Palomar/GP41/Solution.lean) · [scope](Palomar/GP41/formalization.yaml) ([paper v1](https://hexagonmath.org/2610.00370v1)) · [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2027-01-01-000085&version=1) |
| IV.2 | [Four perfect matchings for snarks with a 2-circuit 2-factor](https://hexagonmath.org/2612.00832) | Every such snark except the Petersen graph is covered by four perfect matchings, one of them the complement of the 2-factor. | [guide](papers/two-circuit-four-matchings/README.md) · [theorems](GraphPuzzles/Claims/TwoCircuitFourMatchings.lean) | [statement](Palomar/GP42/Challenge.lean) · [solution](Palomar/GP42/Solution.lean) · [scope](Palomar/GP42/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.00832v1)) · [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2027-01-01-000086&version=1) |
| IV.3 | [Unrealisable colour sets of cubic 6-poles and non-removable hexagons in snarks](https://hexagonmath.org/2612.00727) | Five colour sets that no cubic 6-pole realises, and an answer to Problem 7.9 on non-removable hexagons. | [guide](GraphPuzzles/SixPoles/README.md) · [theorems](GraphPuzzles/SixPoles/Claims.lean) | [statement](Palomar/GP43/Challenge.lean) · [solution](Palomar/GP43/Solution.lean) · [scope](Palomar/GP43/formalization.yaml) ([paper v2](https://hexagonmath.org/2612.00727v2)) |
| IV.5 | [The Petersen graph is the only 2-connected primitive snark](https://hexagonmath.org/2612.07963) | The theorem in the title. *Conditional, see below.* | [guide](GraphPuzzles/PrimitiveSnark/README.md) · [theorems](GraphPuzzles/PrimitiveSnark/Claims.lean) | – |
| IV.7 | [Removable circuits in cycle permutation graphs and minimal contra pairs](https://hexagonmath.org/2612.09123) | A cycle permutation graph has a removable circuit unless it is the Petersen graph. Minimal contra pairs with weights 1 and 2 are classified. | [guide](GraphPuzzles/RemovableCircuits/README.md) · [theorems](GraphPuzzles/RemovableCircuits/Claims.lean) | [statement](Palomar/GP47/Challenge.lean) · [solution](Palomar/GP47/Solution.lean) · [scope](Palomar/GP47/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.09123v1)) |
| IV.8 | [Pfaffian orientations of cycle permutation graphs](https://hexagonmath.org/2612.10532) | Every Pfaffian cycle permutation graph is 3-edge-colourable. *Conditional, see below.* | [guide](GraphPuzzles/PfaffianPermutation/README.md) · [theorems](GraphPuzzles/PfaffianPermutation/Claims.lean) | – |
| IV.9 | [Frank number and bipartizing matchings of cycle permutation graphs](https://hexagonmath.org/2612.10671) | Every cycle permutation graph except the Petersen graph has Frank number two and a bipartizing matching. For permutation snarks both can be chosen together. | [guide](GraphPuzzles/FrankPermutation/README.md) · [theorems](GraphPuzzles/FrankPermutation/Claims.lean) | [statement](Palomar/GP49/Challenge.lean) · [solution](Palomar/GP49/Solution.lean) · [scope](Palomar/GP49/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.10671v1)) |
| IV.10 | [Frank number of non-strong snarks](https://hexagonmath.org/2612.10681) | Every non-strong snark except the Petersen graph has Frank number two. *Conditional, see below.* | [guide](GraphPuzzles/FrankNonStrong/README.md) · [theorems](GraphPuzzles/FrankNonStrong/Claims.lean) | – |

### V. Flows and colourings

| No. | Paper | Result | Lean | Independent statement |
| --- | --- | --- | --- | --- |
| V.2 | [The complex flow number of the Petersen graph](https://hexagonmath.org/2612.01302) | The exact value, the optimal flows up to symmetry, and the effect of expanding vertices to triangles. | [guide](GraphPuzzles/ComplexFlow/README.md) · [theorems](GraphPuzzles/ComplexFlow/Claims.lean) | [statement](Palomar/GP52/Challenge.lean) · [solution](Palomar/GP52/Solution.lean) · [scope](Palomar/GP52/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.01302v1)) |
| V.3 | [Proper ℤ₃ × ℤ₃-colourings of bridgeless cubic graphs](https://hexagonmath.org/2612.03568) | Every bridgeless cubic graph has such a colouring. | [guide](GraphPuzzles/GroupColourings/README.md) · [theorems](GraphPuzzles/GroupColourings/Claims.lean) | [statement](Palomar/GP53/Challenge.lean) · [solution](Palomar/GP53/Solution.lean) · [scope](Palomar/GP53/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.03568v1)) |
| V.4 | [The lower golden inequality and sharp divisibility for cubic flow polynomials](https://hexagonmath.org/2612.04783) | The lower golden inequality, its equality case for planar graphs, and the divisibility results. *Partly conditional, see below.* | [guide](GraphPuzzles/FlowPolynomial/README.md) · [theorems](GraphPuzzles/FlowPolynomial/Final.lean) | [statement](Palomar/GP54/Challenge.lean) · [solution](Palomar/GP54/Solution.lean) · [scope](Palomar/GP54/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.04783v1)) |
| V.6 | [Nowhere-zero 5-flows on cubic graphs of weak oddness at most 4](https://hexagonmath.org/2612.09768) | Every bridgeless cubic graph of weak oddness at most 4 has a nowhere-zero 5-flow. | [guide](GraphPuzzles/FiveFlowOddness/README.md) · [theorems](GraphPuzzles/FiveFlowOddness/Claims.lean) | [statement](Palomar/GP56/Challenge.lean) · [solution](Palomar/GP56/Solution.lean) · [scope](Palomar/GP56/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.09768v1)) |
| V.7 | [Signed cubic graphs with flow number 6 and circular flow number close to 4](https://hexagonmath.org/2612.10593) | Counterexamples to two conjectures of Kompišová and Máčajová, also with large girth. *Partly conditional, see below.* | [guide](GraphPuzzles/SignedFlowSix/README.md) · [theorems](GraphPuzzles/SignedFlowSix/Claims.lean) | – |
| V.8 | [Nowhere-zero 5-flows on signed permutation snarks](https://hexagonmath.org/2612.10946) | Flow-admissible signed permutation snarks have nowhere-zero 5-flows, with one exception up to switching and isomorphism: a signed Petersen graph. | [guide](GraphPuzzles/SignedPermutationSnarks/README.md) · [theorems](GraphPuzzles/SignedPermutationSnarks/Claims.lean) | [statement](Palomar/GP58/Challenge.lean) · [solution](Palomar/GP58/Solution.lean) · [scope](Palomar/GP58/formalization.yaml) ([paper v1](https://hexagonmath.org/2612.10946v1)) |
| V.9 | [Circular flow numbers of permutation snarks](https://hexagonmath.org/2612.11619) | Every cycle permutation graph except the Petersen graph has a circular 9/2-flow, and the bound is sharp. | [guide](GraphPuzzles/NineHalves/README.md) · [theorems](GraphPuzzles/NineHalves/Claims.lean) | [statement](Palomar/GP59/Challenge.lean) · [solution](Palomar/GP59/Solution.lean) · [scope](Palomar/GP59/formalization.yaml) ([paper v2](https://hexagonmath.org/2612.11619v2)) |

### Cycle double covers

The library also proves that every finite bridgeless multigraph has a
[cycle double cover](GraphPuzzles/CycleCovers/General/README.md). This builds on
[OpenAI's formalization](https://github.com/openai/cdc-lean), through a
[port to the current Lean version](https://github.com/gexahedron/cdc-lean).

## Conditional results

These theorems take the listed inputs as explicit hypotheses. Lean does not prove the inputs.

| Paper | Input | What needs it |
| --- | --- | --- |
| IV.5 | The [census of small snarks](GraphPuzzles/PrimitiveSnark/README.md#the-one-input-the-census-of-small-snarks) | The main theorem and its corollary |
| IV.8 | [Five finite computations](GraphPuzzles/PfaffianPermutation/README.md#the-five-computations), evaluated by compiled Lean code | The main theorem |
| IV.10 | The published census of snarks up to 36 vertices and one finite computation ([details](GraphPuzzles/FrankNonStrong/README.md#the-two-inputs)) | The main theorem |
| V.4 | The four-colour theorem | Only strict inequality for graphs that are not 3-edge-colourable |
| V.7 | The [six-flow theorem](https://arxiv.org/abs/2612.40142) of Han, Li, Lu and Luo for signed graphs | Only the upper bound in Theorem 1.5 |

The linear running times in IV.9 are proved in the paper only.

## Verification programs

| Paper | Programs | Role |
| --- | --- | --- |
| I.2 | [papers/gp12](papers/gp12/README.md) | Reproduce the finite calculation and examples. The Lean proof does not use them. |
| IV.8 | [papers/gp48](papers/gp48/README.md) | Evaluate the five computations, with separate C++ and Python checks. |
| IV.10 | [papers/gp410](papers/gp410/README.md) | Evaluate the interval lemma in Lean and in C++. |
| IV.11 | [papers/gp411](papers/gp411/README.md) | Carry out the seven finite checks of [Orientable 2-bisections of snarks of oddness 2](https://hexagonmath.org/2612.10690). This paper has no Lean proof. |
| V.9 | [papers/gp59](papers/gp59/README.md) | Reproduce the tables. The Lean proof does not use them. |

## Build and check

The project uses Lean and Mathlib 4.37.1. From the repository root:

```sh
lake exe cache get
lake build
```

To use the results, import `GraphPuzzles`, or a single module from the
[formalization guide](GraphPuzzles/README.md).

To check the axioms of the recorded theorems:

```sh
lake build GraphPuzzles.Audit
```

The only axioms allowed are `propext`, `Classical.choice` and `Quot.sound`.
The [verification guide](VERIFICATION.md) covers the remaining checks, including how to
compare each solution with its independent statement.

## Repository layout

| Path | Contents |
| --- | --- |
| [GraphPuzzles/](GraphPuzzles/README.md) | The library: definitions, proofs and a guide for each topic |
| [Palomar/](Palomar) | Independent statements and solutions, one folder per paper (`GP47` is IV.7) |
| [papers/](papers) | Verification programs, and sources or PDFs of some papers |
| [checks/](checks) | Short files that check individual statements |
| [comparator/](comparator) | Comparison settings for III.1 |
| [RELEASE_NOTES.md](RELEASE_NOTES.md) | Changes between releases |

## Related repositories

| Repository | Contents |
| --- | --- |
| [unit-vector-flows-lean](https://github.com/gexahedron/unit-vector-flows-lean) | II.2, S²-flows on bridgeless graphs |
| [sabidussi-lean](https://github.com/gexahedron/sabidussi-lean) | III.1, the original standalone proof |
| [faithful-unit-distance-lean](https://github.com/gexahedron/faithful-unit-distance-lean) | V.5, faithful unit-distance drawings of subcubic graphs |
| [eppdc-lean](https://github.com/gexahedron/eppdc-lean) | VIII.1, Eulerian perfect path double covers |

## Citation and licence

Cite the relevant paper for a mathematical result, and [CITATION.cff](CITATION.cff) for the software.
The code is under the [Apache License 2.0](LICENSE). Several program folders in
[papers/](papers) have their own licence, stated in their READMEs.
