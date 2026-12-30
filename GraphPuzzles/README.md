# Formalization guide

This page describes the mathematical statements, their Lean entry points,
the source layout, and how to build and check the proofs.

## Results and entry points

| Result | Entry point |
| --- | --- |
| Sabidussi's compatibility conjecture with 4 colours | `GraphPuzzles.Results.Sabidussi` |
| Cycle double covers of finite bridgeless graphs | `GraphPuzzles.Results.CycleDoubleCover` |
| Strong 5-cycle double covers for critical, permutation and colouring-defect-three snarks | `GraphPuzzles.Results.StrongFiveCycleDoubleCover` |
| Unique factorisations of hypohamiltonian, permutation and hypohamiltonian permutation snarks | `GraphPuzzles.Results.SnarkFactorisation` |
| Four perfect matchings for snarks with a two-circuit 2-factor | `GraphPuzzles.Results.TwoCircuitFourMatchings` |
| Oriented five-cycle double covers of colouring-defect-three snarks, containing each optimal triple's core | `GraphPuzzles.Results.OrientedFiveCycleDoubleCover` |
| Seven further papers on flows, colourings, decompositions and hexagons | [GraphPuzzles.HexagonMathClaims](HexagonMathClaims.lean) |
| The Petersen graph is the only 2-connected primitive snark, given the census of small snarks | [GraphPuzzles.PrimitiveSnark.Claims](PrimitiveSnark/Claims.lean) |
| Removable circuits and the classification of minimal contra pairs | [GraphPuzzles.RemovableCircuits.Claims](RemovableCircuits/Claims.lean) |
| Berge–Fulkerson covers of cycle permutation graphs and spoke patterns on an odd rim | [GraphPuzzles.BergeFulkersonPermutation.Claims](BergeFulkersonPermutation/Claims.lean) |
| Nowhere-zero 5-flows on bridgeless cubic graphs of weak oddness at most four | [GraphPuzzles.FiveFlowOddness.Claims](FiveFlowOddness/Claims.lean) |
| Pfaffian cycle permutation graphs are 3-edge-colourable, given five Boolean checks | [GraphPuzzles.PfaffianPermutation.Claims](PfaffianPermutation/Claims.lean) |
| Signed cubic graphs with flow number 6 and circular flow number approaching 4 | [GraphPuzzles.SignedFlowSix.Claims](SignedFlowSix/Claims.lean) |
| Frank number and bipartizing matchings of cycle permutation graphs | [GraphPuzzles.FrankPermutation.Claims](FrankPermutation/Claims.lean) |
| Frank number of non-strong snarks | [GraphPuzzles.FrankNonStrong.Claims](FrankNonStrong/Claims.lean) |
| Nowhere-zero 5-flows on signed permutation snarks | [GraphPuzzles.SignedPermutationSnarks.Claims](SignedPermutationSnarks/Claims.lean) |
| Sharp 9/2 bound for cycle permutation graphs other than the Petersen graph | [GraphPuzzles.NineHalves.Claims](NineHalves/Claims.lean) |

The [paper index](../README.md) links the individual statements and solutions.

Import `GraphPuzzles` for the results together, or import one of the entry
points above. The declarations share the `GraphPuzzles` namespace.

## Sabidussi compatibility

The headline declaration is `GraphPuzzles.LoopMultigraph.sabidussi_theorem`.
Its strengthened colouring conclusion and compatible decomposition use
ordinary nonempty, connected, 2-regular circuits. The dominating-circuit
corollary supplies a five-cycle double cover with the prescribed circuit as
an entire layer.

The [paper](../papers/sabidussi/sabidussi_proof.pdf) accompanies the proof.
The PDF is kept under `papers/sabidussi/`. The original
[sabidussi-lean repository](https://github.com/gexahedron/sabidussi-lean)
remains available independently; this project uses the `GraphPuzzles` module
paths.

## Cycle double covers

The declaration `GraphPuzzles.LoopMultigraph.exists_ordinaryCycleDoubleCover`
covers loops, parallel edges, isolated vertices, disconnected graphs and the
empty graph. Its list retains repeated circuit occurrences and covers each
edge exactly twice. The eight-layer result permits empty or disconnected
layers; decomposing those layers may produce more than eight ordinary
circuits.

The proof uses the pinned
[OpenAI formalization](https://github.com/openai/cdc-lean/tree/577e9d9ea326d520f80672ee69b830bf1d513df5).
This project supplies the bridge to its graph representation, restores loops,
and decomposes the cover into ordinary circuits. The upstream source and
attribution remain in the dependency.

## Strong five-cycle double covers

The [paper](../papers/strong-five-cdc/strong_five_cycle_double_covers.pdf)
and its [exact TeX source](../papers/strong-five-cdc/strong_five_cycle_double_covers.tex)
accompany the proofs. Critical and permutation cubic graphs admit every
prescribed circuit as an **entire member** of a five-cover. For numerical
colouring defect three, the prescribed circuit is a **component** of a
member. The proof constructs the hexagonal core from the numerical defect
hypothesis.

Import `GraphPuzzles.Results.StrongFiveCycleDoubleCover` for the underlying
proofs or `GraphPuzzles.Claims.StrongFiveCycleDoubleCover` for the paper
statements. The [paper-to-Lean guide](../papers/strong-five-cdc/README.md)
lists the theorem names, hypotheses and conventions.
These proof sources and paper files are retained unchanged.

The extension proof is in `CycleCovers/CircuitExtension{,Corollaries,Exact}.lean`.
`CycleCovers/TwoCircuitFactor.lean` constructs the permutation-graph colouring;
`CycleCovers/StrongFive.lean` supplies the critical and permutation conclusions.
`DefectThree/StrongFive.lean` combines the optimal matching triple and hexagon
construction to obtain the numerical defect-three conclusion.

`CycleCovers/StrongProperties.lean` defines strong containment.
`CycleCovers/CoverTransportBasic.lean` transports ordinary covers through
vertex and edge relabelling and endpoint reversals.

## Snark factorisations

The [paper](../papers/factorisations/unique_factorisation_snarks.pdf) and its
[TeX source](../papers/factorisations/unique_factorisation_snarks.tex) accompany
proofs of unique factorisation for hypohamiltonian snarks, permutation snarks
and their intersection. Decompositions use cycle-separating four-edge cuts.
Terminal factors are cyclically five-edge-connected and remain in the
original class. Uniqueness compares multisets up to graph isomorphism,
including repeated isomorphism types.

Import `GraphPuzzles.Results.SnarkFactorisation` for the proofs or
`GraphPuzzles.Claims.SnarkFactorisation` for the combined paper statements.
The [paper-to-Lean guide](../papers/factorisations/README.md) lists the
statements, intermediate closure proofs and the formalization scope.
The permutation theorem proves its class hypotheses directly; it does not
assume the conjecture that permutation snarks are bicritical.

`Factorization/FactorChain.lean` proves abstract multiset uniqueness;
`Factorization/FactorMain.lean` applies it to a good class of finite graphs.
The `Hypohamiltonian/` and `Permutation/` subdirectories prove the class
instances and descent lemmas. The `Diamond/` subdirectory proves the
commuting refinements used by the atom argument. Bicritical factorisation
and its local structural lemmas are included as prerequisites.

## Four perfect matchings

The [paper](../papers/two-circuit-four-matchings/two_circuit_four_perfect_matchings.pdf)
and [standalone TeX source](../papers/two-circuit-four-matchings/two_circuit_four_perfect_matchings.tex)
prove that a snark other than the Petersen graph, with a 2-factor consisting
of two circuits, has a cover by four perfect matchings. The cover includes
the matching complementary to the specified factor. Chords are allowed;
the result includes permutation snarks. The perfect matching index is
exactly four.

Import `GraphPuzzles.Claims.TwoCircuitFourMatchings` for the prescribed-cover,
exact-index and permutation statements. The
[paper-to-Lean guide](../papers/two-circuit-four-matchings/README.md) maps the
paper's results and hypotheses to declarations.

`Matching/FourCover.lean` constructs the odd-path reduction and lifts the
cover back to the original graph. `Cuts/SeparatingCut.lean` proves that the
cross-spoke cut is separating. `Matching/KMTheorem.lean` assembles the final
proof. Both mathematical ingredients are proved in Lean:
`Poles/ThreePoleTransfer.lean` supplies Karabáš–Máčajová's Hamiltonian
three-pole theorem, and `Bricks/CamposLucchesi.lean` supplies the separating-cut
theorem. Their reviewed prerequisites include Tutte's theorem via Mathlib,
Edmonds' rational matching polytope, matching-covered graphs, tight cuts,
near-bricks, odd ears, reductions and the Petersen exception.

## Oriented five-cycle double covers

The [paper](../papers/defect-three-oriented-five/defect3_oriented_5cdc.pdf)
and its [TeX source](../papers/defect-three-oriented-five/defect3_oriented_5cdc.tex)
prove that every optimal matching triple in a snark of colouring defect three
has an oriented five-cycle double cover containing the triple's entire
hexagonal core as one indexed member. Each member is a directed even
subgraph and may be disconnected. Every edge belongs to exactly two members,
with opposite directions.

Import `GraphPuzzles.Claims.OrientedFiveCycleDoubleCover` for the exact paper
statement, the numerical existence statement and the structural hexagonal-core
version. The [paper-to-Lean guide](../papers/defect-three-oriented-five/README.md)
explains the hypotheses and maps the construction to its declarations.

`DefectThree/OrientedFive.lean` retains the chosen optimal triple's core
through extraction and endpoint relabelling. `DefectThree/HexagonOrientation.lean`
constructs the three auxiliary orientations using binary orientation parity
and a Kempe-colouring obstruction. `CycleCovers/OrientedCover.lean` proves
the ordered-pair criterion and verifies the sign-word table and both vertex
balance cases. `CycleCovers/OrientedProperties.lean` and
`CycleCovers/OrientedTransport.lean` supply forgetful and relabelling operations.

## Graph model and source layout

The graph model allows labelled parallel edges and loops; each loop
contributes two incidences to degree. Vertices and edges have independent
types. `Graph/Model.lean` contains the trusted graph and circuit data.
The factorisation proofs also use `FinGraph`, which represents finite
labelled graphs and multipoles by finite sets of natural-number labels.
Its Hamilton cycles, proper colourings, cuts, completions and isomorphisms
are defined in `FinGraph/`.

| Directory | Contents |
| --- | --- |
| `Core/` | Four-colour algebra, local patterns, parity, balancing, cyclic words and finite counting |
| `Graph/` | Endpoint graph model, boundaries, connectivity, bridgelessness, relabelling and the cyclic-word bridge |
| `Circuits/` | Ordinary circuits, Euler traversals and parity colourings |
| `CycleCovers/` | Dominating-circuit covers, exact circuit extension, strong and oriented five-covers, and the general CDC bridge |
| `DefectThree/` | Matching triples, hexagonal core extraction, auxiliary orientations, and strong and oriented five-covers |
| `FinGraph/` | Finite graphs, multipoles, colourings, Hamilton cycles, completions and isomorphisms |
| `Poles/` | Hamiltonian three-poles, their four-covers, and Kempe-walk colourings |
| `Matching/` | Perfect matchings, Tutte bridge, rational matching polytope and four-cover assembly |
| `Bricks/`, `Cuts/`, `Ears/`, `Reduction/`, `Petersen/` | Reviewed matching-theory prerequisites for Campos–Lucchesi |
| `Factorization/` | Atom and diamond arguments, class closure and unique terminal factors |
| `RemovableCircuits/` | Displays, prisms and weighted circuit covers in [Graph Puzzles IV.7](RemovableCircuits/README.md) |
| `BergeFulkersonPermutation/` | Six perfect matchings covering every edge twice in [Graph Puzzles I.2](BergeFulkersonPermutation/README.md) |
| `FiveFlowOddness/` | Weak oddness, cyclic cuts and integer 5-flows in [Graph Puzzles V.6](FiveFlowOddness/README.md) |
| `PrimitiveSnark/` | Junctions, reductions and decompositions of snarks; Graph Puzzles IV.5 ([guide](PrimitiveSnark/README.md)) |
| `Results/` | Imports for the mathematical results |
| `Claims/` | Statements with explicit graph hypotheses and conclusions |

## Build and verify

Lean and Mathlib are at `v4.37.1`. The Mathlib revision is
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
The [CDC port](https://github.com/gexahedron/cdc-lean/tree/8d3633d799400c4a2e0c2ae4366e533f60966a15)
is pinned in the same manifest.

See the [verification guide](../VERIFICATION.md) for the full build, individual
statements and exact axiom checks. The production library has no proof holes.
The separate Comparator challenges use deliberate placeholders to specify
the claims independently of the solutions.

## Licensing and citation

Code is licensed under [Apache-2.0](../LICENSE). Cite the individual papers
for their mathematical results; `CITATION.cff` describes the software.
