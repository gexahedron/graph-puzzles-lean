# Nowhere-zero 5-flows on signed permutation snarks (Graph Puzzles V.8)

Lean formalization of *Graph Puzzles V.8-preview: Nowhere-zero 5-flows on signed permutation
snarks*.

```
lake exe cache get
lake --wfail build GraphPuzzles.SignedPermutationSnarks.Audit
```

`Audit.lean` checks with `#guard_msgs` that every claim below depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `axiom` or `native_decide` is used.

Corollary 1.3 uses the Petersen instance of Theorem 5 of Kompišová and Máčajová
(*Flow number and circular flow number of signed cubic graphs*, Discrete Math. 345
(2022) 112917). [PetersenNumbers.lean](PetersenNumbers.lean) proves both values
in Lean. The fifteen absolute edge values are the distances between six points on
a line. Separation by at least one forces diameter at least five, and the integers
from zero through five give an attaining flow. All claims below are now proved
from the stated graph and signature hypotheses.

## The claims (`Claims.lean`, namespace `GraphPuzzles.SignedPermutationSnarks.Claims`)

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.2 | `theorem_1_2` | a flow-admissible signed cubic graph without loops, with a display and without a proper 3-edge-colouring has a nowhere-zero 5-flow or is isomorphic after switching to `P^σ` |
| Corollary 1.3 | `corollary_1_3` | such a signed graph has `Φ - Φ_c ≤ 1` |
| Theorem 1.4 | `theorem_1_4` | the conclusion of Theorem 1.2 for cyclically 5-edge-connected cubic graphs with a display of odd length |
| Proposition 2.4 | `proposition_2_4` | both rims negative: a nowhere-zero integer 4-flow |
| Proposition 2.5 | `proposition_2_5` | both rims positive: a closed current system |
| Proposition 2.6 | `proposition_2_6` | rims of opposite signs and at least three breaks: a closed current system, or the exceptional display of length 5 |
| Lemma 2.7 | `lemma_2_7` | a nowhere-zero `𝔽₅`-flow lifts to a nowhere-zero integer 5-flow |
| Lemma 7.2 | `lemma_7_2` | the base of the induction (length 3) |
| Lemma 7.6 | `lemma_7_6` | a standard replacement with more than one break |
| Proposition 8.1 | `proposition_8_1` | a doubly odd interval |
| Proposition 10.3 | `proposition_10_3` | the closed current system for exactly three breaks. The proof rules out failure of every test. |
| Proposition 11.1 | `proposition_11_1` | at least five breaks |
| Lemmas 2.3 (a), 2.8, 2.9, 3.1, 4.1, 4.2, 7.1 | `lemma_2_3_a`, `lemma_2_8`, `lemma_2_9`, `lemma_3_1`, `lemma_4_1`, `lemma_4_2`, `lemma_7_1` | the tools; their statements are spelled out in `Statements.lean` |

## Model (`Defs.lean`, `DefsInduction.lean`)

* Signed graphs, flows, switching and the flow numbers are those of
  `GraphPuzzles.SignedFlowSix` (`SG`, `HasNZFlow`, `FlowAdmissible`, `IsFlowNumber`,
  `IsCircularFlowNumber`, `SwitchIso`). A display is `RemovableCircuits.Display`: two disjoint
  induced circuits that cover the vertices.
* `Loopless`, `Uncolourable` (no proper 3-edge-colouring), `IsCyc5`, the signed Petersen graph
  `pSigma` and `IsPSigma S := SwitchIso S pSigma`.
* `IsFlowIn`: flows with contributions in a commutative ring; `HasF5Flow`, `HasIntFlow`.
* The model display `model π neg` on the cycle permutation graph `permGraph π` with a
  signature `neg`; `RimNeg`, `InCutForm`, `closingSign`.
* A strip `Strip ι` is a pair of rows `α`, `β` of the same labels with ratios `ρ i = ±1`.
  Ranks are counted from `0`. `IsCS x y` is a current system, `Extends a a' b b'` the extension
  of a quadruple, and `Closed εA εB` a current system with `x₀ = ε_A xₙ`, `y₀ = ε_B yₙ`; for the
  strip of a signed display in cut form this is a nowhere-zero `𝔽₅`-flow.
* Blocks and common intervals (`IsBlockAt`, `IsCommonInterval`, `IsNontrivialCI`), `restrict`,
  `erase`, `contract`; the changes of the cut form `rotA`, `rotB`, `revA`, `revB`, `negRho`,
  `swap`; `breaks` (the number `D`); `Colourable`.
* The matching graph `H(T, t)` (`MV`, `MAdj`, `HasPM`), multipliers, obstructions, compressed
  rows; segment problems (`Seg`, `SegProblem`).
* `DefsInduction.lean`: the hypotheses (H1)–(H4) of Sections 7–11 as `Strip.H1`, …, `Strip.H4`,
  standard replacements, doubly odd intervals, and `PNAt` (the conclusion of Proposition 2.6).

## Layout

* `Statements.lean`, `StatementsInduction.lean`: the statements of the paper that are shared
  between the parts of the proof, each a `def …Statement : Prop`.
* `S6Defs.lean` … `S11Defs.lean`, `S6Statements.lean` … `S11Statements.lean`: definitions and
  intermediate statements for Sections 6–11.
* Every other file proves statements; a file `XyzMain.lean` ends with theorems named after
  the statements they prove, in the namespace `Xyz`, and takes the statements it uses as
  explicit hypotheses.
* `AllS2to5.lean`, `AllS6.lean` … `AllS11.lean`: the statements deduced from one another, with
  no hypotheses left (namespace `All`).
* `Main.lean`: Theorems 1.2 and 1.4, Corollary 1.3 and Propositions 2.4–2.6.

## Differences from the paper

* The three propositions of Section 2 and Sections 6–11 are stated for strips. The transfer
  between signed graphs with a display and strips (the model display, the cut form, the
  correspondence between flows and closed current systems) is a separate part
  (`Tr*.lean`, `Rims*.lean`, `CutF*.lean`, `Cur*.lean`, `Asm*.lean`).
* Ranks, positions and gaps are counted from `0`.
* The induction of Proposition 2.6 is on the length of the strip (`PNMain.lean`); (H2) is its
  induction hypothesis.
* Lemma 7.1 is stated for strips (`BreaksSymStatement`): the number of breaks, read off the
  ratios along the second row, is odd and does not depend on the cut form. That the breaks are
  the negative edges of the signature `η` is `S11SwitchStatement`.
* Tutte's theorem and Hall's theorem are taken from Mathlib; the integral max-flow min-cut
  theorem in the form used in Section 5 is proved here (`Mfmc*.lean`).
* The route of the paper is kept, and the statements have the hypotheses of the paper. Some
  steps are carried out differently where this is shorter in Lean, with the same content. In
  Lemma 2.1 the switching set is written down at once. In Lemma 4.2 the graph `H(T, t)` gets two
  auxiliary vertices, one for each row, in all three parts. In Lemma 6.6 the double count is
  written with signed indicators. In Lemma 7.1 the breaks are counted from the list of ratios,
  without the switching class. In Lemma 9.11 the equations (65) and (66) are one statement. In
  Proposition 10.3 the runs are counted instead of cutting the path at the transitions, and
  Case 2 of Lemma 10.6 is a special case of the geometry with two runs. In Lemma 11.5 (b) the
  path of unmarked `A`-edges is not built; its two consequences are proved directly. In
  Lemma 11.6 the periodicity of the sequence of states is not used, and the choice of `x` in
  Proposition 11.1 is checked by cases on `n mod 3`.
* Some intermediate statements are proved in a stronger form than the paper states: the
  lifting of Lemma 2.7 for every simple cubic graph of even order with the cut property of
  Lemma 2.3 (a), and Case 1 of Lemma 11.4 for any two balanced tight sets. Lemma 9.5 (b) keeps
  the hypothesis `D = 3` of the paper, although the proof does not use it.
