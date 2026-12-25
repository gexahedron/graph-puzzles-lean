# Graph Puzzles IV.3 · Unrealisable colour sets of cubic 6-poles and non-removable hexagons in snarks

The [paper](https://hexagonmath.org/2612.00727v2) concerns the boundary colours of cubic
six-poles and the structure of six-cycles in snarks. The formal statements are in
`GraphPuzzles.SixPoles.Claims`. Run `lake build GraphPuzzles.SixPoles.Audit` to check the
proofs and their axiom dependencies. The allowed axioms are `propext`, `Classical.choice`
and `Quot.sound`.

## Statements for independent comparison

The Palomar challenge compares three results. In Theorem 1.1 the containment of the
boundary colour set in Eᵢ is stated directly. Each proper colouring must induce one
of the listed types up to a global permutation of its three colours. The solution uses
`typ_eq_of_inOrbit` to translate this condition to inclusion of colour sets. Counting
colourings shows that there are none when i is 13, 14, 15, 16 or 28.

Theorem 1.4 shows that if removing the vertices of a six-cycle leaves a three-edge-colourable
graph, the snark has defect three and that very cycle is induced and forms the core of an
optimal triple of perfect matchings. This rules out the example sought in Problem 7.9 of
[Karabáš, Máčajová, Nedela and Škoviera](https://doi.org/10.37236/12333).
The criterion from Corollary 1.5 says that a critical snark has defect three exactly
when it contains a six-cycle. The remaining results below are checked by the library audit.

## Paper ↔ Lean

The first column uses the label in the paper's source.

| Paper | Lean (`Claims.lean` name → proof module) |
| --- | --- |
| Lemma 2.1 (Parity Lemma) | `parity` → `Pole.lean` (`IsColouring.sum_bd`) |
| Lemma kempe-decomp | `kempe_decomp`, `kempeClosed_Col` → `KempeDecomp.lean`, `KempeSets.lean` |
| Lemma rect-sq (i) | `rect_sq_i`, `rect_sq_i_zero` → `RectSq.lean` (from `Pole.count_tB`, `Counts.lean`) |
| Lemma rect-sq (ii) | `rect_sq_ii_one`, `rect_sq_ii_two` → `Counts.lean` |
| Lemma prop-rules (and its converse) | `kempeClosed_iff_rules` → `KempeSets.lean`, `KempeChecks.lean` |
| Theorem five-obstructions | `five_obstructions` → `FiveSets.lean` |
| Remark linear-system | `linear_system_pole`, `linear_system`, `five_obstructions_linear` → `LinearSystem.lean`, `LinearSystemGordan.lean`, `LinearSystemN1.lean`–`LinearSystemN6.lean`, `LinearSystemData.lean` |
| Corollary kmn-problems (KMN13 Problems 1, 2) | `kmn_problems` → `KMNProblems.lean` |
| Steffen 2015, Corollary 2.5 (cited) | `three_le_uncovered` → `Steffen.lean` |
| KMNS24, Theorem 3.3 (cited) | `MatchingTriple.IsOptimal.exists_hexagonalCore` (already in `GraphPuzzles.DefectThree`) |
| The cycle `6`-pole `H₆` (§4.1) | `hex_pole` → `HexPole.lean`, `SmallPoles.lean` |
| Lemma hex-partition | `hex_partition`, `hex_partition_sets` → `HexPartition.lean`, `HexPole.lean` |
| Remark after Lemma hex-partition (`H₆` is `A₇`) | `hex_eq_A7` → `HexPole.lean` |
| Lemma elim-U0 | `elim_U0` → `HexPartition.lean` |
| Proposition induced-core | `SixCycle.exists_core_colouring` → `Problem79.lean` |
| Lemma one-extra (normal form of the chord, table of `Col(H_f)`) | `one_extra_table` → `OneExtra.lean` |
| Observation on `CS₁₀` (Lemma inducedness) | `two_le_card_Col4` → `OneExtra.lean` |
| Lemmas one-extra, inducedness, conclusion | `SixCycle.chordless` → `Problem79.lean` (finite check `chordOK_all`, `HexWords.lean`) |
| Theorem problem79 | `problem79` → `Problem79.lean` |
| Corollary critical | `removable_of_defect`, `critical_defect_three_iff`, `critical_core` → `Critical.lean` |
| Theorem catalogue-reduction | `catalogue_reduction`, `classes_partition` → `Catalogue.lean` |
| Theorem catalogue-reduction (ii), table of §5.1 | `catalogue_ii`, `realisable_atom` → `Catalogue.lean`, `AtomicPoles.lean`, `AtomicPoleA8.lean` |
| Proposition e25 | `e25_comp`, `e25_not_disjoint`, `e25_not_colourDisjoint` → `Catalogue.lean` |
| Equation (three-comp) | `three_comp` → `Catalogue.lean` |
| Lemma six-minimal | `six_minimal` → `SixMinimal.lean` |
| Proposition exact-partners | `exact_partners` → `Catalogue.lean` |
| Remark scope | `e25_minimal`, `scope_e15`, `scope_six`, `scope_undetermined`, `a2plus_closed` → `Scope.lean` |

## Model

- **Poles.** An ordered cubic `6`-pole is `Pole H 6`: pole edges `Es`, cubic inner vertices
  and six distinct terminal vertices, one at the outer end of each free end. `AllLive`
  (every terminal carries a pole edge) says that the six free ends exist. The poles of the
  paper satisfy it, including disconnected ones and those with free edges.
- **Colours and types.** Colours are the nonzero elements of `ZMod 2 × ZMod 2`. The `31` types
  are numbered in the order of KMN13, Table 1: `A` is `30`, `B_e` is `29 - e`, and `T_M` is
  `14 - M`, where pairs and matchings are listed lexicographically from `0`.
  `Eset i` and `Aset j` decode the characteristic integers of KMN13, Table 2.
- **Permutations.** A tuple `(π(1), …, π(6))` becomes the function `![π(1) - 1, …, π(6) - 1]`.
  It acts on types by `permSet`, and `Pole.reorderBy σ` reorders the free ends with
  `Col(P^σ) = σ(Col P)`.
- **Graphs.** Snarks, `3`-arrays, optimal arrays, cores, the colouring defect and `IsCritical`
  come from the project (`GraphPuzzles.DefectThree`, `GraphPuzzles.CycleCovers`). A six-cycle
  is a `SixCycle H`.

## Deviations and finite checks

1. **Lemma kempe-decomp.** A class consists of the switches along sets of `{r,s}`-Kempe *paths*
   of one colouring. So `c(O) = 0`, which meets the lemma's assertion "some `c(O) ≥ 0`".
   - The counting relations of Lemma rect-sq use the same switches one at a time, as
     bijections: a single-chain involution for part (ii), and switches along `sd p f` for
     part (i). They are not sums over classes.
2. **Kernel-checked finite computations** replace hand case analyses whose claims are finite.
   Each is a Bool checker with a soundness lemma, run by `decide +kernel`:
   - the converse of Lemma prop-rules (`convOK_all`);
   - the instances of the rect-sq relations used in Theorem five-obstructions (the `4`-cycles
     through each pair and the sets `L_e ∩ 𝓔ᵢ`);
   - Lemma hex-partition (`hexB_all`) and Lemma elim-U0 (`elimB_eq`);
   - the disjointness table of §5.1 and the complement identities (e25-comp) and (three-comp);
   - Lemma six-minimal (`Rule.ok`, `Rule.reachB`). The rule lists encode the paper's blocks
     `U`, `V` and the spanning trees of its table, with both directions of each tree edge.
3. **Problem 7.9, chords.** In the proof of Theorem problem79, the finite check `chordOK_all`
   replaces Lemmas one-extra and inducedness and the observation on `CS₁₀`. For every
   involution `μ ≠ id` of the cycle positions and every boundary word, it shows that the cap
   accepts the word, either directly or after one Kempe switch. This yields a colouring of the
   snark. The lemmas themselves are also formalized as stated: the chord normal form and the
   table of the three `4`-poles `H_f` (`one_extra_table`, explicit poles with kernel-checked
   colouring certificates) and the `CS₁₀` observation (`two_le_card_Col4`, a check over the
   `10` involutions of four positions).
4. **Col(H₆).** `H₆` is an explicit pole (`hexPole`, a `KSpec` of `SmallPoles.lean`). Its
   colour vectors are exactly those accepted by the paper's partial-sum criterion `capInd`
   (`vec_hex`, a kernel-checked enumeration of the colourings), so `Col(H₆) = HexCol`, and
   Lemma hex-partition, proved for `capInd`, is a statement about the pole.
5. **Atomic poles.** KMN13 gives the colour sets of the atomic poles `A₁, A₂, A₃, A₅, A₈` but
   not their colouring computations. Here each set is realised by an explicit pole (`PoleSpec`)
   with a kernel-checked certificate:
   - colourings are enumerated as `3^k` free choices propagated along a spanning tree;
   - one witness colouring is given per type.

   The poles are:

   | Pole | Construction |
   | --- | --- |
   | `A₁` | free edges `16 \| 25 \| 34` |
   | `A₂` | two claws `123 \| 456` |
   | `A₃` | free edge `12` and a `2`-vertex `4`-pole on `34 \| 56` |
   | `A₅` | a path of four vertices |
   | `A₈` | Petersen graph with three independent edges cut (found by computer search, then reordered) |

   Part (ii) of Theorem catalogue-reduction also records that `π(𝓐ⱼ)` is realisable.
6. **Proposition exact-partners.** The paper uses the invariance of Kempe-closedness under
   `Sym(6)`. Instead, Lemma six-minimal is applied to the reordered pole `Q^{κ⁻¹}`, whose colour
   set is `κ⁻¹(Col Q)`.
7. **Remark linear-system.** `λ` is a real function on all sets of colour vectors, supported
   on the admissible sets `Q_{1,2}(x, M) ⊆ S₃ · 𝒳` (`IsSol`). The pole's solution is
   `λ_Q = ∑ |O| / |Q(O)|` over the Kempe classes `O` with `Q(O) = Q`; `kclass_fiber` shows
   `|O| / |Q(O)| = 2 ^ c(O)`. "A computation shows" is replaced by kernel-checked integer
   certificates found by integer linear programming: for the five sets, weights on colour
   vectors with zero sum on each type and positive sum on each admissible `Q` (a Gordan
   alternative, so `∑ λ_Q · w(Q) = ∑ w(v) n(v) = 0` forces `λ = 0`); for the other `33`
   members of `𝓕`, explicit integer solutions.
8. **Remark scope.** The hypotheses are the inclusion `Col(P) ⊆ ψ(Ω \ 𝓑)`; why such `𝓑 ∈ 𝓕`
   and `ψ` exist (KMN13, Proposition 2 and Theorem 2) is cited, not formalized. The colour sets
   of the `6`-poles `A₁₀, …, A₁₄, A₁⁺, A₂⁺` of KMN13, Table 3 enter as data (`T3set`, decoded
   from their characteristic integers); their realisability is cited from that table. For the
   second set of each undetermined case (`𝓐₁`, `𝓐₂`, `𝓐₃`) realisability is proved by the
   explicit atomic poles. `𝓔₂₅` has no proper Kempe-closed subset (`e25_minimal`, by the rule
   machinery of Lemma six-minimal; the reachability search starts from a bichromatic type
   supplied by condition (ii) of Lemma prop-rules, since it cannot start at `A`).

## Scope of the library proofs

The library covers the stated theorems, corollaries, propositions, lemmas and remarks.
The following items explain where it relies on cited data or hypotheses and which
questions remain open.

- KMN13, Proposition 2 (the two `6`-poles of a `6`-edge-cut of a snark are colour-open) and
  KMN13, Theorem 2 (the family `𝓕` is set-complete). Remark scope uses them only to say why
  its hypothesis `Col(P) ⊆ ψ(Ω \ 𝓑)` holds for some `𝓑 ∈ 𝓕`; the Lean statements assume
  that inclusion.
- The realisability of the `6`-poles `A₁₀, …, A₁₄, A₁⁺, A₂⁺` of KMN13, Table 3 (Remark scope);
  their colour sets are taken from that table.
- The paper's open questions (whether the `24` sets of parts (ii)–(iv) of Theorem
  catalogue-reduction are realisable) and its discussion of the KMNS24 conjectures, which are
  not claims.
