# GP V.3 — Every bridgeless cubic graph has a proper ℤ₃ × ℤ₃-colouring

Lean formalisation of the paper *z3xz3_colouring* (GP V.3). Namespace
`GraphPuzzles.GroupColourings`. Graphs are `GraphPuzzles.LoopMultigraph` (finite, with loops
and parallel edges allowed). The statements are collected in `Claims.lean`. `Audit.lean` checks
that each of them depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no
`sorry`, `axiom` or `native_decide`.

## Paper ↔ Lean

| Paper | `Claims.lean` | Proof in |
| --- | --- | --- |
| Theorem 1.1 (`thm:main`) | `theorem_1_1` | `Main.lean` (`exists_properColouring_Z3Z3`) |
| Proper `A`-colourings = `C(A)`-colourings, `A` finite (Section 1) | `properColouring_iff_CA` | `Remarks.lean` |
| `C(ℤ₃²)` = lines of AG(2,3) off the origin, 4 parallel pairs, 3 blocks per point (Section 1) | `C33_spec` | `Remarks.lean` (`decide +kernel`) |
| Möbius–Kantor equivalence (Section 1) | `properColouring_iff_mobiusKantor`, `theorem_1_1_mobiusKantor` | `Colouring.lean` |
| A₅ and the mitre: definitions (AG(2,3) copy of F₄ plus a fifth line), `A5` and `𝓜₍₂,₁₎` are instances, uniqueness up to isomorphism (Section 1, KMP+09 §2) | `A5_and_mitre_unique` | `KMPConfigs.lean` (`IsA5Config`, `IsMitreConfig`, `normal_form_check`) |
| AG(2,3)-colouring with an unused point (after Thm 1.1) | `properColouring_iff_AG23_missing_point` | `Colouring.lean` |
| `C(ℤ₃²)` contains A₅ and the mitre; Thm 1.1 would follow from A₅- or mitre-colourability (after Thm 1.1) | `properColouring_of_A5_or_mitre` | `Remarks.lean` |
| Homomorphisms compose with colourings; class 1 maps to everything; non-3-edge-colourable graphs only take class-2 configurations (Section 1) | `homomorphism_remarks` | `Remarks.lean` |
| Theorem 1.2 (i)–(iv) (`thm:subconfigs`) | `theorem_1_2_i` … `theorem_1_2_iv`, `theorem_1_2_iii_groups` | `Subconfigs.lean` |
| Theorem 1.2, counts 255/174/81/41/40/… | `theorem_1_2_counts` | `Subconfigs.lean` (`decide +kernel`) |
| Section 2: no loops, weak 3-edge-colourings (sum 0), `deg_Q(C)` = number of vertices of `C` | `section_2_preliminaries` | `StartingData.lean`, `Remarks.lean` |
| Lemma 2.1 (`lem:starting-data`) | `lemma_2_1` | `StartingData.lean` (`startingData_of_fano`), `Main.lean` |
| Example after Lemma 2.1 (truncated K₄: (ii) does not follow from (i)) | `example_after_lemma_2_1` | `Example.lean` |
| §3.1 first coordinate (`eq:f-rule`) | `section_3_1_first_coordinate` | `QExists.lean` (`exists_first_coordinate_graph`), `Core.lean` |
| Lemma 3.1 (`lem:q-exists`), as stated in the paper | `lemma_3_1` | `QExists.lean` (`q_exists_graph`), reducing to `TourCore.lean` (`q_exists`), `Dihedral.lean` |
| §3.2–3.3 (second coordinate, completion) | used by `theorem_1_1` | `Core.lean` (`core_colouring`), `Frame.lean` (`exists_properColouring_of_startingData`) |
| Lemma 4.1 (`lem:mitre`) | `lemma_4_1` | `Mitre.lean` |
| Remark 4.2 (ℤ torsion-free) | `remark_4_2` | `Mitre.lean` |
| Corollary 4.3 (`cor:transfer`) | `corollary_4_3` | `Transfer.lean` |
| Closing remark of Section 4: blocks outside a triangle form an A₅; A₅-colourable ⇔ proper ℤ₃²-colouring leaving a triangle unused | `section_4_A5_colourable`, `section_4_A5_colourable_iff` | `KMPConfigs.lean` (`isIso_sdiff_triangle`, `a5Colourable_iff'`) |
| MS05, Theorem 1.1 (≤ 6 Fano lines) | `ms05_theorem_1_1` | `SixLines.lean` (`exists_fano_six_lines`) |
| Jaeger: no 1- or 3-cuts ⇒ nowhere-zero ℤ₂²-flow | `jaeger_klein_flow` | `FourFlow.lean` |
| Perfect matching meeting every 3-cut once | `perfectMatching_meeting_threeCuts_once` | `SixLines.lean` (`exists_pm_threeCut`) |
| F₄ is of class 2 (KMP+09); the blocks `B₁, …, B₅` of §4 (`A5 = S5I.image blk`, i.e. `A5_eq`) | used in Thm 1.2 | `Subconfigs.lean` (`F4_isClassTwo`, `A5_eq`) |
| Parity subgraphs `G_j/F`, integration along circuits, forests | used in Lemma 2.1 and §3 | `StartingData.lean` (`pdeg_coord`), `Potential.lean` |

## Modelling choices

- A proper `A`-colouring (`IsProperColouring`) gives non-zero colours, colours that sum to
  zero at each vertex, and distinct colours on distinct half-edges at each vertex. A
  `B`-colouring by a configuration (`IsConfigColouring`) is injective on the half-edges at each
  vertex and puts a block of `B` there. `C33` is `C(ℤ₃ × ℤ₃)`, and `AG23` is the set of the
  twelve lines of AG(2,3).
- Fano colourings are proper `ℤ₂³`-colourings. `numLines` counts the distinct colour sets at
  the vertices.
- `Q = G/F` is encoded by `Circ G M` (the circuits of `F = G − M`, as a quotient of `V`) and
  `qEnds G M e i`. "Acyclic" means that no non-empty subset of `U` is an even subgraph of `Q`
  (`IsAcyclicFor`).
- Lemma 2.1 (ii) is stated for every set of vertices of `Q` closed under the edges of `R`. This
  is the same as stating it for every union of components of `R`, which is equivalent to the
  paper's componentwise form.
- Lemma 3.1 is stated in the paper's setting: a bridgeless cubic graph, a `1`-factor `M`, a set
  `U` with property (ii) of Lemma 2.1, an orientation of the circuits of `F` (a `Frame`), and a
  first coordinate `f` satisfying `(3.1)`; `q` is a function on `E` whose values on `R = M \ U`
  are `±1`, and `b_C(q)` is written out as a sum over the ordinary vertices of `C`. The proof
  (`q_exists_graph`) reduces to the abstract form `q_exists` (`TourCore.lean`), which is kept
  internal: there `X` is the set of ordinary vertices, `r` the involution given by the edges of
  `R`, the fibres of `cyc` the circuits of `F`, and `ε` the signs.
- Configurations are finite families of blocks (`Finset (Finset P)`); `IsIso S T` is a bijection
  between the covered points carrying the blocks of `S` onto those of `T`. A₅ and the mitre are
  defined as in KMP+09, Section 2 (`IsA5Config`, `IsMitreConfig`): a set `S` of lines of AG(2,3)
  isomorphic to `F₄` plus a line `L ∉ S` of AG(2,3) with `|L \ pts(S)| = 1` (A₅) or
  `L ⊆ pts(S)` (mitre). `A5` is the explicit configuration `{B₁, …, B₅}` of §4 and `mitre` the
  explicit mitre on `Fin 7` of `Mitre.lean`; both are shown to be instances, and every instance
  is isomorphic to them. "A₅-colourable" means colourable by some configuration isomorphic to
  `A5`. "A copy of `F₄`" means a configuration isomorphic to the explicit `F4` (the four lines
  of the Fano plane through `e₀` or equal to `{e₁, e₂, e₁ + e₂}`); that all such four-line sets
  are isomorphic is the cited uniqueness of `F_m` (see "Not formalized").
- `C(A)` (`CA`) is defined for finite abelian groups; the remark of Section 1 is stated for
  those (the paper allows infinite `A` in the definition; only finite groups and `ℤ` occur).
- Corollary 4.3: the mapping `ψ` is defined on all of ℤ₃². Its values outside the colours used
  by `c` play no role. "Not 3-edge-colourable" means that there is no colouring by `I`
  (`IsThreeEdgeColourable`).
- The frame (`Frame.lean`) fixes the following for `(G, M)`:
  - an orientation of the circuits of `F`, from `exists_orientation_of_parity`;
  - the successor permutation `nx`;
  - the out-edges `e⁺(v)`, with `e⁻(v) = e⁺(nx⁻¹ v)`;
  - the `M`-partner `m v`.

## Deviations from the paper

1. **MS05, Theorem 1.1 (different reduction, same colouring step).** The original proof
   (Máčajová–Škoviera, Lemma 3.2 and the proof of Theorem 1.1) inducts over cycle-separating
   2- and 3-edge cuts down to cyclically 4-edge-connected graphs. There it takes, by Plesník's
   theorem, a perfect matching through a prescribed edge, contracts the circuits of the
   complementary 2-factor, applies Jaeger's 4-flow theorem to the 4-edge-connected quotient,
   embeds the ℤ₂²-flow as `(g, h, 0)`, and integrates along the circuits, so that the line
   `{(0,1,0), (1,0,0), (1,1,0)}` is never used. The formalisation keeps the last three steps
   (with the distinguished coordinate written first) but replaces the induction over small cuts
   by a single perfect matching that meets every 3-edge cut exactly once:
   - (a) By Edmonds' perfect matching polytope (`exists_matchingCombination_third`, already in
     the project), the vector `1/3` is a convex combination of perfect matchings. Each of them
     meets a 3-edge-cut in an odd number of edges, so each meets it in exactly one edge.
   - (b) For such an `M`, every edge cut of `Q = G/F` (loops of `Q` deleted) is an edge cut of
     `G` that consists of edges of `M`. Hence `Q` has no cut of size 1 or 3.
   - (c) Jaeger's argument gives a nowhere-zero ℤ₂²-flow `ψ` of `Q`. A 2-cut is contracted
     recursively, components are treated separately, and in the 4-edge-connected case
     Nash-Williams–Tutte gives two disjoint spanning trees and hence two even sets covering `E`.
     The code adapts the Jaeger–Kilpatrick 8-flow proof of `cdc_lean`
     (`CDCLean/JaegerKilpatrick.lean`), with ℤ₂³ replaced by ℤ₂² and a 4-edge-connected base
     case.
   - (d) The edges of `M` get the colours `(0, ψ)`; loops of `Q` get a fixed non-zero value.
     The edges `e⁺(v)` of `F` get the colours `(1, η(v))`, where η is integrated along the
     oriented circuits. The line `{x₀ = 0}` is never used at a vertex, so at most six lines
     appear.
2. **Lemma 2.1.** `U` is chosen as a parity subgraph inside `W₂` with the fewest edges, which
   makes it acyclic. Part (ii) is proved through `W₃ ⊆ M \ U` (`proj₂`, `proj₃` and
   `pdeg_coord` in `StartingData.lean`).
3. **§3.1, balance of ε on each circuit.** This is proved by telescoping
   `Σ_v (f(e⁻(v)) − f(e⁺(v))) = 0` in ℤ, instead of by the alternation along the circuit.
4. **Lemma 3.1, marked transitions.** The paper marks one transition at each circuit with
   `d_C = 1`, plus one more at a circuit with `d_C` odd and at least 3 when needed. Lean marks
   one transition at every circuit with `d_C` odd; the parity argument is the same.
5. **Lemma 3.1, merging the trails.** The proof takes the sign pairing that maximises the
   number of pairs lying on a common trail. It then applies the paper's swap, using the
   identity `s' = swap(b,b')·swap(a,a')·s`.
6. **Integration and potentials.** Integration along circuits and potentials on forests are
   obtained from the cycle-space criterion (`exists_potential_perm`,
   `exists_potential_of_acyclic`), instead of by explicit traversal.
7. **Finite checks.** All finite checks use `decide` or `decide +kernel`; no `native_decide`
   is used. In the paper these are hand case analyses of finite configurations:
   - Theorem 1.2 and its counts;
   - the mitre isomorphism and coefficients;
   - the GL(2,3) normal forms;
   - the uniqueness of A₅ and of the mitre (`normal_form_check`: for every four lines of
     AG(2,3) covering seven points with a point `0` on three of them, and every fifth line, an
     element of GL(2,3) carries the five lines to a fixed A₅ or mitre; the point on three lines
     of a copy of F₄ is first translated to `0`, and an isomorphism with F₄ preserves block,
     point and degree counts, `IsAGF4.invariants`);
   - the triangle normal form (`triangle_check`: GL(2,3) carries the five blocks outside every
     triangle onto `{B₁, …, B₅}`);
   - the truncated-K₄ example after Lemma 2.1 (`Example.lean`);
   - the homomorphism table `tab:a5-homs`;
   - the GL(3,2) normalisation of a Fano colouring;
   - the local colour triples of §3.

## Not formalized

Background statements that the paper only cites, and that its proofs do not use:

- the Máčajová–Raspaud–Škoviera conjecture for the other exceptional groups `ℤ₄ × ℤ₂`, `ℤ₁₀`,
  `ℤ₁₁` (MRS05, Conjecture 3.2; open), the Four-Line, Five-Line and Mitre Conjectures (MS05,
  KMP+09), Fan–Raspaud (FR94), Archdeacon's conjectures (Arc86) and their resolutions in MRS05
  and HS04 (every bridgeless cubic graph is `S`-colourable for every Steiner triple system of
  order > 3, in particular AG(2,3)-colourable);
- KMP+09, Proposition 5.1 and Theorems 3.1, 3.2, 5.2, 5.4 (the classification of the
  non-exceptional groups, `F₄`/`F₅`/`A₅`-colourability, `C(ℤ₄ × ℤ₂) ≅ F₅`, copies of `A₅` in
  `C(ℤ₁₀)` and `C(ℤ₁₁)`); MS05 Theorem 4.6 and MS14 (oddness two); SS24;
- the uniqueness of `F_m` (`4 ≤ m ≤ 7`) up to isomorphism (KMP+09, Section 2); only `F₄` is
  used, as the explicit configuration `F4`;
- that the Möbius–Kantor configuration is the unique symmetric `8₃` configuration and that its
  incidence graph is `GP(8,3)` (KMP+09, Section 7);
- that none of the four `C(A)`, `A` exceptional, admits a homomorphism to another (KMP+09,
  Section 5);
- the outline of the proof of KMP+09 Theorem 3.2 (six lines of AG(2,3)) in the introduction.

## Building

```
nice -n 10 lake build GraphPuzzles.GroupColourings.Audit --wfail
```

A single file: `nice -n 10 lake env lean -j1 -M4096 GraphPuzzles/GroupColourings/<File>.lean`.
