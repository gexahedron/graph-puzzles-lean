module

public import GraphPuzzles.GroupColourings.Main
public import GraphPuzzles.GroupColourings.Transfer
public import GraphPuzzles.GroupColourings.Mitre
public import GraphPuzzles.GroupColourings.QExists
public import GraphPuzzles.GroupColourings.Example
public import GraphPuzzles.GroupColourings.KMPConfigs
public import GraphPuzzles.GroupColourings.Remarks

@[expose] public section

/-!
# Checked statements: *Every bridgeless cubic graph has a proper `ℤ₃ × ℤ₃`-colouring* (GP V.3)

Graphs are `GraphPuzzles.LoopMultigraph`s: finite, loops and parallel edges allowed.  Numbering
follows the paper.  Every statement below is the paper's statement in the setting the paper
fixes at that point (for Lemma 3.1: a bridgeless cubic graph, `M` and `U` as in Lemma 2.1, a
cyclic orientation of the circuits of `F` and the first coordinate `f` of Section 3.1), with no
further hypotheses; all are proved from the axioms `propext`, `Classical.choice` and
`Quot.sound` only (see `Audit.lean`).  The results of the
literature that the proofs use are proved as well and listed at the end: Máčajová and
Škoviera's six-line theorem (MS05, Theorem 1.1), Jaeger's `ℤ₂²`-flow theorem for graphs without
cuts of size one or three, and the perfect matching meeting every three-edge cut once (from
Edmonds' perfect matching polytope, already in this project).  The route to MS05 is a
reconstruction; see `README.md`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles.GroupColourings.Claims

open GraphPuzzles.GroupColourings

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Section 1 -/

/-- **Theorem 1.1** (`thm:main`).  Every bridgeless cubic graph admits a proper
`ℤ₃ × ℤ₃`-colouring: non-zero colours, distinct at every vertex, summing to zero at every
vertex. -/
theorem theorem_1_1 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∃ c : E → ZMod 3 × ZMod 3, IsProperColouring G c :=
  exists_properColouring_Z3Z3 G hcubic hb

/-- **Section 1, the Möbius–Kantor configuration.**  The proper `ℤ₃ × ℤ₃`-colourings of a cubic
graph are exactly its colourings by `C(ℤ₃ × ℤ₃)`, the Möbius–Kantor configuration `8₃`. -/
theorem properColouring_iff_mobiusKantor (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) (c : E → ZMod 3 × ZMod 3) :
    IsProperColouring G c ↔ IsConfigColouring G C33 c :=
  isProperColouring_iff_isConfigColouring_C33 G hcubic c

/-- **Theorem 1.1, Möbius–Kantor form.** -/
theorem theorem_1_1_mobiusKantor (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) : ∃ c : E → ZMod 3 × ZMod 3, IsConfigColouring G C33 c :=
  exists_mobiusKantor_colouring G hcubic hb

/-- **Section 1, after Theorem 1.1.**  A cubic graph has a proper `ℤ₃ × ℤ₃`-colouring if and
only if it has an `AG(2,3)`-colouring that leaves one of the nine points unused. -/
theorem properColouring_iff_AG23_missing_point (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) :
    (∃ c : E → ZMod 3 × ZMod 3, IsProperColouring G c) ↔
      ∃ c : E → ZMod 3 × ZMod 3, IsConfigColouring G AG23 c ∧ ∃ p, ∀ e, c e ≠ p :=
  exists_properColouring_iff_AG23 G hcubic

/-- **Section 1, `A₅` and the mitre** (KMP+09, Section 2).  `AG(2,3)` contains a copy of `F₄`;
adding a fifth line that contains exactly one further point gives `A₅`, and adding a fifth line
inside the seven points of the copy gives the mitre.  The configuration `A5` (the blocks
`B₁, …, B₅` of Section 4) is an `A₅`, `𝓜₍₂,₁₎` is a mitre, and each is unique up to
isomorphism. -/
theorem A5_and_mitre_unique :
    IsA5Config A5 ∧ IsMitreConfig (Mx (2, 1)) ∧
    (∀ T : Finset (Finset (ZMod 3 × ZMod 3)), IsA5Config T → IsIso T A5) ∧
    (∀ T : Finset (Finset (ZMod 3 × ZMod 3)), IsMitreConfig T → IsIso T mitre) ∧
    (∀ T T' : Finset (Finset (ZMod 3 × ZMod 3)), IsA5Config T → IsA5Config T' → IsIso T T') ∧
    (∀ T T' : Finset (Finset (ZMod 3 × ZMod 3)), IsMitreConfig T → IsMitreConfig T' →
      IsIso T T') :=
  ⟨isA5Config_A5, isMitreConfig_Mx, fun _ h ↦ h.isIso_A5, fun _ h ↦ h.isIso_mitre,
    fun _ _ h h' ↦ isIso_of_isA5Config h h', fun _ _ h h' ↦ isIso_of_isMitreConfig h h'⟩

/-- **Section 1, `C(A)`.**  For a finite abelian group `A`, the proper `A`-colourings of a cubic
graph are exactly its `C(A)`-colourings; `C(ℤ₃ × ℤ₃)` is `C33`. -/
theorem properColouring_iff_CA {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) (c : E → A) :
    IsProperColouring G c ↔ IsConfigColouring G (CA A) c :=
  isProperColouring_iff_isConfigColouring_CA G hcubic c

/-- **Section 1, the Möbius–Kantor configuration.**  `C(ℤ₃ × ℤ₃)` is `C33`; its blocks are the
eight lines of `AG(2,3)` avoiding the origin, they form four parallel pairs, and every non-zero
point lies in exactly three blocks. -/
theorem C33_spec :
    C33 = CA (ZMod 3 × ZMod 3) ∧ C33 = AG23.filter (fun t ↦ (0 : ZMod 3 × ZMod 3) ∉ t) ∧
    C33.card = 8 ∧ (∀ b ∈ C33, (C33.filter fun b' ↦ Disjoint b b').card = 1) ∧
    ∀ x : ZMod 3 × ZMod 3, x ≠ 0 → (C33.filter fun b ↦ x ∈ b).card = 3 :=
  ⟨C33_eq_CA, C33_structure⟩

/-- **Section 1, after Theorem 1.1.**  `C(ℤ₃ × ℤ₃)` contains copies of `A₅` and of the mitre;
hence a cubic graph that is colourable by a configuration isomorphic to `A₅` or to the mitre has
a proper `ℤ₃ × ℤ₃`-colouring (so Theorem 1.1 would follow from the Five-Line Conjecture, via
KMP+09 Theorem 3.2, and from the Mitre Conjecture). -/
theorem properColouring_of_A5_or_mitre :
    (A5 ⊆ C33 ∧ IsA5Config A5 ∧ Mx (2, 1) ⊆ C33 ∧ IsMitreConfig (Mx (2, 1)) ∧
      IsIso (Mx (2, 1)) mitre) ∧
    (∀ {P : Type} [DecidableEq P] (G : LoopMultigraph V E), (∀ v, G.degree v = 3) →
      ∀ {T : Finset (Finset P)}, (IsIso T A5 ∨ IsIso T mitre) →
        (∃ c : E → P, IsConfigColouring G T c) →
          ∃ c : E → ZMod 3 × ZMod 3, IsProperColouring G c) := by
  refine ⟨C33_contains_A5_mitre, fun G hcubic T hT ⟨c, hc⟩ ↦ ?_⟩
  rcases hT with hT | hT
  · exact properColouring_of_A5 G hcubic hT hc
  · exact properColouring_of_mitre G hcubic hT hc

/-- **Section 1, homomorphisms and class `1`.**  Composing a colouring of a cubic graph with a
homomorphism gives a colouring; a configuration of class `1` admits a homomorphism to every
configuration with a three-point block; and a cubic graph that is not `3`-edge-colourable can be
coloured only by configurations of class `2`. -/
theorem homomorphism_remarks {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) :
    (∀ {S : Finset (Finset P)} {T : Finset (Finset Q)}, (∀ b ∈ T, b.card = 3) →
      ∀ {φ : P → Q}, IsHom S T φ → ∀ {c : E → P}, IsConfigColouring G S c →
        IsConfigColouring G T (fun e ↦ φ (c e))) ∧
    (∀ {S : Finset (Finset P)} {T : Finset (Finset Q)} {b : Finset Q}, IsClassOne S → b ∈ T →
      b.card = 3 → ∃ φ : P → Q, IsHom S T φ) ∧
    ([Nonempty V] → ¬ IsThreeEdgeColourable G → ∀ {S : Finset (Finset P)} {c : E → P},
      IsConfigColouring G S c → IsClassTwo S) :=
  ⟨fun hT _ hφ _ hc ↦ hφ.configColouring hcubic hT hc, fun h hb hb3 ↦ h.exists_isHom hb hb3,
    fun hn _ _ hc ↦ isClassTwo_of_configColouring hcubic hn hc⟩

/-- **Theorem 1.2 (i)** (`thm:subconfigs`).  A non-empty subconfiguration `𝓢` of
`C(ℤ₃ × ℤ₃)` is of class `1` if and only if the set `𝓞` of omitted blocks contains a parallel
pair. -/
theorem theorem_1_2_i {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (hne : S.Nonempty) : IsClassOne S ↔ HasParallelPair (C33 \ S) :=
  subconfigs_i hS hne

/-- **Theorem 1.2 (ii).**  If `𝓢` is of class `2`, then exactly one of the following holds: all
blocks of `𝓞` pass through a common non-zero point, or `𝓞` contains a triangle. -/
theorem theorem_1_2_ii {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (h2 : IsClassTwo S) : Xor (HasCommonPoint (C33 \ S)) (HasTriangle (C33 \ S)) :=
  subconfigs_ii hS h2

/-- **Theorem 1.2 (iii).**  If all blocks of `𝓞` pass through `x ≠ 0`, then `𝓜ₓ ⊆ 𝓢`, and `𝓢`
admits no homomorphism to `C(A)` whenever `A` has no element of order `3`. -/
theorem theorem_1_2_iii {S : Finset (Finset (ZMod 3 × ZMod 3))} {x : ZMod 3 × ZMod 3}
    (hx0 : x ≠ 0) (hx : ∀ b ∈ C33 \ S, x ∈ b) :
    Mx x ⊆ S ∧ ∀ (A : Type) [AddCommGroup A], (∀ a : A, addOrderOf a ≠ 3) →
      ¬ ∃ φ : ZMod 3 × ZMod 3 → A, IsHomToC A S φ :=
  ⟨subconfigs_iii_subset hx, fun _ _ hA ↦ subconfigs_iii hx0 hx hA⟩

/-- **Theorem 1.2 (iii), "in particular".**  No homomorphism to `C(ℤ₄ × ℤ₂)`, `C(ℤ₁₀)` or
`C(ℤ₁₁)`. -/
theorem theorem_1_2_iii_groups {S : Finset (Finset (ZMod 3 × ZMod 3))} {x : ZMod 3 × ZMod 3}
    (hx0 : x ≠ 0) (hx : ∀ b ∈ C33 \ S, x ∈ b) :
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (¬ ∃ φ : ZMod 3 × ZMod 3 → ZMod 11, IsHomToC (ZMod 11) S φ) :=
  subconfigs_iii_groups hx0 hx

/-- **Theorem 1.2 (iv).**  If `𝓢` is of class `2` and `𝓞` contains a triangle, then `𝓢` is
isomorphic to `A₅` or to `F₄`, according as it has five or four blocks, and it admits
homomorphisms to each of `C(ℤ₄ × ℤ₂)`, `C(ℤ₁₀)` and `C(ℤ₁₁)`. -/
theorem theorem_1_2_iv {S : Finset (Finset (ZMod 3 × ZMod 3))} (hS : S ⊆ C33)
    (h2 : IsClassTwo S) (htri : HasTriangle (C33 \ S)) :
    ((S.card = 5 ∧ IsIso S A5) ∨ (S.card = 4 ∧ IsIso S F4)) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsHomToC (ZMod 4 × ZMod 2) S φ) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 10, IsHomToC (ZMod 10) S φ) ∧
    (∃ φ : ZMod 3 × ZMod 3 → ZMod 11, IsHomToC (ZMod 11) S φ) :=
  subconfigs_iv hS h2 htri

/-- **Theorem 1.2, the counts** (kernel-checked enumeration).  Of the `255` possible sets `𝓞`,
`174` contain a parallel pair; among the other `81`, all blocks pass through a common point in
`41` (the empty set, `8` single blocks, `24` pairs and `8` triples); the remaining `40` are the
`24` triangles and `16` sets of four blocks, each containing a triangle. -/
theorem theorem_1_2_counts :
    (C33.powerset.erase C33).card = 255 ∧
    ((C33.powerset.erase C33).filter HasParallelPair).card = 174 ∧
    ((C33.powerset.erase C33).filter fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O).card = 41 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 0).card = 1 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 1).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 2).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ HasCommonPoint O ∧ O.card = 3).card = 8 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O).card = 40 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 3 ∧ HasTriangle O).card = 24 ∧
    ((C33.powerset.erase C33).filter
      fun O ↦ ¬ HasParallelPair O ∧ ¬ HasCommonPoint O ∧ O.card = 4 ∧ HasTriangle O).card = 16 :=
  subconfigs_counts

/-! ### Section 2 -/

/-- **Section 2, preliminaries.**  A bridgeless cubic graph has no loops; three values of `ℤ₃`
are all distinct or all equal if and only if they sum to `0` (weak `3`-edge-colourings); and for
a `1`-factor `M`, `deg_Q(C) = |V(C)|` for every circuit `C` of `F = G − E(M)`. -/
theorem section_2_preliminaries (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3) :
    (G.IsBridgeless → ∀ e, G.endAt e 0 ≠ G.endAt e 1) ∧
    (∀ a b c : ZMod 3, ((a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨ (a = b ∧ b = c)) ↔ a + b + c = 0) ∧
    ∀ {M : Finset E}, (∀ v, G.degreeIn M v = 1) → ∀ C : Circ G M,
      qdeg G M M C = (Finset.univ.filter fun v ↦ circ G M v = C).card :=
  ⟨loopless_of_bridgeless G hcubic, weak_iff, fun hM C ↦ qdeg_M_eq_card G hcubic hM C⟩

/-- **Lemma 2.1** (`lem:starting-data`).  Every bridgeless cubic graph `G` has a `1`-factor `M`
such that, for `F = G − E(M)` and `Q = G/F`, the graph `Q` has an acyclic spanning subgraph `U`
(a set of edges of `M` containing no non-empty even subgraph of `Q`) with
(i) `R = Q − E(U)` even, and
(ii) every set of vertices of `Q` closed under the edges of `R` (equivalently, every union of
components of `R`) contains an even number of vertices `C` with `deg_U(C)` odd. -/
theorem lemma_2_1 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    ∃ M : Finset E, (∀ v, G.degreeIn M v = 1) ∧ ∃ U ⊆ M, IsAcyclicFor (qEnds G M) U ∧
      (∀ C, Even (qdeg G M (M \ U) C)) ∧
      ∀ Z : Finset (Circ G M), (∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)) →
        Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card :=
  startingData G hcubic hb

/-- **Section 2, after Lemma 2.1: (ii) does not follow from (i).**  For the truncated `K₄`
(`K₄` with each vertex replaced by a circuit of length `3`) and `M` the six edges outside these
circuits, `Q` is isomorphic to `K₄`; the spanning star `U` of `Q` at a vertex is acyclic and
satisfies (i), while `R = Q − E(U)` has two components, which contain one and three vertices of
odd degree in `U`; so (ii) fails. -/
theorem example_after_lemma_2_1 :
    let G := TruncatedK4.G
    let M := TruncatedK4.M
    let U := TruncatedK4.U
    let β := TruncatedK4.beta
    (∀ v, G.degree v = 3) ∧ G.IsBridgeless ∧ (∀ v, G.degreeIn M v = 1) ∧
    (Function.Bijective β ∧
      Set.BijOn (fun e ↦ ({β (qEnds G M e 0), β (qEnds G M e 1)} : Finset (Fin 4)))
        (M : Set (Fin 18)) ((Finset.univ : Finset (Fin 4)).powersetCard 2 :
          Set (Finset (Fin 4)))) ∧
    (U ⊆ M ∧ (∀ e ∈ U, β (qEnds G M e 0) = 0) ∧
      U.image (fun e ↦ β (qEnds G M e 1)) = {1, 2, 3} ∧ U.card = 3) ∧
    IsAcyclicFor (qEnds G M) U ∧ (∀ C, Even (qdeg G M (M \ U) C)) ∧
    (∀ Z, TruncatedK4.IsClosed Z ↔
      (Z = ∅ ∨ Z = TruncatedK4.Z₀ ∨ Z = TruncatedK4.Z₁ ∨ Z = TruncatedK4.Z₀ ∪ TruncatedK4.Z₁)) ∧
    Disjoint TruncatedK4.Z₀ TruncatedK4.Z₁ ∧
    (TruncatedK4.Z₀.filter fun C ↦ Odd (qdeg G M U C)).card = 1 ∧
    (TruncatedK4.Z₁.filter fun C ↦ Odd (qdeg G M U C)).card = 3 ∧
    ¬ ∀ Z : Finset (Circ G M), (∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)) →
      Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card :=
  ⟨TruncatedK4.G_cubic, TruncatedK4.G_isBridgeless, TruncatedK4.M_perfect, TruncatedK4.Q_iso_K4,
    TruncatedK4.U_star, TruncatedK4.star_acyclic, TruncatedK4.star_property_i,
    TruncatedK4.components_R, TruncatedK4.Z_disjoint, TruncatedK4.odd_counts.1,
    TruncatedK4.odd_counts.2, TruncatedK4.not_property_ii⟩

/-! ### Section 3 -/

/-- **Section 3.1, the first coordinate** (`eq:f-rule`).  Let `M` and `U` be as in Lemma 2.1 and
fix a cyclic orientation of the circuits of `F` (`Fr`; `e⁺(v) = Fr.outE v`,
`e⁻(v) = Fr.outE (Fr.nx.symm v)`, `e_v = Fr.mE v`; `v` is special if `e_v ∈ U`).  There is
`f : E(G) → ℤ₃`, zero exactly on `E(R)` and `±1` elsewhere, with `f(e⁺(v)) = -f(e⁻(v))` at the
ordinary and `f(e⁺(v)) = f(e⁻(v))` at the special vertices, and whose value on an edge of `U`
is the common value on the edges of `F` at its ends. -/
theorem section_3_1_first_coordinate (G : LoopMultigraph V E) {M : Finset E} (Fr : Frame G M)
    (U : Finset E) (hac : IsAcyclicFor (qEnds G M) U) (hi : ∀ C, Even (qdeg G M (M \ U) C)) :
    ∃ f : E → ZMod 3, (∀ e ∈ M \ U, f e = 0) ∧ (∀ e, e ∉ M \ U → f e = 1 ∨ f e = -1) ∧
      (∀ v, Fr.mE v ∉ U → f (Fr.outE v) = -f (Fr.outE (Fr.nx.symm v))) ∧
      (∀ v, Fr.mE v ∈ U → f (Fr.outE v) = f (Fr.outE (Fr.nx.symm v))) ∧
      ∀ v, Fr.mE v ∈ U → f (Fr.mE v) = f (Fr.outE v) :=
  exists_first_coordinate_graph G Fr U hac hi

/-- **Lemma 3.1** (`lem:q-exists`).  In the setting of Section 3 (a bridgeless cubic graph `G`,
`M` and `U` as in Lemma 2.1, a cyclic orientation `Fr` of the circuits of `F`, and a first
coordinate `f` satisfying `(3.1)`, `eq:f-rule`), there is `q : E(R) → {1, -1}` satisfying
`(3.5)` (`eq:target`) for every circuit `C` of `F`: the sum
`b_C(q) = ∑_{v ∈ V_ord(C)} f(e⁻(v)) q(e_v)` is `0` if `deg_U(C) = 0` and non-zero if
`deg_U(C) = 1`.  Only property (ii) of Lemma 2.1 is needed. -/
theorem lemma_3_1 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) {M : Finset E} (U : Finset E)
    (hii : ∀ Z : Finset (Circ G M), (∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)) →
      Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card)
    (Fr : Frame G M) (f : E → ZMod 3) (hf : ∀ v, f (Fr.outE v) = 1 ∨ f (Fr.outE v) = -1)
    (hford : ∀ v, Fr.mE v ∉ U → f (Fr.outE v) = -f (Fr.outE (Fr.nx.symm v)))
    (hfspec : ∀ v, Fr.mE v ∈ U → f (Fr.outE v) = f (Fr.outE (Fr.nx.symm v))) :
    ∃ q : E → ZMod 3, (∀ e ∈ M \ U, q e = 1 ∨ q e = -1) ∧ ∀ C : Circ G M,
      (qdeg G M U C = 0 → ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C ∧ Fr.mE v ∉ U),
          f (Fr.outE (Fr.nx.symm v)) * q (Fr.mE v) = 0) ∧
      (qdeg G M U C = 1 → ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C ∧ Fr.mE v ∉ U),
          f (Fr.outE (Fr.nx.symm v)) * q (Fr.mE v) ≠ 0) :=
  q_exists_graph G hcubic hb U hii Fr f hf hford hfspec

/-! ### Section 4 -/

/-- **Lemma 4.1** (`lem:mitre`).  For every `x ≠ 0`, `𝓜ₓ` is isomorphic to the mitre
configuration; a homomorphism `φ : 𝓜ₓ → C(A)` satisfies `3 φ(-x) = 0`, and `φ(-x)` has order
`3`. -/
theorem lemma_4_1 {x : ZMod 3 × ZMod 3} (hx : x ≠ 0) :
    IsIso (Mx x) mitre ∧ ∀ (A : Type) [AddCommGroup A] (φ : ZMod 3 × ZMod 3 → A),
      IsHomToC A (Mx x) φ → 3 • φ (-x) = 0 ∧ addOrderOf (φ (-x)) = 3 :=
  ⟨Mx_isIso_mitre hx, fun _ _ _ hφ ↦
    ⟨three_nsmul_eq_zero_of_isHomToC hx hφ, addOrderOf_eq_three_of_isHomToC hx hφ⟩⟩

/-- **Remark 4.2.**  No `𝓜ₓ` admits a homomorphism to `C(ℤ)`. -/
theorem remark_4_2 {x : ZMod 3 × ZMod 3} (hx : x ≠ 0) (φ : ZMod 3 × ZMod 3 → ℤ) :
    ¬ IsHomToC ℤ (Mx x) φ :=
  not_isHomToC_Mx_int hx φ

/-- **Corollary 4.3** (`cor:transfer`).  Let `c` be a proper `ℤ₃ × ℤ₃`-colouring of a cubic graph
that is not `3`-edge-colourable, and let `𝓞` be the set of blocks of `C(ℤ₃ × ℤ₃)` that are not
the set of colours at any vertex.  For `A = ℤ₄ × ℤ₂`, `ℤ₁₀`, `ℤ₁₁`, a mapping `ψ` of the colours
with `ψ ∘ c` a proper `A`-colouring exists if and only if `𝓞` contains a triangle. -/
theorem corollary_4_3 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hn : ¬ IsThreeEdgeColourable G) {c : E → ZMod 3 × ZMod 3} (hc : IsProperColouring G c) :
    ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 4 × ZMod 2, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 10, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) ∧
      ((∃ ψ : ZMod 3 × ZMod 3 → ZMod 11, IsProperColouring G (fun e ↦ ψ (c e))) ↔
        HasTriangle (C33 \ usedBlocks G c)) :=
  transfer G hcubic hn hc

/-- **Section 4, closing remark.**  The blocks of `C(ℤ₃ × ℤ₃)` outside a triangle form a copy of
`A₅`; hence a cubic graph is `A₅`-colourable (by any configuration isomorphic to `A₅`) if and
only if it has a proper `ℤ₃ × ℤ₃`-colouring that leaves a triangle unused. -/
theorem section_4_A5_colourable {b₁ b₂ b₃ : Finset (ZMod 3 × ZMod 3)} (h₁ : b₁ ∈ C33)
    (h₂ : b₂ ∈ C33) (h₃ : b₃ ∈ C33) (ht : IsTriangle b₁ b₂ b₃) :
    IsIso (C33 \ {b₁, b₂, b₃}) A5 :=
  isIso_sdiff_triangle h₁ h₂ h₃ ht

/-- **Section 4, closing remark, the colouring statement.** -/
theorem section_4_A5_colourable_iff {P : Type*} [DecidableEq P] (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) {T : Finset (Finset P)} (hT : IsIso T A5) :
    (∃ c : E → P, IsConfigColouring G T c) ↔
      ∃ c : E → ZMod 3 × ZMod 3, IsProperColouring G c ∧ HasTriangle (C33 \ usedBlocks G c) :=
  a5Colourable_iff' G hcubic hT

/-! ### Literature used in the proofs -/

/-- **MS05, Theorem 1.1** (Máčajová–Škoviera).  Every bridgeless cubic graph has a Fano
colouring (a proper `ℤ₂³`-colouring) that uses at most six lines. -/
theorem ms05_theorem_1_1 (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) :
    ∃ c : E → ZMod 2 × ZMod 2 × ZMod 2, IsProperColouring G c ∧ numLines G c ≤ 6 :=
  exists_fano_six_lines G hcubic hb

/-- **Jaeger.**  A finite loopless multigraph with no edge cut of size one or three has a
nowhere-zero `ℤ₂ × ℤ₂`-flow. -/
theorem jaeger_klein_flow {W F : Type*} [Fintype W] [Fintype F] [DecidableEq W] [DecidableEq F]
    (H : CDCLean.FiniteGraph W F) (h : NoOddSmallCut H) :
    Nonempty (H.NowhereZeroFlow (Fin 2 → ZMod 2)) :=
  kleinFlow_of_noOddSmallCut H h

/-- **Perfect matchings and three-edge cuts.**  A bridgeless cubic graph has a perfect matching
meeting every three-edge cut in exactly one edge (from Edmonds' perfect matching polytope). -/
theorem perfectMatching_meeting_threeCuts_once (G : LoopMultigraph V E)
    (hcubic : ∀ v, G.degree v = 3) (hb : G.IsBridgeless) :
    ∃ M : Finset E, (∀ v, G.degreeIn M v = 1) ∧
      ∀ X : Finset V, (G.dangling X).card = 3 → (M ∩ G.dangling X).card = 1 :=
  exists_pm_threeCut G hcubic hb

end GraphPuzzles.GroupColourings.Claims
