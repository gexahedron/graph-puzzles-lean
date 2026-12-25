module

public import GraphPuzzles.SixPoles.KempeDecomp
public import GraphPuzzles.SixPoles.KMNProblems
public import GraphPuzzles.SixPoles.Critical
public import GraphPuzzles.SixPoles.Catalogue
public import GraphPuzzles.SixPoles.RectSq
public import GraphPuzzles.SixPoles.OneExtra
public import GraphPuzzles.SixPoles.Scope
public import GraphPuzzles.SixPoles.LinearSystemData

@[expose] public section

/-!
# Claims of the six-poles lane (gp4_3_e13, *Non-removable hexagons and the colour set E₁₃*)

Graphs are `GraphPuzzles.LoopMultigraph`s.  An ordered cubic `6`-pole is a `Pole H 6`: a set `Es`
of pole edges of `H`, a set `inner` of cubic inner vertices and six distinct terminal vertices
`term t`, one at the outer end of each free end; `AllLive` says that every terminal carries a
pole edge (so `P` has six free ends, possibly joined in pairs by free edges).  A colouring is a
nowhere-zero `ℤ₂ × ℤ₂`-labelling of the pole edges that is proper at the inner vertices
(`IsColouring`); `bd g` is the induced colour vector and `Col P ⊆ Fin 31` the colour set, with
the `31` types in the order of KMN13, Table 1.  `Eset i` and `Aset j` are the colour sets
`𝓔ᵢ, 𝓐ⱼ` of KMN13, Table 2, decoded from their characteristic integers.

Snarks, `3`-arrays (`MatchingTriple`), optimal arrays, cores and the colouring defect are those
of `GraphPuzzles.DefectThree`; `ProperOff S g` is a `3`-edge-colouring of `G - S`.

Paper numbering: Lemma 2.1 = Parity Lemma, then Lemmas kempe-decomp, rect-sq, prop-rules,
hex-partition, elim-U0, Theorems five-obstructions, problem79, catalogue-reduction, Corollaries
kmn-problems, critical, Propositions e25, exact-partners, Lemma six-minimal (labels of the
paper's source).
-/

namespace GraphPuzzles.SixPoles.Claims

open GraphPuzzles GraphPuzzles.LoopMultigraph GraphPuzzles.SixPoles

set_option linter.unusedSectionVars false

variable {V E V' E' : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Fintype V'] [Fintype E'] [DecidableEq V'] [DecidableEq E']

/-! ## Section 2: poles, colour sets, Kempe chains -/

/-- **Lemma 2.1 (Parity Lemma).** The colours on the free ends of a coloured `k`-pole sum to
`0` in `ℤ₂ × ℤ₂`. -/
theorem parity {H : LoopMultigraph V E} {k : ℕ} {P : Pole H k} {g : E → Color}
    (hg : P.IsColouring g) : ∑ t, P.bd g t = 0 :=
  hg.sum_bd

/-- **Lemma kempe-decomp.** For a pair of colours (the colour `γ ≠ 0` outside it), the
colourings fall into classes `kclass γ g`: each class contains `g`, consists of colourings, and
is the class of each of its members; its colourings induce exactly the vectors
`Q_{r,s}(x, M) = Qset γ x m` for `x = ∂g` and the matching `m` of the `{r,s}`-Kempe paths, each
induced by exactly `2 ^ c` colourings of the class (here `c = 0`). -/
theorem kempe_decomp {H : LoopMultigraph V E} {k : ℕ} (P : Pole H k) (hl : ∀ t, P.Live t)
    {γ : Color} (hγ : γ ≠ 0) :
    (∀ g, P.IsColouring g → g ∈ P.kclass γ g ∧ ∀ g' ∈ P.kclass γ g, P.IsColouring g') ∧
    (∀ g, P.IsColouring g → ∀ g' ∈ P.kclass γ g, P.kclass γ g' = P.kclass γ g) ∧
    ∀ g, P.IsColouring g → ∃ (x : Word k) (m : Fin k → Fin k) (c : ℕ),
      x = P.bd g ∧ (∀ i, m (m i) = i) ∧ (∀ i, m i = i ↔ x i = γ) ∧
      (P.kclass γ g).image P.bd = Pole.Qset γ x m ∧
      ∀ y ∈ Pole.Qset γ x m, ((P.kclass γ g).filter fun g' ↦ P.bd g' = y).card = 2 ^ c :=
  P.kempe_decomp hl hγ

/-- **Lemma kempe-decomp, last assertion** (KMN13, Proposition 1). The colour set of a
colourable `6`-pole is Kempe-closed. -/
theorem kempeClosed_Col {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive)
    {g : E → Color} (hg : P.IsColouring g) : KempeClosed P.Col :=
  P.kempeClosed_Col hl hg

/-- **Lemma rect-sq (i).** If `Col(P) ⊆ 𝒳` and `A ∉ 𝒳`, there are integers `q_C ≥ 0`, one
for each `4`-cycle `C` of the bichromatic graph of `𝒳` (`cycOf X`, as sets of pairs), such that
the count of every bichromatic type `B_e` is the sum of the `q_C` over the `4`-cycles through
`e`. -/
theorem rect_sq_i {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive) {X : ColourSet}
    (hX : P.Col ⊆ X) (hA : tA ∉ X) :
    ∃ q : Finset (Fin 15) → ℕ, ∀ p : Fin 15,
      P.count (tB p) = ∑ C ∈ (cycOf X).filter (fun C ↦ p ∈ C), q C :=
  P.rect_sq_i hl hX hA

/-- **Lemma rect-sq (i)**, the case of a pair on no `4`-cycle: if `B_e ∉ 𝒳` then the count of
`B_e` is `0` (more generally, it is `0` when no `4`-cycle of the bichromatic graph passes
through `e`). -/
theorem rect_sq_i_zero {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive) {X : ColourSet}
    (hX : P.Col ⊆ X) (hA : tA ∉ X) {p : Fin 15} (hp : tB p ∉ X) : P.count (tB p) = 0 :=
  P.rect_sq_i_zero hl hX hA hp

/-- **Lemma rect-sq (ii).** If `L_e ∩ 𝒳 = {y}`, the type `y` has count `0`. -/
theorem rect_sq_ii_one {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive)
    {X : ColourSet} (hX : P.Col ⊆ X) (p : Fin 15) (y : Fin 31) (h : Le p ∩ X = {y}) :
    P.count y = 0 :=
  P.rule_one hl hX p y h

/-- **Lemma rect-sq (ii).** If `L_e ∩ 𝒳 = {y, z}`, the types `y` and `z` have equal counts. -/
theorem rect_sq_ii_two {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive)
    {X : ColourSet} (hX : P.Col ⊆ X) (p : Fin 15) (y z : Fin 31) (h : Le p ∩ X = {y, z})
    (hyz : y ≠ z) : P.count y = P.count z :=
  P.rule_two hl hX p y z h hyz

/-- **Lemma prop-rules** and its converse: a set of types is Kempe-closed iff it is nonempty
and satisfies conditions (i)–(iii). -/
theorem kempeClosed_iff_rules {X : ColourSet} :
    KempeClosed X ↔ X.Nonempty ∧ PR1 X ∧ PR2 X ∧ PR3 X :=
  SixPoles.kempeClosed_iff_rules

/-! ## Section 3: the five obstructions -/

/-- **Theorem five-obstructions.** If `Col(P) ⊆ 𝓔ᵢ` for some `i ∈ {13, 14, 15, 16, 28}`, then
`P` is uncolourable. -/
theorem five_obstructions {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive) {i : ℕ}
    (hi : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 28) (h : P.Col ⊆ Eset i) (g : E → Color) :
    ¬ P.IsColouring g :=
  P.five_obstructions hl hi h g

/-- **Remark linear-system (3.1).** For an ordered cubic `6`-pole with `Col(P) ⊆ 𝒳`, the
numbers `λ_Q = ∑_{Q(O) = Q} 2 ^ c(O)` over the Kempe classes `O` for the colours `1, 2` solve the
linear system of `𝒳` (`IsSol`: `λ ≥ 0`, supported on the sets `Q_{1,2}(x, M) ⊆ S₃ · 𝒳`, with
`n(κ v) = n(v)` for `n(v) = ∑_{Q ∋ v} λ_Q`), and `n(v)` is the count of the type of `v`. -/
theorem linear_system_pole {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive)
    {X : ColourSet} (hX : P.Col ⊆ X) :
    IsSol X (poleLam P) ∧ (∀ v, nSum (poleLam P) v = P.N v) ∧
      ∀ v, Admissible v → nSum (poleLam P) v = P.count (typ v) :=
  pole_solution hl hX

/-- **Remark linear-system (3.1).** The linear system has only the zero solution for
`𝓔₁₃, 𝓔₁₄, 𝓔₁₅, 𝓔₁₆, 𝓔₂₈`, and a nonzero solution for each of the other `33` members of
`𝓕` (`𝓔ᵢ`, `i ≤ 28`, and `𝓐ⱼ`, `1 ≤ j ≤ 9`). -/
theorem linear_system :
    (∀ i ∈ ({13, 14, 15, 16, 28} : Finset ℕ), ∀ lam, IsSol (Eset i) lam → lam = 0) ∧
    (∀ i < 29, i ∉ ({13, 14, 15, 16, 28} : Finset ℕ) → ∃ lam, IsSol (Eset i) lam ∧ lam ≠ 0) ∧
    (∀ j, 1 ≤ j → j ≤ 9 → ∃ lam, IsSol (Aset j) lam ∧ lam ≠ 0) :=
  ⟨zero_only, nonzero_E, nonzero_A⟩

/-- **Remark linear-system (3.1)**, consequence: the linear system alone proves Theorem
five-obstructions. -/
theorem five_obstructions_linear {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive)
    {i : ℕ} (hi : i ∈ ({13, 14, 15, 16, 28} : Finset ℕ)) (h : P.Col ⊆ Eset i) (g : E → Color) :
    ¬ P.IsColouring g :=
  uncolourable_of_system hl hi h g

/-- **Corollary kmn-problems.** No nonempty subset of `𝓔₁₃, 𝓔₁₄, 𝓔₁₅, 𝓔₁₆, 𝓔₂₈` is realisable;
these five sets are Kempe-closed and unrealisable, so a Kempe-closed unrealisable set exists
(KMN13, Problem 1: yes; Problem 2: no). -/
theorem kmn_problems :
    (∀ i, FiveIdx i → ∀ Y : ColourSet, Y.Nonempty → Y ⊆ Eset i → ¬ Realisable Y) ∧
    (∀ i, FiveIdx i → KempeClosed (Eset i) ∧ ¬ Realisable (Eset i)) ∧
    (∃ X : ColourSet, KempeClosed X ∧ ¬ Realisable X) :=
  SixPoles.kmn_problems

/-! ## Section 4: six-cycles in snarks -/

/-- **Steffen, Corollary 2.5.** Every `3`-array of a snark leaves at least three edges
uncovered. -/
theorem three_le_uncovered {H : LoopMultigraph V E} (hc : ∀ v, H.degree v = 3)
    (hl : ∀ e, H.endAt e 0 ≠ H.endAt e 1) (hn : ¬ ∃ g : E → Color, H.ProperOff ∅ g)
    (M : H.MatchingTriple) : 3 ≤ M.uncovered.card :=
  SixPoles.three_le_uncovered hc hl hn M

/-- **Lemma hex-partition.** For an admissible colour vector `x` on the six spokes of a
hexagon, `x` extends to the hexagon (`capInd`) iff its type lies in `Col(H₆)`, and `isK x` iff
its type lies in `𝒦`. -/
theorem hex_partition {x : Word 6} (hx : Admissible x) :
    (capInd x = true ↔ typ x ∈ HexCol) ∧ (isK x = true ↔ typ x ∈ Kset) :=
  SixPoles.hex_partition hx

/-- **The cycle `6`-pole `H₆`** (§4.1): the hexagon with one dangling edge at each vertex,
built as an explicit pole.  It induces exactly the colour vectors accepted by the partial-sum
criterion `capInd`, and `Col(H₆) = (1; E(C₆); {3, 7, 8, 15})`. -/
theorem hex_pole (x : Word 6) :
    hexPole.AllLive ∧ ((∃ g, hexPole.IsColouring g ∧ hexPole.bd g = x) ↔ capInd x = true) ∧
      hexPole.Col = HexCol :=
  ⟨hexPole_allLive, vec_hex x, Col_hex⟩

/-- **Lemma hex-partition**, in full: `Col(H₆)`, `𝒦`, `π₀(𝓔₁₃)` and `𝒰` described by the
cyclic distances of pairs and matchings, their sizes `11, 2, 12, 6`, and the partition of
`Ω`. -/
theorem hex_partition_sets :
    hexPole.Col = triple true {0, 5, 9, 12, 14, 4} {2, 6, 7, 14} ∧
    hexPole.Col = {tA} ∪ (Finset.univ.filter fun p ↦ pdist p = 1).image tB ∪
      (Finset.univ.filter fun q ↦ mdists q = [1, 1, 3] ∨ mdists q = [3, 3, 3]).image tT ∧
    hexPole.Col.card = 11 ∧
    Kset = {tT 0, tT 12} ∧ Kset = {typ (wd 1 1 2 2 3 3), typ (wd 1 2 2 3 3 1)} ∧
    Kset = (Finset.univ.filter fun q ↦ mdists q = [1, 1, 1]).image tT ∧
    Estar = permSet piMap (Eset 13) ∧
    Estar = triple false (Finset.univ.filter fun p ↦ pdist p ≠ 1) {4, 8, 10} ∧
    ({4, 8, 10} : Finset (Fin 15)) = Finset.univ.filter (fun q ↦ mdists q = [2, 2, 3]) ∧
    Estar.card = 12 ∧
    Uset = (Finset.univ.filter fun q ↦ mdists q = [1, 2, 2]).image tT ∧ Uset.card = 6 ∧
    Disjoint hexPole.Col Kset ∧ Disjoint hexPole.Col Estar ∧ Disjoint hexPole.Col Uset ∧
    Disjoint Kset Estar ∧ Disjoint Kset Uset ∧ Disjoint Estar Uset ∧
    hexPole.Col ∪ Kset ∪ Estar ∪ Uset = Omega :=
  hex_partition_full

/-- The remark after Lemma hex-partition: up to the order of its free ends, `H₆` is the atomic
`6`-pole `A₇` of KMN13. -/
theorem hex_eq_A7 : hexPole.Col = permSet ![0, 4, 2, 3, 1, 5] (Aset 7) :=
  hexCol_eq_A7

/-- **Lemma one-extra.** An extra edge `f = vᵢvⱼ` of a six-cycle is, up to a symmetry of the
cycle, `v₁v₂`, `v₁v₃` or `v₁v₄` (by the cyclic distance `1, 2, 3`), and the colour sets of the
three ordered `4`-poles `H_f` are `{1111, 1122, 1221}`, `{1111, 1122, 1221}` and
`{1111, 1122, 1212}`. -/
theorem one_extra_table :
    (∀ i j : Fin 6, i ≠ j → ∃ r refl,
      ((dihedral r refl i = 0 ∧ dihedral r refl j = cdist i j) ∨
        (dihedral r refl j = 0 ∧ dihedral r refl i = cdist i j)) ∧
      1 ≤ cdist i j ∧ cdist i j ≤ 3 ∧ (cdist i j = 1 ↔ (j = i + 1 ∨ i = j + 1))) ∧
    hfPole1.Col4 = {typ4 ![c₁, c₁, c₁, c₁], typ4 ![c₁, c₁, c₂, c₂], typ4 ![c₁, c₂, c₂, c₁]} ∧
    hfPole2.Col4 = {typ4 ![c₁, c₁, c₁, c₁], typ4 ![c₁, c₁, c₂, c₂], typ4 ![c₁, c₂, c₂, c₁]} ∧
    hfPole3.Col4 = {typ4 ![c₁, c₁, c₁, c₁], typ4 ![c₁, c₁, c₂, c₂], typ4 ![c₁, c₂, c₁, c₂]} ∧
    hfPole1.Col4.card = 3 ∧ hfPole2.Col4.card = 3 ∧ hfPole3.Col4.card = 3 :=
  ⟨chord_normal_form, one_extra⟩

/-- The observation on `CS₁₀` used in Lemma inducedness: a colourable ordered cubic `4`-pole
has at least two colour types. -/
theorem two_le_card_Col4 {H : LoopMultigraph V E} (P : Pole H 4) (hl : ∀ t, P.Live t)
    {g : E → Color} (hg : P.IsColouring g) : 2 ≤ P.Col4.card :=
  SixPoles.two_le_card_Col4 P hl hg

/-- **Lemma elim-U0.** A pole with `Col(P) ⊆ π₀(𝓔₁₃) ∪ 𝒰` has `Col(P) ⊆ π₀(𝓔₁₃)`. -/
theorem elim_U0 {H : LoopMultigraph V E} (P : Pole H 6) (hl : P.AllLive)
    (h : P.Col ⊆ Estar ∪ Uset) : P.Col ⊆ Estar :=
  P.elim_U0 hl h

/-- **Theorem problem79.** Let `G` be a snark and `C` a six-cycle such that `G - V(C)` is
`3`-edge-colourable.  Then `G` has colouring defect `3`, `C` is induced, and `C` is a core
hexagon: the core of an optimal `3`-array with three uncovered edges. -/
theorem problem79 {H : LoopMultigraph V E} (hs : H.IsSnark) (C : SixCycle H)
    (hext : ∃ g₀, H.ProperOff C.vset g₀) :
    H.HasColoringDefect 3 ∧ (∀ e, (∀ k, H.endAt e k ∈ C.vset) → ∃ m, C.h m = e) ∧
      ∃ M : H.MatchingTriple, M.IsOptimal ∧ M.uncovered.card = 3 ∧
        M.core = Finset.univ.image C.h :=
  C.problem79 hs hext

/-- **Corollary critical (1).** Every six-cycle of a snark of colouring defect at least `4` is
removable. -/
theorem removable_of_defect {H : LoopMultigraph V E} (hs : H.IsSnark) {d : ℕ}
    (hd : H.HasColoringDefect d) (h4 : 4 ≤ d) (C : SixCycle H) :
    ¬ ∃ g, H.ProperOff C.vset g :=
  SixPoles.removable_of_defect hs hd h4 C

/-- **Corollary critical (2).** A critical snark has colouring defect `3` iff it contains a
six-cycle. -/
theorem critical_defect_three_iff {H : LoopMultigraph V E} (hs : H.IsSnark)
    (hcrit : H.IsCritical) : H.HasColoringDefect 3 ↔ Nonempty (SixCycle H) :=
  SixPoles.critical_defect_three_iff hs hcrit

/-- **Corollary critical (3).** Every six-cycle of a critical snark is induced and a core
hexagon. -/
theorem critical_core {H : LoopMultigraph V E} (hs : H.IsSnark) (hcrit : H.IsCritical)
    (C : SixCycle H) :
    (∀ e, (∀ k, H.endAt e k ∈ C.vset) → ∃ m, C.h m = e) ∧
      ∃ M : H.MatchingTriple, M.IsOptimal ∧ M.uncovered.card = 3 ∧
        M.core = Finset.univ.image C.h :=
  SixPoles.critical_core hs hcrit C

/-! ## Section 5: the catalogue -/

/-- The atomic colour sets `𝓐₁, 𝓐₂, 𝓐₃, 𝓐₅, 𝓐₈` are realisable (explicit poles). -/
theorem realisable_atom {j : ℕ} (hj : AtomIdx j) : Realisable (Aset j) :=
  SixPoles.realisable_atom hj

/-- **Theorem catalogue-reduction (ii)** (the table of Section 5.1). -/
theorem catalogue_ii {i : ℕ} (hi : SeventeenIdx i) :
    ∃ π : Equiv.Perm (Fin 6), ∃ j, AtomIdx j ∧ Realisable (Aset j) ∧
      Realisable (permSet π (Aset j)) ∧ Eset i ∩ permSet π (Aset j) = ∅ :=
  SixPoles.catalogue_ii hi

/-- **Proposition e25**, equation (e25-comp): `Ω \ 𝓔₂₅ = τ(𝓔₁₅)`, `τ = (1, 4, 5, 6, 3, 2)`. -/
theorem e25_comp : Omega \ Eset 25 = permSet tau (Eset 15) :=
  SixPoles.e25_comp

/-- **Proposition e25.** No colourable `6`-pole `Q` has `Col(Q) ∩ ψ(𝓔₂₅) = ∅`. -/
theorem e25_not_disjoint {H : LoopMultigraph V E} {Q : Pole H 6} (hl : Q.AllLive)
    {g : E → Color} (hg : Q.IsColouring g) (ψ : Equiv.Perm (Fin 6)) :
    ¬ Disjoint Q.Col (permSet ψ (Eset 25)) :=
  SixPoles.e25_not_disjoint hl hg ψ

/-- **Proposition e25**, last assertion: a pole `P` with `𝓔₂₅ ⊆ Col(P)` is colour-disjoint from
no colourable `6`-pole. -/
theorem e25_not_colourDisjoint {H : LoopMultigraph V E} {H' : LoopMultigraph V' E'}
    {P : Pole H 6} (hP : Eset 25 ⊆ P.Col) {Q : Pole H' 6} (hl : Q.AllLive) {g : E' → Color}
    (hg : Q.IsColouring g) : ¬ ColourDisjoint P Q :=
  SixPoles.e25_not_colourDisjoint hP hl hg

/-- **Equation (three-comp).** `ρ(𝓔₂₃) = Ω \ 𝓔₉`, `ρ(𝓔₂₂) = Ω \ 𝓔₁₀`, `σ(𝓔₂₁) = Ω \ 𝓔₁₂` for
`ρ = (3, 4, 6, 5, 1, 2)` and `σ = (3, 4, 5, 6, 2, 1)`. -/
theorem three_comp :
    permSet rho (Eset 23) = Omega \ Eset 9 ∧ permSet rho (Eset 22) = Omega \ Eset 10 ∧
      permSet sigma (Eset 21) = Omega \ Eset 12 :=
  ⟨comp_23_9, comp_22_10, comp_21_12⟩

/-- **Lemma six-minimal.** Each of `𝓔₉, 𝓔₁₀, 𝓔₁₂, 𝓔₂₃, 𝓔₂₂, 𝓔₂₁` is Kempe-closed and has no
proper Kempe-closed subset. -/
theorem six_minimal {i : ℕ} (hi : SixIdx i) :
    KempeClosed (Eset i) ∧ ∀ Y : ColourSet, Y ⊆ Eset i → KempeClosed Y → Y = Eset i :=
  SixPoles.six_minimal hi

/-- **Proposition exact-partners.** For each of the six sets `𝓩` and each colourable `P` with
`Col(P) ⊆ 𝓩`: `Col(P) = 𝓩`, and every colourable `Q` colour-disjoint from `P` has
`Col(Q) = Ω \ 𝓩`. -/
theorem exact_partners {i : ℕ} (hi : SixIdx i) {H : LoopMultigraph V E}
    {H' : LoopMultigraph V' E'} {P : Pole H 6} (hl : P.AllLive) {g : E → Color}
    (hg : P.IsColouring g) (hsub : P.Col ⊆ Eset i) :
    P.Col = Eset i ∧ ∀ {Q : Pole H' 6}, Q.AllLive → ∀ {g' : E' → Color}, Q.IsColouring g' →
      ColourDisjoint P Q → Q.Col = Omega \ Eset i :=
  SixPoles.exact_partners hi hl hg hsub

/-- **Theorem catalogue-reduction**, the four classes: the index sets have `5 + 17 + 1 + 6`
elements and cover `{0, …, 28}`. -/
theorem classes_partition :
    fiveSet ∪ seventeenSet ∪ {25} ∪ sixSet = Finset.range 29 ∧
      fiveSet.card + seventeenSet.card + ({25} : Finset ℕ).card + sixSet.card = 29 :=
  SixPoles.classes_partition

/-- **Theorem catalogue-reduction.** Parts (i)–(iv). -/
theorem catalogue_reduction {H : LoopMultigraph V E} {H' : LoopMultigraph V' E'} :
    (∀ i, FiveIdx i → ∀ P : Pole H 6, P.AllLive → P.Col ⊆ Eset i → ∀ g, ¬ P.IsColouring g) ∧
    (∀ i, SeventeenIdx i → ∃ π : Equiv.Perm (Fin 6), ∃ j, AtomIdx j ∧ Realisable (Aset j) ∧
      Eset i ∩ permSet π (Aset j) = ∅) ∧
    (Omega \ Eset 25 = permSet tau (Eset 15) ∧
      ∀ P : Pole H 6, Eset 25 ⊆ P.Col → ∀ Q : Pole H' 6, Q.AllLive → ∀ g, Q.IsColouring g →
        ¬ ColourDisjoint P Q) ∧
    (permSet rho (Eset 23) = Omega \ Eset 9 ∧ permSet rho (Eset 22) = Omega \ Eset 10 ∧
      permSet sigma (Eset 21) = Omega \ Eset 12 ∧
      ∀ i, SixIdx i → ∀ P : Pole H 6, P.AllLive → ∀ g, P.IsColouring g → P.Col ⊆ Eset i →
        P.Col = Eset i ∧ ∀ Q : Pole H' 6, Q.AllLive → ∀ g', Q.IsColouring g' →
          ColourDisjoint P Q → Q.Col = Omega \ Eset i) :=
  SixPoles.catalogue_reduction

/-! ## Remark scope (5.4) -/

/-- **Remark scope.** `𝓔₂₅` has no proper Kempe-closed subset (the computation after KMN13,
Theorem 2). -/
theorem e25_minimal {Y : ColourSet} (hY : Y ⊆ Eset 25) (hK : KempeClosed Y) : Y = Eset 25 :=
  SixPoles.e25_minimal hY hK

/-- **Remark scope, `𝓑 = 𝓔₁₅`.** If `Col(P) ⊆ ψ(Ω \ 𝓔₁₅)` for a colourable `P`, then
`Col(P) = ψ(τ⁻¹(𝓔₂₅))` and no colourable `6`-pole is colour-disjoint from `P`. -/
theorem scope_e15 {H : LoopMultigraph V E} {H' : LoopMultigraph V' E'} {P : Pole H 6}
    (hl : P.AllLive) {g : E → Color} (hg : P.IsColouring g) (ψ : Equiv.Perm (Fin 6))
    (hsub : P.Col ⊆ permSet ψ (Finset.univ \ Eset 15)) :
    P.Col = permSet ψ (Finset.univ \ Eset 15) ∧ P.Col = permSet (ψ.trans tau.symm) (Eset 25) ∧
      ∀ {Q : Pole H' 6}, Q.AllLive → ∀ {g' : E' → Color}, Q.IsColouring g' →
        ¬ ColourDisjoint P Q :=
  SixPoles.scope_e15 hl hg ψ hsub

/-- **Remark scope, the six sets.** If `Col(P) ⊆ ψ(Ω \ 𝓑)` for a colourable `P` and `𝓑` one of
`𝓔₉, 𝓔₁₀, 𝓔₁₂, 𝓔₂₁, 𝓔₂₂, 𝓔₂₃`, then `Col(P) = ψ(Ω \ 𝓑)` and `Col(Q) = ψ(𝓑)` for every
colourable `Q` colour-disjoint from `P`. -/
theorem scope_six {i : ℕ} (hi : SixIdx i) {H : LoopMultigraph V E} {H' : LoopMultigraph V' E'}
    {P : Pole H 6} (hl : P.AllLive) {g : E → Color} (hg : P.IsColouring g)
    (ψ : Equiv.Perm (Fin 6)) (hsub : P.Col ⊆ permSet ψ (Finset.univ \ Eset i)) :
    P.Col = permSet ψ (Finset.univ \ Eset i) ∧
      ∀ {Q : Pole H' 6}, Q.AllLive → ∀ {g' : E' → Color}, Q.IsColouring g' →
        ColourDisjoint P Q → Q.Col = permSet ψ (Eset i) :=
  SixPoles.scope_six hi hl hg ψ hsub

/-- **Remark scope, the undetermined cases.** For `𝓑 = 𝓐₁, 𝓐₃, 𝓐₄, 𝓐₅, 𝓐₉, 𝓔₄`, the set
`Ω \ 𝓑` contains an image of the colour set of `A₁₄, A₁₃, A₁₂, A₁₀, A₁₁, A₁⁺` of KMN13,
Table 3 (`T3set`), and an image of the realisable set `𝓐₂, 𝓐₁, 𝓐₁, 𝓐₁, 𝓐₃, 𝓐₁`; the two are not
images of each other, and the first is an image of no member of `𝓕`. -/
theorem scope_undetermined :
    ∀ c ∈ [(Aset 1, T3set 14, 2), (Aset 3, T3set 13, 1), (Aset 4, T3set 12, 1),
      (Aset 5, T3set 10, 1), (Aset 9, T3set 11, 3), (Eset 4, T3set 101, 1)],
    (∃ π₁ π₂ : Fin 6 → Fin 6, permSet π₁ c.2.1 ⊆ Finset.univ \ c.1 ∧
      permSet π₂ (Aset c.2.2) ⊆ Finset.univ \ c.1) ∧
    Realisable (Aset c.2.2) ∧
    (∀ σ : Equiv.Perm (Fin 6), permSet σ c.2.1 ≠ permSet σ (Aset c.2.2) ∧
      permSet σ (Aset c.2.2) ≠ c.2.1) ∧
    ∀ Z ∈ Fam, ∀ σ : Equiv.Perm (Fin 6), permSet σ Z ≠ c.2.1 :=
  SixPoles.scope_undetermined

/-- **Remark scope, `A₂⁺`.** The colour set of `A₂⁺` (KMN13, Table 3) properly contains an
image of `𝓔₉`; its complement is properly contained in the image `ζ` of `𝓔₂₃`, which has no
proper Kempe-closed subset; hence no Kempe-closed set is disjoint from `Col(A₂⁺)`, and no
colourable `6`-pole is colour-disjoint from a pole with that colour set. -/
theorem a2plus_closed {H : LoopMultigraph V E} {H' : LoopMultigraph V' E'} :
    (permSet ![0, 1, 3, 2, 4, 5] (Eset 9) ⊂ T3set 102 ∧
      zeta = permSet ![2, 3, 4, 5, 0, 1] (Eset 23) ∧ Finset.univ \ T3set 102 ⊂ zeta ∧
      ∀ Y, Y ⊆ zeta → KempeClosed Y → Y = zeta) ∧
    (∀ Y : ColourSet, KempeClosed Y → ¬ Disjoint Y (T3set 102)) ∧
    ∀ {P : Pole H 6}, P.Col = T3set 102 → ∀ {Q : Pole H' 6}, Q.AllLive →
      ∀ {g : E' → Color}, Q.IsColouring g → ¬ ColourDisjoint P Q :=
  SixPoles.a2plus_closed

end GraphPuzzles.SixPoles.Claims
