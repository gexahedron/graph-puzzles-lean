module

public import GraphPuzzles.CompatibleDecompositions.BasisAdjust
public import GraphPuzzles.CompatibleDecompositions.Corollaries
public import GraphPuzzles.CompatibleDecompositions.Loops
public import GraphPuzzles.CompatibleDecompositions.PolyExact
public import GraphPuzzles.CompatibleDecompositions.EvenCycles
public import GraphPuzzles.CompatibleDecompositions.TriLocal
public import GraphPuzzles.CompatibleDecompositions.AssembleOdd
public import GraphPuzzles.CompatibleDecompositions.Main
public import GraphPuzzles.CompatibleDecompositions.Examples
public import GraphPuzzles.CompatibleDecompositions.DimerDims
public import GraphPuzzles.CompatibleDecompositions.KunnethEq
public import GraphPuzzles.CompatibleDecompositions.SpecDualIff
public import GraphPuzzles.CompatibleDecompositions.PolyExactInt
public import GraphPuzzles.CompatibleDecompositions.OddRepAll
public import GraphPuzzles.CompatibleDecompositions.TriTransLocal
public import GraphPuzzles.CompatibleDecompositions.K5Example

@[expose] public section

/-!
# Checked statements: *Compatible circuit decompositions from 6 spanning trees* (GP III.5)

Graphs are `GraphPuzzles.LoopMultigraph`s.  Numbering follows the paper.  Every statement
below is proved without extra hypotheses: Theorem 1.1 (`theorem_1_1`), Corollary 1.2
(`corollary_1_2`, `corollary_1_2_edgeConnected`), Corollary 1.3 (`corollary_1_3`,
`corollary_1_3_edgeConnected`) and the lemmas and propositions of Sections 2–6 on the way.

Section 3 lives in the ambient chain space `Ch F α = (α → Option (Fin 3)) → F` (the part of
`⋀(⊕ D_i)` of degree at most one in each `D_i`); `Bound χ Y A c` says that `H_j(Y/A) = 0` for
all `j` with `6j < c`, i.e. `6μ(Y/A) ≥ c`.
-/

set_option linter.unusedSectionVars false

universe u

namespace GraphPuzzles.CompatibleDecompositions.Claims

open GraphPuzzles.CompatibleDecompositions

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- **Lemma 2.1** (`lem:triangles`).  Three positions form a triangle component of the conflict
graph `Γ` if and only if they are the edges of a `3`-cycle of `G` all of whose three
transitions are prescribed. -/
theorem lemma_2_1 (T : TransitionSystem G) (S : Finset E) :
    T.IsTriangleComponent S ↔ Nonempty (T.PrescribedTriangle S) :=
  ⟨fun h ↦ ⟨h.triangle⟩, fun ⟨P⟩ ↦ P.isTriangleComponent⟩

/-- **Lemma 2.3** (`lem:basis-adjust`).  If an allowed face gives a basis of `Q`, its palettes
can be re-chosen so that it is still a basis face and every one-position gap is colourable. -/
theorem lemma_2_3 (T : TransitionSystem G) {I : Finset E} {p : E → Palette}
    (hB : T.IsBasisFace I p) : ∃ p', T.IsBasisFace I p' ∧ T.GapCondition I p' :=
  hB.1.basis_adjust hB.2.1 hB.2.2

/-- **Lemma 2.4** (`lem:tri-trans`).  Translations on triangle components realise every
element of `L` as a change of the parity matrix of a proper colouring of `Γ`. -/
theorem lemma_2_4 (T : TransitionSystem G) {w : Mat V} (hw : w ∈ Lsp G T)
    (c : E → Fin 4) (hc : ProperColouring T c) :
    ∃ c' : E → Fin 4, ProperColouring T c' ∧
      parityMat G c' = parityMat G c + w :=
  exists_proper_add_of_mem_Lsp T hw c hc

/-- **Proposition 2.5** (`prop:reduction`).  If `Q` has a basis face, then `E(G)` has a
partition into at most four even subgraphs compatible with `T`. -/
theorem proposition_2_5 (T : TransitionSystem G) (hEul : Eulerian G) {I : Finset E}
    {p : E → Palette} (hB : T.IsBasisFace I p) :
    ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  T.prop_reduction hEul hB

/-- **Lemma 6.1** (`lem:poly-exact`).  Exactness of a cochain complex of finite free modules
over `K[x_σ]` in degrees `< s + |σ|`, from exactness of all its specialisations `E(a)` in
degrees `< s + trdeg_K K(a)`. -/
theorem lemma_6_1 {σ : Type} [Fintype σ] {K : Type u} [Field K]
    (E' : MatCx (MvPolynomial σ K)) (s : ℕ)
    (h : ∀ (F : Type u) [Field F] [Algebra K F] (a : σ → F) (j : ℕ),
      (j : Cardinal.{u}) < s + Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) →
      (E'.map (MvPolynomial.aeval a).toRingHom).ExactAt j) :
    ∀ j, j < s + Fintype.card σ → E'.ExactAt j :=
  poly_exact_trdeg σ K E' s h

/-- **Corollary 1.2, edge-connectivity clause** (proof at the end of Section 6).  An
`11`-edge-connected loopless Eulerian multigraph has six pairwise edge-disjoint spanning trees
(Nash-Williams–Tutte, formalised in `cdc_lean`). -/
theorem corollary_1_2_trees [Nonempty V] (hloop : Loopless G) (hEul : Eulerian G)
    (h11 : IsKEdgeConnected G 11) : HasDisjointSpanningTrees G 6 :=
  hasDisjointSpanningTrees_six hloop hEul h11

/-- **Corollary 1.2, first step.**  A compatible partition into at most four even subgraphs
gives a compatible circuit decomposition. -/
theorem corollary_1_2_decomposition {T : TransitionSystem G} {c : E → Fin 4}
    (hc : IsCompatibleEvenColouring G T c) :
    ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T :=
  exists_compatible_decomposition_of_colouring hc

/-- **Corollary 1.2, last assertion.**  A circuit decomposition compatible with the transitions
of a circuit decomposition `S` has no transition in common with `S` and shares no circuit
with it. -/
theorem corollary_1_2_mutual (hloop : Loopless G) (S S' : G.OrdinaryCircuitDecomposition)
    (h : CompatibleWith S' (decompTransitions S)) :
    (∀ v, Disjoint ((decompTransitions S).trans v) ((decompTransitions S').trans v)) ∧
      ∀ e : E, ∃ C ∈ S.circuits, e ∈ C.edges ∧ ∀ C' ∈ S'.circuits, C'.edges ≠ C.edges :=
  mutuallyCompatible_of_compatible hloop S S' h

/-- **Corollary 1.3, reduction to the loopless part.**  Deleting the loops keeps the graph
Eulerian and keeps the spanning trees, and a compatible partition of the loopless part for the
remaining pairs extends to a compatible partition of `E(G)` and to a compatible circuit
decomposition. -/
theorem corollary_1_3_reduction (hEul : Eulerian G) (htr : HasDisjointSpanningTrees G 6)
    (T : LoopTransitionSystem G) :
    Loopless (nonLoopPart G) ∧ Eulerian (nonLoopPart G) ∧
      HasDisjointSpanningTrees (nonLoopPart G) 6 ∧
      ∀ c' : NonLoop G → Fin 4,
        IsCompatibleEvenColouring (nonLoopPart G) (restrictTransitions T) c' →
          (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
          ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T := by
  refine ⟨nonLoopPart_loopless, nonLoopPart_eulerian hEul, nonLoopPart_trees htr,
    fun c' hc' ↦ ?_⟩
  obtain ⟨c, hc⟩ := extend_colouring T hc'
  exact ⟨⟨c, hc⟩, exists_loopCompatible_decomposition hc⟩

section Local

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- **Lemma 3.1** (`lem:tri-local`).  For a triangle component `Δ` (at most one selected
position), `6μ(𝒞_Δ) ≥ W_Δ`. -/
theorem lemma_3_1 (χ : Fnl F α) {S : Finset α} (hS : S.card ≤ 3) :
    Bound χ (triSp S) ⊥ (∑ i ∈ S, wtri (χ i)) :=
  lemma_tri_local χ hS

/-- **Lemma 3.2** (`lem:strong-surj`).  If `y` is strong, the contraction
`ι_{χ_y} : B_{xy} → D_x` is surjective. -/
theorem lemma_3_2 [CharP F 2] (χ : Fnl F α) {x y : α} (hxy : x ≠ y) (hy : IsStrong (χ y)) :
    (dimerSp x y : Submodule F (Ch F α)).map (ctr χ {x, y} {x}) = dsp {x} :=
  dimerSp_map_ctr_left χ hxy hy

/-- **Proposition 3.3** (`prop:paths`).  For the path with positions `L` (in order):
(3.1) `6μ(P₀) ≥ W̃₀`, (3.2) `6μ(Z₀) ≥ W̃₀ + 2` with `Z₀ = P₀/P₁`, and (3.3) `6μ(P₀) ≥ W̃₀ + 1`
when no position is zero and some position is weak. -/
theorem proposition_3_3 [CharP F 2] (χ : Fnl F α) (L : List α) (hL : L.Nodup) :
    Bound χ (pathCx L) ⊥ (wsum χ L) ∧
      Bound χ (pathCx L) (pathCx L.tail) (wsum χ L + 2) ∧
      ((∀ x ∈ L, χ x ≠ 0) → (∃ x ∈ L, IsWeak (χ x)) →
        Bound χ (pathCx L) ⊥ (wsum χ L + 1)) :=
  prop_paths χ L hL

/-- The path complex is the span of the faces of the path (rule (i), runs of length one or
two). -/
theorem pathCx_spanned_by_faces (L : List α) (hL : L.Nodup) :
    (pathCx L : Submodule F (Ch F α)) = cfgSp (adjL L) L.toFinset :=
  pathCx_eq_cfgSp L hL

/-- **Proposition 3.4 (i)** (`prop:even-cycles`).  For a cycle `C` of length `n ≥ 4` with a zero
position or two weak positions, `6μ(X) ≥ W̃_C`. -/
theorem proposition_3_4_i [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α}
    (hC : IsCyc adj S)
    (h : (∃ s ∈ S, χ s = 0) ∨ ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ IsWeak (χ s) ∧ IsWeak (χ t)) :
    Bound χ (cfgSp adj S) ⊥ (∑ i ∈ S, wt (χ i)) :=
  prop_cycles_i χ hC h

/-- **Proposition 3.4 (ii)** (`prop:even-cycles`).  For an even cycle `C`, `6μ(X) ≥ W̃_C` and
`6μ(𝒞_C) ≥ W̃_C`. -/
theorem proposition_3_4_ii [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α}
    (hC : IsCyc adj S) (hn : Even S.card) :
    Bound χ (cfgSp adj S) ⊥ (∑ i ∈ S, wt (χ i)) ∧
      Bound χ (evenSp adj S) ⊥ (∑ i ∈ S, wt (χ i)) :=
  ⟨prop_cycles_ii_X χ hC hn, prop_cycles_ii χ hC hn⟩

/-- **Lemma 4.2** (`lem:odd-rep`), first part: if `H_j(X') ≠ 0` for some `j < W_C/6`, then
`j = m` and `W_C ≥ 3n - 2`. -/
theorem lemma_4_2_degree [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α} {m : ℕ}
    (C : OddCyc adj S m) (hC : IsCyc adj S) (hm : 2 ≤ m) {j : ℕ}
    (hj : 6 * j < ∑ i ∈ S, twt (χ i)) (h : ¬ ExactRel χ (cfg3Sp adj S) ⊥ j) :
    j = m ∧ 3 * S.card ≤ ∑ i ∈ S, twt (χ i) + 2 :=
  lem_odd_rep_deg χ C hC hm hj h

/-- **Lemma 4.2** (`lem:odd-rep`), second part: if `6m < W_C` and `s₀` has the smallest weight,
then for a numbering starting at `s₀` every cycle of degree `m` of `X'` is homologous in `X'` to
a cycle in `K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2m-1}`. -/
theorem lemma_4_2_rep [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α} {m : ℕ}
    (hC : IsCyc adj S) (hS : S.card = 2 * m + 1) (hm : 2 ≤ m)
    (hW : 6 * m < ∑ i ∈ S, twt (χ i)) {s0 : α} (hs0 : s0 ∈ S)
    (hmin : ∀ i ∈ S, twt (χ s0) ≤ twt (χ i)) :
    ∃ C : OddCyc adj S m, C.e 0 = s0 ∧
      ∀ z ∈ (cfg3Sp adj S : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
        ∃ y ∈ (cfg3Sp adj S : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ (C.plc (-1)) :=
  lem_odd_rep χ hC hS hm hW hs0 hmin

/-- **Lemma 4.3** (`lem:all-full`): under the hypotheses of Lemma 4.2 every position is full. -/
theorem lemma_4_3 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α} {m : ℕ}
    (hC : IsCyc adj S) (hS : S.card = 2 * m + 1) (hm : 2 ≤ m) {j : ℕ}
    (hj : 6 * j < ∑ i ∈ S, twt (χ i)) (h : ¬ ExactRel χ (cfg3Sp adj S) ⊥ j) :
    ∀ i ∈ S, IsFull (χ i) :=
  lem_all_full χ hC hS hm hj h

/-- **Proposition 4.1** (`prop:odd-local`): on an odd cycle of length `2m+1 ≥ 5`,
`H_j(𝒞_C) = 0` for `6j < W_C`, except possibly when `j = m`, every position is full, and all
functionals are proportional to one covector. -/
theorem proposition_4_1 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α} {m : ℕ}
    (hC : IsCyc adj S) (hS : S.card = 2 * m + 1) (hm : 2 ≤ m) (j : ℕ)
    (hj : 6 * j < ∑ i ∈ S, twt (χ i)) :
    ExactRel χ (oddSp adj S m) ⊥ j ∨
      (j = m ∧ (∀ i ∈ S, IsFull (χ i)) ∧ ∃ c : Fin 3 → F, ∀ i ∈ S, ∃ t : F, χ i = t • c) :=
  prop_odd_local χ hC hS hm j hj

/-- **Proposition 5.2** (`prop:len5`), with "hence `μ(𝒞_C) ≥ 3`": `6μ(𝒞_C) ≥ 18` for an
aligned `5`-cycle. -/
theorem proposition_5_2_bound [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α}
    (hC : IsCyc adj S) (hS : S.card = 5) (hfull : ∀ i ∈ S, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ S, ∃ t : F, χ i = t • c) :
    Bound χ (oddSp adj S 2) ⊥ 18 := by
  have hW : ∑ i ∈ S, twt (χ i) = 15 := by rw [sum_twt_of_full χ hfull, hS]
  refine Aligned.prop_len5_bound χ hC hS hfull hal
    (repHyp_of_odd_rep χ hC hS le_rfl (by omega)) fun j hj ↦ ?_
  rcases prop_odd_local χ hC hS le_rfl j (by omega) with h | h
  · exact h
  · omega

/-- **Lemma 5.1** (`lem:common-line`), core identity: if `f(p)χ(p⋆) = χ(p)g(p⋆)` for all
palettes, then `f = (β + γσ)χ + γΦ`. -/
theorem lemma_5_1_core [CharP F 2] {c : Fin 3 → F} (hc : Aligned.Full c) {f g : Fin 3 → F}
    (h : ∀ p : Palette, ev f (pc p) * ev c (pc p.compl) = ev c (pc p) * ev g (pc p.compl)) :
    ∃ β γ : F, f = (β + γ * Aligned.sig c) • c + γ • Aligned.phi c :=
  Aligned.common_line_core hc h

/-- **Lemma 5.1** (`lem:common-line`), in the abstract form: a `⋆`-invariant space of functions
on the palettes, containing the constants, whose elements have the form `f(p)/χ(p) + t`,
consists of the functions `β + γ(σ + x(p))`. -/
theorem lemma_5_1 [CharP F 2] {c : Fin 3 → F} (hc : Aligned.Full c) (V : Submodule F (Palette → F))
    (hconst : ∀ t : F, (fun _ ↦ t) ∈ V)
    (hrep : ∀ ρ ∈ V, ∃ f : Fin 3 → F, ∃ t : F, ∀ p, ρ p = ev f (pc p) / ev c (pc p) + t)
    (hstar : ∀ ρ ∈ V, (fun p ↦ ρ p.compl) ∈ V) :
    ∀ ρ ∈ V, ∃ β γ : F, ∀ p, ρ p = β + γ * (Aligned.sig c + ev c (pc p)) :=
  Aligned.lemma_5_1 hc V hconst hrep hstar

/-- **Proposition 5.2** (`prop:len5`): for an aligned `5`-cycle (all positions full, all
functionals proportional), `H_2(𝒞_C) = 0`. -/
theorem proposition_5_2 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α}
    (hC : IsCyc adj S) (hS : S.card = 5) (hfull : ∀ i ∈ S, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ S, ∃ t : F, χ i = t • c) :
    ExactRel χ (oddSp adj S 2) ⊥ 2 :=
  prop_5_2_exact χ hC hS hfull hal

/-- **Proposition 5.3** (`prop:len7`): for an aligned `7`-cycle, if `H_3(𝒞_C) ≠ 0`, then
`χ_i(u) = 0` at every position. -/
theorem proposition_5_3 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α}
    (hC : IsCyc adj S) (hS : S.card = 7) (hfull : ∀ i ∈ S, IsFull (χ i))
    (hal : ∃ c : Fin 3 → F, ∀ i ∈ S, ∃ t : F, χ i = t • c) :
    ¬ ExactRel χ (oddSp adj S 3) ⊥ 3 → ∀ i ∈ S, ∑ a, χ i a = 0 :=
  prop_5_3 χ hC hS hfull hal

/-- **(6.1)** (`eq:commute`): `∂_k² = 0` and `∂_k ∂_l = ∂_l ∂_k`, for contractions with any two
families of functionals. -/
theorem eq_commute [CharP F 2] (χ χ' : Fnl F α) (x : Ch F α) :
    bd χ (bd χ x) = 0 ∧ bd χ (bd χ' x) = bd χ' (bd χ x) :=
  ⟨bd_bd χ x, bd_comm χ χ' x⟩

/-- **Künneth lower bound** (Section 6): `6μ(Y ⊗ Z) ≥ 6μ(Y) + 6μ(Z)` for graded subcomplexes
on disjoint position sets. -/
theorem kunneth_bound [CharP F 2] (χ : Fnl F α) {B : Finset α} {Y Z : Submodule F (Ch F α)}
    (hYB : Y ≤ inSp B) (hZB : Z ≤ offSp B) (hYg : Graded Y) (hZg : Graded Z)
    (hYc : IsSubcx χ Y) (hZc : IsSubcx χ Z) {a b : ℕ} (hY : Bound χ Y ⊥ a)
    (hZ : Bound χ Z ⊥ b) : Bound χ (Submodule.map₂ (mulB B) Y Z) ⊥ (a + b) :=
  bound_tensor χ hYB hZB hYg hZg hYc hZc hY hZ

end Local

section Global

variable {F : Type*} [Field F]

/-- **`U = ⊗_C U_C`** (Section 6): the faces on a closed set of positions split along a closed
subset. -/
theorem faceSp_tensor (T : TransitionSystem G) {C S : Finset E} (hC : T.IsClosed C)
    (hCS : Disjoint C S) :
    T.faceSp F (C ∪ S) = Submodule.map₂ (mulB C) (T.faceSp F C) (T.faceSp F S) :=
  TransitionSystem.faceSp_union hC hCS

/-- **`μ(U_F, ∂) ≥ Σ_C μ(U_C)`** over the components of `Γ` (Künneth formula). -/
theorem faceSp_bound_components [CharP F 2] (T : TransitionSystem G) (χ : Fnl F E)
    (c : Finset E → ℕ) (hloc : ∀ C ∈ T.comps, Bound χ (T.faceSp F C) ⊥ (c C)) :
    Bound χ (T.faceSp F Finset.univ) ⊥ (∑ C ∈ T.comps, c C) :=
  T.bound_faceSp_univ χ c hloc

/-- **`U_C ⊗ F = 𝒞_C`** (Section 6) for a triangle component. -/
theorem faceSp_triangle (T : TransitionSystem G) {e : E}
    (ht : T.IsTriangleComponent (T.comp e)) :
    T.faceSp F (T.comp e) = triSp (T.comp e) :=
  TransitionSystem.faceSp_eq_triSp F ht

/-- **`U_C ⊗ F = 𝒞_C`** for a path component, listed in order by `L`. -/
theorem faceSp_path (T : TransitionSystem G) {e : E} (hpath : ¬ T.IsCycleComp e)
    {L : List E} (hL : L.Nodup) (hLC : L.toFinset = T.comp e)
    (hadj : ∀ u ∈ T.comp e, ∀ v ∈ T.comp e, (T.conflict.Adj u v ↔ adjL L u v)) :
    T.faceSp F (T.comp e) = pathCx L :=
  TransitionSystem.faceSp_eq_pathCx F hpath hL hLC hadj

/-- Every path component of `Γ` has such a listing. -/
theorem path_listing (T : TransitionSystem G) (e : E) (hpath : ¬ T.IsCycleComp e) :
    ∃ L : List E, L.Nodup ∧ L.toFinset = T.comp e ∧
      ∀ u ∈ T.comp e, ∀ v ∈ T.comp e, (T.conflict.Adj u v ↔ adjL L u v) :=
  T.exists_path_listing e hpath

/-- **`U_C ⊗ F = 𝒞_C`** for an even cycle component. -/
theorem faceSp_even_cycle (T : TransitionSystem G) {e : E} (hcyc : T.IsCycleComp e)
    (hev : Even (T.comp e).card) :
    T.faceSp F (T.comp e) = evenSp T.conflict.Adj (T.comp e) :=
  TransitionSystem.faceSp_eq_evenSp F hcyc hev

/-- **`U_C ⊗ F = 𝒞_C`** for an odd cycle component of length `2m+1 ≥ 5` (rule (iv) of
Definition 2.2 is the configuration condition of Section 4). -/
theorem faceSp_odd_cycle (T : TransitionSystem G) {e : E} {m : ℕ} (hcyc : T.IsCycleComp e)
    (hn : (T.comp e).card = 2 * m + 1) (hm : 2 ≤ m) :
    T.faceSp F (T.comp e) = oddSp T.conflict.Adj (T.comp e) m :=
  TransitionSystem.faceSp_eq_oddSp F hcyc hn hm

/-- Cycle components of at least four positions are cycles in the sense of Section 3. -/
theorem cycle_component (T : TransitionSystem G) (e : E) (hcyc : T.IsCycleComp e)
    (h4 : 4 ≤ (T.comp e).card) : IsCyc T.conflict.Adj (T.comp e) :=
  T.isCyc_comp e hcyc h4

variable [Algebra F₂ F]

/-- **(6.2)** (`eq:chi-a`): `χ_i(p) = λ_a(b_i ⊗ p + L)` for `χ_i = Σ_k a_k χ_i^k`. -/
theorem eq_chi_a (T : TransitionSystem G) (a : Fin (rk G T) → F) (i : E) (p : Palette) :
    ev (chiA G T a i) (pc p) = lamL G T a (cls G T i p) :=
  ev_chiA G T a i p

/-- **The specialisation `ℰ(a)` is the dual of `(U_F, ∂(a))`** (Section 6.3): if
`H_j(U_F, ∂(a)) = 0` for `j < n`, then `H^j(ℰ(a)) = 0` for `j < n`. -/
theorem specialisation_dual (T : TransitionSystem G) (a : Fin (rk G T) → F) {n : ℕ}
    (hB : Bound (chiA G T a) (T.faceSp F Finset.univ) ⊥ (6 * n)) :
    ∀ j < n, (T.Ecx.map (MvPolynomial.aeval a).toRingHom).ExactAt j :=
  T.exactAt_of_bound a hB

end Global

/-- **Lemma 6.2** (`lem:trdeg`): `H_j(U_F, ∂(a)) = 0` for all `j < trdeg_{𝔽₂} 𝔽₂(a)`. -/
theorem lemma_6_2 (T : TransitionSystem G) (hT6 : HasDisjointSpanningTrees G 6)
    {F : Type*} [Field F] [Algebra F₂ F] (a : Fin (rk G T) → F) (j : ℕ)
    (hj : (j : Cardinal) < Algebra.trdeg F₂ (IntermediateField.adjoin F₂ (Set.range a))) :
    ExactRel (chiA G T a) (T.faceSp F Finset.univ) ⊥ j :=
  CompatibleDecompositions.lemma_6_2 T hT6 a j hj

/-- **(eq:exact)**: `H^j(ℰ) = 0` for all `j < r`. -/
theorem eq_exact (T : TransitionSystem G) (hT6 : HasDisjointSpanningTrees G 6) :
    ∀ j < rk G T, T.Ecx.ExactAt j :=
  CompatibleDecompositions.eq_exact T hT6

/-- **Extraction of a basis face** (end of Section 6): if `H^j(ℰ) = 0` for all `j < r`, then
`Q` has a basis face (via `ω_J` and the permanent formula in characteristic `2`). -/
theorem extraction (T : TransitionSystem G) (hex : ∀ j < rk G T, T.Ecx.ExactAt j) :
    ∃ I p, T.IsBasisFace I p :=
  TransitionSystem.exists_basisFace_of_exact hex

/-- **Theorem 1.1** (`thm:main`).  Let `G` be a finite loopless Eulerian multigraph with six
pairwise edge-disjoint spanning trees, and `T` a partial `2`-transition system on `G`.  Then
`E(G)` can be partitioned into at most four even subgraphs (the colour classes of `c`) so that
the two edges of every transition of `T` lie in different parts. -/
theorem theorem_1_1 (hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) (T : TransitionSystem G) :
    ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  CompatibleDecompositions.theorem_1_1 hloop hEul hT6 T

/-- **Corollary 1.2** (`cor:12ec`).  Let `G` be a finite loopless Eulerian multigraph with six
pairwise edge-disjoint spanning trees.  Then every partial `2`-transition system admits a
compatible circuit decomposition.  In particular, `G` has a pair of mutually compatible circuit
decompositions, and they are distinct if `G` has an edge. -/
theorem corollary_1_2 (hloop : Loopless G) (hEul : Eulerian G)
    (hT6 : HasDisjointSpanningTrees G 6) :
    (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
      ∃ S S' : G.OrdinaryCircuitDecomposition, MutuallyCompatible S S' ∧
        CompatibleWith S' (decompTransitions S) ∧ (Nonempty E → S ≠ S') :=
  CompatibleDecompositions.corollary_1_2 hloop hEul hT6

/-- **Corollary 1.2**, "in particular" clause: the same for every `11`-edge-connected finite
loopless Eulerian multigraph. -/
theorem corollary_1_2_edgeConnected (hloop : Loopless G) (hEul : Eulerian G)
    (h11 : IsKEdgeConnected G 11) :
    (∀ T : TransitionSystem G, ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T) ∧
      ∃ S S' : G.OrdinaryCircuitDecomposition, MutuallyCompatible S S' ∧
        CompatibleWith S' (decompTransitions S) ∧ (Nonempty E → S ≠ S') :=
  CompatibleDecompositions.corollary_1_2_edgeConnected hloop hEul h11

/-- **Corollary 1.2**, "equivalently": for Eulerian multigraphs `11`- and `12`-edge-connectivity
coincide. -/
theorem corollary_1_2_eleven_iff_twelve (hEul : Eulerian G) :
    IsKEdgeConnected G 11 ↔ IsKEdgeConnected G 12 :=
  edgeConnected_eleven_iff hEul

/-- **Corollary 1.3** (`cor:loops`).  Let `G` be a finite Eulerian multigraph, possibly with
loops, with six pairwise edge-disjoint spanning trees, and `T` a partial `2`-transition system
of incidences.  Then `E(G)` has a partition into at most four even subgraphs compatible with `T`,
and `G` has a circuit decomposition compatible with `T`. -/
theorem corollary_1_3 (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T :=
  CompatibleDecompositions.corollary_1_3 hEul hT6 T

/-- **Corollary 1.3**, "in particular" clause: the same for every `12`-edge-connected finite
Eulerian multigraph with loops. -/
theorem corollary_1_3_edgeConnected (hEul : Eulerian G) (h12 : IsKEdgeConnected G 12)
    (T : LoopTransitionSystem G) :
    (∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c) ∧
      ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T :=
  CompatibleDecompositions.corollary_1_3_edgeConnected hEul h12 T

/-! ## Statements made in the prose of the paper

The paper states the following facts outside its numbered results (Section 1 and the remarks of
Sections 2, 3 and 6). -/

/-- **Section 1**: a partial system leaves an even number of edges unpaired at every vertex,
pairing them extends it to a `2`-transition system, and every decomposition or partition
compatible with the extension is compatible with the original system. -/
theorem partial_system_extends (hloop : Loopless G) (hEul : Eulerian G) (T : TransitionSystem G) :
    ∃ T' : TransitionSystem G, T.Extends T' ∧ T'.IsFull ∧
      (∀ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T' → CompatibleWith S T) ∧
      ∀ c : E → Fin 4, IsCompatibleEvenColouring G T' c → IsCompatibleEvenColouring G T c := by
  obtain ⟨T', hext, hfull⟩ := exists_full_extension hloop hEul T
  exact ⟨T', hext, hfull, fun _ h ↦ h.of_extends hext, fun _ h ↦ h.of_extends hext⟩

/-- **Section 1**: the transitions of a circuit decomposition form a `2`-transition system. -/
theorem decompTransitions_full (hloop : Loopless G) (S : G.OrdinaryCircuitDecomposition) :
    (decompTransitions S).IsFull :=
  decompTransitions_isFull hloop S

/-- **Section 1**: two circuit decompositions are mutually compatible (they have no transition
in common) if and only if each is compatible with the transitions of the other. -/
theorem mutuallyCompatible_iff_each (hloop : Loopless G) (S S' : G.OrdinaryCircuitDecomposition) :
    MutuallyCompatible S S' ↔
      CompatibleWith S' (decompTransitions S) ∧ CompatibleWith S (decompTransitions S') :=
  CompatibleDecompositions.mutuallyCompatible_iff hloop S S'

/-- **Section 1**: if the two edges of a transition of `T` form an edge cut of `G`, then every
circuit through one of them contains the other, and no circuit decomposition is compatible with
`T`. -/
theorem edgeCut_transition_obstruction (T : TransitionSystem G) {v : V} {t : Finset E}
    (ht : t ∈ T.trans v) {X : Finset V} (hX : edgeCut G X = t) :
    (∀ C : G.OrdinaryCircuit, ∀ e ∈ t, e ∈ C.edges → t ⊆ C.edges) ∧
      ¬ ∃ S : G.OrdinaryCircuitDecomposition, CompatibleWith S T :=
  not_compatible_of_edgeCut T ht hX

/-- `k` edge-disjoint spanning trees need `k(|V| - 1)` edges. -/
theorem trees_edge_count {k : ℕ} (h : HasDisjointSpanningTrees G k) :
    k * (Fintype.card V - 1) ≤ Fintype.card E :=
  card_mul_le_of_hasDisjointSpanningTrees h

/-- **Section 1**: `K₇` is `6`-edge-connected (and loopless Eulerian), but it has `21` edges,
while six edge-disjoint spanning trees of `K₇` would have `36`. -/
theorem K7_example :
    Loopless K7 ∧ Eulerian K7 ∧ IsKEdgeConnected K7 6 ∧ Fintype.card (Fin 21) = 21 ∧
      6 * (Fintype.card (Fin 7) - 1) = 36 ∧ ¬ HasDisjointSpanningTrees K7 6 :=
  ⟨K7_loopless, K7_eulerian, K7_edgeConnected, rfl, rfl, K7_not_six_trees⟩

/-- **Section 1** (`[FGJ07, Section 2]`): `K₅` (loopless, every pair of vertices joined by one
edge) has a circuit decomposition `S₅` into two circuits of length five, and no circuit
decomposition of `K₅` is compatible with the transitions of `S₅`. -/
theorem K5_example :
    Loopless K5 ∧ (∀ u v : Fin 5, u ≠ v →
      (Finset.univ.filter fun e : Fin 10 ↦ (K5.endAt e 0 = u ∧ K5.endAt e 1 = v) ∨
        (K5.endAt e 0 = v ∧ K5.endAt e 1 = u)).card = 1) ∧
      S5.circuits.length = 2 ∧ (∀ C ∈ S5.circuits, C.edges.card = 5) ∧
      ¬ ∃ S : K5.OrdinaryCircuitDecomposition, CompatibleWith S (decompTransitions S5) :=
  ⟨K5_loopless, K5_complete, CompatibleDecompositions.K5_example⟩

/-- **Section 1**: for a `k`-edge-connected `H`, the doubled multigraph `2H` is loopless (if `H`
is), Eulerian and `2k`-edge-connected, and the parallel pairs form a `2`-transition system on
it.  In particular `2H` is `6`-edge-connected for every `3`-edge-connected `H`, hence for every
`3`-connected cubic graph. -/
theorem double_example {H : LoopMultigraph V E} (hH : Loopless H) {k : ℕ}
    (hk : IsKEdgeConnected H k) :
    Loopless (double H) ∧ Eulerian (double H) ∧ IsKEdgeConnected (double H) (2 * k) ∧
      (parallelPairs H).IsFull :=
  ⟨double_loopless hH, double_eulerian, double_edgeConnected hk, parallelPairs_isFull⟩

/-- **Section 1**: the system of parallel pairs on `2H` has a compatible partition into at most
four even subgraphs if and only if four even subgraphs of `H` cover each edge exactly twice. -/
theorem parallelPairs_compatible_iff (H : LoopMultigraph V E) :
    (∃ c : E × Fin 2 → Fin 4, IsCompatibleEvenColouring (double H) (parallelPairs H) c) ↔
      ∃ S : Fin 4 → Finset E, (∀ k, H.IsEvenEdgeSet (S k)) ∧
        ∀ e, (Finset.univ.filter fun k ↦ e ∈ S k).card = 2 :=
  ⟨fun ⟨_, hc⟩ ↦ doubleCover_of_compatible hc, fun ⟨_, hS, h2⟩ ↦ compatible_of_doubleCover hS h2⟩

/-- **Section 1** (`[Zha12, Theorem 1.3.2]`, the direction used): if four even subgraphs of a
cubic graph cover each edge exactly twice, the graph has a proper `3`-edge-colouring (a proper
colouring by the three nonzero elements of `𝔽₂²`). -/
theorem cubic_doubleCover_colourable {H : LoopMultigraph V E} (hc : ∀ v, H.degree v = 3)
    {S : Fin 4 → Finset E} (hS : ∀ k, H.IsEvenEdgeSet (S k))
    (h2 : ∀ e, (Finset.univ.filter fun k ↦ e ∈ S k).card = 2) :
    ∃ g : E → Color, H.ProperOff ∅ g :=
  properOff_of_doubleCover hc hS h2

/-- **Section 1**: the Petersen graph `P` is cubic with no proper `3`-edge-colouring, so no four
even subgraphs of `P` cover each edge exactly twice; `2P` is `6`-edge-connected, and the system of
parallel pairs on `2P` has no compatible partition into fewer than five even subgraphs. -/
theorem petersen_example :
    (∀ v, LoopMultigraph.petersen.degree v = 3) ∧
      (¬ ∃ g : Fin 15 → Color, LoopMultigraph.petersen.ProperOff ∅ g) ∧
      (¬ ∃ S : Fin 4 → Finset (Fin 15), (∀ k, LoopMultigraph.petersen.IsEvenEdgeSet (S k)) ∧
        ∀ e, (Finset.univ.filter fun k ↦ e ∈ S k).card = 2) ∧
      IsKEdgeConnected (double LoopMultigraph.petersen) 6 ∧
      ¬ ∃ c : Fin 15 × Fin 2 → Fin 4,
        IsCompatibleEvenColouring (double LoopMultigraph.petersen)
          (parallelPairs LoopMultigraph.petersen) c :=
  ⟨FlowPolynomial.petersen_cubic, FlowPolynomial.petersen_not_colourable,
    petersen_no_four_doubleCover, petersen_double_edgeConnected, petersen_double_not_compatible⟩

/-- **Section 1**: every nonempty proper subset of `V(P)` is left by at least three edges of `P`,
so `2P` has three pairwise edge-disjoint spanning trees (Nash-Williams–Tutte), while the
conclusion of Theorem 1.1 fails for it: six trees cannot be replaced by three. -/
theorem three_trees_example :
    IsKEdgeConnected LoopMultigraph.petersen 3 ∧
      HasDisjointSpanningTrees (double LoopMultigraph.petersen) 3 ∧
      ¬ ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LoopMultigraph V E), Loopless G → Eulerian G → HasDisjointSpanningTrees G 3 →
          ∀ T : TransitionSystem G, ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c :=
  ⟨petersen_edgeConnected, petersen_double_three_trees, three_trees_not_enough⟩

/-- Nash-Williams–Tutte in the form used in Section 1: a loopless `2k`-edge-connected
multigraph has `k` edge-disjoint spanning trees. -/
theorem trees_of_edgeConnected [Nonempty V] (hloop : Loopless G) {k : ℕ}
    (h : IsKEdgeConnected G (2 * k)) : HasDisjointSpanningTrees G k :=
  hasDisjointSpanningTrees_of_edgeConnected hloop h

/-- **Lemma 2.4** (`lem:tri-trans`), in the paper's form: let `c` be a proper colouring of `Γ`,
`Δ` a triangle component and `L_Δ = span {b_e ⊗ u : e ∈ V(Δ)} ⊆ L`.  For every `w ∈ L_Δ` there is
`t ∈ 𝔽₂²` such that translating the colours on `Δ` by `t` gives a proper colouring `c'` with
`M(c') = M(c) + w`. -/
theorem lemma_2_4_triangle (T : TransitionSystem G) {S : Finset E}
    (hS : T.IsTriangleComponent S) {w : Mat V} (hw : w ∈ LDelta (G := G) S)
    (c : E → Fin 4) (hc : ProperColouring T c) :
    LDelta (G := G) S ≤ Lsp G T ∧
      ∃ t : Fin 4, ProperColouring T (transl c S t) ∧
        parityMat G (transl c S t) = parityMat G c + w :=
  ⟨LDelta_le_Lsp T hS, tri_trans T hS hw c hc⟩

section LocalProse

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- **Section 3**: `dim B_ij = 5` for distinct positions `i, j`. -/
theorem dim_dimer [CharP F 2] {x y : α} (hxy : x ≠ y) :
    Module.finrank F (dimerSp x y : Submodule F (Ch F α)) = 5 :=
  finrank_dimerSp hxy

/-- **Section 3**: `dim B_ijk = 6` for distinct positions `i, j, k`. -/
theorem dim_triple [CharP F 2] {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Module.finrank F (tripSp x y z : Submodule F (Ch F α)) = 6 :=
  finrank_tripSp hxy hxz hyz

/-- **The Künneth formula** (Section 3): `μ(Y' ⊗ Y'') = μ(Y') + μ(Y'')` in `ℕ ∪ {∞}`, for
graded subcomplexes `Y'` on a set `B` of positions and `Y''` off `B`. -/
theorem kunneth_formula [CharP F 2] (χ : Fnl F α) {B : Finset α} {Y Z : Submodule F (Ch F α)}
    (hYB : Y ≤ inSp B) (hZB : Z ≤ offSp B) (hYg : Graded Y) (hZg : Graded Z)
    (hYc : IsSubcx χ Y) (hZc : IsSubcx χ Z) :
    muE χ (Submodule.map₂ (mulB B) Y Z) = muE χ Y + muE χ Z :=
  muE_tensor χ hYB hZB hYg hZg hYc hZc

/-- `6μ(Y) ≥ c` (the relation `Bound`) in terms of `μ(Y) ∈ ℕ ∪ {∞}`. -/
theorem bound_iff_muE (χ : Fnl F α) {Y : Submodule F (Ch F α)} {c : ℕ} :
    Bound χ Y ⊥ c ↔ ∀ j : ℕ, 6 * j < c → (j : ℕ∞) < muE χ Y :=
  CompatibleDecompositions.bound_iff_le_muE χ

/-- **Lemma 4.2** (`lem:odd-rep`), in the paper's form: if `H_j(X') ≠ 0` for some `j < W_C/6`,
then `j = m` and `W_C ≥ 3n - 2`; moreover, for every numbering `0, 1, …, 2m` of the positions
around `C` (an `OddCyc`, in either direction) in which `w_0` is the smallest weight, every class
in `H_m(X')` is represented by a cycle in `K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2m-1}`. -/
theorem lemma_4_2 [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α} {m : ℕ}
    (hC : IsCyc adj S) (C₀ : OddCyc adj S m) (hm : 2 ≤ m) {j : ℕ}
    (hj : 6 * j < ∑ i ∈ S, twt (χ i)) (h : ¬ ExactRel χ (cfg3Sp adj S) ⊥ j) :
    j = m ∧ 3 * S.card ≤ ∑ i ∈ S, twt (χ i) + 2 ∧
      ∀ C : OddCyc adj S m, (∀ i ∈ S, twt (χ (C.e 0)) ≤ twt (χ i)) →
        ∀ z ∈ (cfg3Sp adj S : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
          ∃ y ∈ (cfg3Sp adj S : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ (C.plc (-1)) :=
  lem_odd_rep_paper χ hC C₀ hm hj h

/-- **Lemma 4.2**, second part, for every numbering (with `6m < W_C` as hypothesis): if `w_0` is
the smallest weight in the numbering `C`, every cycle of degree `m` of `X'` is homologous in `X'`
to a cycle in `K_1 ⊗ K_3 ⊗ ⋯ ⊗ K_{2m-1}`. -/
theorem lemma_4_2_rep_all [CharP F 2] (χ : Fnl F α) {adj : α → α → Prop} {S : Finset α} {m : ℕ}
    (C : OddCyc adj S m) (hm : 2 ≤ m) (hW : 6 * m < ∑ i ∈ S, twt (χ i))
    (hmin : ∀ i ∈ S, twt (χ (C.e 0)) ≤ twt (χ i)) :
    ∀ z ∈ (cfg3Sp adj S : Submodule F (Ch F α)), IsHom m z → bd χ z = 0 →
      ∃ y ∈ (cfg3Sp adj S : Submodule F (Ch F α)), z - bd χ y ∈ kerSp χ (C.plc (-1)) :=
  lem_odd_rep_all χ C hm hW hmin

end LocalProse

section GlobalProse

variable {F : Type*} [Field F]

/-- **Section 6**: `μ(U_F, ∂) = Σ_C μ(𝒞_C)` over the components `C` of `Γ` (Künneth formula). -/
theorem mu_components [CharP F 2] (T : TransitionSystem G) (χ : Fnl F E) :
    muE χ (T.faceSp F Finset.univ) = ∑ C ∈ T.comps, muE χ (T.faceSp F C) :=
  T.muE_faceSp_univ χ

variable [Algebra F₂ F]

/-- **Section 6.3**: `H^j(ℰ(a))` is the dual space of `H_j(U_F, ∂(a))`; in particular, for
every `j`, `H_j(U_F, ∂(a)) = 0` if and only if `H^j(ℰ(a)) = 0`. -/
theorem specialisation_dual_iff (T : TransitionSystem G) (a : Fin (rk G T) → F) (j : ℕ) :
    ExactRel (chiA G T a) (T.faceSp F Finset.univ) ⊥ j ↔
      (T.Ecx.map (MvPolynomial.aeval a).toRingHom).ExactAt j :=
  TransitionSystem.exactRel_iff_exactAt a j

end GlobalProse

/-- For finitely many elements `a` of an extension field, `trdeg_K K(a)` is finite. -/
theorem trdeg_finite {σ : Type} [Finite σ] {K : Type u} [Field K] {F : Type u} [Field F]
    [Algebra K F] (a : σ → F) :
    ∃ t : ℕ, Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) = t :=
  exists_trdeg_eq_nat a

/-- **Lemma 6.1** (`lem:poly-exact`) for an integer `s`: if for every extension field `F ⊇ K`
and every `a ∈ F^σ`, `H^j(ℰ(a)) = 0` for all `j < s + trdeg_K K(a)`, then `H^j(ℰ) = 0` for all
`j < s + |σ|`. -/
theorem lemma_6_1_int {σ : Type} [Fintype σ] {K : Type u} [Field K]
    (E' : MatCx (MvPolynomial σ K)) (s : ℤ)
    (h : ∀ (F : Type u) [Field F] [Algebra K F] (a : σ → F) (t j : ℕ),
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range a)) = t → (j : ℤ) < s + t →
        (E'.map (MvPolynomial.aeval a).toRingHom).ExactAt j) :
    ∀ j : ℕ, (j : ℤ) < s + Fintype.card σ → E'.ExactAt j :=
  poly_exact_int σ K E' s h

end GraphPuzzles.CompatibleDecompositions.Claims
