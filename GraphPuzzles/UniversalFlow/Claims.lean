module

public import GraphPuzzles.SixFlow.Seymour
public import GraphPuzzles.UniversalFlow.Flow
public import GraphPuzzles.UniversalFlow.E6
public import GraphPuzzles.UniversalFlow.LowDim
public import GraphPuzzles.UniversalFlow.Covers
public import GraphPuzzles.UniversalFlow.RootSystems
public import GraphPuzzles.UniversalFlow.Seven

@[expose] public section

/-!
# Claims of *A universal `S⁵`-flow* (Graph Puzzles II.3)

Graphs are `GraphPuzzles.LoopMultigraph`s (finite, loops and multiple edges allowed), with the
reference orientation `endAt e 0 → endAt e 1`; a flow is an edge function with zero divergence
(outflow minus inflow) at every vertex. The set `𝒫 ⊂ ℝ⁶` is `GraphPuzzles.UniversalFlow.P`; its
elements are written out coordinatewise in `GraphPuzzles.UniversalFlow.vec_apply`.
-/

namespace GraphPuzzles.UniversalFlow.Claims

open scoped BigOperators RealInnerProductSpace
open GraphPuzzles.LoopMultigraph GraphPuzzles.SixFlow GraphPuzzles.UniversalFlow

universe u v

/-! ### The set `𝒫` (Theorem 1.1 and Section 4) -/

/-- Theorem 1.1: `𝒫` has `64` elements. -/
theorem card_P : P.card = 64 := UniversalFlow.card_P

/-- Theorem 1.1: `𝒫` is centrally symmetric. -/
theorem P_centrallySymmetric (x : EuclideanSpace ℝ (Fin 6)) : -x ∈ P ↔ x ∈ P :=
  UniversalFlow.P_centrallySymmetric x

/-- Theorem 1.1: `𝒫 ⊂ S⁵`. -/
theorem norm_of_mem_P {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P) : ‖x‖ = 1 :=
  UniversalFlow.norm_of_mem_P hx

/-- Theorem 1.1: `𝒫 ⊂ ℚ(√3)⁶`. -/
theorem coord_of_mem_P {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ P) (i : Fin 6) :
    ∃ q r : ℚ, x i = q + r * √3 :=
  UniversalFlow.coord_of_mem_P hx i

/-- Section 4: `|𝒫₁| = 48`, `|𝒫₂| = 16`, `𝒫 = 𝒫₁ ∪ 𝒫₂`. -/
theorem card_P1_P2 : P1.card = 48 ∧ P2.card = 16 ∧ P = P1 ∪ P2 :=
  ⟨card_P1, card_P2, P_eq_union⟩

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1.** A finite graph has a `𝒫`-flow if and only if it is bridgeless. -/
theorem theorem_1_1 {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) :
    (∃ F : E → EuclideanSpace ℝ (Fin 6),
        (∀ x, (∑ e, if G.endAt e 0 = x then F e else 0) -
          (∑ e, if G.endAt e 1 = x then F e else 0) = 0) ∧ ∀ e, F e ∈ P) ↔
      G.IsBridgeless := by
  constructor
  · rintro ⟨F, hF, hP⟩
    exact isBridgeless_of_PFlow G ⟨hF, hP⟩
  · intro hG
    obtain ⟨φ, hφ, hb⟩ := exists_sixFlow_of_isBridgeless G hG
    obtain ⟨F, hF, hP⟩ := exists_PFlow_of_sixFlow G φ ⟨hφ, hb⟩
    exact ⟨F, hF, hP⟩

/-- Proof of Theorem 1.1, converse direction: on a graph with a bridge, every `ℝ⁶`-valued flow
vanishes on the bridge; so such a graph has no `S⁵`-flow. -/
theorem no_S5_flow_of_bridge {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (hG : ¬ G.IsBridgeless)
    (F : E → EuclideanSpace ℝ (Fin 6))
    (hF : ∀ x, (∑ e, if G.endAt e 0 = x then F e else 0) -
      (∑ e, if G.endAt e 1 = x then F e else 0) = 0) : ∃ e, F e = 0 := by
  simp only [IsBridgeless, not_forall] at hG
  obtain ⟨e, c, hc, he⟩ := hG
  exact ⟨e, flow_eq_zero_of_bridge G hF e c hc he⟩

/-- **Sections 2–4.** The flow `F = (a U + b V, ½ (d₀₀, d₁₀, d₀₁, d₁₁))` built from a nowhere-zero
`6`-flow is a `𝒫`-flow. -/
theorem PFlow_of_sixFlow {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (φ : E → ℤ)
    (hφ : ∀ x, (∑ e, if G.endAt e 0 = x then φ e else 0) -
      (∑ e, if G.endAt e 1 = x then φ e else 0) = 0)
    (hb : ∀ e, 0 < |φ e| ∧ |φ e| < 6) :
    ∃ F : E → EuclideanSpace ℝ (Fin 6),
      (∀ x, (∑ e, if G.endAt e 0 = x then F e else 0) -
        (∑ e, if G.endAt e 1 = x then F e else 0) = 0) ∧ ∀ e, F e ∈ P := by
  obtain ⟨F, hF, hP⟩ := exists_PFlow_of_sixFlow G φ ⟨hφ, hb⟩
  exact ⟨F, hF, hP⟩

/-- **Remark after Theorem 1.1.** For the linear form `λ(sU + tV, w) = s + 2t + 6 w₀₀`, the
composite `λ ∘ F` of a `𝒫`-flow `F` is a nowhere-zero `6`-flow. -/
theorem lam_comp_PFlow' {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (F : E → EuclideanSpace ℝ (Fin 6))
    (hF : ∀ x, (∑ e, if G.endAt e 0 = x then F e else 0) -
      (∑ e, if G.endAt e 1 = x then F e else 0) = 0) (hP : ∀ e, F e ∈ P) :
    ∃ φ : E → ℤ, (∀ x, (∑ e, if G.endAt e 0 = x then φ e else 0) -
        (∑ e, if G.endAt e 1 = x then φ e else 0) = 0) ∧
      (∀ e, 0 < |φ e| ∧ |φ e| < 6) ∧ ∀ e, (φ e : ℝ) = lam (F e) := by
  obtain ⟨φ, ⟨hφ, hb⟩, hlam⟩ := lam_comp_PFlow G ⟨hF, hP⟩
  exact ⟨φ, hφ, hb, hlam⟩

/-- The defining property of `λ`. -/
theorem lam_spec (s t : ℝ) (w : Fin 4 → ℝ) :
    lam (join (s • U + t • UniversalFlow.V) w) = s + 2 * t + 6 * w 0 :=
  lam_join s t w

/-! ### Literature used in the proofs -/

/-- **Seymour's 6-flow theorem** (Seymour 1981), for graphs with loops and multiple edges. -/
theorem seymour_six_flow {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (hG : G.IsBridgeless) :
    ∃ φ : E → ℤ, (∀ x, (∑ e, if G.endAt e 0 = x then φ e else 0) -
        (∑ e, if G.endAt e 1 = x then φ e else 0) = 0) ∧ ∀ e, 0 < |φ e| ∧ |φ e| < 6 :=
  exists_sixFlow_of_isBridgeless G hG

/-- **Seymour's 6-flow theorem**, the statement `SeymourSixFlowStatement` of `cdc_lean`. -/
theorem seymour_cdcLean : CDCLean.FiniteGraph.SeymourSixFlowStatement.{u, v} :=
  seymourSixFlowStatement

/-- **Tutte's lifting theorem** (Tutte 1954): an integer function whose divergence is divisible
by `n` everywhere is congruent modulo `n` to an integer flow with values in `(-n, n)`. -/
theorem tutte_lifting {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (n : ℕ) (hn : 0 < n) (ψ : E → ℤ)
    (hψ : ∀ x, (n : ℤ) ∣ (∑ e, if G.endAt e 0 = x then ψ e else 0) -
      (∑ e, if G.endAt e 1 = x then ψ e else 0)) :
    ∃ φ : E → ℤ, (∀ x, (∑ e, if G.endAt e 0 = x then φ e else 0) -
        (∑ e, if G.endAt e 1 = x then φ e else 0) = 0) ∧
      ∀ e, φ e ≡ ψ e [ZMOD n] ∧ |φ e| < n :=
  tutte_lift (G := G) n hn ψ hψ

/-- **Circulations of even subgraphs** (Section 3): an even edge set carries a flow with values
`±1` on it and `0` elsewhere. -/
theorem circulation_of_even {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) {D : Finset E} (hD : G.IsEvenEdgeSet D) :
    ∃ d : E → ℤ, (∀ x, (∑ e, if G.endAt e 0 = x then d e else 0) -
        (∑ e, if G.endAt e 1 = x then d e else 0) = 0) ∧
      (∀ e ∈ D, d e = 1 ∨ d e = -1) ∧ ∀ e ∉ D, d e = 0 :=
  exists_circulation (G := G) hD

/-- **Thomassen's Proposition 1** in the integer form `(eq:pairs)`: a flow with values in
`{0, ±1, ±2}` is `a - b` for integer flows `a, b` with `(a, b) ∈ {±(1,0), ±(0,1), ±(1,-1)}` on
its support and `(a, b) = (0, 0)` off it. -/
theorem thomassen_pairs {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (φ : E → ℤ) (hφ : IsFlow G φ)
    (hb : ∀ e, |φ e| < 3) :
    ∃ a b : E → ℤ, IsFlow G a ∧ IsFlow G b ∧ (∀ e, a e - b e = φ e) ∧
      (∀ e, φ e = 0 → a e = 0 ∧ b e = 0) ∧ ∀ e, φ e ≠ 0 → IsSixthRootPair (a e) (b e) :=
  exists_sixthRoot_pair φ hφ hb

/-! ### Proposition 5.1 -/

/-- **Proposition 5.1.** `𝒫 ∪ 𝒫₀` has `72` elements and is a crystallographic root system in
`ℝ⁶` (unit vectors spanning `ℝ⁶`, `2⟨r,u⟩ ∈ ℤ`, closed under the reflections). -/
theorem proposition_5_1_root_system : Phi = P ∪ P0 ∧ Phi.card = 72 ∧ IsRootSystem Phi :=
  ⟨Phi_eq, card_Phi, isRootSystem_Phi⟩

/-- **Proposition 5.1, type `E₆`.** `𝒫 ∪ 𝒫₀` has a base with Cartan matrix
`CartanMatrix.E 6`. -/
theorem proposition_5_1_type_E6 : HasBaseOfTypeE6 Phi := hasBaseOfTypeE6_Phi

/-- **Proposition 5.1, field of definition.** If `L ⊆ ℝ` is a subfield and `L⁶` contains a set
congruent to `𝒫` (the image of `𝒫` under an isometry `g` of `ℝ⁶`), then `√3 ∈ L`. -/
theorem proposition_5_1_sqrt3 (L : Subfield ℝ)
    {g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)} (hg : Isometry g)
    (hL : ∀ x ∈ P, ∀ i, g x i ∈ L) : √3 ∈ L :=
  sqrt3_mem_of_congruent L hg hL

/-- Proposition 5.1, field of definition, for any map that preserves the distances between the
points of `𝒫`. -/
theorem proposition_5_1_sqrt3' (L : Subfield ℝ)
    (g : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6))
    (hg : ∀ x ∈ P, ∀ y ∈ P, dist (g x) (g y) = dist x y) (hL : ∀ x ∈ P, ∀ i, g x i ∈ L) :
    √3 ∈ L :=
  sqrt3_mem_of_isometric L g hg hL

/-! ### Introduction: the `112`, `12`, `40` and `240` vectors -/

/-- **Introduction.** The `112` vectors of `ℝ⁷` with four coordinates `±½`, at one of the seven
supports given by the symmetric differences of the non-empty subfamilies of `(A, B, C)`: there are
`112` of them, they lie in `S⁶`, and a finite graph has a flow with values in them if and only if
it is bridgeless. -/
theorem P112_universal {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) :
    P112.card = 112 ∧ (∀ x ∈ P112, ‖x‖ = 1) ∧
      ((∃ X : E → EuclideanSpace ℝ (Fin 7), IsFlow G X ∧ ∀ e, X e ∈ P112) ↔ G.IsBridgeless) :=
  ⟨card_P112, fun _ hx ↦ norm_of_mem_P112 hx, exists_P112_flow_iff G⟩

/-- **Section 3.** The `𝒫`-flow `F` is `ι ∘ X` for an `S⁶`-flow `X` with values in the `112`
vectors and in the hyperplane `W`. -/
theorem PFlow_eq_iota_comp {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : LoopMultigraph V E} {F : E → EuclideanSpace ℝ (Fin 6)}
    (hF : IsPFlow G F) :
    ∃ X : E → EuclideanSpace ℝ (Fin 7), IsFlow G X ∧
      ∀ e, X e ∈ P112 ∧ X e 0 + X e 1 + X e 2 = 0 ∧ iota (X e) = F e :=
  exists_P112_flow_of_PFlow hF

/-- **Section 3.** `ι` is an isometry of the hyperplane `W` (first three coordinates summing to
zero) into `ℝ⁶`. -/
theorem iota_isometry {x y : EuclideanSpace ℝ (Fin 7)} (hx : x 0 + x 1 + x 2 = 0)
    (hy : y 0 + y 1 + y 2 = 0) : ⟪iota x, iota y⟫ = ⟪x, y⟫ :=
  inner_iota hx hy

/-- **Section 3, remark after `(eq:flow)`.** With `ℝ² = ℂ`, `s U + t V = e^{πi/4} (s - t ω) / √2`,
so the first two coordinates of `F` form the rotated copy `e^{πi/4} h / √2` of `h = a - b ω`. -/
theorem flow_rotated_copy (s t : ℝ) :
    (⟨(s • U + t • UniversalFlow.V) 0, (s • U + t • UniversalFlow.V) 1⟩ : ℂ) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) / (√2 : ℝ) * (s - t * omega3) := by
  rw [complex_sU_tV, one_add_I_div_two]

/-- **Introduction.** Even subgraphs `D₁, …, D_k` covering each edge exactly `m` times give a flow
with values in the unit vectors with `m` coordinates `±1/√m` (at the subgraphs containing the
edge) and all other coordinates `0`. -/
theorem flow_of_even_cover {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) {k m : ℕ} (D : Fin k → Finset E)
    (hD : ∀ i, G.IsEvenEdgeSet (D i)) (hm0 : 0 < m) (hm : ∀ e, coverCount D e = m) :
    ∃ F : E → EuclideanSpace ℝ (Fin k), IsFlow G F ∧
      ∀ e, F e ∈ (suppCodes k m).image (cvec √(m : ℝ)) ∧ ‖F e‖ = 1 := by
  obtain ⟨F, hF, hFe⟩ := exists_suppCodes_flow_of_cover G D hD hm √(m : ℝ)
  exact ⟨F, hF, fun e ↦ ⟨hFe e, norm_of_mem_suppCodes_image (by positivity)
    (Real.sq_sqrt (by positivity)) (hFe e)⟩⟩

/-- **Introduction (12 vectors).** A graph with a nowhere-zero `4`-flow has three even subgraphs
covering each edge exactly twice, and a flow with values in the set `P12` of `12` unit vectors of
`ℝ³`. -/
theorem P12_flow_of_fourFlow {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) (φ : E → ℤ) (hφ : IsFlow G φ)
    (hb : ∀ e, 0 < |φ e| ∧ |φ e| < 4) :
    (∃ D : Fin 3 → Finset E, (∀ i, G.IsEvenEdgeSet (D i)) ∧ ∀ e, coverCount D e = 2) ∧
      ∃ F : E → EuclideanSpace ℝ (Fin 3), IsFlow G F ∧ ∀ e, F e ∈ P12 :=
  ⟨exists_threeCover_of_fourFlow G φ hφ hb, exists_P12_flow_of_fourFlow G φ hφ hb⟩

/-- **Introduction.** `|P12| = 12` and `P12 ⊂ S²`. -/
theorem P12_spec : P12.card = 12 ∧ ∀ x ∈ P12, ‖x‖ = 1 :=
  ⟨card_P12, fun _ hx ↦ norm_of_mem_P12 hx⟩

/-- **Introduction.** `|P40| = 40` and `P40 ⊂ S⁴ ∩ ℚ(√2)⁵`. -/
theorem P40_spec : P40.card = 40 ∧ ∀ x ∈ P40, ‖x‖ = 1 ∧ ∀ i, ∃ q r : ℚ, x i = q + r * √2 :=
  ⟨card_P40, fun _ hx ↦ ⟨norm_of_mem_P40 hx, coord_of_mem_P40 hx⟩⟩

/-- **Introduction.** `|P240| = 240` and `P240 ⊂ S⁵ ∩ ℚ⁶`. -/
theorem P240_spec : P240.card = 240 ∧ ∀ x ∈ P240, ‖x‖ = 1 ∧ ∀ i, ∃ q : ℚ, x i = q :=
  ⟨card_P240, fun _ hx ↦ ⟨norm_of_mem_P240 hx, coord_of_mem_P240 hx⟩⟩

/-- **Introduction (five-cycle double cover conjecture ⇒ 40 vectors).** If every bridgeless graph
has five even subgraphs covering each edge exactly twice, then every bridgeless graph has a flow
with values in `P40`. -/
theorem P40_flow_of_fiveCDC (h : FiveCycleDoubleCoverConjecture.{u, v}) {V : Type u}
    {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (hG : G.IsBridgeless) :
    ∃ F : E → EuclideanSpace ℝ (Fin 5), IsFlow G F ∧ ∀ e, F e ∈ P40 :=
  exists_P40_flow_of_fiveCDC h G hG

/-- **Introduction: the least `k` is at most `4` if the five-cycle double cover conjecture
holds.** -/
theorem least_k_le_four_of_fiveCDC (h : FiveCycleDoubleCoverConjecture.{u, v}) :
    ∃ P' : Finset (EuclideanSpace ℝ (Fin 5)), (∀ x ∈ P', ‖x‖ = 1) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LoopMultigraph V E), G.IsBridgeless →
          ∃ F : E → EuclideanSpace ℝ (Fin 5), IsFlow G F ∧ ∀ e, F e ∈ P' :=
  universal_S4_of_fiveCDC h

/-- **Introduction: the least `k` is at most `5`** (by Theorem 1.1). -/
theorem least_k_le_five :
    ∃ P' : Finset (EuclideanSpace ℝ (Fin 6)), (∀ x ∈ P', ‖x‖ = 1) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LoopMultigraph V E), G.IsBridgeless →
          ∃ F : E → EuclideanSpace ℝ (Fin 6), IsFlow G F ∧ ∀ e, F e ∈ P' :=
  universal_S5.{u, v}

/-- **Introduction (Berge–Fulkerson ⇒ 240 vectors), cubic graphs.** In a cubic graph, six perfect
matchings covering each edge exactly twice give six even subgraphs covering each edge exactly four
times, and hence a flow with values in `P240`. -/
theorem P240_flow_of_perfectMatchings {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (M : Fin 6 → Finset E) (hM : ∀ i v, G.degreeIn (M i) v = 1) (hc : ∀ e, coverCount M e = 2) :
    (∃ D : Fin 6 → Finset E, (∀ i, G.IsEvenEdgeSet (D i)) ∧ ∀ e, coverCount D e = 4) ∧
      ∃ F : E → EuclideanSpace ℝ (Fin 6), IsFlow G F ∧ ∀ e, F e ∈ P240 := by
  obtain ⟨D, hD, hDc⟩ := exists_sixCover_of_perfectMatchings G hcubic M hM hc
  exact ⟨⟨D, hD, hDc⟩, exists_P240_flow_of_cover G D hD hDc⟩

/-! ### Introduction: the least `k` is at least `2` -/

/-- **Thomassen's Proposition 1, the direction used in the paper.** A cubic graph with a flow
with values in the unit circle of `ℂ` is bipartite. -/
theorem cubic_unitFlow_bipartite {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (F : E → ℂ) (hF : IsFlow G F) (hu : ∀ e, ‖F e‖ = 1) : IsBipartite G :=
  isBipartite_of_unitFlow G hcubic F hF hu

/-- **Introduction.** `K₄` is cubic, bridgeless and not bipartite. -/
theorem K4_spec : (∀ v, K4.degree v = 3) ∧ K4.IsBridgeless ∧ ¬ IsBipartite K4 :=
  ⟨K4_cubic, K4_isBridgeless, K4_not_isBipartite⟩

/-- **Introduction: the least `k` is at least `2`.** For `k ∈ {0, 1}` no set of unit vectors of
`ℝ^{k+1}` (finite or not) carries a flow of every bridgeless graph: `K₄` has no `S^k`-flow. -/
theorem least_k_ge_two (k : ℕ) (hk : k ≤ 1) (P' : Set (EuclideanSpace ℝ (Fin (k + 1))))
    (hP : ∀ x ∈ P', ‖x‖ = 1) :
    ¬ ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), G.IsBridgeless →
        ∃ F : E → EuclideanSpace ℝ (Fin (k + 1)), IsFlow G F ∧ ∀ e, F e ∈ P' :=
  no_universal_set_low_dim k hk P' hP

/-! ### Section 5: `Φ₇`, and the `12` and `40` vectors as root systems -/

/-- **Section 5, proof of Proposition 5.1.** The unit vectors of `Λ` are the `126` vectors
`cvec 2 c` with `c ∈ roots7`, they form a root system `Φ₇` of `ℝ⁷`, and `Φ₇` has a base with
Cartan matrix `CartanMatrix.E 7` (type `E₇`). -/
theorem Phi7_type_E7 :
    (∀ c : Fin 7 → ℤ, c ∈ roots7 ↔ InLat7 c ∧ dot c c = 4) ∧ Phi7.card = 126 ∧
      IsRootSystem Phi7 ∧ HasBaseOfCartan Phi7 (CartanMatrix.E 7) :=
  ⟨fun _ ↦ mem_roots7_iff, card_Phi7, isRootSystem_Phi7, hasBaseOfCartan_E7⟩

/-- **Section 5, proof of Proposition 5.1.** `Φ₆ = Φ₇ ∩ W` has `72` roots and `ι(Φ₆) = 𝒫 ∪ 𝒫₀`. -/
theorem Phi6_spec :
    (Phi6 : Set (EuclideanSpace ℝ (Fin 7))) = (Phi7 : Set _) ∩ {x | x 0 + x 1 + x 2 = 0} ∧
      Phi6.card = 72 ∧ Phi6.image iota = Phi :=
  ⟨Phi6_eq, card_Phi6, iota_image_Phi6⟩

/-- **Section 5, last paragraph.** For the coordinate order `A, B, A △ B, C, C △ A, C △ B,
C △ A △ B`, the `112` vectors of the Introduction are the roots of `Φ₇` outside `ℤ⁷`. -/
theorem P112_eq_roots_outside_Z7 :
    ((Phi7 : Set (EuclideanSpace ℝ (Fin 7))) \ {x | ∀ i, ∃ m : ℤ, x i = m}) = P112 :=
  P112_eq

/-- **Section 5, last paragraph.** The `12` vectors form a root system of type `A₃`. -/
theorem P12_type_A3 : IsRootSystem P12 ∧ HasBaseOfCartan P12 (CartanMatrix.A 3) :=
  ⟨isRootSystem_P12, hasBaseOfCartan_P12⟩

/-- **Section 5, last paragraph.** The `40` vectors form a root system of type `D₅`. -/
theorem P40_type_D5 : IsRootSystem P40 ∧ HasBaseOfCartan P40 (CartanMatrix.D 5) :=
  ⟨isRootSystem_P40, hasBaseOfCartan_P40⟩

/-- The type-`E₆` statement is the case `C = (CartanMatrix.E 6)` of `HasBaseOfCartan`. -/
theorem proposition_5_1_type_E6' : HasBaseOfCartan Phi (CartanMatrix.E 6) :=
  (hasBaseOfTypeE6_iff Phi).mp hasBaseOfTypeE6_Phi

end GraphPuzzles.UniversalFlow.Claims
