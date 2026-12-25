module

public import GraphPuzzles.ComplexFlow.Attachment
public import GraphPuzzles.ComplexFlow.FlowerFamily
public import GraphPuzzles.ComplexFlow.Tessellation

@[expose] public section

/-!
# Claims of GP V.2, *The complex flow number of the Petersen graph*

Paper numbering in the docstrings.  Graphs are `GraphPuzzles.LoopMultigraph`s; `petersen` is
the project's Petersen graph.  A complex flow is `f : E → ℂ` with `IsVFlow G f` (inflow minus
outflow vanishes at every vertex, for the orientation `endAt e 0 → endAt e 1`); `IsRFlow G r f`
adds `1 ≤ ‖f e‖ ≤ r - 1`; `phiC G` and `phiD d G` are the infima of the admissible `r`
(Mattiolo–Mazzuoccolo–Rajník–Tabarelli); `rad f = max ‖f e‖ / min ‖f e‖`.
-/

namespace GraphPuzzles.ComplexFlow

/-- `g` vanishes only at `0` (Lemma 3.1). -/
theorem gg_eq_zero_iff {p : ℝ} : gg p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ gg_zero⟩
  have hU := UU_pos
  have hca := aa_lt_cc
  have hN := NN_pos
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · exfalso
    rw [show p = -(-p) by ring, gg_neg (by linarith)] at h
    have hl := lam_pos
    have : 0 < min (-p / lam) 1 := lt_min (div_pos (by linarith) hl) one_pos
    linarith
  · rfl
  · exfalso
    rcases le_or_gt p NN with hpN | hpN
    · rw [gg_of_nonneg hp.le hpN] at h
      have hc := Tp_concave.2 (show (0 : ℝ) ∈ Set.Icc 0 NN from ⟨le_rfl, hN.le⟩)
        (show NN ∈ Set.Icc 0 NN from ⟨hN.le, le_rfl⟩)
        (show 0 ≤ 1 - p / NN by rw [sub_nonneg, div_le_one hN]; exact hpN)
        (div_nonneg hp.le hN.le) (by ring)
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        div_mul_cancel₀ _ hN.ne', Tp_zero, Tp_NN] at hc
      have h2 : Tp p = aa := by
        have := div_eq_zero_iff.1 h
        rcases this with h | h
        · linarith
        · linarith
      have : 0 < p / NN * (cc - aa) := mul_pos (div_pos hp hN) (by linarith)
      nlinarith
    · rw [gg_of_gt hpN] at h
      have : 0 < 2 * (cc - aa) / UU := div_pos (by linarith) hU
      linarith

end GraphPuzzles.ComplexFlow

namespace GraphPuzzles.ComplexFlow.Claims

open GraphPuzzles LoopMultigraph GraphPuzzles.ComplexFlow GraphPuzzles.ComplexFlow.PolyConf

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1, lower bound.** Every nowhere-zero complex flow `f` on `P` satisfies
`rad(f) ≥ √(7/3)`. -/
theorem theorem_1_1_rad_ge {f : Fin 15 → ℂ} (hf : IsVFlow petersen f) (hne : ∀ e, f e ≠ 0) :
    √(7 / 3) ≤ rad f :=
  rad_ge hf hne

/-- **Theorem 1.1, attainment.** Equality `rad(f) = √(7/3)` is attained. -/
theorem theorem_1_1_attained :
    ∃ f : Fin 15 → ℂ, IsVFlow petersen f ∧ (∀ e, f e ≠ 0) ∧ rad f = √(7 / 3) :=
  ⟨fopt, fopt_nz⟩

/-- **Theorem 1.1.** `φ_c(P) = φ_2(P) = 1 + √(7/3)`. -/
theorem theorem_1_1_phi : phiC petersen = 1 + √(7 / 3) ∧ phiD 2 petersen = 1 + √(7 / 3) :=
  ⟨phiC_petersen, phiD_two_petersen⟩

/-- **Theorem 1.1, single orbit.** The flows with `rad(f) = √(7/3)` form one orbit under
automorphisms of `P` (endpoint isomorphisms `P ≅ P`, which may reverse edges), positive scalings
and orthogonal maps of the plane. -/
theorem theorem_1_1_orbit : ∃ f₀ : Fin 15 → ℂ, ∀ f : Fin 15 → ℂ,
    (IsVFlow petersen f ∧ (∀ e, f e ≠ 0) ∧ rad f = √(7 / 3)) ↔
      ∃ σ : EndpointIso petersen petersen, ∃ c : ℝ, 0 < c ∧ ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ,
        ∀ e, f e = c • L (pullIso σ f₀ e) :=
  ⟨fopt, optimal_iff⟩

/-- **The infimum in `φ_c` is attained** (MMRT23, p. 2; proved here by compactness), for any
graph with an edge and an admissible `r`. -/
theorem flowNum_attained' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Nonempty E] (G : LoopMultigraph V E) (h : ∃ r, ∃ f : E → ℂ, IsRFlow G r f) :
    ∃ f : E → ℂ, IsRFlow G (phiC G) f :=
  flowNum_attained G h

/-! ### Section 2 -/

/-- **`eq:basic` (1).** Every angle of a triangle with sides in `[1, R]` lies in `[a, β]`,
`a = arccos(11/14)`, `β = arccos(-1/6) < 100°`. -/
theorem eq_basic {x z y : ℝ} (hx : InR x) (hz : InR z) (hy : InR y) :
    Real.arccos (11 / 14) ≤ tri x z y ∧ tri x z y ≤ Real.arccos (-1 / 6) ∧
      Real.arccos (-1 / 6) < 5 * Real.pi / 9 :=
  ⟨aa_le_tri hx hz hy, tri_le_bet hx hz hy, bet_lt⟩

/-- **Lemma 2.1.** For a flow on `P` (as a function on darts) with lengths in `[1, R]`, an
automorphism `φ` relabels `P` so that the turns along the nine-cycle
`u₀v₀w₀u₁v₁w₁u₂v₂w₂`, the pentagons and the hexagon are positive (the thirty triples of
`stdTriples`) and each of these five cycles has turn sum `2π`. -/
theorem lemma_2_1 {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) : ∃ φ ∈ auts,
    (∀ t ∈ stdTriples, 0 < turn (pullF F φ) t.1 t.2.1 t.2.2) ∧
    cycSum (pullF F φ) nineC = 2 * Real.pi ∧ cycSum (pullF F φ) pentA = 2 * Real.pi ∧
    cycSum (pullF F φ) pentB = 2 * Real.pi ∧ cycSum (pullF F φ) pentC = 2 * Real.pi ∧
    cycSum (pullF F φ) hexC = 2 * Real.pi :=
  cycle_lemma hF hN

/-- **Lemma 2.1, the remaining edges.** Two vertices of `P` are adjacent iff they are
consecutive on the nine-cycle `u₀v₀w₀u₁v₁w₁u₂v₂w₂`, or form one of the pairs `s uᵢ` or
`vᵢ w_{i+1}`. -/
theorem lemma_2_1_edges : ∀ x y : Fin 10, adjB x y = true ↔
    (∃ k : Fin 9, (x = nineC k ∧ y = nineC (k + 1)) ∨ (y = nineC k ∧ x = nineC (k + 1))) ∨
    (∃ i : Fin 3, (x = sV ∧ y = uV i) ∨ (y = sV ∧ x = uV i)) ∨
    (∃ i : Fin 3, (x = vV i ∧ y = wV (i + 1)) ∨ (y = vV i ∧ x = wV (i + 1))) :=
  remaining_edges

/-- **Lemma 2.1, the thirty positive turns.** After the relabelling, the turn along
`x → c → y` is positive exactly for the thirty distinct triples along the nine-cycle, the three
pentagons and the hexagon: each positive turn lies on exactly one of the five cycles. -/
theorem lemma_2_1_turns {F : Fin 10 → Fin 10 → ℂ} (hF : DartFlow F) (hN : Normed F) :
    ∃ φ ∈ auts, stdTriples.Nodup ∧ stdTriples.length = 30 ∧
      ∀ x c y : Fin 10, adjB c x = true → adjB c y = true → x ≠ y →
        (0 < turn (pullF F φ) x c y ↔ (x, c, y) ∈ stdTriples) :=
  positive_turns_once hF hN

/-! ### Section 3 -/

/-- **`eq:sum` (5).** `p_i + q_i = M + 1 - h_i` for the polygon of §3. -/
theorem eq_sum {X Y Z : Fin 3 → ℂ} (P : PolyConf X Y Z) (i : Fin 3) :
    AX X Y i + BZ Y Z i = MM + 1 - hh X Y Z i :=
  P.deficit_sum i

/-- **Lemma 3.1 (arcbound).** The function `g = gg` has the listed properties (`GProps`:
`g : ℝ → [0,1]`, vanishing at `0`, nonincreasing on `(-∞, 0]`, increasing and concave on
`[0, M]`, `4 < M < 4.1`, `g(3/2) > 11/20`, `g(M-1) > 11/12`, `g(M) = 1`, `g ≥ 0.74` on
`[M, ∞)`, and `eq:tail` with its strict form), it vanishes only at `0`, and every polygon of §3
satisfies `eq:single` and `eq:double` (`ArcData`). -/
theorem lemma_3_1 : GProps gg MM ∧ (∀ p, gg p = 0 → p = 0) ∧
    ∀ X Y Z : Fin 3 → ℂ, PolyConf X Y Z → ArcData gg MM (hh X Y Z) (AX X Y) (BZ Y Z) :=
  ⟨gg_props, fun _ h => gg_eq_zero_iff.1 h, fun _ _ _ P => P.arcData⟩

/-- **Lemma 3.2 (balance).** From the properties of `g` and the arc data, every excess is `1`
and the deficits are `(M, 0)` on every chord, or `(0, M)` on every chord. -/
theorem lemma_3_2 {g : ℝ → ℝ} {M : ℝ} {h A B : Fin 3 → ℝ} (hg : GProps g M)
    (hd : ArcData g M h A B) :
    (∀ i, h i = 1) ∧ ((∀ i, A i = M ∧ B i = 0) ∨ (∀ i, A i = 0 ∧ B i = M)) :=
  balance hg hd

/-! ### Section 4 -/

/-- **Lemma 4.1 (replace).** For an outer side with deficit `p ≥ 0` and `1 ≤ z ≤ R`,
`t + W(x, z) ≥ T(p) + W(r(p), z)`, with equality only if `t = T(p)`, `x = r(p)`, `ℓ = 1`,
`y = R`. -/
theorem lemma_4_1 {y x ℓ : ℝ} (S : Outer y x ℓ) (hp : tri y ℓ x ≤ gam) {z : ℝ} (hz : InR z) :
    mT (tri y ℓ x) + WW (mr (tri y ℓ x)) z ≤ tri y x ℓ + WW x z ∧
    (mT (tri y ℓ x) + WW (mr (tri y ℓ x)) z = tri y x ℓ + WW x z →
      tri y x ℓ = mT (tri y ℓ x) ∧ x = mr (tri y ℓ x) ∧ ℓ = 1 ∧ y = RR) :=
  S.replace hp hz

/-! ### Section 6 -/

/-- **Theorem 6.1 (expansion).** For every `S ⊆ V(P)`, `φ_c(P_S) ≥ φ_c(P)`, with equality iff
`V(P) ∖ S` contains four pairwise nonadjacent vertices.  `PS S` attaches the edge from `x`
towards its neighbour `nb x j` at the triangle vertex `(x, j)`. -/
theorem theorem_6_1 (S : Finset (Fin 10)) : phiC petersen ≤ phiC (PS S) ∧
    (phiC (PS S) = phiC petersen ↔
      ∃ v : Fin 4 → Fin 10, Function.Injective v ∧
        (∀ i j, ¬ ∃ e, (pE e 0 = v i ∧ pE e 1 = v j) ∨ (pE e 0 = v j ∧ pE e 1 = v i)) ∧
        ∀ i, v i ∉ S) :=
  expansion S

/-- **Theorem 6.1 for every attachment.** The same holds when the edge towards `nb x j` is
attached at `(x, π x j)` for arbitrary permutations `π x` of the triangle. -/
theorem theorem_6_1_attach (S : Finset (Fin 10)) (π : Fin 10 → Equiv.Perm (Fin 3)) :
    phiC petersen ≤ phiC (PSG S π) ∧
    (phiC (PSG S π) = phiC petersen ↔
      ∃ v : Fin 4 → Fin 10, Function.Injective v ∧
        (∀ i j, ¬ ∃ e, (pE e 0 = v i ∧ pE e 1 = v j) ∨ (pE e 0 = v j ∧ pE e 1 = v i)) ∧
        ∀ i, v i ∉ S) :=
  expansion_attach S π

/-- **Corollary 6.2 (flower).** `φ_c(P_Δ) > φ_c(P) = φ_c(J₃) = 1 + √(7/3)`, where `J₃` is
Isaacs' flower snark `flowerJ3`. -/
theorem corollary_6_2 : phiC petersen < phiC PDelta ∧ phiC petersen = phiC flowerJ3 ∧
    phiC flowerJ3 = 1 + √(7 / 3) :=
  flower_J3

/-- `J₃` is the expansion of one vertex of `P`. -/
theorem flowerJ3_iso : Nonempty (EndpointIso (PS {1}) flowerJ3) := ⟨j3Iso⟩

/-- **After Corollary 6.2.** The flower snarks `J_n` (`flowerJ n`, for all `n ≥ 1`; the family
member `flowerJ 3` is isomorphic to `flowerJ3`, so `φ_c(J₃) = 1 + √(7/3)`) satisfy
`φ_c(J_n) ≤ 2.387893647 < φ_c(J₃)` for every odd `n ≥ 5`.  The paper cites MR26, Corollary 4
and MMRT23, Proposition 17 (a numerical flow on `J₅`); here an exact flow on every `J_n`, odd
`n ≥ 5`, is constructed (`FlowerFamily.fJ`): the `J₅` flow with one block repeated, as in the
insertion of MR26, Lemma 3. -/
theorem flower_family (n : ℕ) [NeZero n] (hn : Odd n) (h5 : 5 ≤ n) :
    phiC (flowerJ 3) = 1 + √(7 / 3) ∧ phiC (flowerJ n) ≤ 2387893647 / 10 ^ 9 ∧
      (2387893647 / 10 ^ 9 : ℝ) < 1 + √(7 / 3) ∧ phiC (flowerJ n) < phiC (flowerJ 3) := by
  obtain ⟨h1, h2, h3⟩ := phiC_flowerJ_lt n hn h5
  exact ⟨phiC_flowerJ_three, h1, h2, h3⟩

/-! ### End of Section 5: the torus and the tessellation -/

/-- **End of §5, the torus.** For the optimal flow, the positive turns give at each vertex a
cyclic order of its three neighbours (`rot`); the faces of this rotation system are the
nine-cycle, the three pentagons and the hexagon (lengths `9, 5, 5, 5, 6`), every dart lies on
exactly one face, and `10 - 15 + 5 = 0`: the embedding is on the torus. -/
theorem torus_embedding_fopt :
    (∀ c x : Fin 10, adjB c x = true →
      adjB c (rot c x) = true ∧ rot c x ≠ x ∧ rot c (rot c (rot c x)) = x ∧
        0 < turn Fo x c (rot c x)) ∧
    (∀ k, faceNext (nineC k, nineC (k + 1)) = (nineC (k + 1), nineC (k + 1 + 1))) ∧
    (∀ k, faceNext (pentA k, pentA (k + 1)) = (pentA (k + 1), pentA (k + 1 + 1))) ∧
    (∀ k, faceNext (pentB k, pentB (k + 1)) = (pentB (k + 1), pentB (k + 1 + 1))) ∧
    (∀ k, faceNext (pentC k, pentC (k + 1)) = (pentC (k + 1), pentC (k + 1 + 1))) ∧
    (∀ k, faceNext (hexC k, hexC (k + 1)) = (hexC (k + 1), hexC (k + 1 + 1))) ∧
    faceDarts.Nodup ∧ (∀ x c : Fin 10, (x, c) ∈ faceDarts ↔ adjB x c = true) ∧
    (Fintype.card (Fin 10) : ℤ) - Fintype.card (Fin 15) + 5 = 0 :=
  torus_embedding

/-- **End of §5, flow triangles** (Gáborik, Definition 7). The flow triangles of the optimal
flow form a flow triangulation: the chain at every vertex is anticlockwise, the side of `T_v`
for the dart `u → v` is a segment `[p, p + F(u, v)]` of length in `[1, R]`, and the two sides of
every edge are attachable. -/
theorem flow_triangulation_fopt :
    (∀ v, 0 < cross (chainVal Fo v 0) (chainVal Fo v 1)) ∧
    (∀ u v, adjB u v = true → ∃ p : ℂ, side Fo v u = segment ℝ p (p + Fo u v) ∧
      InR ‖Fo u v‖) ∧
    (∀ u v, adjB u v = true → ∃ δ : ℂ, tr δ (side Fo u v) = side Fo v u ∧
      Disjoint (interior (tr δ (flowTri Fo u))) (interior (flowTri Fo v))) :=
  isFlowTriangulation

/-- **End of §5, the tessellation** (Gáborik, Definition 10). The flow triangulation of the
optimal flow admits a tessellation: for every `T`-triangulation `T₀, …, T_k` of a walk
(Definition 8), `T₀` and `T_k` have disjoint interiors when `v₀ ≠ v_k`, and have disjoint
interiors or coincide when the walk is closed. -/
theorem tessellation_fopt : AdmitsTessellation Fo :=
  admits_tessellation

/-- The periodic tiling behind the tessellation: the translates
`T_u + c_u` and `T_v + c_v + m g₁ + n g₂` of the flow triangles have disjoint interiors unless
they are the same tile. -/
theorem tiling_fopt (u v : Fin 10) (m n : ℤ) (t : ℂ) (hne : ¬ (u = v ∧ m = 0 ∧ n = 0)) :
    Disjoint (interior (tr t (hullZ u)))
      (interior (tr (t + ez (cZ v - cZ u + m • g1 + n • g2)) (hullZ v))) :=
  tiles_disjoint u v m n t hne

end GraphPuzzles.ComplexFlow.Claims
