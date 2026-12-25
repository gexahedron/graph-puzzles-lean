module

public import GraphPuzzles.SixFlow.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Universal sets in `S⁰` and `S¹` do not exist (Introduction of the paper)

The paper: "the least `k` is at least `2`: the complete graph `K₄` is cubic, bridgeless and not
bipartite, and a cubic graph with an `S¹`-flow is bipartite by Proposition 1 of [Th14]".

* `cube_eq_of_sum_eq_zero`: three complex numbers of modulus `1` with zero sum have equal cubes
  (they are `z, ωz, ω²z`).
* `isBipartite_of_unitFlow` (**Thomassen, Proposition 1**, the cubic part used by the paper):
  a cubic graph (loops and multiple edges allowed) with a flow in the unit circle of `ℂ` is
  bipartite. At a vertex the three outgoing values `x₁, x₂, x₃` (the value of an edge at its
  tail, minus the value at its head) have zero sum, so their cubes agree; the common cube changes
  sign along every edge, and the two ends of every edge lie on different sides of a line
  through `0`. Thomassen first rotates the flow so that one value is `1` and then shows that the
  flow is an `R₃`-flow; the cube argument is the same computation without the rotation.
* `K4`: the complete graph `K₄`, cubic, bridgeless and not bipartite (finite checks).
* `no_universal_set_low_dim`: for `k ∈ {0, 1}` no set `P ⊆ S^k ⊂ ℝ^{k+1}` (finite or not) gives
  every bridgeless graph a `P`-flow. For `k = 0` the sphere `S⁰ ⊂ ℝ` is mapped isometrically
  into the unit circle of `ℂ`; for `k = 1` the plane `ℝ²` is identified with `ℂ`.
-/

namespace GraphPuzzles.UniversalFlow

open scoped BigOperators ComplexConjugate
open GraphPuzzles.LoopMultigraph GraphPuzzles.SixFlow

/-! ### Three unit vectors with zero sum -/

theorem mul_conj_eq_one {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- Three complex numbers of modulus one with zero sum have equal cubes. -/
theorem cube_eq_of_sum_eq_zero {z₁ z₂ z₃ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (h₃ : ‖z₃‖ = 1)
    (h : z₁ + z₂ + z₃ = 0) : z₁ ^ 3 = z₂ ^ 3 := by
  have c₁ := mul_conj_eq_one h₁
  have c₂ := mul_conj_eq_one h₂
  have c₃ := mul_conj_eq_one h₃
  have hc : conj z₁ + conj z₂ + conj z₃ = 0 := by
    rw [← map_add, ← map_add, h, map_zero]
  have hz : z₁ * z₂ * z₃ * (conj z₁ + conj z₂ + conj z₃) = 0 := by rw [hc, mul_zero]
  have e₂ : z₁ * z₂ + z₁ * z₃ + z₂ * z₃ = 0 := by
    linear_combination hz - z₂ * z₃ * c₁ - z₁ * z₃ * c₂ - z₁ * z₂ * c₃
  linear_combination (z₁ ^ 2 - z₂ ^ 2) * h - (z₁ - z₂) * e₂

/-- Three unit complex numbers indexed by a type with three elements and with zero sum have equal
cubes. -/
theorem cube_eq_of_card_three {T : Type*} [Fintype T] (hT : Fintype.card T = 3) (g : T → ℂ)
    (hg : ∀ t, ‖g t‖ = 1) (hs : ∑ t, g t = 0) (a b : T) : g a ^ 3 = g b ^ 3 := by
  let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq hT).symm
  have hs' : g (e 0) + g (e 1) + g (e 2) = 0 := by
    rw [← hs, ← e.sum_comp, Fin.sum_univ_three]
  have k1 : g (e 1) ^ 3 = g (e 0) ^ 3 :=
    (cube_eq_of_sum_eq_zero (hg _) (hg _) (hg _) hs').symm
  have k2 : g (e 2) ^ 3 = g (e 0) ^ 3 :=
    (cube_eq_of_sum_eq_zero (hg (e 0)) (hg (e 2)) (hg (e 1)) (by linear_combination hs')).symm
  have key : ∀ i : Fin 3, g (e i) ^ 3 = g (e 0) ^ 3 := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rfl
    · exact k1
    · exact k2
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  rw [key i, key j]

/-! ### Bipartite graphs -/

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A graph is bipartite if its vertices can be two-coloured so that the ends of every edge get
different colours (so a bipartite graph has no loops). -/
def IsBipartite (G : LoopMultigraph V E) : Prop :=
  ∃ c : V → Bool, ∀ e, c (G.endAt e 0) ≠ c (G.endAt e 1)

/-- The value of an edge function at a half-edge, oriented away from the vertex: `F e` at the
tail `endAt e 0`, and `-F e` at the head `endAt e 1`. -/
def outVal {A : Type*} [Neg A] (F : E → A) (h : HalfEdge E) : A :=
  if h.2 = 0 then F h.1 else -F h.1

/-- The divergence is the sum of the outgoing values over the half-edges at a vertex. -/
theorem div_eq_sum_halfEdges {A : Type*} [AddCommGroup A] (G : LoopMultigraph V E)
    (F : E → A) (v : V) : div G F v = ∑ h : G.halfEdgesAt v, outVal F h.1 := by
  classical
  have h1 : ∑ h : G.halfEdgesAt v, outVal F h.1 =
      ∑ h ∈ Finset.univ.filter (fun h : HalfEdge E ↦ G.vertex h = v), outVal F h :=
    (Finset.sum_subtype _ (fun h ↦ by simp) _).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type, div]
  simp only [Fin.sum_univ_two, outVal, vertex]
  rw [Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp_all

/-- The half-plane `{Im z > 0} ∪ {Im z = 0, Re z > 0}`: it contains exactly one of `z` and `-z`
for every `z ≠ 0`. -/
def upperHalf (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)

theorem upperHalf_neg_iff {z : ℂ} (hz : z ≠ 0) : upperHalf (-z) ↔ ¬ upperHalf z := by
  simp only [upperHalf, Complex.neg_im, Complex.neg_re]
  rcases lt_trichotomy z.im 0 with hb | hb | hb
  · constructor
    · intro _ h
      rcases h with h | ⟨h, _⟩ <;> linarith
    · intro _
      exact Or.inl (by linarith)
  · have ha : z.re ≠ 0 := fun ha ↦ hz (Complex.ext ha hb)
    rcases lt_or_gt_of_ne ha with ha | ha
    · constructor
      · intro _ h
        rcases h with h | ⟨_, h⟩ <;> linarith
      · intro _
        exact Or.inr ⟨by linarith, by linarith⟩
    · constructor
      · rintro (h | ⟨_, h⟩) <;> linarith
      · intro h
        exact absurd (Or.inr ⟨hb, ha⟩) h
  · constructor
    · rintro (h | ⟨h, _⟩) <;> linarith
    · intro h
      exact absurd (Or.inl hb) h

/-- **Thomassen, Proposition 1** (the cubic case used in the paper). A cubic graph, possibly with
loops and multiple edges, that has a flow with values in the unit circle of `ℂ` is bipartite. -/
theorem isBipartite_of_unitFlow (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (F : E → ℂ) (hF : IsFlow G F) (hu : ∀ e, ‖F e‖ = 1) : IsBipartite G := by
  classical
  have hout : ∀ h : HalfEdge E, ‖outVal F h‖ = 1 := by
    intro h
    unfold outVal
    split_ifs
    · exact hu _
    · rw [norm_neg]; exact hu _
  -- the cube of the outgoing values is the same at all half-edges of a vertex
  have hcube : ∀ v (h₁ h₂ : G.halfEdgesAt v), outVal F h₁.1 ^ 3 = outVal F h₂.1 ^ 3 := by
    intro v h₁ h₂
    have hs : ∑ h : G.halfEdgesAt v, outVal F h.1 = 0 := by
      rw [← div_eq_sum_halfEdges]; exact hF v
    exact cube_eq_of_card_three (hcubic v) (fun h ↦ outVal F h.1) (fun h ↦ hout h.1) hs h₁ h₂
  refine ⟨fun v ↦ decide (∃ h : G.halfEdgesAt v, upperHalf (outVal F h.1 ^ 3)), fun e ↦ ?_⟩
  have hc : ∀ v (h₀ : G.halfEdgesAt v),
      (∃ h : G.halfEdgesAt v, upperHalf (outVal F h.1 ^ 3)) ↔ upperHalf (outVal F h₀.1 ^ 3) := by
    intro v h₀
    exact ⟨fun ⟨h, hh⟩ ↦ by rwa [hcube v h h₀] at hh, fun hh ↦ ⟨h₀, hh⟩⟩
  have h0 : (∃ h : G.halfEdgesAt (G.endAt e 0), upperHalf (outVal F h.1 ^ 3)) ↔
      upperHalf (F e ^ 3) := hc (G.endAt e 0) ⟨(e, 0), rfl⟩
  have h1 : (∃ h : G.halfEdgesAt (G.endAt e 1), upperHalf (outVal F h.1 ^ 3)) ↔
      upperHalf ((-F e) ^ 3) := hc (G.endAt e 1) ⟨(e, 1), rfl⟩
  have hne : F e ^ 3 ≠ 0 := pow_ne_zero _ (by rw [← norm_ne_zero_iff, hu e]; norm_num)
  rw [neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_mul, upperHalf_neg_iff hne] at h1
  intro heq
  have := (h0.symm.trans (decide_eq_decide.mp heq)).trans h1
  exact iff_not_self this

/-! ### The complete graph `K₄` -/

/-- The ends of the six edges of `K₄`. -/
def k4Ends : Fin 6 → Fin 2 → Fin 4 :=
  ![![0, 1], ![0, 2], ![0, 3], ![1, 2], ![1, 3], ![2, 3]]

/-- The complete graph `K₄`. -/
def K4 : LoopMultigraph (Fin 4) (Fin 6) := ⟨k4Ends⟩

theorem K4_cubic : ∀ v, K4.degree v = 3 := by decide

theorem K4_isBridgeless : K4.IsBridgeless := by
  unfold IsBridgeless
  decide

theorem K4_not_isBipartite : ¬ IsBipartite K4 := by
  unfold IsBipartite
  decide

/-- `K₄` has no flow with values in the unit circle of `ℂ`. -/
theorem K4_no_unitFlow (F : Fin 6 → ℂ) (hF : IsFlow K4 F) : ¬ ∀ e, ‖F e‖ = 1 :=
  fun hu ↦ K4_not_isBipartite (isBipartite_of_unitFlow K4 K4_cubic F hF hu)

/-! ### `S⁰` and `S¹` -/

/-- For `k ≤ 1`, the space `ℝ^{k+1}` maps additively and isometrically into `ℂ`. -/
theorem exists_addHom_isometric_complex (k : ℕ) (hk : k ≤ 1) :
    ∃ T : EuclideanSpace ℝ (Fin (k + 1)) →+ ℂ, ∀ x, ‖T x‖ = ‖x‖ := by
  interval_cases k
  · refine ⟨Complex.ofRealHom.toAddMonoidHom.comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap.toAddMonoidHom,
      fun x ↦ ?_⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Complex.ofRealHom_eq_coe, Complex.norm_real]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    rfl
  · exact ⟨Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv.toLinearMap.toAddMonoidHom,
      fun x ↦ Complex.orthonormalBasisOneI.repr.symm.norm_map x⟩

/-- `K₄` has no `S^k`-flow for `k ≤ 1`. -/
theorem K4_no_sphere_flow (k : ℕ) (hk : k ≤ 1) (F : Fin 6 → EuclideanSpace ℝ (Fin (k + 1)))
    (hF : IsFlow K4 F) : ¬ ∀ e, ‖F e‖ = 1 := by
  intro hu
  obtain ⟨T, hT⟩ := exists_addHom_isometric_complex k hk
  exact K4_no_unitFlow (fun e ↦ T (F e)) (hF.map T) (fun e ↦ by rw [hT, hu])

/-- **Introduction: the least `k` is at least `2`.** For `k ∈ {0, 1}` there is no set
`P ⊆ S^k ⊂ ℝ^{k+1}` such that every bridgeless graph has a `P`-flow: `K₄` has none. -/
theorem no_universal_set_low_dim (k : ℕ) (hk : k ≤ 1) (P : Set (EuclideanSpace ℝ (Fin (k + 1))))
    (hP : ∀ x ∈ P, ‖x‖ = 1) :
    ¬ ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), G.IsBridgeless →
        ∃ F : E → EuclideanSpace ℝ (Fin (k + 1)), IsFlow G F ∧ ∀ e, F e ∈ P := by
  intro h
  obtain ⟨F, hF, hFP⟩ := h (Fin 4) (Fin 6) K4 K4_isBridgeless
  exact K4_no_sphere_flow k hk F hF (fun e ↦ hP _ (hFP e))

end GraphPuzzles.UniversalFlow
