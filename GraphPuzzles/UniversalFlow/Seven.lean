module

public import GraphPuzzles.SixFlow.Seymour
public import GraphPuzzles.UniversalFlow.Flow
public import GraphPuzzles.UniversalFlow.RootSystems

@[expose] public section

/-!
# The `S⁶`-flow `X` and the set of `112` vectors (Introduction, Section 3)

The flow `X = ½ (a, b, c, d₀₀, d₁₀, d₀₁, d₁₁)` of Section 3 takes its values in the set `P112` of
the `112` vectors of the Introduction and in the hyperplane `W`, and `F = ι ∘ X`. We obtain `X`
from the `𝒫`-flow `F = (a U + b V, ½ (d₀₀, …, d₁₁))` of `Flow.lean`: its integer code
`e ↦ (a e, b e, d e)` is a flow because `vec` is additive and injective, and `X` is the image of
this code under the additive map `(a, b, w) ↦ ½ (a, b, -a - b, w)`. Consequently a finite graph
has a `P112`-flow if and only if it is bridgeless, which is the claim of the Introduction that the
`112` vectors form a finite subset of `S⁶` with the required property.
-/

namespace GraphPuzzles.UniversalFlow

open scoped BigOperators RealInnerProductSpace
open GraphPuzzles.LoopMultigraph GraphPuzzles.SixFlow

universe u v

/-- `vec` as an additive map. -/
noncomputable def vecHom : Code →+ EuclideanSpace ℝ (Fin 6) where
  toFun := vec
  map_zero' := vec_zero
  map_add' := vec_add

/-- The additive map `(a, b, w) ↦ (a, b, -a - b, w₀₀, w₁₀, w₀₁, w₁₁)`. -/
def code7 : Code →+ (Fin 7 → ℤ) where
  toFun c := ![c.1, c.2.1, -c.1 - c.2.1, c.2.2 0, c.2.2 1, c.2.2 2, c.2.2 3]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' c d := by
    ext i
    fin_cases i <;> simp
    ring

theorem code7_mem_halfRoots7 : ∀ c ∈ Pcodes, code7 c ∈ halfRoots7 := by decide +kernel

theorem code7_sum_zero (c : Code) : code7 c 0 + code7 c 1 + code7 c 2 = 0 := by
  simp [code7]

theorem iota_code7 (c : Code) : iota (cvec 2 (code7 c)) = vec c := by
  rw [iota_cvec]
  rfl

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- The codes of a `𝒫`-flow form an integer flow. -/
theorem exists_code_flow {G : LoopMultigraph V E} {F : E → EuclideanSpace ℝ (Fin 6)}
    (hF : IsPFlow G F) : ∃ c : E → Code, IsFlow G c ∧ ∀ e, c e ∈ Pcodes ∧ vec (c e) = F e := by
  have h := fun e ↦ Finset.mem_image.mp (hF.2 e)
  choose c hc hcF using h
  refine ⟨c, fun v ↦ vec_injective ?_, fun e ↦ ⟨hc e, hcF e⟩⟩
  have hd := div_map (G := G) vecHom c v
  have hF' : (fun e ↦ vecHom (c e)) = F := funext hcF
  rw [hF', hF.1 v] at hd
  exact (show vec (div G c v) = 0 from hd.symm).trans vec_zero.symm

omit [DecidableEq E] in
/-- **Section 3.** A `𝒫`-flow `F` is `ι ∘ X` for a flow `X` with values in `P112 ∩ W`. -/
theorem exists_P112_flow_of_PFlow {G : LoopMultigraph V E} {F : E → EuclideanSpace ℝ (Fin 6)}
    (hF : IsPFlow G F) :
    ∃ X : E → EuclideanSpace ℝ (Fin 7), IsFlow G X ∧
      ∀ e, X e ∈ P112 ∧ X e 0 + X e 1 + X e 2 = 0 ∧ iota (X e) = F e := by
  obtain ⟨c, hc, hcP⟩ := exists_code_flow hF
  refine ⟨fun e ↦ cvec 2 (code7 (c e)), (hc.map code7).map (cvecHom 7 2), fun e ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [P112, codes112_eq]
    exact Finset.mem_image.mpr ⟨_, code7_mem_halfRoots7 _ (hcP e).1, rfl⟩
  · simp only [cvec_apply]
    have := code7_sum_zero (c e)
    have h : ((code7 (c e) 0 + code7 (c e) 1 + code7 (c e) 2 : ℤ) : ℝ) = 0 := by
      exact_mod_cast this
    push_cast at h
    linarith
  · rw [iota_code7, (hcP e).2]

omit [DecidableEq E] in
/-- A flow with values in a set of nonzero vectors vanishes on no edge, so the graph is
bridgeless. -/
theorem isBridgeless_of_flow_ne_zero {G : LoopMultigraph V E} {A : Type*} [AddCommGroup A]
    {X : E → A} (hX : IsFlow G X) (h0 : ∀ e, X e ≠ 0) : G.IsBridgeless := by
  intro e c hc
  by_contra he
  exact h0 e (UniversalFlow.flow_eq_zero_of_bridge G hX e c hc he)

/-- **Introduction: the `112` vectors.** A finite graph has a flow with values in the set `P112`
of `112` unit vectors of `ℝ⁷` if and only if it is bridgeless. -/
theorem exists_P112_flow_iff {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : LoopMultigraph V E) :
    (∃ X : E → EuclideanSpace ℝ (Fin 7), IsFlow G X ∧ ∀ e, X e ∈ P112) ↔ G.IsBridgeless := by
  constructor
  · rintro ⟨X, hX, hP⟩
    refine isBridgeless_of_flow_ne_zero hX fun e h ↦ ?_
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp (hP e)
    rw [codes112_eq] at hc
    have h1 := norm_cvec_eq_one (s := 2) (N := 4) (by norm_num) (by norm_num)
      (Finset.mem_filter.mp hc).2.2
    rw [hce, h, norm_zero] at h1
    exact zero_ne_one h1
  · intro hG
    obtain ⟨φ, hφ, hb⟩ := exists_sixFlow_of_isBridgeless G hG
    obtain ⟨F, hF⟩ := exists_PFlow_of_sixFlow G φ ⟨hφ, hb⟩
    obtain ⟨X, hX, hXP⟩ := exists_P112_flow_of_PFlow hF
    exact ⟨X, hX, fun e ↦ (hXP e).1⟩

/-- `P112 ⊂ S⁶`. -/
theorem norm_of_mem_P112 {x : EuclideanSpace ℝ (Fin 7)} (hx : x ∈ P112) : ‖x‖ = 1 := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
  rw [codes112_eq] at hc
  exact norm_cvec_eq_one (N := 4) (by norm_num) (by norm_num) (Finset.mem_filter.mp hc).2.2

/-- **Introduction: the least `k` is at most `5`.** By Theorem 1.1 there is a finite set of unit
vectors of `ℝ⁶` such that every bridgeless graph has a flow with values in it. -/
theorem universal_S5 :
    ∃ P' : Finset (EuclideanSpace ℝ (Fin 6)), (∀ x ∈ P', ‖x‖ = 1) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : LoopMultigraph V E), G.IsBridgeless →
          ∃ F : E → EuclideanSpace ℝ (Fin 6), IsFlow G F ∧ ∀ e, F e ∈ P' := by
  refine ⟨P, fun _ hx ↦ norm_of_mem_P hx, fun V E _ _ _ _ G hG ↦ ?_⟩
  obtain ⟨φ, hφ, hb⟩ := exists_sixFlow_of_isBridgeless G hG
  obtain ⟨F, hF⟩ := exists_PFlow_of_sixFlow G φ ⟨hφ, hb⟩
  exact ⟨F, hF⟩

/-- `ω = e^{2πi/3} = -1/2 + (√3/2) i`. -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- **Section 3, remark after `(eq:flow)`.** If `ℝ²` is identified with `ℂ`, then
`s U + t V = (1 + i) (s - t ω) / 2`, and `(1 + i) / 2 = e^{πi/4} / √2`
(`one_add_I_div_two`). In particular `a U + b V = e^{πi/4} h / √2` for `h = a - b ω`. -/
theorem complex_sU_tV (s t : ℝ) :
    (⟨(s • U + t • UniversalFlow.V) 0, (s • U + t • UniversalFlow.V) 1⟩ : ℂ) =
      (1 + Complex.I) / 2 * (s - t * omega3) := by
  apply Complex.ext <;> simp [U, UniversalFlow.V, omega3, Complex.mul_re, Complex.mul_im] <;> ring

theorem one_add_I_div_two :
    (1 + Complex.I) / 2 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) / (√2 : ℝ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  field_simp
  push_cast
  ring

end GraphPuzzles.UniversalFlow
