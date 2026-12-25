module

public import GraphPuzzles.CompatibleDecompositions.GlobalCx
public import Mathlib.Data.ENat.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The Künneth formula as an equality

`μ(Y) = min {j : H_j(Y) ≠ 0} ∈ ℕ∞` (`muE`, with `min ∅ = ∞`).  For graded subcomplexes `Y` on a
set `B` of positions and `Z` off `B`, the Künneth formula of Section 3,
`μ(Y ⊗ Z) = μ(Y) + μ(Z)` (`muE_tensor`), and its consequence in Section 6,
`μ(U_F, ∂) = Σ_C μ(𝒞_C)` over the components of `Γ` (`muE_faceSp_univ`).

The inequality `≥` is `kunneth` (contracting homotopies).  For `≤` we follow the usual
argument: if `y` and `z` are cycles of degrees `μ(Y)` and `μ(Z)` that are not boundaries, choose
functionals `φ` on the chains of `Y` and `ψ` on the chains of `Z` vanishing on the boundaries
with `φ(y) ≠ 0 ≠ ψ(z)`; then `φ ⊗ ψ` vanishes on the boundaries of `Y ⊗ Z` (Leibniz rule) and
is nonzero on the cycle `y ⊗ z`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- `μ(Y) = min {j : H_j(Y) ≠ 0}`, in `ℕ∞` (`⊤` if `Y` is exact in every degree). -/
noncomputable def muE (χ : Fnl F α) (Y : Submodule F (Ch F α)) : ℕ∞ := by
  classical
  exact if h : ∃ j, ¬ ExactRel χ Y ⊥ j then (Nat.find h : ℕ∞) else ⊤

variable (χ : Fnl F α)

theorem muE_eq_coe_iff {Y : Submodule F (Ch F α)} {n : ℕ} :
    muE χ Y = n ↔ (∀ j < n, ExactRel χ Y ⊥ j) ∧ ¬ ExactRel χ Y ⊥ n := by
  classical
  unfold muE
  split_ifs with h
  · rw [Nat.cast_inj, Nat.find_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun j hj ↦ not_not.mp (h2 j hj), h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun j hj ↦ not_not.mpr (h1 j hj)⟩
  · push Not at h
    simp only [ENat.top_ne_natCast, false_iff, not_and, not_not]
    exact fun _ ↦ h n

theorem muE_eq_top_iff {Y : Submodule F (Ch F α)} : muE χ Y = ⊤ ↔ ∀ j, ExactRel χ Y ⊥ j := by
  classical
  unfold muE
  split_ifs with h
  · simp only [ENat.natCast_ne_top, false_iff, not_forall]; exact h
  · push Not at h; simpa using h

/-- `μ(Y) > j` if and only if `H_i(Y) = 0` for all `i ≤ j`. -/
theorem lt_muE_iff {Y : Submodule F (Ch F α)} {j : ℕ} :
    (j : ℕ∞) < muE χ Y ↔ ∀ i ≤ j, ExactRel χ Y ⊥ i := by
  classical
  unfold muE
  split_ifs with h
  · rw [Nat.cast_lt, Nat.lt_find_iff]
    exact forall₂_congr fun _ _ ↦ not_not
  · push Not at h
    simp only [ENat.natCast_lt_top, true_iff]
    exact fun i _ ↦ h i

/-- `6μ(Y) ≥ c` in terms of `muE`. -/
theorem bound_iff_le_muE {Y : Submodule F (Ch F α)} {c : ℕ} :
    Bound χ Y ⊥ c ↔ ∀ j : ℕ, 6 * j < c → (j : ℕ∞) < muE χ Y := by
  constructor
  · intro h j hj
    exact (lt_muE_iff χ).mpr fun i hi ↦ h i (by omega)
  · intro h j hj
    exact (lt_muE_iff χ).mp (h j hj) j le_rfl

/-! ### The upper bound -/

theorem isHom_mulB {B : Finset α} {a b : ℕ} {S T : Ch F α} (hS : IsHom a S) (hT : IsHom b T) :
    IsHom (a + b) (mulB B S T) := by
  intro m hm
  rw [mulB_apply] at hm
  have h1 : S (restr B m) ≠ 0 := fun h ↦ hm (by rw [h, zero_mul])
  have h2 : T (restrN B m) ≠ 0 := fun h ↦ hm (by rw [h, mul_zero])
  rw [← deg_restr_add B m, hS _ h1, hT _ h2]

/-- A functional vanishing on a subspace and nonzero at a vector outside it. -/
theorem exists_functional {W : Submodule F (Ch F α)} {x : Ch F α} (hx : x ∉ W) :
    ∃ φ : Ch F α →ₗ[F] F, φ x ≠ 0 ∧ ∀ w ∈ W, φ w = 0 := by
  have hq : W.mkQ x ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero F hq
  refine ⟨ψ ∘ₗ W.mkQ, hψ, fun w hw ↦ ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

/-- The projection onto the multi-indices off `B`. -/
abbrev offCut (B : Finset α) : Ch F α →ₗ[F] Ch F α := cut fun m ↦ ∀ i ∈ B, m i = none

theorem offCut_of_suppOff {B : Finset α} {T : Ch F α} (hT : SuppOff B T) : offCut B T = T := by
  funext m
  rw [cut_apply]
  split_ifs with h
  · rfl
  · by_contra h0
    exact h (hT m (Ne.symm h0))

theorem not_exists_mem_bd {Y : Submodule F (Ch F α)} {j : ℕ} (h : ¬ ExactRel χ Y ⊥ j) :
    ∃ y ∈ Y, IsHom j y ∧ bd χ y = 0 ∧ y ∉ Y.map (bd χ) := by
  unfold ExactRel at h
  push Not at h
  obtain ⟨y, hy, hyj, hyc, hyn⟩ := h
  refine ⟨y, hy, hyj, by simpa using hyc, ?_⟩
  rintro ⟨y', hy', rfl⟩
  exact hyn y' hy' (by simp)

/-- **Künneth, upper bound**: if `H_a(Y) ≠ 0` and `H_b(Z) ≠ 0`, then `H_{a+b}(Y ⊗ Z) ≠ 0`. -/
theorem not_exactRel_tensor {B : Finset α} {Y Z : Submodule F (Ch F α)} (hYB : Y ≤ inSp B)
    (hZB : Z ≤ offSp B) {a b : ℕ} (hY : ¬ ExactRel χ Y ⊥ a) (hZ : ¬ ExactRel χ Z ⊥ b) :
    ¬ ExactRel χ (map₂ (mulB B) Y Z) ⊥ (a + b) := by
  classical
  obtain ⟨y0, hy0, hy0h, hy0c, hy0n⟩ := not_exists_mem_bd χ hY
  obtain ⟨z0, hz0, hz0h, hz0c, hz0n⟩ := not_exists_mem_bd χ hZ
  obtain ⟨φ, hφ0, hφ⟩ := exists_functional hy0n
  obtain ⟨ψ, hψ0, hψ⟩ := exists_functional hz0n
  set ψ' : Ch F α →ₗ[F] F := ψ ∘ₗ offCut B with hψ'
  set δ : Idx α → Ch F α := fun m₂ j ↦ if m₂ = j then 1 else 0 with hδ
  set Φ : Ch F α →ₗ[F] F := ∑ m₂ : Idx α, ψ' (δ m₂) • (φ ∘ₗ sliceB B m₂) with hΦdef
  have hψ'off : ∀ T, SuppOff B T → ψ' T = ψ T := fun T hT ↦ by
    simp only [hψ', LinearMap.coe_comp, Function.comp_apply, offCut_of_suppOff hT]
  have hδ0 : ∀ m₂ : Idx α, ¬ (∀ i ∈ B, m₂ i = none) → ψ' (δ m₂) = 0 := by
    intro m₂ hm₂
    have : offCut B (δ m₂) = 0 := by
      funext m
      rw [cut_apply, Pi.zero_apply]
      split_ifs with h
      · simp only [hδ]
        rw [ite_eq_right]
        rintro rfl
        exact hm₂ h
      · rfl
    simp only [hψ', LinearMap.coe_comp, Function.comp_apply, this, map_zero]
  have hΦ : ∀ S, SuppIn B S → ∀ T, Φ (mulB B S T) = φ S * ψ' T := by
    intro S hS T
    have h1 : ψ' T = ∑ m₂, T m₂ * ψ' (δ m₂) := by
      rw [LinearMap.pi_apply_eq_sum_univ ψ' T]
      rfl
    simp only [hΦdef, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      LinearMap.coe_comp, Function.comp_apply, sliceB_mulB _ hS, map_smul, smul_eq_mul]
    rw [h1, Finset.mul_sum]
    refine sum_congr rfl fun m₂ _ ↦ ?_
    by_cases hm₂ : ∀ i ∈ B, m₂ i = none
    · have : restrN B m₂ = m₂ := by
        funext i; by_cases hi : i ∈ B <;> simp [restrN, hi, hm₂ i]
      rw [this]; ring
    · rw [hδ0 m₂ hm₂]; ring
  have hker : map₂ (mulB B) Y Z ≤ LinearMap.ker (Φ ∘ₗ bd χ) := by
    rw [map₂_le]
    intro S hS T hT
    have hSB : SuppIn B S := hYB hS
    have hTB : SuppOff B T := hZB hT
    rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, bd_mulB χ hSB hTB, map_add,
      hΦ _ hSB.bd_supp, hΦ _ hSB, hφ _ ⟨S, hS, rfl⟩, hψ'off _ hTB.bd_supp,
      hψ _ ⟨T, hT, rfl⟩]
    ring
  intro hex
  have hw : mulB B y0 z0 ∈ map₂ (mulB B) Y Z := apply_mem_map₂ _ hy0 hz0
  have hwc : bd χ (mulB B y0 z0) = 0 := by
    rw [bd_mulB χ (hYB hy0) (hZB hz0), hy0c, hz0c, map_zero, LinearMap.zero_apply, map_zero,
      add_zero]
  obtain ⟨x, hx, hwx⟩ := hex _ hw (isHom_mulB hy0h hz0h) (by rw [hwc]; exact zero_mem _)
  rw [mem_bot, sub_eq_zero] at hwx
  have h1 : Φ (mulB B y0 z0) = φ y0 * ψ z0 := by rw [hΦ _ (hYB hy0), hψ'off _ (hZB hz0)]
  have h2 : Φ (bd χ x) = 0 := hker hx
  rw [← hwx, h1] at h2
  exact mul_ne_zero hφ0 hψ0 h2

/-! ### The equality -/

variable [CharP F 2]

/-- **The Künneth formula** `μ(Y ⊗ Z) = μ(Y) + μ(Z)` for graded subcomplexes `Y` on `B` and
`Z` off `B`. -/
theorem muE_tensor {B : Finset α} {Y Z : Submodule F (Ch F α)} (hYB : Y ≤ inSp B)
    (hZB : Z ≤ offSp B) (hYg : Graded Y) (hZg : Graded Z) (hYc : IsSubcx χ Y)
    (hZc : IsSubcx χ Z) : muE χ (map₂ (mulB B) Y Z) = muE χ Y + muE χ Z := by
  classical
  by_cases hYt : ∀ j, ExactRel χ Y ⊥ j
  · rw [(muE_eq_top_iff χ).mpr hYt, top_add, muE_eq_top_iff]
    intro n
    exact kunneth χ hYB hZB hYg hZg hYc hZc (k := n + 1) (l := 0) (fun j _ ↦ hYt j)
      (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) n (by omega)
  by_cases hZt : ∀ j, ExactRel χ Z ⊥ j
  · rw [(muE_eq_top_iff χ).mpr hZt, add_top, muE_eq_top_iff]
    intro n
    exact kunneth χ hYB hZB hYg hZg hYc hZc (k := 0) (l := n + 1)
      (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun j _ ↦ hZt j) n (by omega)
  push Not at hYt hZt
  set a := Nat.find hYt
  set b := Nat.find hZt
  have hYa : muE χ Y = a :=
    (muE_eq_coe_iff χ).mpr ⟨fun j hj ↦ not_not.mp (Nat.find_min hYt hj), Nat.find_spec hYt⟩
  have hZb : muE χ Z = b :=
    (muE_eq_coe_iff χ).mpr ⟨fun j hj ↦ not_not.mp (Nat.find_min hZt hj), Nat.find_spec hZt⟩
  rw [hYa, hZb, ← Nat.cast_add, muE_eq_coe_iff]
  refine ⟨kunneth χ hYB hZB hYg hZg hYc hZc (k := a) (l := b)
    (fun j hj ↦ not_not.mp (Nat.find_min hYt hj)) (fun j hj ↦ not_not.mp (Nat.find_min hZt hj)),
    not_exactRel_tensor χ hYB hZB (Nat.find_spec hYt) (Nat.find_spec hZt)⟩

/-! ### `μ(U_F) = Σ_C μ(𝒞_C)` -/

theorem muE_unitSp : muE χ (unitSp : Submodule F (Ch F α)) = 0 := by
  rw [← Nat.cast_zero, muE_eq_coe_iff]
  refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun h ↦ ?_⟩
  have hone : IsHom 0 (one : Ch F α) := by
    have := (one_isDsp (F := F) (α := α)).isHom; simpa using this
  have hmem : ∀ y ∈ (unitSp : Submodule F (Ch F α)), IsHom 0 y := by
    intro y hy
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
    exact (mem_degSp (F := F)).mp (smul_mem _ c ((mem_degSp (F := F)).mpr hone))
  obtain ⟨y, hy, hy1⟩ := h one (subset_span rfl) hone (by rw [hone.bd_zero]; exact zero_mem _)
  rw [(hmem y hy).bd_zero, sub_zero, mem_bot] at hy1
  exact one_ne_zero' hy1

namespace TransitionSystem

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

theorem muE_faceSp_sup (χ : Fnl F E) :
    ∀ 𝒮 ⊆ T.comps, muE χ (T.faceSp F (𝒮.sup id)) = ∑ C ∈ 𝒮, muE χ (T.faceSp F C) := by
  intro 𝒮
  induction 𝒮 using Finset.induction_on with
  | empty =>
    intro _
    rw [sup_empty, sum_empty]
    exact (congrArg (muE χ) faceSp_empty).trans (muE_unitSp χ)
  | insert C 𝒮 hC ih =>
    intro hsub
    have hCm : C ∈ T.comps := hsub (mem_insert_self C 𝒮)
    have hsub' : 𝒮 ⊆ T.comps := (subset_insert C 𝒮).trans hsub
    have hdisj : Disjoint C (𝒮.sup id) := by
      rw [Finset.disjoint_sup_right]
      intro C' hC'
      exact disjoint_of_mem_comps hCm (hsub' hC') (fun h ↦ hC (h ▸ hC'))
    rw [sup_insert, id, sum_insert hC, ← ih hsub']
    change muE χ (T.faceSp F (C ∪ 𝒮.sup id)) = _
    rw [faceSp_union (isClosed_of_mem_comps hCm) hdisj]
    exact muE_tensor χ (faceSp_le_inSp C)
      ((faceSp_le_inSp _).trans (fun _ hT ↦ SuppIn.suppOff hdisj hT))
      (faceSp_graded C) (faceSp_graded _) (faceSp_subcx χ C) (faceSp_subcx χ _)

/-- **Section 6**: `μ(U_F, ∂) = Σ_C μ(𝒞_C)` over the components `C` of `Γ`. -/
theorem muE_faceSp_univ (χ : Fnl F E) :
    muE χ (T.faceSp F univ) = ∑ C ∈ T.comps, muE χ (T.faceSp F C) := by
  have := T.muE_faceSp_sup χ T.comps subset_rfl
  rwa [sup_comps_eq_univ] at this

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
