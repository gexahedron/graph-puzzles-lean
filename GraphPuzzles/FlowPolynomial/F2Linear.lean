module

public import GraphPuzzles.FlowPolynomial.Small
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-!
# The binary cycle space

For a multigraph `H`, the `F₂`-flows form the kernel of the incidence matrix `N`, and the
functions `V → F₂` constant along every edge form the kernel of `Nᵀ`.  Rank–nullity and
`rank Nᵀ = rank N` give `dim(flows) + |V| = |E| + dim(locally constant functions)`; the last
dimension is the number of components (we only use that it is `1` for a connected graph and at
least `2` otherwise).  For a connected graph, every vector of even weight on the vertices is the
boundary of a function on the edges.

We also record that functions on the edges with prescribed net inflows form a coset of the flows.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Module
open scoped BigOperators

universe u uV uE

set_option linter.unusedSectionVars false

section Coset

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V]
variable {A : Type u} [AddCommGroup A]

/-- Functions with prescribed net inflows form a coset of the flows. -/
theorem card_prescribed_eq (H : LoopMultigraph V E) (s : V → A) {z₀ : E → A}
    (hz₀ : ∀ v, inflow H z₀ v = s v) :
    Nat.card {z : E → A // ∀ v, inflow H z v = s v} = Nat.card {z : E → A // IsFlow H z} :=
  Nat.card_congr
    { toFun := fun z ↦ ⟨z.1 - z₀, fun v ↦ by rw [inflow_sub, z.2 v, hz₀ v, sub_self]⟩
      invFun := fun z ↦ ⟨z.1 + z₀, fun v ↦ by rw [inflow_add, z.2 v, hz₀ v, zero_add]⟩
      left_inv := fun z ↦ by ext1; simp
      right_inv := fun z ↦ by ext1; simp }

end Coset

variable {V : Type uV} {E : Type uE} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem F₂_neg (x : F₂) : -x = x := by revert x; decide

/-- The incidence matrix over `F₂`. -/
def incMat (H : LoopMultigraph V E) : Matrix V E F₂ := fun v e ↦ H.edgeIncidence v e

theorem inflow_eq_mulVec (H : LoopMultigraph V E) (z : E → F₂) (v : V) :
    inflow H z v = (incMat H).mulVec z v := by
  unfold inflow contrib
  simp only [Matrix.mulVec, dotProduct, incMat, edgeIncidence]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp [sub_eq_add_neg]

theorem vecMul_incMat (H : LoopMultigraph V E) (c : V → F₂) (e : E) :
    Matrix.vecMul c (incMat H) e = c (H.endAt e 0) + c (H.endAt e 1) := by
  simp only [Matrix.vecMul, dotProduct, incMat, edgeIncidence, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The boundary map. -/
def bd (H : LoopMultigraph V E) : (E → F₂) →ₗ[F₂] (V → F₂) := (incMat H).mulVecLin

/-- The binary cycle space. -/
def flowSpace (H : LoopMultigraph V E) : Submodule F₂ (E → F₂) := LinearMap.ker (bd H)

/-- The functions constant along every edge, as the annihilator of the boundaries. -/
def lcSpace (H : LoopMultigraph V E) : Submodule F₂ (V → F₂) :=
  (LinearMap.ker (bd H).dualMap).comap (dotProductEquiv F₂ V).toLinearMap

theorem mem_flowSpace (H : LoopMultigraph V E) (z : E → F₂) :
    z ∈ flowSpace H ↔ IsFlow H z := by
  simp only [flowSpace, bd, LinearMap.mem_ker, Matrix.mulVecLin_apply, IsFlow, inflow_eq_mulVec]
  exact ⟨fun h v ↦ by rw [h]; rfl, fun h ↦ funext h⟩

theorem F₂_add_eq_zero_iff (a b : F₂) : a + b = 0 ↔ a = b := by revert a b; decide

theorem mem_lcSpace (H : LoopMultigraph V E) (c : V → F₂) :
    c ∈ lcSpace H ↔ ∀ e, c (H.endAt e 0) = c (H.endAt e 1) := by
  simp only [lcSpace, Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
  constructor
  · intro h e
    have := LinearMap.congr_fun h (Pi.single e 1)
    simp only [LinearMap.dualMap_apply, dotProductEquiv_apply_apply, bd,
      Matrix.mulVecLin_apply, LinearMap.zero_apply, Matrix.dotProduct_mulVec] at this
    rw [dotProduct_single, mul_one, vecMul_incMat] at this
    exact (F₂_add_eq_zero_iff _ _).mp this
  · intro h
    refine LinearMap.ext fun z ↦ ?_
    have hv : Matrix.vecMul c (incMat H) = 0 := funext fun e ↦ by
      rw [vecMul_incMat, h e]; exact F₂_add_self _
    change dotProduct c (Matrix.mulVec (incMat H) z) = 0
    rw [Matrix.dotProduct_mulVec, hv, zero_dotProduct]

theorem finrank_lcSpace_eq (H : LoopMultigraph V E) :
    finrank F₂ (lcSpace H) = finrank F₂ (LinearMap.ker (bd H).dualMap) := by
  unfold lcSpace
  rw [Submodule.comap_equiv_eq_map_symm]
  exact LinearEquiv.finrank_map_eq _ _

theorem finrank_range_bd_add (H : LoopMultigraph V E) :
    finrank F₂ (LinearMap.range (bd H)) + finrank F₂ (lcSpace H) = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (bd H).dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    Module.finrank_fintype_fun_eq_card] at h
  rw [finrank_lcSpace_eq]; exact h

/-- `dim(flows) + |V| = |E| + dim(locally constant functions)`. -/
theorem finrank_flowSpace_add (H : LoopMultigraph V E) :
    finrank F₂ (flowSpace H) + Fintype.card V = Fintype.card E + finrank F₂ (lcSpace H) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (bd H)
  have h2 := finrank_range_bd_add H
  rw [Module.finrank_fintype_fun_eq_card] at h1
  unfold flowSpace
  omega

theorem card_flows_F₂ (H : LoopMultigraph V E) :
    Nat.card {z : E → F₂ // IsFlow H z} = 2 ^ finrank F₂ (flowSpace H) := by
  have : Nat.card {z : E → F₂ // IsFlow H z} = Nat.card (flowSpace H) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ (mem_flowSpace H z).symm)
  rw [this]
  have : Fintype (flowSpace H) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F₂), ZMod.card]

theorem const_mem_lcSpace (H : LoopMultigraph V E) (a : F₂) : (fun _ ↦ a) ∈ lcSpace H :=
  (mem_lcSpace H _).mpr fun _ ↦ rfl

theorem one_le_finrank_lcSpace (H : LoopMultigraph V E) [Nonempty V] :
    1 ≤ finrank F₂ (lcSpace H) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h
  have := const_mem_lcSpace H 1
  rw [h, Submodule.mem_bot] at this
  have := congrFun this (Classical.arbitrary V)
  exact one_ne_zero this

/-- Boolean colourings versus `F₂`-valued functions. -/
def boolToF₂ (b : Bool) : F₂ := if b then 1 else 0

theorem boolToF₂_inj {a b : Bool} : boolToF₂ a = boolToF₂ b ↔ a = b := by
  revert a b; decide

theorem F₂_pair_aux : ∀ (s t a b : F₂), s + t * a = 0 → s + t * b = 0 → a ≠ b → s = 0 ∧ t = 0 := by
  decide

/-- A disconnected multigraph has at least two independent locally constant functions. -/
theorem two_le_finrank_lcSpace (H : LoopMultigraph V E) (hH : ¬ H.IsConnected) :
    2 ≤ finrank F₂ (lcSpace H) := by
  unfold IsConnected at hH
  push Not at hH
  obtain ⟨c, hc, x, y, hxy⟩ := hH
  let c' : V → F₂ := fun v ↦ boolToF₂ (c v)
  have hc' : c' ∈ lcSpace H := (mem_lcSpace H _).mpr fun e ↦ by simp [c', hc e]
  have hli : LinearIndependent F₂ ![(⟨fun _ ↦ 1, const_mem_lcSpace H 1⟩ : lcSpace H), ⟨c', hc'⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hx := congrFun (congrArg Subtype.val hst) x
    have hy := congrFun (congrArg Subtype.val hst) y
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, Submodule.coe_zero, Pi.zero_apply, c'] at hx hy
    have hxy' : boolToF₂ (c x) ≠ boolToF₂ (c y) := fun h ↦ hxy (boolToF₂_inj.mp h)
    exact F₂_pair_aux _ _ _ _ hx hy hxy'
  have := hli.fintype_card_le_finrank
  simpa using this

theorem finrank_lcSpace_of_connected (H : LoopMultigraph V E) [Nonempty V] (hH : H.IsConnected) :
    finrank F₂ (lcSpace H) = 1 := by
  apply le_antisymm _ (one_le_finrank_lcSpace H)
  have hle : lcSpace H ≤ Submodule.span F₂ {fun _ ↦ (1 : F₂)} := by
    intro c hc
    rw [mem_lcSpace] at hc
    rw [Submodule.mem_span_singleton]
    refine ⟨c (Classical.arbitrary V), funext fun v ↦ ?_⟩
    have hb := hH (fun w ↦ decide (c w = 1))
      (fun e ↦ by show decide (c _ = 1) = decide (c _ = 1); rw [hc e]) v (Classical.arbitrary V)
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
    have hv : c v = 0 ∨ c v = 1 := by generalize c v = a; revert a; decide
    have hw : c (Classical.arbitrary V) = 0 ∨ c (Classical.arbitrary V) = 1 := by
      generalize c (Classical.arbitrary V) = a; revert a; decide
    rcases hv with hv | hv <;> rcases hw with hw | hw <;> simp_all
  calc finrank F₂ (lcSpace H) ≤ finrank F₂ (Submodule.span F₂ {fun _ ↦ (1 : F₂)}) :=
        Submodule.finrank_mono hle
    _ ≤ 1 := by
      have := finrank_span_le_card (R := F₂) ({fun _ ↦ (1 : F₂)} : Set (V → F₂))
      simpa using this

/-- In a connected multigraph every vector of even weight is a boundary. -/
theorem exists_inflow_eq_of_connected (H : LoopMultigraph V E) [Nonempty V] (hH : H.IsConnected)
    (s : V → F₂) (hs : ∑ v, s v = 0) : ∃ z : E → F₂, ∀ v, inflow H z v = s v := by
  let σ : (V → F₂) →ₗ[F₂] F₂ :=
    { toFun := fun t ↦ ∑ v, t v
      map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a b ↦ by simp [Finset.mul_sum] }
  have hle : LinearMap.range (bd H) ≤ LinearMap.ker σ := by
    rintro _ ⟨z, rfl⟩
    simp only [LinearMap.mem_ker, σ, LinearMap.coe_mk, AddHom.coe_mk, bd, Matrix.mulVecLin_apply]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [← Finset.sum_mul]
    simp [incMat, edgeIncidence, Finset.sum_add_distrib]
  have hσ : LinearMap.range σ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    refine ⟨fun v ↦ if v = Classical.arbitrary V then a else 0, ?_⟩
    simp [σ]
  have hker : finrank F₂ (LinearMap.ker σ) + 1 = Fintype.card V := by
    have := LinearMap.finrank_range_add_finrank_ker σ
    rw [hσ, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at this
    omega
  have hrange : finrank F₂ (LinearMap.range (bd H)) + 1 = Fintype.card V := by
    have h2 := finrank_range_bd_add H
    rw [finrank_lcSpace_of_connected H hH] at h2
    exact h2
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hmem : s ∈ LinearMap.ker σ := by simpa [σ] using hs
  rw [← heq] at hmem
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, fun v ↦ by rw [inflow_eq_mulVec]; exact congrFun hz v⟩

end GraphPuzzles.FlowPolynomial
