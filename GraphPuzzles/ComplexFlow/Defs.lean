module

public import GraphPuzzles.ComplexFlow.Imports
public import GraphPuzzles.Graph.Model

@[expose] public section

/-!
# Complex flows and `d`-dimensional flow numbers

Definitions of the paper (§1) and of Mattiolo, Mazzuoccolo, Rajník and Tabarelli (MMRT23, §1).
Every edge of a `LoopMultigraph` is oriented from its end `0` to its end `1`; MMRT's
"orientation together with an assignment" is equivalent, since reversing an edge negates its
value and keeps its norm.

* `IsVFlow G f`: the net inflow of `f : E → M` vanishes at every vertex.
* `IsRFlow G r f`: an `(r, d)`-NZF: a flow with `1 ≤ ‖f e‖ ≤ r - 1` on every edge.
* `flowNum M G = inf {r | G has an M-valued (r, ·)-NZF}`; `phiC G = flowNum ℂ G` is the complex
  flow number and `phiD d G = flowNum (EuclideanSpace ℝ (Fin d)) G` is MMRT's `φ_d`.
* `rad f = max ‖f e‖ / min ‖f e‖`, the ratio of the paper.
-/

namespace GraphPuzzles.ComplexFlow

open GraphPuzzles

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The net inflow of an edge function at a vertex. -/
def inflowV {M : Type*} [AddCommGroup M] (G : LoopMultigraph V E) (f : E → M) (v : V) : M :=
  ∑ e, ((if G.endAt e 1 = v then f e else 0) - (if G.endAt e 0 = v then f e else 0))

/-- A flow with values in an abelian group: the net inflow vanishes at every vertex. -/
def IsVFlow {M : Type*} [AddCommGroup M] (G : LoopMultigraph V E) (f : E → M) : Prop :=
  ∀ v, inflowV G f v = 0

/-- An `(r, d)`-NZF of MMRT23: a flow all of whose values have norm in `[1, r - 1]`. -/
def IsRFlow {M : Type*} [NormedAddCommGroup M] (G : LoopMultigraph V E) (r : ℝ) (f : E → M) :
    Prop :=
  IsVFlow G f ∧ ∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ r - 1

/-- The flow number with values in `M`. -/
noncomputable def flowNum (M : Type*) [NormedAddCommGroup M] (G : LoopMultigraph V E) : ℝ :=
  sInf {r : ℝ | ∃ f : E → M, IsRFlow G r f}

/-- The complex flow number `φ_c`. -/
noncomputable def phiC (G : LoopMultigraph V E) : ℝ := flowNum ℂ G

/-- MMRT's `d`-dimensional flow number `φ_d`. -/
noncomputable def phiD (d : ℕ) (G : LoopMultigraph V E) : ℝ :=
  flowNum (EuclideanSpace ℝ (Fin d)) G

/-- The ratio `rad f = max_e ‖f e‖ / min_e ‖f e‖`. -/
noncomputable def rad (f : E → ℂ) : ℝ := (⨆ e, ‖f e‖) / (⨅ e, ‖f e‖)

/-! ### `φ_2 = φ_c` -/

theorem inflowV_map {M N F : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike F M N]
    [AddMonoidHomClass F M N] (L : F) (G : LoopMultigraph V E) (f : E → M) (v : V) :
    inflowV G (fun e => L (f e)) v = L (inflowV G f v) := by
  unfold inflowV
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem isVFlow_map_iff {M N F : Type*} [AddCommGroup M] [AddCommGroup N] [EquivLike F M N]
    [AddEquivClass F M N] (L : F) (G : LoopMultigraph V E) (f : E → M) :
    IsVFlow G (fun e => L (f e)) ↔ IsVFlow G f := by
  unfold IsVFlow
  refine forall_congr' fun v => ?_
  rw [inflowV_map L]
  exact map_eq_zero_iff L (EquivLike.injective L)

theorem isRFlow_map_iff {M N : Type*} [NormedAddCommGroup M] [NormedAddCommGroup N]
    [NormedSpace ℝ M] [NormedSpace ℝ N] (L : M ≃ₗᵢ[ℝ] N) (G : LoopMultigraph V E) (r : ℝ)
    (f : E → M) : IsRFlow G r (fun e => L (f e)) ↔ IsRFlow G r f := by
  unfold IsRFlow
  rw [isVFlow_map_iff L]
  simp

theorem flowNum_congr {M N : Type*} [NormedAddCommGroup M] [NormedAddCommGroup N]
    [NormedSpace ℝ M] [NormedSpace ℝ N] (L : M ≃ₗᵢ[ℝ] N) (G : LoopMultigraph V E) :
    flowNum M G = flowNum N G := by
  unfold flowNum
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf⟩; exact ⟨fun e => L (f e), (isRFlow_map_iff L G r f).2 hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun e => L.symm (f e), (isRFlow_map_iff L G r _).1 ?_⟩
    simpa using hf

/-- **`φ_2 = φ_c`**: `EuclideanSpace ℝ (Fin 2)` and `ℂ` are isometric. -/
theorem phiD_two (G : LoopMultigraph V E) : phiD 2 G = phiC G :=
  (flowNum_congr Complex.orthonormalBasisOneI.repr G).symm

end GraphPuzzles.ComplexFlow
