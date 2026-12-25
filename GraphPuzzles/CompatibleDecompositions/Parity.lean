module

public import GraphPuzzles.CompatibleDecompositions.Triangles
public import GraphPuzzles.CompatibleDecompositions.Palette
public import GraphPuzzles.Circuits.OrdinaryCircuit
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

/-!
# Parity matrices, switch columns and the space `Q` (Section 2 of the paper)

`W ⊗ D` is realised as the space `N` of `V × {1,2,3,4}` matrices over `F₂` whose row sums and
column sums vanish (the paper uses exactly this identification when it observes
`M(c) ∈ W ⊗ D`).  The switch column of an edge `e` and a vector `y` is the rank-one matrix
`b_e ⊗ y`.  `L` is spanned by the columns `b_e ⊗ u` of the triangular positions and
`Q = N / L`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Matrices with rows indexed by the vertices and columns by the four colours. -/
abbrev Mat (V : Type*) := V → Fin 4 → F₂

/-- The rank-one matrix `w ⊗ y`. -/
def tens (w : V → F₂) (y : Fin 4 → F₂) : Mat V := fun v γ ↦ w v * y γ

/-- `tens` as a bilinear map. -/
def tensₗ : (V → F₂) →ₗ[F₂] (Fin 4 → F₂) →ₗ[F₂] Mat V :=
  LinearMap.mk₂ F₂ tens
    (fun w w' y ↦ by funext v γ; simp [tens, add_mul])
    (fun c w y ↦ by funext v γ; simp [tens, mul_assoc])
    (fun w y y' ↦ by funext v γ; simp [tens, mul_add])
    (fun c w y ↦ by funext v γ; simp [tens]; ring)

@[simp] theorem tensₗ_apply (w : V → F₂) (y : Fin 4 → F₂) : tensₗ w y = tens w y := rfl

/-- The space `W ⊗ D`: matrices with vanishing row sums and column sums. -/
def N (V : Type*) [Fintype V] : Submodule F₂ (Mat V) where
  carrier := {M | (∀ v, ∑ γ, M v γ = 0) ∧ ∀ γ, ∑ v, M v γ = 0}
  add_mem' := by
    rintro M M' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun v ↦ ?_, fun γ ↦ ?_⟩
    · simp [Finset.sum_add_distrib, h1 v, h1' v]
    · simp [Finset.sum_add_distrib, h2 γ, h2' γ]
  zero_mem' := ⟨fun v ↦ by simp, fun γ ↦ by simp⟩
  smul_mem' := by
    rintro c M ⟨h1, h2⟩
    refine ⟨fun v ↦ ?_, fun γ ↦ ?_⟩
    · simp [← Finset.mul_sum, h1 v]
    · simp [← Finset.mul_sum, h2 γ]

theorem mem_N {M : Mat V} : M ∈ N V ↔ (∀ v, ∑ γ, M v γ = 0) ∧ ∀ γ, ∑ v, M v γ = 0 :=
  Iff.rfl

theorem tens_mem_N {w : V → F₂} {y : Fin 4 → F₂} (hw : ∑ v, w v = 0) (hy : ∑ γ, y γ = 0) :
    tens w y ∈ N V := by
  refine ⟨fun v ↦ ?_, fun γ ↦ ?_⟩
  · simp [tens, ← Finset.mul_sum, hy]
  · simp [tens, ← Finset.sum_mul, hw]

variable (G : LoopMultigraph V E)

/-- The incidence vector `b_e` of an edge. -/
def incVec (e : E) : V → F₂ := fun v ↦ G.edgeIncidence v e

theorem incVec_eq (e : E) :
    incVec G e = Pi.single (G.endAt e 0) 1 + Pi.single (G.endAt e 1) 1 := by
  funext v
  simp only [incVec, edgeIncidence, Pi.add_apply, Pi.single_apply]
  congr 1 <;> split_ifs <;> simp_all [eq_comm]

theorem sum_incVec (e : E) : ∑ v, incVec G e v = 0 := by
  rw [incVec_eq]
  simp [Finset.sum_add_distrib]

/-- The switch column `b_e ⊗ y`. -/
def swCol (e : E) (y : Fin 4 → F₂) : Mat V := tens (incVec G e) y

theorem swCol_mem_N (e : E) {y : Fin 4 → F₂} (hy : ∑ γ, y γ = 0) : swCol G e y ∈ N V :=
  tens_mem_N (sum_incVec G e) hy

/-- The parity matrix `M(c)` of a colouring. -/
def parityMat (c : E → Fin 4) : Mat V :=
  fun v γ ↦ ∑ e ∈ Finset.univ.filter (fun e ↦ c e = γ), G.edgeIncidence v e

/-- The colour classes are even subgraphs if and only if the parity matrix vanishes. -/
theorem isEven_classes_iff (c : E → Fin 4) :
    (∀ k, G.IsEvenEdgeSet (Finset.univ.filter fun e ↦ c e = k)) ↔ parityMat G c = 0 := by
  constructor
  · intro h
    funext v γ
    exact h γ v
  · intro h k v
    exact congrFun (congrFun h v) k

theorem degree_eq_degreeIn_univ (v : V) : G.degree v = G.degreeIn Finset.univ v := by
  change Fintype.card {h : HalfEdge E // G.vertex h = v} = _
  rw [Fintype.card_subtype]
  rfl

theorem sum_edgeIncidence (v : V) : ∑ e, G.edgeIncidence v e = (G.degree v : F₂) := by
  rw [degree_eq_degreeIn_univ, degreeIn_cast]

/-- **The parity matrix lies in `W ⊗ D`.** -/
theorem parityMat_mem_N (hEul : Eulerian G) (c : E → Fin 4) : parityMat G c ∈ N V := by
  refine ⟨fun v ↦ ?_, fun γ ↦ ?_⟩
  · simp only [parityMat]
    rw [Finset.sum_fiberwise Finset.univ c (fun e ↦ G.edgeIncidence v e), sum_edgeIncidence]
    exact (ZMod.natCast_eq_zero_iff_even).mpr (hEul v)
  · simp only [parityMat]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    exact sum_incVec G e

/-- Recolouring a single edge adds a switch column to the parity matrix. -/
theorem parityMat_update (c : E → Fin 4) (e : E) (γ : Fin 4) :
    parityMat G (Function.update c e γ) =
      parityMat G c + swCol G e (Pi.single (c e) 1 + Pi.single γ 1) := by
  funext v δ
  simp only [parityMat, Pi.add_apply, swCol, tens, incVec]
  have hsplit : ∀ d : E → Fin 4, ∑ f ∈ Finset.univ.filter (fun f ↦ d f = δ),
      G.edgeIncidence v f =
      (∑ f ∈ (Finset.univ.erase e).filter (fun f ↦ d f = δ), G.edgeIncidence v f) +
        if d e = δ then G.edgeIncidence v e else 0 := by
    intro d
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun f ↦ d f = δ)
      (fun f ↦ f = e)]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr
      · ext f; simp [and_comm]
      · intros; rfl
    · by_cases hd : d e = δ
      · rw [ite_eq_left hd]
        have : (Finset.univ.filter fun f ↦ d f = δ).filter (fun f ↦ f = e) = {e} := by
          ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]; constructor
          · exact fun h ↦ h.2
          · rintro rfl; exact ⟨hd, rfl⟩
        rw [this, Finset.sum_singleton]
      · rw [ite_eq_right hd]
        apply Finset.sum_eq_zero
        intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact (hd (hf.2 ▸ hf.1)).elim
  rw [hsplit, hsplit]
  have hrest : (Finset.univ.erase e).filter (fun f ↦ Function.update c e γ f = δ) =
      (Finset.univ.erase e).filter (fun f ↦ c f = δ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hf, h⟩; rw [Function.update_of_ne hf] at h; exact ⟨hf, h⟩
    · rintro ⟨hf, h⟩; rw [Function.update_of_ne hf]; exact ⟨hf, h⟩
  rw [hrest, Function.update_self, add_assoc]
  congr 1
  simp only [Pi.single_apply]
  rcases eq_or_ne (c e) δ with h1 | h1 <;> rcases eq_or_ne γ δ with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Recolouring an edge within a palette adds the switch column `b_e ⊗ p`. -/
theorem parityMat_switch (c : E → Fin 4) (e : E) (p : Palette) (hce : c e ∈ p.1)
    {γ : Fin 4} (hγ : γ ∈ p.1) (hne : γ ≠ c e) :
    parityMat G (Function.update c e γ) = parityMat G c + swCol G e (Palette.vec p) := by
  rw [parityMat_update]
  congr 2
  obtain ⟨a, b, hab, hp⟩ := Finset.card_eq_two.mp p.2
  have key : ∀ x y : Fin 4, x ≠ y → ({x, y} : Finset (Fin 4)) = {a, b} →
      (Pi.single x 1 + Pi.single y 1 : Fin 4 → F₂) = Palette.vec p := by
    intro x y hxy hxyab
    funext z
    simp only [Pi.add_apply, Palette.vec, hp, ← hxyab, Finset.mem_insert, Finset.mem_singleton,
      Pi.single_apply]
    by_cases hzx : z = x
    · subst hzx; simp [hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [hzx]
      · simp [hzx, hzy]
  apply key _ _ (Ne.symm hne)
  rw [hp] at hce hγ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hce hγ
  rcases hce with h | h <;> rcases hγ with h' | h' <;> rw [h, h'] at hne ⊢ <;>
    first | exact (hne rfl).elim | exact Finset.pair_comm _ _

end CompatibleDecompositions
end GraphPuzzles
