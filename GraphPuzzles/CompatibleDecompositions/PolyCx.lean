module

public import GraphPuzzles.CompatibleDecompositions.SwitchFnl
public import GraphPuzzles.CompatibleDecompositions.PolyExact

@[expose] public section

/-!
# The cochain complex `ℰ` over `𝔽₂[x_1, …, x_r]` (Section 6.3)

`U_j` is the `𝔽₂`-span of the wedges of the allowed faces with `j` selected positions
(`Uj`), with a fixed basis (`bU`).  The contractions `∂_k` with the functionals `χ_i^k` map
`U_{j+1}` to `U_j`; `Mk k j` is the matrix of the transpose `δ_k : U_j^* → U_{j+1}^*`.
By (6.4) (`bd_comm`, `bd_bd`) the `δ_k` square to zero and commute, so the matrices
`δ = Σ_k x_k δ_k` form a cochain complex `ℰ` of finite free modules over
`R = 𝔽₂[x_1, …, x_r]` (`Ecx`).

Base change `Ch 𝔽₂ → Ch F` along `𝔽₂ → F` (`bc`) maps wedges to wedges and intertwines the
contractions (`bc_bd`), and `∂(a) = Σ_k a_k ∂_k` (`bd_chiA_bc`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule MvPolynomial

/-! ### Commuting contractions -/

section Commute

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The contractions with two families of functionals commute (6.4). -/
theorem bd_comm (χ χ' : Fnl F α) (T : Ch F α) : bd χ (bd χ' T) = bd χ' (bd χ T) := by
  funext m
  rw [bd_bd_apply, bd_bd_apply]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun i' _ ↦ ?_
  by_cases h : m i = none ∧ m i' = none ∧ i ≠ i'
  · obtain ⟨h1, h2, h3⟩ := h
    rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left ⟨h2, h1, h3.symm⟩]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [Function.update_comm h3]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ⟨h'.2.1, h'.1, h'.2.2.symm⟩)]

/-- The contraction is linear in the functionals. -/
theorem bd_sum_smul {ι : Type*} (s : Finset ι) (c : ι → F) (χ : ι → Fnl F α) (T : Ch F α) :
    bd (fun i a ↦ ∑ k ∈ s, c k * χ k i a) T = ∑ k ∈ s, c k • bd (χ k) T := by
  funext m
  rw [bd_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, bd_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hm : m i = none
  · simp only [hm, ite_true, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  · simp [hm]

end Commute

/-! ### Base change -/

section BaseChange

variable {F : Type*} [Field F] [Algebra F₂ F] {α : Type*} [Fintype α] [DecidableEq α]

/-- Base change of chains along `𝔽₂ → F`. -/
def bc (T : Ch F₂ α) : Ch F α := fun m ↦ algebraMap F₂ F (T m)

theorem bc_add (S T : Ch F₂ α) : bc (F := F) (S + T) = bc S + bc T := by
  funext m; simp [bc]

theorem bc_zero : bc (F := F) (0 : Ch F₂ α) = 0 := by funext m; simp [bc]

theorem bc_smul (c : F₂) (T : Ch F₂ α) : bc (F := F) (c • T) = algebraMap F₂ F c • bc T := by
  funext m; simp [bc]

theorem bc_sum {ι : Type*} (s : Finset ι) (T : ι → Ch F₂ α) :
    bc (F := F) (∑ k ∈ s, T k) = ∑ k ∈ s, bc (T k) := by
  funext m; simp [bc]

theorem bc_injective : Function.Injective (bc (F := F) (α := α)) := by
  intro S T h
  funext m
  exact (algebraMap F₂ F).injective (congrFun h m)

theorem bc_wedge (I : Finset α) (p : α → Palette) : bc (F := F) (wedge I p) = wedge I p := by
  funext m
  simp only [bc, wedge]
  split_ifs
  · rw [map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    cases m i with
    | none => simp
    | some a => simp [algebraMap_pc]
  · simp

theorem bc_hp (j : ℕ) (T : Ch F₂ α) : bc (F := F) (hp j T) = hp j (bc T) := by
  funext m; simp only [bc, hp_apply]; split_ifs <;> simp

theorem IsHom.baseChange {j : ℕ} {T : Ch F₂ α} (h : IsHom j T) : IsHom j (bc (F := F) T) := by
  intro m hm
  apply h m
  intro h0
  apply hm
  simp [bc, h0]

/-- Base change intertwines the contractions. -/
theorem bc_bd (χ : Fnl F₂ α) (T : Ch F₂ α) :
    bc (F := F) (bd χ T) = bd (fun i a ↦ algebraMap F₂ F (χ i a)) (bc T) := by
  funext m
  simp only [bc, bd_apply, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

end BaseChange

/-! ### The spaces `U_j` and the polynomial complex -/

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E) (T : TransitionSystem G)

namespace TransitionSystem

variable {G}

/-- `U_j`: the span over `𝔽₂` of the wedges of the allowed faces, in degree `j`. -/
def Uj (j : ℕ) : Submodule F₂ (Ch F₂ E) := T.faceSp F₂ univ ⊓ degSp j

/-- `dim U_j`. -/
noncomputable abbrev dU (j : ℕ) : ℕ := Module.finrank F₂ (T.Uj j)

/-- A fixed basis of `U_j`. -/
noncomputable def bU (j : ℕ) : Module.Basis (Fin (T.dU j)) F₂ (T.Uj j) := Module.finBasis _ _

variable {T}

theorem mem_Uj {j : ℕ} {x : Ch F₂ E} : x ∈ T.Uj j ↔ x ∈ T.faceSp F₂ univ ∧ IsHom j x := by
  rw [Uj, Submodule.mem_inf, mem_degSp]

theorem bd_mem_Uj (χ : Fnl F₂ E) {j : ℕ} {x : Ch F₂ E} (hx : x ∈ T.Uj (j + 1)) :
    bd χ x ∈ T.Uj j := by
  rw [mem_Uj] at hx ⊢
  exact ⟨faceSp_subcx χ univ x hx.1, hx.2.bd_hom⟩

variable (T)

/-- `∂_k : U_{j+1} → U_j`. -/
noncomputable def dk (k : Fin (rk G T)) (j : ℕ) : T.Uj (j + 1) →ₗ[F₂] T.Uj j :=
  (bd (chiK G T k)).restrict fun _ hx ↦ bd_mem_Uj _ hx

@[simp] theorem dk_coe (k : Fin (rk G T)) (j : ℕ) (x : T.Uj (j + 1)) :
    (T.dk k j x : Ch F₂ E) = bd (chiK G T k) x := rfl

/-- The matrix of `δ_k : U_j^* → U_{j+1}^*` (the transpose of `∂_k`). -/
noncomputable def Mk (k : Fin (rk G T)) (j : ℕ) : Matrix (Fin (T.dU (j + 1))) (Fin (T.dU j)) F₂ :=
  fun b' b ↦ (T.bU j).repr (T.dk k j (T.bU (j + 1) b')) b

/-- Products of the matrices are the matrices of the double contractions. -/
theorem Mk_mul_Mk (k l : Fin (rk G T)) (j : ℕ) (b'' : Fin (T.dU (j + 2))) (b : Fin (T.dU j)) :
    (T.Mk k (j + 1) * T.Mk l j) b'' b =
      (T.bU j).repr ⟨bd (chiK G T l) (bd (chiK G T k) (T.bU (j + 2) b'')),
        bd_mem_Uj _ (bd_mem_Uj _ (T.bU (j + 2) b'').2)⟩ b := by
  simp only [Matrix.mul_apply, Mk]
  have hy : (⟨bd (chiK G T l) (bd (chiK G T k) (T.bU (j + 2) b'')),
      bd_mem_Uj _ (bd_mem_Uj _ (T.bU (j + 2) b'').2)⟩ : T.Uj j) =
      T.dk l j (T.dk k (j + 1) (T.bU (j + 2) b'')) := rfl
  rw [hy]
  conv_rhs => rw [← (T.bU (j + 1)).sum_repr (T.dk k (j + 1) (T.bU (j + 2) b''))]
  rw [map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul]

theorem Mk_mul_Mk_comm (k l : Fin (rk G T)) (j : ℕ) :
    T.Mk k (j + 1) * T.Mk l j = T.Mk l (j + 1) * T.Mk k j := by
  ext b'' b
  rw [Mk_mul_Mk, Mk_mul_Mk]
  congr 2
  exact Subtype.ext (bd_comm _ _ _)

theorem Mk_mul_Mk_self (k : Fin (rk G T)) (j : ℕ) : T.Mk k (j + 1) * T.Mk k j = 0 := by
  ext b'' b
  rw [Mk_mul_Mk]
  have : (⟨bd (chiK G T k) (bd (chiK G T k) (T.bU (j + 2) b'')),
      bd_mem_Uj _ (bd_mem_Uj _ (T.bU (j + 2) b'').2)⟩ : T.Uj j) = 0 :=
    Subtype.ext (bd_bd _ _)
  rw [this, map_zero]; rfl

/-- In characteristic `2`, a sum `Σ_{k,l} f k l` with `f k l = f l k` and `f k k = 0`
vanishes. -/
theorem sum_sum_symm_eq_zero {M : Type*} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0)
    {ι : Type*} [Fintype ι] (f : ι → ι → M) (hsymm : ∀ k l, f k l = f l k)
    (hdiag : ∀ k, f k k = 0) : ∑ k, ∑ l, f k l = 0 := by
  rw [← sum_product']
  refine sum_involution (fun q _ ↦ q.swap) (fun q _ ↦ ?_) (fun q _ hq h ↦ ?_)
    (fun q _ ↦ mem_product.mpr ⟨mem_univ _, mem_univ _⟩) (fun q _ ↦ Prod.swap_swap q)
  · simp only [Prod.fst_swap, Prod.snd_swap]; rw [hsymm q.2 q.1]; exact h2 _
  · apply hq
    have : q.2 = q.1 := congrArg Prod.fst h
    rw [show q = (q.1, q.2) from rfl, this, hdiag]

/-- The polynomial ring `R = 𝔽₂[x_1, …, x_r]`. -/
abbrev PR := MvPolynomial (Fin (rk G T)) F₂

/-- **The cochain complex `ℰ`** with `δ = Σ_k x_k δ_k`. -/
noncomputable abbrev Ecx : MatCx (PR T) where
  d := T.dU
  δ j := ∑ k, (X k : PR T) • (T.Mk k j).map (C : F₂ →+* PR T)
  sq j := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.map_mul, Finset.smul_sum, smul_smul]
    apply sum_sum_symm_eq_zero
    · intro x
      ext b'' b
      simp only [Matrix.add_apply, Matrix.zero_apply]
      exact CharTwo.add_self_eq_zero _
    · intro k l
      rw [mul_comm (X k), Mk_mul_Mk_comm]
    · intro k
      rw [Mk_mul_Mk_self, Matrix.map_zero _ (map_zero _), smul_zero]

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
