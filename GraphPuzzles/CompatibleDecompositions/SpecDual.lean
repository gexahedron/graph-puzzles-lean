module

public import GraphPuzzles.CompatibleDecompositions.PolyCx
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Specialisation of `ℰ` is the dual of `(U_F, ∂(a))` (Section 6.3)

For a field `F ⊇ 𝔽₂` and `a ∈ F^r`, the specialisation `ℰ(a)` has the matrices
`Na a j = Σ_k a_k δ_k` (`Ecx_map_δ`).  The base changes `v_j b` of the basis vectors of `U_j`
form a basis of `U_F` in degree `j` (`comb_injective`, `exists_comb`), and in this basis
`∂(a)` has the transposed matrices (`bd_comb`).  Hence `H^j(ℰ(a))` vanishes whenever
`H_j(U_F, ∂(a))` does (`exactAt_of_bound`); the linear algebra is `exact_succ_of_transpose`
and `exact_zero_of_transpose`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule MvPolynomial Matrix

/-! ### Linear algebra: exactness passes to the transposed complex -/

section LinAlg

variable {K : Type*} [Field K]

theorem eq_zero_of_dotProduct {n : ℕ} {u : Fin n → K} (h : ∀ y, u ⬝ᵥ y = 0) : u = 0 := by
  funext b
  have := h (Pi.single b 1)
  simpa [dotProduct, Pi.single_apply] using this

/-- A vector outside the range of `A` is detected by a vector of `ker Aᵀ`. -/
theorem exists_ker_transpose_of_notMem {n0 n1 : ℕ} (A : Matrix (Fin n1) (Fin n0) K)
    {z : Fin n1 → K} (hz : z ∉ LinearMap.range A.mulVecLin) :
    ∃ w, Aᵀ *ᵥ w = 0 ∧ w ⬝ᵥ z ≠ 0 := by
  set W := LinearMap.range A.mulVecLin
  have hq : W.mkQ z ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero K hq
  set φ := ψ ∘ₗ W.mkQ with hφdef
  let w : Fin n1 → K := fun i ↦ φ (fun j ↦ if i = j then 1 else 0)
  have hφ : ∀ x, φ x = w ⬝ᵥ x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    simp only [dotProduct, smul_eq_mul, w]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨w, eq_zero_of_dotProduct fun y ↦ ?_, ?_⟩
  · rw [mulVec_transpose, ← dotProduct_mulVec, ← hφ]
    simp only [hφdef, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    have hy : A *ᵥ y ∈ W := ⟨y, rfl⟩
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hy, map_zero]
  · rw [← hφ]; exact hψ

/-- If `ker Aᵀ ⊆ range Bᵀ`, then `ker B ⊆ range A`. -/
theorem exact_succ_of_transpose {n0 n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n0) K)
    (B : Matrix (Fin n2) (Fin n1) K)
    (h : ∀ z, Aᵀ *ᵥ z = 0 → ∃ y, Bᵀ *ᵥ y = z) : ∀ z, B *ᵥ z = 0 → ∃ y, A *ᵥ y = z := by
  intro z hz
  by_contra hne
  push Not at hne
  have hz' : z ∉ LinearMap.range A.mulVecLin := by
    rintro ⟨y, hy⟩; exact hne y hy
  obtain ⟨w, hw, hwz⟩ := exists_ker_transpose_of_notMem A hz'
  obtain ⟨v, hv⟩ := h w hw
  apply hwz
  rw [← hv, mulVec_transpose, ← dotProduct_mulVec, hz, dotProduct_zero]

/-- If `Aᵀ` is surjective, then `A` is injective. -/
theorem exact_zero_of_transpose {n0 n1 : ℕ} (A : Matrix (Fin n1) (Fin n0) K)
    (h : ∀ z, ∃ y, Aᵀ *ᵥ y = z) : ∀ z, A *ᵥ z = 0 → z = 0 := by
  intro z hz
  apply eq_zero_of_dotProduct
  intro u
  obtain ⟨y, rfl⟩ := h u
  rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, hz, dotProduct_zero]

end LinAlg

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)
variable {F : Type*} [Field F] [Algebra F₂ F]

namespace TransitionSystem

/-- The matrices of the specialisation `ℰ(a)`. -/
noncomputable def Na (a : Fin (rk G T) → F) (j : ℕ) : Matrix (Fin (T.dU (j + 1))) (Fin (T.dU j)) F :=
  ∑ k, a k • (T.Mk k j).map (algebraMap F₂ F)

theorem Na_apply (a : Fin (rk G T) → F) (j : ℕ) (b' : Fin (T.dU (j + 1))) (b : Fin (T.dU j)) :
    T.Na a j b' b = ∑ k, a k * algebraMap F₂ F (T.Mk k j b' b) := by
  simp [Na, Matrix.sum_apply]

theorem Ecx_map_δ (a : Fin (rk G T) → F) (j : ℕ) :
    (T.Ecx.map (aeval a).toRingHom).δ j = T.Na a j := by
  ext b' b
  change Fin (T.dU (j + 1)) at b'
  change Fin (T.dU j) at b
  change (aeval a) ((∑ k, (X k : PR T) • (T.Mk k j).map (C : F₂ →+* PR T)) b' b) =
    T.Na a j b' b
  simp [Na_apply, Matrix.sum_apply]

theorem Ecx_map_δ_apply (a : Fin (rk G T) → F) (j : ℕ) (z : Fin (T.dU j) → F) :
    (T.Ecx.map (aeval a).toRingHom).δ j *ᵥ z = T.Na a j *ᵥ z :=
  congrArg (fun M ↦ M *ᵥ z) (T.Ecx_map_δ a j)

/-- The base changes of the basis vectors of `U_j`. -/
noncomputable def vF (j : ℕ) (b : Fin (T.dU j)) : Ch F E := bc (T.bU j b : Ch F₂ E)

/-- Linear combinations of the `v_j b`. -/
noncomputable def comb (j : ℕ) (y : Fin (T.dU j) → F) : Ch F E := ∑ b, y b • T.vF j b

variable {T}

theorem bc_mem_faceSp {S : Finset E} {x : Ch F₂ E} (hx : x ∈ T.faceSp F₂ S) :
    bc x ∈ T.faceSp F S := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨I, p, hI, rfl⟩ := hw
    rw [bc_wedge]
    exact subset_span ⟨I, p, hI, rfl⟩
  | zero => rw [bc_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [bc_add]; exact add_mem hx hy
  | smul c x _ hx => rw [bc_smul]; exact smul_mem _ _ hx

theorem comb_mem (j : ℕ) (y : Fin (T.dU j) → F) :
    T.comb j y ∈ T.faceSp F univ ∧ IsHom j (T.comb j y) := by
  have hv : ∀ b, T.vF (F := F) j b ∈ T.faceSp F univ ∧ IsHom j (T.vF (F := F) j b) := by
    intro b
    have := mem_Uj.mp (T.bU j b).2
    exact ⟨bc_mem_faceSp this.1, this.2.baseChange⟩
  refine ⟨sum_mem fun b _ ↦ smul_mem _ _ (hv b).1, ?_⟩
  have : T.comb j y ∈ degSp (F := F) (α := E) j :=
    sum_mem fun b _ ↦ smul_mem _ _ ((mem_degSp).mpr (hv b).2)
  exact (mem_degSp).mp this

/-- `∂(a) = Σ_k a_k ∂_k` on base changes. -/
theorem bd_chiA_bc (a : Fin (rk G T) → F) (x : Ch F₂ E) :
    bd (chiA G T a) (bc x) = ∑ k, a k • bc (bd (chiK G T k) x) := by
  have : chiA G T a = fun i b ↦ ∑ k, a k * (fun i b ↦ algebraMap F₂ F (chiK G T k i b)) i b :=
    rfl
  rw [this, bd_sum_smul]
  exact sum_congr rfl fun k _ ↦ by rw [bc_bd]

/-- `∂_k` on the basis of `U_{j+1}`, in the basis of `U_j`. -/
theorem bd_bU (k : Fin (rk G T)) (j : ℕ) (b' : Fin (T.dU (j + 1))) :
    bd (chiK G T k) (T.bU (j + 1) b' : Ch F₂ E) = ∑ b, T.Mk k j b' b • (T.bU j b : Ch F₂ E) := by
  have := congrArg Subtype.val ((T.bU j).sum_repr (T.dk k j (T.bU (j + 1) b')))
  rw [dk_coe] at this
  rw [← this, Submodule.coe_sum]
  rfl

theorem bd_vF (a : Fin (rk G T) → F) (j : ℕ) (b' : Fin (T.dU (j + 1))) :
    bd (chiA G T a) (T.vF (j + 1) b') = ∑ b, T.Na a j b' b • T.vF j b := by
  rw [vF, bd_chiA_bc]
  simp only [bd_bU, bc_sum, bc_smul, smul_sum, smul_smul, Na_apply, sum_smul]
  rw [sum_comm]
  rfl

theorem bd_comb (a : Fin (rk G T) → F) (j : ℕ) (y : Fin (T.dU (j + 1)) → F) :
    bd (chiA G T a) (T.comb (j + 1) y) = T.comb j ((T.Na a j)ᵀ *ᵥ y) := by
  simp only [comb, map_sum, map_smul, bd_vF, smul_sum, smul_smul, mulVec, dotProduct,
    transpose_apply, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ by rw [mul_comm]

/-- The `v_j b` are linearly independent over `F`. -/
theorem comb_injective (j : ℕ) {y : Fin (T.dU j) → F} (hy : T.comb j y = 0) : y = 0 := by
  funext b₀
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend ((T.bU j).coord b₀)
  -- the extension of `Φ` to `Ch F E`
  let w : Idx E → F₂ := fun m ↦ Φ (fun m' ↦ if m = m' then 1 else 0)
  have hΦx : ∀ x : Ch F₂ E, Φ x = ∑ m, x m * w m := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ Φ x]
    simp [w, smul_eq_mul]
  let ΦF : Ch F E → F := fun x ↦ ∑ m, x m * algebraMap F₂ F (w m)
  have hΦF_bc : ∀ x : Ch F₂ E, ΦF (bc x) = algebraMap F₂ F (Φ x) := by
    intro x; simp [ΦF, bc, hΦx, map_sum]
  have hΦF_lin : ∀ (s : Finset (Fin (T.dU j))) (c : Fin (T.dU j) → F) (v : Fin (T.dU j) → Ch F E),
      ΦF (∑ b ∈ s, c b • v b) = ∑ b ∈ s, c b * ΦF (v b) := by
    intro s c v
    simp only [ΦF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h0 := congrArg ΦF hy
  rw [comb, hΦF_lin] at h0
  have hcoord : ∀ b, ΦF (T.vF j b) = if b = b₀ then 1 else 0 := by
    intro b
    rw [vF, hΦF_bc]
    have : Φ (T.bU j b) = (T.bU j).coord b₀ (T.bU j b) := by
      rw [← hΦ]; rfl
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : b = b₀
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [hcoord, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h0
  rw [h0]
  simp [ΦF]

theorem comb_sub (j : ℕ) (y y' : Fin (T.dU j) → F) :
    T.comb j (y - y') = T.comb j y - T.comb j y' := by
  simp [comb, sub_smul, sum_sub_distrib]

theorem comb_inj {j : ℕ} {y y' : Fin (T.dU j) → F} (h : T.comb j y = T.comb j y') : y = y' :=
  sub_eq_zero.mp (comb_injective j (by rw [comb_sub, h, sub_self]))

/-- Every chain of `U_F` in degree `j` is a combination of the `v_j b`. -/
theorem exists_comb (j : ℕ) {x : Ch F E} (hx : x ∈ T.faceSp F univ) (hxj : IsHom j x) :
    ∃ y, T.comb j y = x := by
  have hle : T.faceSp F univ ≤ (span F (Set.range (T.vF (F := F) j))).comap (hp j) := by
    rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨-, hF⟩, rfl⟩
    rw [SetLike.mem_coe, mem_comap]
    by_cases hj : j = I.card
    · subst hj
      rw [(wedge_isDsp I p).isHom.hp_eq, ← bc_wedge (F := F)]
      have hw : wedge (F := F₂) I p ∈ T.Uj I.card :=
        mem_Uj.mpr ⟨wedge_mem_faceSp (subset_univ _) hF, (wedge_isDsp I p).isHom⟩
      have hsum : (wedge I p : Ch F₂ E) =
          ∑ b, (T.bU I.card).repr ⟨_, hw⟩ b • (T.bU I.card b : Ch F₂ E) := by
        have := congrArg Subtype.val ((T.bU I.card).sum_repr ⟨_, hw⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this.symm
      rw [hsum, bc_sum]
      exact sum_mem fun b _ ↦ by
        rw [bc_smul]
        exact smul_mem _ _ (subset_span ⟨b, rfl⟩)
    · rw [(wedge_isDsp I p).isHom.hp_of_ne hj]; exact zero_mem _
  have := hle hx
  rw [mem_comap, hxj.hp_eq] at this
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp this
  exact ⟨y, hy⟩

variable (T)

/-- **The specialisation is the dual complex.**  `6μ(U_F, ∂(a)) ≥ 6n` gives `H^j(ℰ(a)) = 0`
for `j < n`. -/
theorem exactAt_of_bound (a : Fin (rk G T) → F) {n : ℕ}
    (hB : Bound (chiA G T a) (T.faceSp F univ) ⊥ (6 * n)) :
    ∀ j < n, (T.Ecx.map (aeval a).toRingHom).ExactAt j := by
  intro j hj
  cases j with
  | zero =>
    have hsurj : ∀ z, ∃ w, (T.Na a 0)ᵀ *ᵥ w = z := by
      intro z
      obtain ⟨y, hy, hzy⟩ := hB 0 (by omega) (T.comb 0 z) (comb_mem 0 z).1 (comb_mem 0 z).2
        (by rw [(comb_mem 0 z).2.bd_zero]; exact zero_mem _)
      rw [mem_bot, sub_eq_zero] at hzy
      have hy1 : hp (0 + 1) y ∈ T.faceSp F univ := faceSp_graded univ (0 + 1) y hy
      obtain ⟨w, hw⟩ := exists_comb (0 + 1) hy1 (isHom_hp (0 + 1) y)
      refine ⟨w, comb_inj ?_⟩
      rw [← bd_comb a 0 w, hw, bd_hp, ← hzy, (comb_mem 0 z).2.hp_eq]
    intro z hz
    exact exact_zero_of_transpose (T.Na a 0) hsurj z ((T.Ecx_map_δ_apply a 0 z).symm.trans hz)
  | succ j =>
    have hex : ∀ z, (T.Na a j)ᵀ *ᵥ z = 0 → ∃ w, (T.Na a (j + 1))ᵀ *ᵥ w = z := by
      intro z hz
      have hbz : bd (chiA G T a) (T.comb (j + 1) z) = 0 := by
        rw [bd_comb, hz]; simp [comb]
      obtain ⟨y, hy, hzy⟩ := hB (j + 1) (by omega) (T.comb (j + 1) z) (comb_mem _ z).1
        (comb_mem _ z).2 (by rw [hbz]; exact zero_mem _)
      rw [mem_bot, sub_eq_zero] at hzy
      have hy2 : hp (j + 1 + 1) y ∈ T.faceSp F univ := faceSp_graded univ (j + 1 + 1) y hy
      obtain ⟨w, hw⟩ := exists_comb (j + 1 + 1) hy2 (isHom_hp (j + 1 + 1) y)
      refine ⟨w, comb_inj ?_⟩
      rw [← bd_comb a (j + 1) w, hw, bd_hp, ← hzy, (comb_mem _ z).2.hp_eq]
    intro z hz
    obtain ⟨y, hy⟩ := exact_succ_of_transpose (T.Na a j) (T.Na a (j + 1)) hex z
      ((T.Ecx_map_δ_apply a (j + 1) z).symm.trans hz)
    exact ⟨y, (T.Ecx_map_δ_apply a j y).trans hy⟩

/-- The odd-cycle input of Lemma 6.2, for every specialisation. -/
def OddInput : Prop :=
  ∀ (F : Type) [Field F] [Algebra F₂ F] (a : Fin (rk G T) → F) (e : E), T.IsCycleComp e →
    Odd (T.comp e).card → 5 ≤ (T.comp e).card →
      OddLocal (chiA G T a) (T.comp e) ((T.comp e).card / 2) (T.faceSp F (T.comp e))

/-- **Exactness of `ℰ` below `r`** (Section 6.3): Lemma 6.2 for every specialisation plus
the generic-specialisation principle. -/
theorem Ecx_exactAt (hT6 : HasDisjointSpanningTrees G 6) (hodd : T.OddInput) :
    ∀ j < rk G T, T.Ecx.ExactAt j := by
  intro j hj
  refine poly_exact (Fin (rk G T)) F₂ T.Ecx 0 ?_ j (by simpa using hj)
  intro F _ _ a ι _ f hf j' hj'
  exact T.exactAt_of_bound a (lemma_6_2_bound G T hT6 a (hodd F a) f hf) j' (by simpa using hj')

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
