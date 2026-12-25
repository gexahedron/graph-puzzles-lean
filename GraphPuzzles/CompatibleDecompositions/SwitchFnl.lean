module

public import GraphPuzzles.CompatibleDecompositions.Trdeg
public import GraphPuzzles.CompatibleDecompositions.Quotient
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-!
# The functionals `χ_i^k` and `χ_i = Σ_k a_k χ_i^k` (Section 6.2)

Fix a basis `q_1, …, q_r` of `Q` (`qb`).  The functional `χ_i^k : D → 𝔽₂` gives the `k`th
coordinate of the class `b_i ⊗ y + L`; in the coordinates `e_1, e_2, e_3` of `D` (the palettes
`{a, 4}`) it is `chiK k i`.  For a field `F ⊇ 𝔽₂` and `a ∈ F^r`, `λ_a : Q → F` is the
`𝔽₂`-linear map with `λ_a(q_k) = a_k` (`lamL`), and `χ_i = Σ_k a_k χ_i^k` (`chiA`) satisfies
(6.1): `χ_i(p) = λ_a(b_i ⊗ p + L)` (`ev_chiA`).  At triangular positions `χ_i(u) = 0`
(`sum_chiA_of_triangular`).  For a spanning tree, the values `χ_i(p)` with `i` in the tree
generate every `a_k` (`mem_adjoin_values`).

`lemma_6_2_bound` is Lemma 6.2 at the chain level: for `a` with an algebraically independent
subfamily of size `n`, `6μ(U_F, ∂(a)) ≥ 6n`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : LoopMultigraph V E) (T : TransitionSystem G)

/-- `r = dim Q`. -/
noncomputable abbrev rk : ℕ := Module.finrank F₂ (Q G T)

/-- A fixed basis `q_1, …, q_r` of `Q`. -/
noncomputable def qb : Module.Basis (Fin (rk G T)) F₂ (Q G T) := Module.finBasis F₂ (Q G T)

/-- The palettes `e_a = {a, 4}` (colour `4` is `3 : Fin 4`). -/
def ePalette (a : Fin 3) : Palette := Palette.withLast a.castSucc (Fin.castSucc_ne_last a)

/-- The functional `χ_i^k` in the coordinates `e_1, e_2, e_3`. -/
noncomputable def chiK (k : Fin (rk G T)) : Fnl F₂ E :=
  fun i a ↦ (qb G T).repr (cls G T i (ePalette a)) k

theorem vec_eq_sum (p : Palette) :
    Palette.vec p = ∑ a, (pc p a : F₂) • Palette.vec (ePalette a) := by
  revert p; decide

theorem sum_vec_ePalette : ∑ a, Palette.vec (ePalette a) = Palette.u := by decide

theorem swCol_sum (i : E) {ι : Type*} (s : Finset ι) (c : ι → F₂) (y : ι → Fin 4 → F₂) :
    swCol G i (∑ j ∈ s, c j • y j) = ∑ j ∈ s, c j • swCol G i (y j) := by
  simp only [swCol, ← tensₗ_apply, map_sum, map_smul]

theorem cls_eq_sum (i : E) (p : Palette) :
    cls G T i p = ∑ a, (pc p a : F₂) • cls G T i (ePalette a) := by
  simp only [cls, ← map_smul, ← map_sum]
  congr 1
  apply Subtype.ext
  simp only [swN, Submodule.coe_sum, Submodule.coe_smul]
  rw [vec_eq_sum p, swCol_sum]

/-- The coordinates of `b_i ⊗ p + L` are the values `χ_i^k(p)`. -/
theorem repr_cls (i : E) (p : Palette) (k : Fin (rk G T)) :
    (qb G T).repr (cls G T i p) k = ev (chiK G T k i) (pc p) := by
  rw [cls_eq_sum, map_sum]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, ev, chiK]
  exact sum_congr rfl fun a _ ↦ mul_comm _ _

/-- At a triangular position, `χ_i^k(u) = 0`. -/
theorem sum_chiK_of_triangular {i : E} (hi : Triangular G T i) (k : Fin (rk G T)) :
    ∑ a, chiK G T k i a = 0 := by
  have h0 : ∑ a, cls G T i (ePalette a) = 0 := by
    simp only [cls, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show (∑ a, swN G i (ePalette a) : N V).1 ∈ Lsp G T
    simp only [swN, Submodule.coe_sum]
    have : ∑ a, swCol G i (Palette.vec (ePalette a)) = swCol G i Palette.u := by
      rw [← sum_vec_ePalette]
      have := swCol_sum G i univ (fun _ ↦ (1 : F₂)) (fun a ↦ Palette.vec (ePalette a))
      simpa using this.symm
    rw [this]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have := congrArg (fun q ↦ (qb G T).repr q k) h0
  simpa [map_sum, chiK] using this

/-! ### Specialisation at a point `a ∈ F^r` -/

variable {F : Type*} [Field F] [Algebra F₂ F]

/-- `λ_a : Q → F`, the `𝔽₂`-linear map with `λ_a(q_k) = a_k`. -/
noncomputable def lamL (a : Fin (rk G T) → F) : Q G T →ₗ[F₂] F where
  toFun q := ∑ k, a k * algebraMap F₂ F ((qb G T).repr q k)
  map_add' q q' := by simp [map_add, mul_add, sum_add_distrib]
  map_smul' c q := by
    simp only [map_smul, smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
      Algebra.smul_def, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring

theorem lamL_qb (a : Fin (rk G T) → F) (k : Fin (rk G T)) : lamL G T a (qb G T k) = a k := by
  simp [lamL, Finsupp.single_apply]

/-- The functionals `χ_i = Σ_k a_k χ_i^k`. -/
noncomputable def chiA (a : Fin (rk G T) → F) : Fnl F E :=
  fun i b ↦ ∑ k, a k * algebraMap F₂ F (chiK G T k i b)

theorem algebraMap_pc (p : Palette) (b : Fin 3) :
    algebraMap F₂ F (pc p b) = pc p b := by
  unfold pc; split_ifs <;> simp

/-- **(6.1)**: `χ_i(p) = λ_a(b_i ⊗ p + L)`. -/
theorem ev_chiA (a : Fin (rk G T) → F) (i : E) (p : Palette) :
    ev (chiA G T a i) (pc p) = lamL G T a (cls G T i p) := by
  simp only [lamL, LinearMap.coe_mk, AddHom.coe_mk, repr_cls, ev, chiA, map_sum, map_mul,
    algebraMap_pc, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun b _ ↦ by ring

theorem sum_chiA_of_triangular (a : Fin (rk G T) → F) {i : E} (hi : Triangular G T i) :
    ∑ b, chiA G T a i b = 0 := by
  simp only [chiA]
  rw [sum_comm]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [← mul_sum, ← map_sum, sum_chiK_of_triangular G T hi, map_zero, mul_zero]

/-- **The values at a spanning tree generate `a`.** -/
theorem mem_adjoin_values (a : Fin (rk G T) → F) {S : Finset E} (hS : ∀ u w, JoinedBy G S u w)
    (k : Fin (rk G T)) :
    a k ∈ Algebra.adjoin F₂ {y | ∃ i ∈ S, ∃ b, y = chiA G T a i b} := by
  set A := Algebra.adjoin F₂ {y | ∃ i ∈ S, ∃ b, y = chiA G T a i b}
  have htop : (⊤ : Submodule F₂ (Q G T)) ≤ (Subalgebra.toSubmodule A).comap (lamL G T a) := by
    rw [← span_cls_eq_top G T hS, Submodule.span_le]
    rintro _ ⟨i, hi, p, rfl⟩
    show lamL G T a (cls G T i p) ∈ A
    rw [← ev_chiA]
    refine Subalgebra.sum_mem _ fun b _ ↦ Subalgebra.mul_mem _
      (Algebra.subset_adjoin ⟨i, hi, b, rfl⟩) ?_
    unfold pc; split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  have := htop (Submodule.mem_top (x := qb G T k))
  rwa [Submodule.mem_comap, lamL_qb, Subalgebra.mem_toSubmodule] at this

theorem charP_two_of_algebra (F : Type*) [Field F] [Algebra F₂ F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap F₂ F).injective 2

/-- **Lemma 6.2** (chain level, with algebraically independent subfamilies; odd-cycle input as
a hypothesis): if `a ∘ f` is algebraically independent over `𝔽₂`, then the homology of
`(U_F, ∂(a))` vanishes in all degrees `j < |ι|`. -/
theorem lemma_6_2_bound (hT6 : HasDisjointSpanningTrees G 6) (a : Fin (rk G T) → F)
    (hodd : ∀ e, T.IsCycleComp e → Odd (T.comp e).card → 5 ≤ (T.comp e).card →
      OddLocal (chiA G T a) (T.comp e) ((T.comp e).card / 2) (T.faceSp F (T.comp e)))
    {ι : Type*} [Fintype ι] (f : ι → Fin (rk G T)) (hx : AlgebraicIndependent F₂ (a ∘ f)) :
    Bound (chiA G T a) (T.faceSp F univ) ⊥ (6 * Fintype.card ι) := by
  have := charP_two_of_algebra F
  obtain ⟨Tr, hTr, hdisj⟩ := hT6
  exact T.bound_faceSp_of_trees (chiA G T a)
    (fun e ht i hi ↦ sum_chiA_of_triangular G T a ⟨T.comp e, ht, hi⟩) hodd Tr hdisj (a ∘ f) hx
    fun t k ↦ mem_adjoin_values G T a (hTr t).1 (f k)

end CompatibleDecompositions
end GraphPuzzles
