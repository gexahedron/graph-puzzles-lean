module

public import GraphPuzzles.CompatibleDecompositions.SpecDual
public import GraphPuzzles.CompatibleDecompositions.BasisAdjust

@[expose] public section

/-!
# Extraction of a basis face (end of Section 6)

`Ω_J = ω ∘ ∏_{k∈J} ∂_k` (`OmJ`).  From `H^j(ℰ) = 0` for `j < r` the functionals `Ω_J` cannot all
vanish on `U_{|J|}` (downward induction on `|J|`, `van_all`), so `Ω_{\{1..r\}}` is nonzero on the
wedge of an allowed face with `r` selected positions (`exists_face_omega`).  Its value there is the
determinant of the classes of the switch columns (`bdL_ofFn_wedge`, characteristic `2`), so this
face is a basis face (`exists_basisFace`), and Proposition 2.5 gives Theorem 1.1
(`main_of_oddInput`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph Finset Submodule MvPolynomial Matrix

section Composite

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-- The composite of the differentials of a list of functionals, the head applied first. -/
def bdL : List (Fnl F α) → Module.End F (Ch F α)
  | [] => 1
  | χ :: L => bdL L * bd χ

theorem bdL_nil_apply (x : Ch F α) : bdL ([] : List (Fnl F α)) x = x := rfl

theorem bdL_cons_apply (χ : Fnl F α) (L : List (Fnl F α)) (x : Ch F α) :
    bdL (χ :: L) x = bdL L (bd χ x) := rfl

theorem bdL_perm {L L' : List (Fnl F α)} (h : L.Perm L') (x : Ch F α) : bdL L x = bdL L' x := by
  induction h generalizing x with
  | nil => rfl
  | cons χ _ ih => simp only [bdL_cons_apply]; exact ih _
  | swap χ χ' L => simp only [bdL_cons_apply]; rw [bd_comm]
  | trans _ _ ih1 ih2 => exact (ih1 x).trans (ih2 x)

/-- Evaluation at the empty selection, `ω`. -/
def evalOne : Ch F α →ₗ[F] F := LinearMap.proj (fun _ ↦ none)

theorem evalOne_apply (x : Ch F α) : evalOne x = x (fun _ ↦ none) := rfl

theorem evalOne_wedge (I : Finset α) (p : α → Palette) :
    evalOne (wedge (F := F) I p) = if I = ∅ then 1 else 0 := by
  have hs : sel (fun _ : α ↦ (none : Option (Fin 3))) = ∅ := sel_eq_empty_iff.mpr fun _ ↦ rfl
  rw [evalOne_apply, wedge, hs]
  by_cases hI : I = ∅
  · subst hI; simp
  · rw [ite_eq_right (Ne.symm hI), ite_eq_right hI]

/-- **The permanent formula.**  In characteristic `2`, `ω(∂_{g_n} ⋯ ∂_{g_1} ⋀_i p_i)` is the
determinant of the matrix `(g_l(e_i)(p_{e_i}))`. -/
theorem bdL_ofFn_wedge [CharP F 2] : ∀ (n : ℕ) (g : Fin n → Fnl F α) (e : Fin n → α),
    Function.Injective e → ∀ p : α → Palette,
      evalOne (bdL (List.ofFn g) (wedge (univ.image e) p)) =
        (Matrix.of fun i l ↦ ev (g l (e i)) (pc (p (e i)))).det
  | 0, g, e, he, p => by rw [List.ofFn_zero, bdL_nil_apply]; simp [evalOne_wedge]
  | n + 1, g, e, he, p => by
    rw [List.ofFn_succ, bdL_cons_apply, wedge_bd_sum, map_sum, map_sum, det_succ_column_zero,
      sum_image fun x _ y _ h ↦ he h]
    refine sum_congr rfl fun i _ ↦ ?_
    have himg : (univ.image e).erase (e i) = univ.image (e ∘ i.succAbove) := by
      rw [← image_erase he, ← image_image, Fin.image_succAbove_univ, compl_singleton]
    rw [map_smul, map_smul, himg,
      bdL_ofFn_wedge n (fun l ↦ g l.succ) (e ∘ i.succAbove) (he.comp (Fin.succAbove_right_injective))]
    simp only [CharTwo.neg_eq, one_pow, one_mul, smul_eq_mul, Matrix.of_apply]
    rfl

end Composite

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

namespace TransitionSystem

/-- `Ω_J = ω ∘ ∏_{k∈J} ∂_k`. -/
noncomputable def OmJ (J : Finset (Fin (rk G T))) : Ch F₂ E →ₗ[F₂] F₂ :=
  evalOne ∘ₗ bdL (J.toList.map (chiK G T))

variable {T}

theorem OmJ_apply (J : Finset (Fin (rk G T))) (x : Ch F₂ E) :
    T.OmJ J x = evalOne (bdL (J.toList.map (chiK G T)) x) := rfl

theorem OmJ_bd_of_notMem {J : Finset (Fin (rk G T))} {k : Fin (rk G T)} (hk : k ∉ J)
    (x : Ch F₂ E) : T.OmJ J (bd (chiK G T k) x) = T.OmJ (insert k J) x := by
  rw [OmJ_apply, OmJ_apply, ← bdL_cons_apply, ← List.map_cons]
  exact congrArg evalOne (bdL_perm ((toList_insert hk).symm.map _) x)

theorem OmJ_bd_of_mem {J : Finset (Fin (rk G T))} {k : Fin (rk G T)} (hk : k ∈ J)
    (x : Ch F₂ E) : T.OmJ J (bd (chiK G T k) x) = 0 := by
  have hJ : J = insert k (J.erase k) := (insert_erase hk).symm
  have hp : J.toList.Perm (k :: (J.erase k).toList) := by
    conv_lhs => rw [hJ]
    exact toList_insert (notMem_erase k J)
  rw [OmJ_apply, bdL_perm (hp.map _), List.map_cons, bdL_cons_apply, bd_bd, map_zero, map_zero]

/-- `δ` of the constant cochain of a functional `φ`. -/
theorem Ecx_mulVec_const (φ : Ch F₂ E →ₗ[F₂] F₂) (j : ℕ) :
    T.Ecx.δ j *ᵥ (fun b ↦ C (φ (T.bU j b))) =
      fun b' ↦ ∑ k, X k * C (φ (bd (chiK G T k) (T.bU (j + 1) b'))) := by
  funext b'
  simp only [bd_bU, map_sum, map_smul, smul_eq_mul, Ecx, mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, map_mul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun b _ ↦ by ring

theorem constantCoeff_δ (j : ℕ) (b' : Fin (T.dU (j + 1))) (b : Fin (T.dU j)) :
    constantCoeff (T.Ecx.δ j b' b) = 0 := by
  simp [Matrix.sum_apply]

/-- A functional killing `∂_k U_{j+1}` for every `k` kills `U_j`, for `j < r`. -/
theorem vanish_of_exact (hex : ∀ j < rk G T, T.Ecx.ExactAt j) {j : ℕ} (hj : j < rk G T)
    (φ : Ch F₂ E →ₗ[F₂] F₂) (h : ∀ k b', φ (bd (chiK G T k) (T.bU (j + 1) b')) = 0) :
    ∀ b, φ (T.bU j b) = 0 := by
  have hz : T.Ecx.δ j *ᵥ (fun b ↦ C (φ (T.bU j b))) = 0 := by
    rw [Ecx_mulVec_const]; funext b'; show _ = (0 : PR T); simp [h]
  cases j with
  | zero =>
    have := hex 0 hj _ hz
    intro b
    exact MvPolynomial.C_eq_zero.mp (congrFun this b)
  | succ j =>
    obtain ⟨y, hy⟩ := hex (j + 1) hj _ hz
    intro b
    have := congrArg constantCoeff (congrFun hy b)
    simp only [constantCoeff_C] at this
    rw [← this]
    simp [mulVec, dotProduct]

/-- `Ω_J` vanishes on `U_{|J|}`. -/
def Van (J : Finset (Fin (rk G T))) : Prop := ∀ y ∈ T.Uj J.card, T.OmJ J y = 0

theorem van_step (hex : ∀ j < rk G T, T.Ecx.ExactAt j) {J : Finset (Fin (rk G T))}
    (hJ : J.card < rk G T) (hnext : ∀ k ∉ J, T.Van (insert k J)) : T.Van J := by
  have hb := vanish_of_exact hex hJ (T.OmJ J) fun k b' ↦ by
    by_cases hk : k ∈ J
    · exact OmJ_bd_of_mem hk _
    · rw [OmJ_bd_of_notMem hk]
      apply hnext k hk
      rw [card_insert_of_notMem hk]
      exact (T.bU (J.card + 1) b').2
  intro y hy
  have := congrArg Subtype.val ((T.bU J.card).sum_repr ⟨y, hy⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  rw [← this, map_sum]
  exact sum_eq_zero fun b _ ↦ by rw [map_smul, hb, smul_zero]

theorem van_all (hex : ∀ j < rk G T, T.Ecx.ExactAt j) (htop : T.Van univ) :
    ∀ J, T.Van J := by
  have key : ∀ d, ∀ J : Finset (Fin (rk G T)), J.card + d = rk G T → T.Van J := by
    intro d
    induction d with
    | zero =>
      intro J hJ
      have : J = univ := eq_univ_of_card J (by simpa using hJ)
      subst this
      exact htop
    | succ d ih =>
      intro J hJ
      apply van_step hex (by omega)
      intro k hk
      apply ih
      rw [card_insert_of_notMem hk]
      omega
  intro J
  have := card_le_univ J
  simp only [Fintype.card_fin] at this
  exact key (rk G T - J.card) J (by omega)

/-- The chains of `U` of degree `j` lie in the span of the wedges of allowed faces with `j`
selected positions. -/
theorem mem_span_faces {F : Type*} [Field F] {j : ℕ} {y : Ch F E} (hy : y ∈ T.faceSp F univ)
    (hj : IsHom j y) :
    y ∈ span F {w | ∃ I p, T.IsFace I p ∧ I.card = j ∧ w = wedge I p} := by
  have hle : T.faceSp F univ ≤
      (span F {w | ∃ I p, T.IsFace I p ∧ I.card = j ∧ w = wedge I p}).comap (hp j) := by
    rw [faceSp, span_le]
    rintro _ ⟨I, p, ⟨-, hF⟩, rfl⟩
    rw [SetLike.mem_coe, mem_comap]
    by_cases hjI : j = I.card
    · subst hjI
      rw [(wedge_isDsp I p).isHom.hp_eq]
      exact subset_span ⟨I, p, hF, rfl, rfl⟩
    · rw [(wedge_isDsp I p).isHom.hp_of_ne hjI]; exact zero_mem _
  have := hle hy
  rwa [mem_comap, hj.hp_eq] at this

theorem exists_face_omega (hex : ∀ j < rk G T, T.Ecx.ExactAt j) :
    ∃ I p, T.IsFace I p ∧ I.card = rk G T ∧ T.OmJ univ (wedge I p) ≠ 0 := by
  by_contra hne
  push Not at hne
  have htop : T.Van univ := by
    intro y hy
    obtain ⟨hyU, hyj⟩ := mem_Uj.mp hy
    have hspan := mem_span_faces hyU hyj
    have hle : span F₂ {w | ∃ I p, T.IsFace I p ∧ I.card = (univ : Finset (Fin (rk G T))).card ∧
        w = wedge I p} ≤ LinearMap.ker (T.OmJ univ) := by
      rw [span_le]
      rintro _ ⟨I, p, hF, hI, rfl⟩
      rw [card_univ, Fintype.card_fin] at hI
      exact hne I p hF hI
    exact hle hspan
  have h0 := van_all hex htop ∅
  let p0 : E → Palette := fun _ ↦ ePalette 0
  have hone : (one : Ch F₂ E) ∈ T.Uj (∅ : Finset (Fin (rk G T))).card := by
    rw [← wedge_empty p0, card_empty]
    exact mem_Uj.mpr ⟨wedge_mem_faceSp (empty_subset _) (T.isFace_empty p0),
      (wedge_isDsp ∅ p0).isHom⟩
  have := h0 one hone
  rw [OmJ_apply, toList_empty, List.map_nil, bdL_nil_apply, ← wedge_empty p0,
    evalOne_wedge, ite_eq_left rfl] at this
  exact one_ne_zero this

/-- `Ω_{\{1..r\}}` on a wedge with `r` selected positions is the determinant of the classes of its
switch columns. -/
theorem OmJ_univ_wedge {I : Finset E} (p : E → Palette) (hI : I.card = rk G T) :
    T.OmJ univ (wedge I p) =
      (qb G T).det (T.faceFamily I p ∘ ((finCongr hI.symm).trans I.equivFin.symm)) := by
  set eq : Fin (rk G T) ≃ I := (finCongr hI.symm).trans I.equivFin.symm
  set e : Fin (rk G T) → E := fun l ↦ (eq l : E)
  have he : Function.Injective e := Subtype.val_injective.comp eq.injective
  have himg : univ.image e = I := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨l, rfl⟩; exact (eq l).2
    · intro hx; exact ⟨eq.symm ⟨x, hx⟩, by simp [e]⟩
  have hperm : (univ : Finset (Fin (rk G T))).toList.Perm (List.finRange (rk G T)) :=
    (List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_finRange _)).mpr fun a ↦ by simp
  rw [OmJ_apply, bdL_perm (hperm.map _), ← List.ofFn_eq_map,
    show (wedge I p : Ch F₂ E) = wedge (univ.image e) p by rw [himg], bdL_ofFn_wedge _ _ e he, Module.Basis.det_apply, ← det_transpose]
  congr 1
  ext i l
  simp only [transpose_apply, Matrix.of_apply, Module.Basis.toMatrix_apply, Function.comp_apply,
    faceFamily, repr_cls]
  rfl

/-- **Existence of a basis face**, from the exactness of `ℰ` below `r`. -/
theorem exists_basisFace_of_exact (hex : ∀ j < rk G T, T.Ecx.ExactAt j) :
    ∃ I p, T.IsBasisFace I p := by
  obtain ⟨I, p, hF, hI, hne⟩ := exists_face_omega hex
  rw [OmJ_univ_wedge p hI] at hne
  obtain ⟨hli, hsp⟩ := ((qb G T).is_basis_iff_det).mpr (Ne.isUnit hne)
  refine ⟨I, p, hF, (linearIndependent_equiv _).mp hli, ?_⟩
  rwa [Set.range_comp, Set.range_eq_univ.mpr (Equiv.surjective _), Set.image_univ] at hsp

variable (T)

/-- **Existence of a basis face** (Section 6), with the odd-cycle input as a hypothesis. -/
theorem exists_basisFace (hT6 : HasDisjointSpanningTrees G 6) (hodd : T.OddInput) :
    ∃ I p, T.IsBasisFace I p :=
  exists_basisFace_of_exact (T.Ecx_exactAt hT6 hodd)

/-- **Theorem 1.1**, with the odd-cycle input as a hypothesis. -/
theorem main_of_oddInput (hEul : Eulerian G) (hT6 : HasDisjointSpanningTrees G 6)
    (hodd : T.OddInput) : ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c := by
  obtain ⟨I, p, hB⟩ := T.exists_basisFace hT6 hodd
  exact prop_reduction hEul hB

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
