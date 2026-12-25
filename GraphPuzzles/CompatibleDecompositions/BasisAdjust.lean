module

public import GraphPuzzles.CompatibleDecompositions.Chains
public import GraphPuzzles.CompatibleDecompositions.Reduction
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# Lemma 2.3: re-choosing the palettes of a basis face

`IsFace.basis_adjust` is Lemma 2.3 of the paper, and `prop_reduction` is Proposition 2.5.

Whether the family of switch-column classes is a basis is decided by its determinant in the
basis given by the original basis face (`Basis.is_basis_iff_det`).  The dimers are processed
first, in the order supplied by `IsFace.exists_unconstrained` (each dimer has at most one
one-position gap towards the dimers processed before it and the triples), using the identity
(2.2); then the singletons, in any order, using that any four palettes span `D`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} (T : TransitionSystem G)

/-! ### Switch columns as linear maps of the palette vector -/

/-- The projection `y ↦ y + (∑ y) e₀` of `F₂⁴` onto `D`. -/
def projD : (Fin 4 → F₂) →ₗ[F₂] (Fin 4 → F₂) where
  toFun y := y + (∑ a, y a) • (Pi.single 0 1 : Fin 4 → F₂)
  map_add' x y := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_smul]
    abel
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply, smul_add,
      smul_smul]

theorem sum_projD (y : Fin 4 → F₂) : ∑ a, projD y a = 0 := by
  simp only [projD, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_pi_single']

theorem projD_vec (p : Palette) : projD (Palette.vec p) = Palette.vec p := by
  simp [projD, Palette.sum_vec]

/-- `y ↦ b_e ⊗ π(y) + L`. -/
def swQ (e : E) : (Fin 4 → F₂) →ₗ[F₂] Q G T :=
  (LN G T).mkQ ∘ₗ LinearMap.codRestrict (N V) ((tensₗ (incVec G e)) ∘ₗ projD)
    (fun y ↦ tens_mem_N (sum_incVec G e) (sum_projD y))

theorem swQ_vec (e : E) (p : Palette) : swQ T e (Palette.vec p) = cls G T e p := by
  simp only [swQ, cls, LinearMap.coe_comp, Function.comp_apply]
  congr 1
  apply Subtype.ext
  change swCol G e (projD (Palette.vec p)) = swCol G e (Palette.vec p)
  rw [projD_vec]

namespace TransitionSystem

variable {T}

theorem faceFamily_update {I : Finset E} (p : E → Palette) {i : E} (hi : i ∈ I) (q : Palette) :
    T.faceFamily I (Function.update p i q) =
      Function.update (T.faceFamily I p) ⟨i, hi⟩ (cls G T i q) := by
  funext k
  by_cases hk : k = ⟨i, hi⟩
  · subst hk
    simp [faceFamily]
  · have hk' : (k : E) ≠ i := fun h ↦ hk (Subtype.ext h)
    simp [faceFamily, Function.update_of_ne hk', Function.update_of_ne hk]

/-- The singleton step of Lemma 2.3. -/
theorem exists_palette_avoid {I : Finset E} (e₀ : Module.Basis I F₂ (Q G T))
    (p : E → Palette) {i : E} (hi : i ∈ I) (hdet : e₀.det (T.faceFamily I p) ≠ 0)
    (F : Finset Palette) (hFc : F.card ≤ 2) :
    ∃ q ∉ F, e₀.det (T.faceFamily I (Function.update p i q)) ≠ 0 := by
  let f : (Fin 4 → F₂) →ₗ[F₂] F₂ :=
    (e₀.det.toMultilinearMap.toLinearMap (T.faceFamily I p) ⟨i, hi⟩) ∘ₗ swQ T i
  have hf : ∀ q, f (Palette.vec q) = e₀.det (T.faceFamily I (Function.update p i q)) := by
    intro q
    simp [f, swQ_vec, faceFamily_update p hi]
  have h₀ : f (Palette.vec (p i)) ≠ 0 := by
    rw [hf, Function.update_eq_self]
    exact hdet
  have hcard : 4 ≤ (Finset.univ \ F).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have : Fintype.card Palette = 6 := by decide
    omega
  obtain ⟨q, hq, hne⟩ := Palette.exists_mem_ne_zero_of_four f hcard h₀
  exact ⟨q, (Finset.mem_sdiff.mp hq).2, by rw [← hf]; exact hne⟩

/-- The dimer step of Lemma 2.3: one ordered pair `(q, q⋆)` may be forbidden. -/
theorem exists_dimer_palette {I : Finset E} (e₀ : Module.Basis I F₂ (Q G T))
    (p : E → Palette) {i j : E} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (hpj : p j = Palette.compl (p i)) (hdet : e₀.det (T.faceFamily I p) ≠ 0) (qf : Palette) :
    ∃ q ≠ qf, e₀.det (T.faceFamily I
      (Function.update (Function.update p i q) j (Palette.compl q))) ≠ 0 := by
  have hij' : (⟨i, hi⟩ : I) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
  set w := T.faceFamily I p
  let β : (Fin 4 → F₂) →ₗ[F₂] (Fin 4 → F₂) →ₗ[F₂] F₂ :=
    LinearMap.mk₂ F₂ (fun y z ↦ e₀.det (Function.update (Function.update w ⟨i, hi⟩
      (swQ T i y)) ⟨j, hj⟩ (swQ T j z)))
      (by
        intro y₁ y₂ z
        simp only [map_add]
        rw [Function.update_comm hij', Function.update_comm hij', Function.update_comm hij',
          AlternatingMap.map_update_add])
      (by
        intro c y z
        simp only [map_smul]
        rw [Function.update_comm hij', Function.update_comm hij',
          AlternatingMap.map_update_smul])
      (by
        intro y z₁ z₂
        simp only [map_add, AlternatingMap.map_update_add])
      (by
        intro c y z
        simp only [map_smul, AlternatingMap.map_update_smul])
  have hβ : ∀ q, β (Palette.vec q) (Palette.vec (Palette.compl q)) =
      e₀.det (T.faceFamily I (Function.update (Function.update p i q) j (Palette.compl q))) := by
    intro q
    have hjI : j ∈ I := hj
    rw [faceFamily_update _ hjI, faceFamily_update _ hi]
    simp [β, swQ_vec, w]
  have hsum := Palette.sum_bilin_compl β
  by_contra hcon
  push Not at hcon
  have hzero : ∀ q, q ≠ qf → β (Palette.vec q) (Palette.vec (Palette.compl q)) = 0 := by
    intro q hq
    rw [hβ]
    exact hcon q hq
  rw [Finset.sum_eq_single qf (fun q _ hq ↦ hzero q hq) (by simp)] at hsum
  have hall : ∀ q, β (Palette.vec q) (Palette.vec (Palette.compl q)) = 0 := by
    intro q
    by_cases hq : q = qf
    · rw [hq]; exact hsum
    · exact hzero q hq
  apply hdet
  have := hall (p i)
  rw [hβ, ← hpj, Function.update_eq_self, Function.update_eq_self] at this
  exact this

/-! ### Processing the dimers -/

/-- The palettes of `I` satisfy rule (i) and give a basis (in terms of `e₀`). -/
def GoodPalettes {I : Finset E} (e₀ : Module.Basis I F₂ (Q G T)) (p : E → Palette) : Prop :=
  (∀ i ∈ I, ∀ j ∈ I, T.conflict.Adj i j → p j = Palette.compl (p i)) ∧
    e₀.det (T.faceFamily I p) ≠ 0

/-- The other neighbour of a gap at a dimer end is unique. -/
theorem gap_unique {I : Finset E} {i x g y g' y' : E} (hix : T.conflict.Adj i x) (hx : x ∈ I)
    (h : T.IsGap I g i y) (h' : T.IsGap I g' i y') : y = y' := by
  have hgg : g = g' := T.three_nbrs hix h.2.2.2.2.1.symm h'.2.2.2.2.1.symm
    (fun e ↦ h.1 (e ▸ hx)) (fun e ↦ h'.1 (e ▸ hx))
  subst hgg
  exact T.three_nbrs h.2.2.2.2.1 h.2.2.2.2.2 h'.2.2.2.2.2 h.2.2.2.1 h'.2.2.2.1

theorem compl_ne_compl {p q : Palette} (h : p ≠ q) : Palette.compl p ≠ Palette.compl q := by
  intro h'
  apply h
  rw [← Palette.compl_compl p, h', Palette.compl_compl]

theorem ne_compl_symm {p q : Palette} (h : q ≠ Palette.compl p) : p ≠ Palette.compl q := by
  intro h'
  apply h
  rw [h', Palette.compl_compl]

/-- The selected neighbours of a dimer position. -/
theorem dimer_sel_nbr {I : Finset E} {x i y : E} (hxI : x ∈ I) (hR : T.run I x = {x, i})
    (hy : y ∈ I) (hxy : T.conflict.Adj x y) : y = i := by
  have : y ∈ T.run I x := T.mem_run_of_adj (T.mem_run_self hxI) hy hxy
  rw [hR] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · exact (T.conflict.loopless.irrefl _ hxy).elim
  · rfl

theorem dimer_induction {I : Finset E} {p₀ : E → Palette} (hF : T.IsFace I p₀)
    (e₀ : Module.Basis I F₂ (Q G T)) (Y : Finset E)
    (hYD : ∀ x ∈ Y, x ∈ I ∧ (T.run I x).card = 2)
    (hYc : ∀ x ∈ Y, ∀ y ∈ I, T.conflict.Adj x y → y ∈ Y) :
    ∀ p, GoodPalettes e₀ p → ∃ p', GoodPalettes e₀ p' ∧ (∀ z ∉ Y, p' z = p z) ∧
      ∀ g a b, T.IsGap I g a b → a ∈ Y → (b ∈ Y ∨ (b ∈ I ∧ (T.run I b).card = 3)) →
        p' b ≠ Palette.compl (p' a) := by
  classical
  induction Y using Finset.strongInduction with
  | H Y ih =>
  intro p hp
  rcases Y.eq_empty_or_nonempty with hY | hne
  · exact ⟨p, hp, fun _ _ ↦ rfl, fun g a b _ ha _ ↦ by simp [hY] at ha⟩
  obtain ⟨x, hxY, hxu⟩ := hF.exists_unconstrained hYD hYc hne
  obtain ⟨hxI, hx2⟩ := hYD x hxY
  obtain ⟨i, hix, hxi, hRx⟩ := T.dimer_structure hxI hx2
  have hiI : i ∈ I := T.run_subset I x (by rw [hRx]; simp)
  have hiY : i ∈ Y := hYc x hxY i hiI hxi
  have hRi : T.run I i = {i, x} := by
    rw [T.run_eq_of_mem (show i ∈ T.run I x by rw [hRx]; simp), hRx, Finset.pair_comm]
  set Y' := (Y.erase x).erase i with hY'
  have hY'sub : Y' ⊂ Y := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun h ↦ ?_⟩
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    · have : x ∈ Y' := h ▸ hxY
      simp [hY'] at this
  have hmemY' : ∀ z, z ∈ Y' ↔ z ∈ Y ∧ z ≠ x ∧ z ≠ i := by
    intro z
    simp only [hY', Finset.mem_erase]
    tauto
  have hYD' : ∀ z ∈ Y', z ∈ I ∧ (T.run I z).card = 2 :=
    fun z hz ↦ hYD z ((hmemY' z).mp hz).1
  have hYc' : ∀ z ∈ Y', ∀ y ∈ I, T.conflict.Adj z y → y ∈ Y' := by
    intro z hz y hy hzy
    obtain ⟨hzY, hzx, hzi⟩ := (hmemY' z).mp hz
    refine (hmemY' y).mpr ⟨hYc z hzY y hy hzy, ?_, ?_⟩
    · rintro rfl
      exact hzi (dimer_sel_nbr hxI hRx (hYD z hzY).1 hzy.symm)
    · rintro rfl
      exact hzx (dimer_sel_nbr hiI hRi (hYD z hzY).1 hzy.symm)
  obtain ⟨p₁, hp₁, hp₁out, hp₁gap⟩ := ih Y' hY'sub hYD' hYc' p hp
  have hp₁x : p₁ x = p x := hp₁out x (by simp [hmemY'])
  have hp₁i : p₁ i = p i := hp₁out i (by simp [hmemY'])
  have hpx : p₁ x = Palette.compl (p₁ i) := by
    rw [hp₁x, hp₁i, hp.1 x hxI i hiI hxi, Palette.compl_compl]
  -- the palette at `i` must avoid one value
  obtain ⟨q, hqdet, hq⟩ : ∃ q, e₀.det (T.faceFamily I (Function.update
      (Function.update p₁ i q) x (Palette.compl q))) ≠ 0 ∧
      ∀ g y, T.IsGap I g i y → (y ∈ Y ∨ (y ∈ I ∧ (T.run I y).card = 3)) →
        q ≠ Palette.compl (p₁ y) := by
    by_cases hc : ∃ g y, T.IsGap I g i y ∧ (y ∈ Y ∨ (y ∈ I ∧ (T.run I y).card = 3))
    · obtain ⟨g₀, y₀, hgap₀, _⟩ := hc
      obtain ⟨q, hqf, hqdet⟩ := exists_dimer_palette e₀ p₁ hiI hxI hix hpx hp₁.2
        (Palette.compl (p₁ y₀))
      refine ⟨q, hqdet, fun g y hgap _ ↦ ?_⟩
      rw [gap_unique hxi.symm hxI hgap hgap₀]
      exact hqf
    · obtain ⟨q, _, hqdet⟩ := exists_dimer_palette e₀ p₁ hiI hxI hix hpx hp₁.2 (p₁ i)
      exact ⟨q, hqdet, fun g y hgap hy ↦ (hc ⟨g, y, hgap, hy⟩).elim⟩
  set p₂ := Function.update (Function.update p₁ i q) x (Palette.compl q) with hp₂
  have hp₂x : p₂ x = Palette.compl q := by simp [hp₂]
  have hp₂i : p₂ i = q := by simp [hp₂, Function.update_of_ne hix]
  have hp₂o : ∀ z, z ≠ x → z ≠ i → p₂ z = p₁ z := by
    intro z hzx hzi
    simp [hp₂, Function.update_of_ne hzx, Function.update_of_ne hzi]
  refine ⟨p₂, ⟨?_, hqdet⟩, ?_, ?_⟩
  · -- rule (i)
    intro a ha b hb hab
    by_cases hax : a = x
    · subst hax
      rw [dimer_sel_nbr hxI hRx hb hab, hp₂i, hp₂x, Palette.compl_compl]
    by_cases hai : a = i
    · subst hai
      rw [dimer_sel_nbr hiI hRi hb hab, hp₂i, hp₂x]
    have hbx : b ≠ x := by
      rintro rfl
      exact hai (dimer_sel_nbr hxI hRx ha hab.symm)
    have hbi : b ≠ i := by
      rintro rfl
      exact hax (dimer_sel_nbr hiI hRi ha hab.symm)
    rw [hp₂o a hax hai, hp₂o b hbx hbi]
    exact hp₁.1 a ha b hb hab
  · intro z hz
    have hzx : z ≠ x := fun h ↦ hz (h ▸ hxY)
    have hzi : z ≠ i := fun h ↦ hz (h ▸ hiY)
    rw [hp₂o z hzx hzi]
    exact hp₁out z (fun h ↦ hz ((hmemY' z).mp h).1)
  · intro g a b hgap ha hb
    have hnadj := hF.not_adj_of_gap hgap
    by_cases hax : a = x
    · subst hax
      exact (hxu ⟨g, b, hgap, hb⟩).elim
    by_cases hbx : b = x
    · subst hbx
      exact (hxu ⟨g, a, hgap.symm, Or.inl ha⟩).elim
    by_cases hai : a = i
    · subst hai
      rw [hp₂i, hp₂o b hbx (fun h ↦ hgap.2.2.2.1 h.symm)]
      exact ne_compl_symm (hq g b hgap hb)
    by_cases hbi : b = i
    · subst hbi
      rw [hp₂i, hp₂o a hax hai]
      exact hq g a hgap.symm (Or.inl ha)
    rw [hp₂o a hax hai, hp₂o b hbx hbi]
    refine hp₁gap g a b hgap ((hmemY' a).mpr ⟨ha, hax, hai⟩) ?_
    rcases hb with hb | hb
    · exact Or.inl ((hmemY' b).mpr ⟨hb, hbx, hbi⟩)
    · exact Or.inr hb

/-! ### Processing the singletons -/

theorem singleton_induction {I : Finset E} (e₀ : Module.Basis I F₂ (Q G T)) (Y : Finset E)
    (hYS : ∀ x ∈ Y, x ∈ I ∧ (T.run I x).card = 1) :
    ∀ p, GoodPalettes e₀ p → ∃ p', GoodPalettes e₀ p' ∧ (∀ z ∉ Y, p' z = p z) ∧
      ∀ g a b, T.IsGap I g a b → a ∈ Y → p' b ≠ Palette.compl (p' a) := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
    intro p hp
    exact ⟨p, hp, fun _ _ ↦ rfl, fun g a b _ ha ↦ by simp at ha⟩
  | insert a₀ Y' ha₀ ih =>
  intro p hp
  obtain ⟨p₁, hp₁, hp₁out, hp₁gap⟩ :=
    ih (fun x hx ↦ hYS x (Finset.mem_insert_of_mem hx)) p hp
  obtain ⟨ha₀I, ha₀1⟩ := hYS a₀ (Finset.mem_insert_self a₀ Y')
  -- a singleton has no selected neighbour
  have hnosel : ∀ y ∈ I, ¬ T.conflict.Adj a₀ y := by
    intro y hy hay
    have hyR : y ∈ T.run I a₀ := T.mem_run_of_adj (T.mem_run_self ha₀I) hy hay
    have hsub : ({a₀, y} : Finset E) ⊆ T.run I a₀ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact T.mem_run_self ha₀I
      · exact hyR
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hay.ne] at this
    omega
  set Fb : Finset Palette := ((T.nbrs a₀).biUnion fun g ↦ (T.nbrs g).erase a₀).image
    (fun y ↦ Palette.compl (p₁ y)) with hFb
  have hFbc : Fb.card ≤ 2 := by
    refine Finset.card_image_le.trans (Finset.card_biUnion_le.trans ?_)
    have : ∀ g ∈ T.nbrs a₀, ((T.nbrs g).erase a₀).card ≤ 1 := by
      intro g hg
      have hag : a₀ ∈ T.nbrs g := (T.mem_nbrs).mpr ((T.mem_nbrs).mp hg).symm
      rw [Finset.card_erase_of_mem hag]
      have := T.card_nbrs_le_two g
      omega
    refine (Finset.sum_le_sum this).trans ?_
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact T.card_nbrs_le_two a₀
  obtain ⟨q, hqF, hqdet⟩ := exists_palette_avoid e₀ p₁ ha₀I hp₁.2 Fb hFbc
  have hforb : ∀ g y, T.IsGap I g a₀ y → q ≠ Palette.compl (p₁ y) := by
    intro g y hgap h
    apply hqF
    rw [hFb, Finset.mem_image]
    refine ⟨y, Finset.mem_biUnion.mpr ⟨g, (T.mem_nbrs).mpr hgap.2.2.2.2.1.symm,
      Finset.mem_erase.mpr ⟨hgap.2.2.2.1.symm, (T.mem_nbrs).mpr hgap.2.2.2.2.2⟩⟩, h.symm⟩
  set p₂ := Function.update p₁ a₀ q with hp₂
  have hp₂a : p₂ a₀ = q := by simp [hp₂]
  have hp₂o : ∀ z, z ≠ a₀ → p₂ z = p₁ z := fun z hz ↦ by simp [hp₂, Function.update_of_ne hz]
  refine ⟨p₂, ⟨?_, hqdet⟩, ?_, ?_⟩
  · intro a ha b hb hab
    have hba : a ≠ a₀ := by
      rintro rfl
      exact hnosel b hb hab
    have hbb : b ≠ a₀ := by
      rintro rfl
      exact hnosel a ha hab.symm
    rw [hp₂o a hba, hp₂o b hbb]
    exact hp₁.1 a ha b hb hab
  · intro z hz
    rw [hp₂o z (fun h ↦ hz (h ▸ Finset.mem_insert_self a₀ Y'))]
    exact hp₁out z (fun h ↦ hz (Finset.mem_insert_of_mem h))
  · intro g a b hgap ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rw [hp₂a, hp₂o b (fun h ↦ hgap.2.2.2.1 h.symm)]
      exact ne_compl_symm (hforb g b hgap)
    · have hane : a ≠ a₀ := fun h ↦ ha₀ (h ▸ ha')
      by_cases hb : b = a₀
      · subst hb
        rw [hp₂a, hp₂o a hane]
        exact hforb g a hgap.symm
      · rw [hp₂o a hane, hp₂o b hb]
        exact hp₁gap g a b hgap ha'

/-! ### Lemma 2.3 -/

/-- **Lemma 2.3.**  For every basis face there is a basis face with the same selected positions
whose palettes at the two neighbours of each one-position gap are not complementary. -/
theorem IsFace.basis_adjust {I : Finset E} {p : E → Palette} (hF : T.IsFace I p)
    (hli : LinearIndependent F₂ (T.faceFamily I p))
    (hsp : Submodule.span F₂ (Set.range (T.faceFamily I p)) = ⊤) :
    ∃ p', T.IsBasisFace I p' ∧ T.GapCondition I p' := by
  classical
  let e₀ : Module.Basis I F₂ (Q G T) := Module.Basis.mk hli hsp.ge
  have hgood : GoodPalettes e₀ p := by
    refine ⟨hF.compl, ?_⟩
    have : e₀.det (T.faceFamily I p) = 1 := by
      have h := e₀.det_self
      rwa [Module.Basis.coe_mk] at h
    rw [this]
    exact one_ne_zero
  set Dpos := I.filter fun x ↦ (T.run I x).card = 2
  set Spos := I.filter fun x ↦ (T.run I x).card = 1
  have hD : ∀ x ∈ Dpos, x ∈ I ∧ (T.run I x).card = 2 := fun x hx ↦ Finset.mem_filter.mp hx
  have hDc : ∀ x ∈ Dpos, ∀ y ∈ I, T.conflict.Adj x y → y ∈ Dpos := by
    intro x hx y hy hxy
    have hyR : y ∈ T.run I x := T.mem_run_of_adj (T.mem_run_self (hD x hx).1) hy hxy
    exact Finset.mem_filter.mpr ⟨hy, by rw [T.run_eq_of_mem hyR]; exact (hD x hx).2⟩
  obtain ⟨p₁, hp₁, hp₁out, hp₁gap⟩ := dimer_induction hF e₀ Dpos hD hDc p hgood
  obtain ⟨p₂, hp₂, hp₂out, hp₂gap⟩ := singleton_induction e₀ Spos
    (fun x hx ↦ Finset.mem_filter.mp hx) p₁ hp₁
  have hrun : ∀ x ∈ I, (T.run I x).card = 1 ∨ (T.run I x).card = 2 ∨ (T.run I x).card = 3 := by
    intro x hx
    have h1 : 1 ≤ (T.run I x).card := Finset.card_pos.mpr ⟨x, T.mem_run_self hx⟩
    have h3 := IsFace.run_card_le_three T hF hx
    omega
  have hface : T.IsFace I p₂ :=
    { compl := hp₂.1
      triangle := hF.triangle
      pathOrEven := hF.pathOrEven
      noPattern := hF.noPattern
      odd := hF.odd }
  have hbasis := (e₀.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hp₂.2)
  refine ⟨p₂, ⟨hface, hbasis.1, hbasis.2⟩, ?_⟩
  intro g a b hgap
  have haI := hgap.2.1
  have hbI := hgap.2.2.1
  by_cases ha1 : (T.run I a).card = 1
  · exact hp₂gap g a b hgap (Finset.mem_filter.mpr ⟨haI, ha1⟩)
  by_cases hb1 : (T.run I b).card = 1
  · exact ne_compl_symm (hp₂gap g b a hgap.symm (Finset.mem_filter.mpr ⟨hbI, hb1⟩))
  have haS : a ∉ Spos := fun h ↦ ha1 (Finset.mem_filter.mp h).2
  have hbS : b ∉ Spos := fun h ↦ hb1 (Finset.mem_filter.mp h).2
  rw [hp₂out a haS, hp₂out b hbS]
  rcases hrun a haI with h | ha | ha
  · exact (ha1 h).elim
  · refine hp₁gap g a b hgap (Finset.mem_filter.mpr ⟨haI, ha⟩) ?_
    rcases hrun b hbI with h | hb | hb
    · exact (hb1 h).elim
    · exact Or.inl (Finset.mem_filter.mpr ⟨hbI, hb⟩)
    · exact Or.inr ⟨hbI, hb⟩
  · rcases hrun b hbI with h | hb | hb
    · exact (hb1 h).elim
    · exact ne_compl_symm (hp₁gap g b a hgap.symm (Finset.mem_filter.mpr ⟨hbI, hb⟩)
        (Or.inr ⟨haI, ha⟩))
    · exact (hF.not_gap_triples hgap ha hb).elim

/-- **Proposition 2.5.**  If `Q` has a basis face, then `E(G)` has a partition into at most
four even subgraphs such that the two edges of every transition lie in different parts. -/
theorem prop_reduction (hEul : Eulerian G) {I : Finset E} {p : E → Palette}
    (hB : T.IsBasisFace I p) : ∃ c : E → Fin 4, IsCompatibleEvenColouring G T c := by
  obtain ⟨p', ⟨hF', _, hsp'⟩, hgap'⟩ := hB.1.basis_adjust hB.2.1 hB.2.2
  exact T.reduction_of_gapCondition hEul hF'.compl hgap' hsp'

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
