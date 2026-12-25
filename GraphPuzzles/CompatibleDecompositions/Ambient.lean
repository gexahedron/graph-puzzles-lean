module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ambient chain space of Sections 3–6

For a finite set `α` of positions and a field `F`, the part of the exterior algebra
`⋀(⨁_{i ∈ α} D_i)` (with `D_i ≅ F³`) of degree at most one in each `D_i` is the direct sum of
the spaces `⨂_{i ∈ I} D_i`.  In the basis `e_1, e_2, e_3` of `D` (the palettes containing the
colour `4`) its coordinates are indexed by `m : α → Option (Fin 3)`: `m i = none` means that
position `i` is not selected, `m i = some a` selects the coordinate `e_{a+1}` at `i`.  A chain
is a function `(α → Option (Fin 3)) → F` (`Ch F α`); its degree is the number of selected
positions.  In characteristic `2` the exterior product is commutative, so no signs occur.

A family of functionals `χ i ∈ D_i^∨` is given by its values `χ i a = χ_i(e_{a+1})`.  The
contraction differential `bd` deletes each factor in turn.

The exterior product of a chain on a set of positions `B` with a chain avoiding `B` is
`mulB B`.  Complexes are graded submodules closed under `bd`, and quotients `Y / A` are handled
through `ExactRel χ Y A j` (vanishing of the homology of `Y / A` in degree `j`).  The bound
`6 μ(Y / A) ≥ c` of the paper is `Bound χ Y A c`.

The three tools for the local bounds are the short exact sequence (`Bound.trans`), the tensor
product with a block of positions (`bound_block`) and the cone of a surjection (`bound_cone`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

/-- Multi-indices of coordinates: `none` = unselected, `some a` = coordinate at `e_{a+1}`. -/
abbrev Idx (α : Type*) := α → Option (Fin 3)

/-- Chains: coordinates in the tensor basis. -/
abbrev Ch (F α : Type*) := Idx α → F

/-- Functionals at the positions: `χ i a = χ_i(e_{a+1})`. -/
abbrev Fnl (F α : Type*) := α → Fin 3 → F

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Selected positions and degrees -/

/-- The selected positions of a multi-index. -/
def sel (m : Idx α) : Finset α := univ.filter fun i ↦ m i ≠ none

/-- The degree (number of selected positions). -/
def deg (m : Idx α) : ℕ := (sel m).card

theorem mem_sel {m : Idx α} {i : α} : i ∈ sel m ↔ m i ≠ none := by simp [sel]

theorem notMem_sel {m : Idx α} {i : α} : i ∉ sel m ↔ m i = none := by simp [sel]

theorem sel_update_some {m : Idx α} {i : α} (a : Fin 3) :
    sel (Function.update m i (some a)) = insert i (sel m) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [mem_sel]
  · simp [mem_sel, hk]

theorem deg_update_some {m : Idx α} {i : α} (hi : m i = none) (a : Fin 3) :
    deg (Function.update m i (some a)) = deg m + 1 := by
  rw [deg, sel_update_some, card_insert_of_notMem (notMem_sel.mpr hi), deg]

/-! ### Restriction to a set of positions -/

/-- Keep the positions in `B`. -/
def restr (B : Finset α) (m : Idx α) : Idx α := fun i ↦ if i ∈ B then m i else none

/-- Keep the positions outside `B`. -/
def restrN (B : Finset α) (m : Idx α) : Idx α := fun i ↦ if i ∈ B then none else m i

theorem sel_restr (B : Finset α) (m : Idx α) : sel (restr B m) = (sel m).filter (· ∈ B) := by
  ext i; by_cases h : i ∈ B <;> simp [mem_sel, restr, h]

theorem sel_restrN (B : Finset α) (m : Idx α) : sel (restrN B m) = (sel m).filter (· ∉ B) := by
  ext i; by_cases h : i ∈ B <;> simp [mem_sel, restrN, h]

theorem deg_restr_add (B : Finset α) (m : Idx α) :
    deg (restr B m) + deg (restrN B m) = deg m := by
  rw [deg, deg, deg, sel_restr, sel_restrN]
  exact card_filter_add_card_filter_not _

theorem restr_update_mem {B : Finset α} {i : α} (hi : i ∈ B) (m : Idx α) (v : Option (Fin 3)) :
    restr B (Function.update m i v) = Function.update (restr B m) i v := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [restr, hi]
  · simp [restr, Function.update_of_ne hk]

theorem restr_update_notMem {B : Finset α} {i : α} (hi : i ∉ B) (m : Idx α)
    (v : Option (Fin 3)) : restr B (Function.update m i v) = restr B m := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [restr, hi]
  · simp [restr, Function.update_of_ne hk]

theorem restrN_update_mem {B : Finset α} {i : α} (hi : i ∈ B) (m : Idx α) (v : Option (Fin 3)) :
    restrN B (Function.update m i v) = restrN B m := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [restrN, hi]
  · simp [restrN, Function.update_of_ne hk]

theorem restrN_update_notMem {B : Finset α} {i : α} (hi : i ∉ B) (m : Idx α)
    (v : Option (Fin 3)) :
    restrN B (Function.update m i v) = Function.update (restrN B m) i v := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [restrN, hi]
  · simp [restrN, Function.update_of_ne hk]

/-! ### Cutting out a set of multi-indices; degree projections -/

/-- Keep the coordinates at the multi-indices satisfying `p`. -/
def cut (p : Idx α → Prop) [DecidablePred p] : Ch F α →ₗ[F] Ch F α where
  toFun T m := if p m then T m else 0
  map_add' T S := by funext m; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c T := by
    funext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem cut_apply (p : Idx α → Prop) [DecidablePred p] (T : Ch F α) (m : Idx α) :
    cut p T m = if p m then T m else 0 := rfl

/-- The projection onto degree `j`. -/
abbrev hp (j : ℕ) : Ch F α →ₗ[F] Ch F α := cut fun m ↦ deg m = j

theorem hp_apply (j : ℕ) (T : Ch F α) (m : Idx α) :
    hp j T m = if deg m = j then T m else 0 := rfl

/-- Homogeneous chains of degree `j`. -/
def IsHom (j : ℕ) (T : Ch F α) : Prop := ∀ m, T m ≠ 0 → deg m = j

theorem IsHom.hp_eq {j : ℕ} {T : Ch F α} (h : IsHom j T) : hp j T = T := by
  funext m
  rw [hp_apply]
  split_ifs with hm
  · rfl
  · by_contra hne; exact hm (h m (Ne.symm hne))

theorem isHom_hp (j : ℕ) (T : Ch F α) : IsHom j (hp j T) := by
  intro m hm
  rw [hp_apply] at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

theorem hp_hp_of_ne {j k : ℕ} (h : j ≠ k) (T : Ch F α) : hp j (hp k T) = 0 := by
  funext m
  simp only [hp_apply, Pi.zero_apply]
  split_ifs with h1 h2 <;> first | rfl | (exact absurd (h1.symm.trans h2) h)

theorem IsHom.hp_of_ne {j k : ℕ} {T : Ch F α} (hT : IsHom k T) (h : j ≠ k) : hp j T = 0 := by
  rw [← hT.hp_eq, hp_hp_of_ne h]

/-- A submodule is graded if it is closed under all degree projections. -/
def Graded (Y : Submodule F (Ch F α)) : Prop := ∀ j, ∀ T ∈ Y, hp j T ∈ Y

theorem graded_bot : Graded (⊥ : Submodule F (Ch F α)) := by
  intro j T hT; rw [mem_bot] at hT ⊢; rw [hT, map_zero]

theorem Graded.sup {Y Z : Submodule F (Ch F α)} (hY : Graded Y) (hZ : Graded Z) :
    Graded (Y ⊔ Z) := by
  intro j T hT
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hT
  rw [map_add]
  exact add_mem (mem_sup_left (hY j y hy)) (mem_sup_right (hZ j z hz))

/-! ### Supports -/

/-- `T` lives on the positions of `B`. -/
def SuppIn (B : Finset α) (T : Ch F α) : Prop := ∀ m, T m ≠ 0 → ∀ i, i ∉ B → m i = none

/-- `T` avoids the positions of `B`. -/
def SuppOff (B : Finset α) (T : Ch F α) : Prop := ∀ m, T m ≠ 0 → ∀ i ∈ B, m i = none

/-- `T` lies in `⨂_{i ∈ B} D_i`: exactly the positions of `B` are selected. -/
def IsDsp (B : Finset α) (T : Ch F α) : Prop := ∀ m, T m ≠ 0 → sel m = B

theorem IsDsp.suppIn {B : Finset α} {T : Ch F α} (h : IsDsp B T) : SuppIn B T := by
  intro m hm i hi
  by_contra h'
  exact hi (h m hm ▸ mem_sel.mpr h')

theorem IsDsp.isHom {B : Finset α} {T : Ch F α} (h : IsDsp B T) : IsHom B.card T := by
  intro m hm; rw [deg, h m hm]

theorem SuppOff.mono {B C : Finset α} (h : B ⊆ C) {T : Ch F α} (hT : SuppOff C T) :
    SuppOff B T := fun m hm i hi ↦ hT m hm i (h hi)

theorem SuppIn.mono {B C : Finset α} (h : B ⊆ C) {T : Ch F α} (hT : SuppIn B T) :
    SuppIn C T := fun m hm i hi ↦ hT m hm i (fun h' ↦ hi (h h'))

theorem SuppIn.suppOff {B C : Finset α} (h : Disjoint B C) {T : Ch F α} (hT : SuppIn C T) :
    SuppOff B T := fun m hm i hi ↦ hT m hm i (Finset.disjoint_left.mp h hi)

/-- The chains avoiding `B`, as a submodule. -/
def offSp (B : Finset α) : Submodule F (Ch F α) where
  carrier := {T | SuppOff B T}
  add_mem' {S T} hS hT m h i hi := by
    by_cases hS' : S m = 0
    · exact hT m (by simpa [hS'] using h) i hi
    · exact hS m hS' i hi
  zero_mem' m h := absurd rfl h
  smul_mem' c T hT m h i hi := hT m (fun h' ↦ h (by simp [h'])) i hi

/-- The chains living on `B`, as a submodule. -/
def inSp (B : Finset α) : Submodule F (Ch F α) where
  carrier := {T | SuppIn B T}
  add_mem' {S T} hS hT m h i hi := by
    by_cases hS' : S m = 0
    · exact hT m (by simpa [hS'] using h) i hi
    · exact hS m hS' i hi
  zero_mem' m h := absurd rfl h
  smul_mem' c T hT m h i hi := hT m (fun h' ↦ h (by simp [h'])) i hi

/-- `⨂_{i ∈ B} D_i`, as a submodule. -/
def dsp (B : Finset α) : Submodule F (Ch F α) where
  carrier := {T | IsDsp B T}
  add_mem' {S T} hS hT m h := by
    by_cases hS' : S m = 0
    · exact hT m (by simpa [hS'] using h)
    · exact hS m hS'
  zero_mem' m h := absurd rfl h
  smul_mem' c T hT m h := hT m (fun h' ↦ h (by simp [h']))

theorem mem_offSp {B : Finset α} {T : Ch F α} : T ∈ offSp B ↔ SuppOff B T := Iff.rfl
theorem mem_inSp {B : Finset α} {T : Ch F α} : T ∈ inSp B ↔ SuppIn B T := Iff.rfl
theorem mem_dsp {B : Finset α} {T : Ch F α} : T ∈ dsp B ↔ IsDsp B T := Iff.rfl

/-! ### The contraction differential -/

/-- Contraction at position `i` with the coordinate `a`. -/
def shiftOp (i : α) (a : Fin 3) : Ch F α →ₗ[F] Ch F α where
  toFun T m := if m i = none then T (Function.update m i (some a)) else 0
  map_add' T S := by funext m; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c T := by
    funext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem shiftOp_apply (i : α) (a : Fin 3) (T : Ch F α) (m : Idx α) :
    shiftOp i a T m = if m i = none then T (Function.update m i (some a)) else 0 := rfl

/-- The contraction differential `∂`. -/
def bd (χ : Fnl F α) : Ch F α →ₗ[F] Ch F α := ∑ i, ∑ a, χ i a • shiftOp i a

theorem bd_apply (χ : Fnl F α) (T : Ch F α) (m : Idx α) :
    bd χ T m = ∑ i, if m i = none then ∑ a, χ i a * T (Function.update m i (some a)) else 0 := by
  simp only [bd, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    shiftOp_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- The double contraction as a double sum over pairs of distinct positions. -/
theorem bd_bd_apply (χ χ' : Fnl F α) (T : Ch F α) (m : Idx α) :
    bd χ (bd χ' T) m = ∑ i, ∑ i', if m i = none ∧ m i' = none ∧ i ≠ i' then
      ∑ a, ∑ b, χ i a * χ' i' b *
        T (Function.update (Function.update m i (some a)) i' (some b)) else 0 := by
  rw [bd_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : m i = none
  · rw [ite_eq_left hi]
    simp_rw [bd_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i' _
    by_cases hii : i = i'
    · subst hii
      simp
    · simp only [Function.update_of_ne (Ne.symm hii)]
      by_cases hi' : m i' = none
      · simp only [hi', ite_true, hi, Ne, hii, not_false_eq_true, and_self, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        ring
      · simp [hi']
  · rw [ite_eq_right hi]
    symm
    apply Finset.sum_eq_zero
    intro i' _
    rw [ite_eq_right (fun h ↦ hi h.1)]

/-- `∂² = 0` in characteristic `2`. -/
theorem bd_bd [CharP F 2] (χ : Fnl F α) (T : Ch F α) : bd χ (bd χ T) = 0 := by
  funext m
  rw [bd_bd_apply, Pi.zero_apply, ← Finset.sum_product']
  refine Finset.sum_ninvolution Prod.swap ?_ ?_ (fun _ ↦ by simp) (fun _ ↦ rfl)
  · rintro ⟨i, i'⟩
    simp only [Prod.fst_swap, Prod.snd_swap]
    by_cases h : m i = none ∧ m i' = none ∧ i ≠ i'
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, Ne.symm h.2.2⟩]
      have : ∑ a, ∑ b, χ i' a * χ i b *
          T (Function.update (Function.update m i' (some a)) i (some b)) =
          ∑ a, ∑ b, χ i a * χ i' b *
          T (Function.update (Function.update m i (some a)) i' (some b)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [Function.update_comm (Ne.symm h.2.2)]
        ring
      rw [this, CharTwo.add_self_eq_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩), add_zero]
  · rintro ⟨i, i'⟩ hne heq
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    apply hne
    simp only
    rw [ite_eq_right (fun h ↦ h.2.2 heq.2)]

/-- `∂` lowers the degree by one. -/
theorem bd_hp (χ : Fnl F α) (j : ℕ) (T : Ch F α) : bd χ (hp (j + 1) T) = hp j (bd χ T) := by
  funext m
  rw [bd_apply, hp_apply, bd_apply]
  split_ifs with hm
  · apply Finset.sum_congr rfl; intro i _
    split_ifs with hi
    · apply Finset.sum_congr rfl; intro a _
      rw [hp_apply, deg_update_some hi, hm, ite_eq_left rfl]
    · rfl
  · apply Finset.sum_eq_zero; intro i _
    split_ifs with hi
    · apply Finset.sum_eq_zero; intro a _
      rw [hp_apply, deg_update_some hi, ite_eq_right (by omega), mul_zero]
    · rfl

theorem bd_hp_zero (χ : Fnl F α) (T : Ch F α) : bd χ (hp 0 T) = 0 := by
  funext m
  rw [bd_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero; intro i _
  split_ifs with hi
  · apply Finset.sum_eq_zero; intro a _
    rw [hp_apply, deg_update_some hi, ite_eq_right (by omega), mul_zero]
  · rfl

theorem IsHom.bd_hom {χ : Fnl F α} {j : ℕ} {T : Ch F α} (h : IsHom (j + 1) T) :
    IsHom j (bd χ T) := by
  rw [← h.hp_eq, bd_hp]; exact isHom_hp j _

theorem IsHom.bd_zero {χ : Fnl F α} {T : Ch F α} (h : IsHom 0 T) : bd χ T = 0 := by
  rw [← h.hp_eq, bd_hp_zero]

theorem SuppIn.bd_supp {χ : Fnl F α} {B : Finset α} {T : Ch F α} (h : SuppIn B T) :
    SuppIn B (bd χ T) := by
  intro m hm k hk
  rw [bd_apply] at hm
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  split_ifs at hi with hmi
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hT := h _ (right_ne_zero_of_mul ha) k hk
    by_cases hki : k = i
    · subst hki; exact hmi
    · rwa [Function.update_of_ne hki] at hT
  · exact absurd rfl hi

theorem SuppOff.bd_supp {χ : Fnl F α} {B : Finset α} {T : Ch F α} (h : SuppOff B T) :
    SuppOff B (bd χ T) := by
  intro m hm k hk
  rw [bd_apply] at hm
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  split_ifs at hi with hmi
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hT := h _ (right_ne_zero_of_mul ha) k hk
    by_cases hki : k = i
    · subst hki; exact hmi
    · rwa [Function.update_of_ne hki] at hT
  · exact absurd rfl hi

/-- The boundary of a chain of `⨂_{i ∈ B} D_i` lives on proper subsets of `B`. -/
theorem IsDsp.bd_sel {χ : Fnl F α} {B : Finset α} {T : Ch F α} (h : IsDsp B T) (m : Idx α)
    (hm : bd χ T m ≠ 0) : ∃ i ∈ B, sel m = B.erase i := by
  rw [bd_apply] at hm
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  split_ifs at hi with hmi
  · obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    have hT := h _ (right_ne_zero_of_mul ha)
    rw [sel_update_some] at hT
    have hiB : i ∈ B := hT ▸ Finset.mem_insert_self _ _
    refine ⟨i, hiB, ?_⟩
    rw [← hT, Finset.erase_insert (notMem_sel.mpr hmi)]
  · exact absurd rfl hi

/-! ### Exterior product of chains on complementary sets of positions -/

/-- The product of a chain on `B` with a chain off `B`. -/
def mulB (B : Finset α) : Ch F α →ₗ[F] Ch F α →ₗ[F] Ch F α :=
  LinearMap.mk₂ F (fun S T m ↦ S (restr B m) * T (restrN B m))
    (fun S S' T ↦ by funext m; simp [add_mul])
    (fun c S T ↦ by funext m; simp [mul_assoc])
    (fun S T T' ↦ by funext m; simp [mul_add])
    (fun c S T ↦ by funext m; simp [mul_left_comm])

theorem mulB_apply (B : Finset α) (S T : Ch F α) (m : Idx α) :
    mulB B S T m = S (restr B m) * T (restrN B m) := rfl

/-- The Leibniz rule. -/
theorem bd_mulB (χ : Fnl F α) {B : Finset α} {S T : Ch F α} (hS : SuppIn B S)
    (hT : SuppOff B T) : bd χ (mulB B S T) = mulB B (bd χ S) T + mulB B S (bd χ T) := by
  funext m
  simp only [Pi.add_apply, mulB_apply, bd_apply, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hiB : i ∈ B
  · have h1 : restr B m i = m i := by simp [restr, hiB]
    have h3 : restrN B m i = none := by simp [restrN, hiB]
    have h2 : ∀ a, T (Function.update (restrN B m) i (some a)) = 0 := by
      intro a
      by_contra h
      have := hT _ h i hiB
      simp at this
    simp only [restr_update_mem hiB, restrN_update_mem hiB, h1, h2, h3, mul_zero,
      Finset.sum_const_zero, ite_true, add_zero]
    split_ifs
    · rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    · rw [zero_mul]
  · have h1 : restrN B m i = m i := by simp [restrN, hiB]
    have h3 : restr B m i = none := by simp [restr, hiB]
    have h2 : ∀ a, S (Function.update (restr B m) i (some a)) = 0 := by
      intro a
      by_contra h
      have := hS _ h i hiB
      simp at this
    simp only [restr_update_notMem hiB, restrN_update_notMem hiB, h1, h2, h3, mul_zero,
      zero_mul, Finset.sum_const_zero, ite_true, zero_add]
    split_ifs
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    · rw [mul_zero]

theorem SuppIn.apply_eq_zero {B : Finset α} {S : Ch F α} (hS : SuppIn B S) (m : Idx α)
    (h : ¬ ∀ i, i ∉ B → m i = none) : S m = 0 := by
  by_contra h'
  exact h (hS m h')

theorem mulB_suppIn {B C : Finset α} {S T : Ch F α} (hT : SuppIn C T) :
    SuppIn (B ∪ C) (mulB B S T) := by
  intro m hm i hi
  rw [mulB_apply] at hm
  simp only [Finset.mem_union, not_or] at hi
  have := hT _ (right_ne_zero_of_mul hm) i hi.2
  simpa [restrN, hi.1] using this

theorem mulB_suppOff {B C : Finset α} {S T : Ch F α} (hS : SuppOff C S) (hT : SuppOff C T) :
    SuppOff C (mulB B S T) := by
  intro m hm i hi
  rw [mulB_apply] at hm
  have h1 := hS _ (left_ne_zero_of_mul hm) i hi
  have h2 := hT _ (right_ne_zero_of_mul hm) i hi
  by_cases hiB : i ∈ B
  · simpa [restr, hiB] using h1
  · simpa [restrN, hiB] using h2

theorem mulB_isDsp {B C : Finset α} {S T : Ch F α} (hS : IsDsp B S) (hT : IsDsp C T)
    (_hBC : Disjoint B C) : IsDsp (B ∪ C) (mulB B S T) := by
  intro m hm
  rw [mulB_apply] at hm
  have h1 := hS _ (left_ne_zero_of_mul hm)
  have h2 := hT _ (right_ne_zero_of_mul hm)
  rw [sel_restr] at h1
  rw [sel_restrN] at h2
  rw [← h1, ← h2, Finset.filter_union_filter_not_eq]

/-- Degree of a product with a homogeneous left factor. -/
theorem hp_mulB {B : Finset α} {d : ℕ} {S : Ch F α} (hS : IsHom d S) (j : ℕ) (T : Ch F α) :
    hp (j + d) (mulB B S T) = mulB B S (hp j T) := by
  funext m
  rw [hp_apply, mulB_apply, mulB_apply, hp_apply]
  by_cases h0 : S (restr B m) = 0
  · simp [h0]
  · have hd := hS _ h0
    have := deg_restr_add B m
    by_cases h : deg (restrN B m) = j
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]

theorem hp_mulB_low {B : Finset α} {d : ℕ} {S : Ch F α} (hS : IsHom d S) {j : ℕ} (hj : j < d)
    (T : Ch F α) : hp j (mulB B S T) = 0 := by
  funext m
  rw [hp_apply, mulB_apply, Pi.zero_apply]
  by_cases h0 : S (restr B m) = 0
  · simp [h0]
  · have hd := hS _ h0
    have := deg_restr_add B m
    rw [ite_eq_right (by omega)]

/-- Degree of a product, in general. -/
theorem hp_mulB' {B : Finset α} {d : ℕ} {S : Ch F α} (hS : IsHom d S) (J : ℕ) (T : Ch F α) :
    hp J (mulB B S T) = mulB B S (if d ≤ J then hp (J - d) T else 0) := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, J = j + d := ⟨J - d, by omega⟩
    rw [hp_mulB hS, Nat.add_sub_cancel]
  · rw [hp_mulB_low hS (by omega), map_zero]

/-! ### Slices and extraction of coefficients -/

/-- Merge the `B`-part of `m` with the rest of `m₂`. -/
def merge (B : Finset α) (m m₂ : Idx α) : Idx α := fun i ↦ if i ∈ B then m i else m₂ i

/-- The slice of `T` at the off-`B` multi-index `m₂`, as a chain on `B`. -/
def sliceB (B : Finset α) (m₂ : Idx α) : Ch F α →ₗ[F] Ch F α where
  toFun T m := if ∀ i, i ∉ B → m i = none then T (merge B m m₂) else 0
  map_add' T S := by funext m; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c T := by
    funext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem sliceB_mulB {B : Finset α} (m₂ : Idx α) {S : Ch F α} (hS : SuppIn B S) (T : Ch F α) :
    sliceB B m₂ (mulB B S T) = T (restrN B m₂) • S := by
  funext m
  simp only [sliceB, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mulB_apply]
  split_ifs with h
  · have h1 : restr B (merge B m m₂) = m := by
      funext i; by_cases hi : i ∈ B <;> simp [restr, merge, hi, h i]
    have h2 : restrN B (merge B m m₂) = restrN B m₂ := by
      funext i; by_cases hi : i ∈ B <;> simp [restrN, merge, hi]
    rw [h1, h2, mul_comm]
  · rw [hS.apply_eq_zero m h, mul_zero]

theorem sliceB_mem {B : Finset α} (m₂ : Idx α) {W' : Submodule F (Ch F α)}
    (hW' : ∀ T ∈ W', SuppIn B T) {T : Ch F α} (hT : T ∈ map₂ (mulB B) W' ⊤) :
    sliceB B m₂ T ∈ W' := by
  have : map₂ (mulB B) W' ⊤ ≤ W'.comap (sliceB B m₂) := by
    rw [map₂_le]
    intro w hw t _
    rw [mem_comap, sliceB_mulB m₂ (hW' w hw)]
    exact W'.smul_mem _ hw
  exact this hT

theorem mem_map₂_span_iff {B : Finset α} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Ch F α) (P : Submodule F (Ch F α)) (T : Ch F α) :
    T ∈ map₂ (mulB B) (span F (Set.range w)) P ↔
      ∃ p : ι → Ch F α, (∀ k, p k ∈ P) ∧ T = ∑ k, mulB B (w k) (p k) := by
  constructor
  · intro hT
    let S : Submodule F (Ch F α) :=
      { carrier := {T | ∃ p : ι → Ch F α, (∀ k, p k ∈ P) ∧ T = ∑ k, mulB B (w k) (p k)}
        add_mem' := by
          rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
          exact ⟨p + q, fun k ↦ add_mem (hp k) (hq k), by simp [Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, fun _ ↦ zero_mem _, by simp⟩
        smul_mem' := by
          rintro c _ ⟨p, hp, rfl⟩
          exact ⟨c • p, fun k ↦ smul_mem _ c (hp k), by simp [Finset.smul_sum]⟩ }
    have : map₂ (mulB B) (span F (Set.range w)) P ≤ S := by
      rw [map₂_le]
      intro s hs t ht
      induction hs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        refine ⟨Pi.single k t, fun l ↦ ?_, ?_⟩
        · by_cases hl : l = k
          · subst hl; simpa using ht
          · simp [hl, zero_mem]
        · rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
          simp
      | zero => exact ⟨0, fun _ ↦ zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        rw [map_add, LinearMap.add_apply]; exact S.add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul, LinearMap.smul_apply]; exact S.smul_mem c hx
    exact this hT
  · rintro ⟨p, hp, rfl⟩
    exact sum_mem fun k _ ↦ apply_mem_map₂ _ (subset_span ⟨k, rfl⟩) (hp k)

/-- Coefficients of a product decomposition along an independent family are unique, modulo
products with a space `W'` independent of the family. -/
theorem extract {B : Finset α} {ι : Type*} [Fintype ι] {w : ι → Ch F α}
    (hw : LinearIndependent F w) (hwB : ∀ k, SuppIn B (w k)) {W' : Submodule F (Ch F α)}
    (hW' : ∀ T ∈ W', SuppIn B T) (hdisj : Disjoint (span F (Set.range w)) W')
    {p : ι → Ch F α} (hp : ∀ k, SuppOff B (p k))
    (h : ∑ k, mulB B (w k) (p k) ∈ map₂ (mulB B) W' ⊤) : ∀ k, p k = 0 := by
  intro k
  funext m₂
  by_cases hm : ∀ i ∈ B, m₂ i = none
  · have hr : restrN B m₂ = m₂ := by
      funext i; by_cases hi : i ∈ B <;> simp [restrN, hi, hm i]
    have h1 := sliceB_mem m₂ hW' h
    rw [map_sum] at h1
    simp only [sliceB_mulB m₂ (hwB _), hr] at h1
    have h2 : ∑ l, p l m₂ • w l ∈ span F (Set.range w) :=
      sum_mem fun l _ ↦ smul_mem _ _ (subset_span ⟨l, rfl⟩)
    have h3 : ∑ l, p l m₂ • w l = 0 := by
      have := hdisj.le_bot ⟨h2, h1⟩
      simpa using this
    exact Fintype.linearIndependent_iff.mp hw (fun l ↦ p l m₂) h3 k
  · push Not at hm
    obtain ⟨i, hi, hne⟩ := hm
    by_contra h'
    exact hne (hp k m₂ h' i hi)

theorem extract_bot {B : Finset α} {ι : Type*} [Fintype ι] {w : ι → Ch F α}
    (hw : LinearIndependent F w) (hwB : ∀ k, SuppIn B (w k)) {p : ι → Ch F α}
    (hp : ∀ k, SuppOff B (p k)) (h : ∑ k, mulB B (w k) (p k) = 0) : ∀ k, p k = 0 :=
  extract (W' := ⊥) hw hwB (fun T hT ↦ by rw [mem_bot] at hT; subst hT; exact fun m h ↦ absurd rfl h)
    disjoint_bot_right hp (by rw [h]; exact zero_mem _)

/-! ### Relative exactness and bounds -/

/-- The homology of the quotient complex `Y / A` vanishes in degree `j`. -/
def ExactRel (χ : Fnl F α) (Y A : Submodule F (Ch F α)) (j : ℕ) : Prop :=
  ∀ z ∈ Y, IsHom j z → bd χ z ∈ A → ∃ y ∈ Y, z - bd χ y ∈ A

/-- The bound `6 μ(Y / A) ≥ c`: the homology of `Y / A` vanishes in all degrees `j` with
`6 j < c`. -/
def Bound (χ : Fnl F α) (Y A : Submodule F (Ch F α)) (c : ℕ) : Prop :=
  ∀ j, 6 * j < c → ExactRel χ Y A j

/-- A subcomplex: closed under `∂`. -/
def IsSubcx (χ : Fnl F α) (Y : Submodule F (Ch F α)) : Prop := ∀ T ∈ Y, bd χ T ∈ Y

theorem isSubcx_bot (χ : Fnl F α) : IsSubcx χ (⊥ : Submodule F (Ch F α)) := by
  intro T hT; rw [mem_bot] at hT ⊢; rw [hT, map_zero]

theorem IsSubcx.sup {χ : Fnl F α} {Y Z : Submodule F (Ch F α)} (hY : IsSubcx χ Y)
    (hZ : IsSubcx χ Z) : IsSubcx χ (Y ⊔ Z) := by
  intro T hT
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hT
  rw [map_add]
  exact add_mem (mem_sup_left (hY y hy)) (mem_sup_right (hZ z hz))

theorem Bound.mono {χ : Fnl F α} {Y A : Submodule F (Ch F α)} {c c' : ℕ} (h : Bound χ Y A c)
    (hc : c' ≤ c) : Bound χ Y A c' := fun j hj ↦ h j (by omega)

theorem bound_zero (χ : Fnl F α) (Y A : Submodule F (Ch F α)) : Bound χ Y A 0 :=
  fun _ hj ↦ absurd hj (by omega)

theorem exactRel_of_le {χ : Fnl F α} {Y A : Submodule F (Ch F α)} {j : ℕ}
    (h : ∀ z ∈ Y, IsHom j z → z ∈ A) : ExactRel χ Y A j :=
  fun z hz hzj _ ↦ ⟨0, zero_mem _, by simpa using h z hz hzj⟩

theorem exactRel_self (χ : Fnl F α) (Y : Submodule F (Ch F α)) (j : ℕ) : ExactRel χ Y Y j :=
  exactRel_of_le fun _ hz _ ↦ hz

theorem bound_self (χ : Fnl F α) (Y : Submodule F (Ch F α)) (c : ℕ) : Bound χ Y Y c :=
  fun j _ ↦ exactRel_self χ Y j

/-- The short exact sequence `0 → B/A → Y/A → Y/B → 0`. -/
theorem ExactRel.trans [CharP F 2] {χ : Fnl F α} {Y B A : Submodule F (Ch F α)} (hAB : A ≤ B)
    (hB : Graded B) (hY : Graded Y) (hBY : B ≤ Y) {j : ℕ} (h1 : ExactRel χ B A j)
    (h2 : ExactRel χ Y B j) : ExactRel χ Y A j := by
  intro z hz hzj hza
  obtain ⟨y, hy, hzy⟩ := h2 z hz hzj (hAB hza)
  have hz' : z - bd χ (hp (j + 1) y) ∈ B := by
    have := hB j _ hzy
    rwa [map_sub, hzj.hp_eq, ← bd_hp] at this
  have hzj' : IsHom j (z - bd χ (hp (j + 1) y)) := by
    have : z - bd χ (hp (j + 1) y) = hp j (z - bd χ y) := by rw [map_sub, hzj.hp_eq, ← bd_hp]
    rw [this]; exact isHom_hp j _
  obtain ⟨y'', hy'', hzy''⟩ := h1 _ hz' hzj' (by rwa [map_sub, bd_bd, sub_zero])
  refine ⟨hp (j + 1) y + y'', add_mem (hY _ _ hy) (hBY hy''), ?_⟩
  rw [map_add, ← sub_sub]
  exact hzy''

theorem Bound.trans [CharP F 2] {χ : Fnl F α} {Y B A : Submodule F (Ch F α)} (hAB : A ≤ B)
    (hB : Graded B) (hY : Graded Y) (hBY : B ≤ Y) {c : ℕ} (h1 : Bound χ B A c)
    (h2 : Bound χ Y B c) : Bound χ Y A c :=
  fun j hj ↦ (h1 j hj).trans hAB hB hY hBY (h2 j hj)

/-! ### The tensor product with a block of positions -/

section Block

variable [CharP F 2] {χ : Fnl F α}

theorem fullCut_mulB {B : Finset α} {S : Ch F α} (hS : IsDsp B S) (T : Ch F α) :
    cut (fun m ↦ B ⊆ sel m) (mulB B S T) = mulB B S T := by
  funext m
  rw [cut_apply]
  split_ifs with h
  · rfl
  · rw [mulB_apply]
    by_cases h0 : S (restr B m) = 0
    · rw [h0, zero_mul]
    · exfalso; apply h
      have := hS _ h0
      rw [sel_restr] at this
      intro i hi
      rw [← this] at hi
      exact (Finset.mem_filter.mp hi).1

theorem fullCut_mulB_bd {B : Finset α} {S : Ch F α} (hS : IsDsp B S) (T : Ch F α) :
    cut (fun m ↦ B ⊆ sel m) (mulB B (bd χ S) T) = 0 := by
  funext m
  rw [cut_apply, Pi.zero_apply]
  split_ifs with h
  · rw [mulB_apply]
    by_cases h0 : bd χ S (restr B m) = 0
    · rw [h0, zero_mul]
    · exfalso
      obtain ⟨i, hi, hsel⟩ := hS.bd_sel _ h0
      have : i ∈ sel (restr B m) := by
        rw [sel_restr]; exact Finset.mem_filter.mpr ⟨h hi, hi⟩
      rw [hsel] at this
      exact (Finset.notMem_erase i B) this
  · rfl

theorem fullCut_mulB_small {B1 B2 : Finset α} (hB : B1 ⊆ B2) (hne : B1 ≠ B2) {S T : Ch F α}
    (_hS : SuppIn B1 S) (hT : SuppOff B2 T) : cut (fun m ↦ B2 ⊆ sel m) (mulB B1 S T) = 0 := by
  funext m
  rw [cut_apply, Pi.zero_apply]
  split_ifs with h
  · rw [mulB_apply]
    by_cases h0 : S (restr B1 m) = 0
    · rw [h0, zero_mul]
    · by_cases h1 : T (restrN B1 m) = 0
      · rw [h1, mul_zero]
      · exfalso; apply hne
        apply Finset.Subset.antisymm hB
        intro i hi
        by_contra hi1
        have := hT _ h1 i hi
        simp only [restrN, hi1, ite_false] at this
        exact mem_sel.mp (h hi) this
  · rfl

theorem exCut_mulB {B1 B2 : Finset α} (hB : B1 ⊆ B2) {S T : Ch F α} (hS : IsDsp B1 S)
    (hT : SuppOff B2 T) : cut (fun m ↦ sel m ∩ B2 = B1) (mulB B1 S T) = mulB B1 S T := by
  funext m
  rw [cut_apply]
  split_ifs with h
  · rfl
  · rw [mulB_apply]
    by_cases h0 : S (restr B1 m) = 0
    · rw [h0, zero_mul]
    · by_cases h1 : T (restrN B1 m) = 0
      · rw [h1, mul_zero]
      · exfalso; apply h
        have hs := hS _ h0
        rw [sel_restr] at hs
        ext i
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hi, hi2⟩
          by_contra hi1
          have := hT _ h1 i hi2
          simp only [restrN, hi1, ite_false] at this
          exact mem_sel.mp hi this
        · intro hi
          refine ⟨?_, hB hi⟩
          rw [← hs] at hi
          exact (Finset.mem_filter.mp hi).1

theorem exCut_mulB_bd {B1 B2 : Finset α} {S T : Ch F α} (hS : IsDsp B1 S) (_hT : SuppOff B2 T) :
    cut (fun m ↦ sel m ∩ B2 = B1) (mulB B1 (bd χ S) T) = 0 := by
  funext m
  rw [cut_apply, Pi.zero_apply]
  split_ifs with h
  · rw [mulB_apply]
    by_cases h0 : bd χ S (restr B1 m) = 0
    · rw [h0, zero_mul]
    · by_cases h1 : T (restrN B1 m) = 0
      · rw [h1, mul_zero]
      · exfalso
        obtain ⟨i, hi, hsel⟩ := hS.bd_sel _ h0
        have hi' : i ∈ sel m ∩ B2 := h ▸ hi
        have : i ∈ sel (restr B1 m) := by
          rw [sel_restr]; exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hi').1, hi⟩
        rw [hsel] at this
        exact (Finset.notMem_erase i B1) this
  · rfl

variable {B : Finset α} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Block lemma.** For an independent family `w` in `⨂_{i ∈ B} D_i` and a complex `P/P'`
avoiding `B`, the quotient `(A + W ⊗ P) / A` behaves like `(W ⊗ P/P')[|B|]`, provided `A`
contains `∂W ⊗ P` and `W ⊗ P'`, and the part of `A` with all of `B` selected lies in
`W' ⊗ (anything) + W ⊗ P'` for a space `W'` independent of `W`. -/
theorem exactRel_block {w : ι → Ch F α}
    (hw : LinearIndependent F w) (hwB : ∀ k, IsDsp B (w k)) {W' : Submodule F (Ch F α)}
    (hW' : ∀ T ∈ W', SuppIn B T) (hdisj : Disjoint (span F (Set.range w)) W')
    {P P' A : Submodule F (Ch F α)} (hP : ∀ T ∈ P, SuppOff B T) (hPP' : P' ≤ P)
    (hPg : Graded P) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P, mulB B (bd χ (w k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P', mulB B (w k) T ∈ A)
    (hA3 : ∀ T ∈ A, cut (fun m ↦ B ⊆ sel m) T ∈
      map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) (span F (Set.range w)) P')
    {j : ℕ} (hj : ExactRel χ P P' j) :
    ExactRel χ (A ⊔ map₂ (mulB B) (span F (Set.range w)) P) A (j + B.card) := by
  intro z hz hzj hza
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_sup.mp hz
  obtain ⟨p, hpP, rfl⟩ := (mem_map₂_span_iff w P t).mp ht
  have hwd : ∀ k, IsHom B.card (w k) := fun k ↦ (hwB k).isHom
  set a' := hp (j + B.card) a with ha'
  set p' : ι → Ch F α := fun k ↦ hp j (p k) with hp'
  have hz' : a + ∑ k, mulB B (w k) (p k) = a' + ∑ k, mulB B (w k) (p' k) := by
    rw [← hzj.hp_eq, map_add, map_sum]
    simp only [hp_mulB (hwd _), a', p']
  rw [hz'] at hza ⊢
  have ha'A : a' ∈ A := hAg _ _ ha
  have hp'P : ∀ k, p' k ∈ P := fun k ↦ hPg _ _ (hpP k)
  have hp'j : ∀ k, IsHom j (p' k) := fun k ↦ isHom_hp _ _
  have hp'off : ∀ k, SuppOff B (p' k) := fun k ↦ hP _ (hp'P k)
  have hbd : bd χ (a' + ∑ k, mulB B (w k) (p' k)) = bd χ a' +
      (∑ k, mulB B (bd χ (w k)) (p' k) + ∑ k, mulB B (w k) (bd χ (p' k))) := by
    rw [map_add, map_sum, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    exact bd_mulB χ (hwB k).suppIn (hp'off k)
  have hfull : ∑ k, mulB B (w k) (bd χ (p' k)) ∈
      map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) (span F (Set.range w)) P' := by
    have e : ∑ k, mulB B (w k) (bd χ (p' k)) =
        cut (fun m ↦ B ⊆ sel m) (bd χ (a' + ∑ k, mulB B (w k) (p' k))) -
        cut (fun m ↦ B ⊆ sel m) (bd χ a') := by
      rw [hbd, map_add, map_add, map_sum, map_sum]
      simp only [fullCut_mulB_bd (hwB _), fullCut_mulB (hwB _), Finset.sum_const_zero, zero_add]
      abel
    rw [e]
    exact sub_mem (hA3 _ hza) (hA3 _ (hAc _ ha'A))
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup.mp hfull
  obtain ⟨q, hqP', rfl⟩ := (mem_map₂_span_iff w P' y).mp hy
  have hdiff : ∑ k, mulB B (w k) (bd χ (p' k) - q k) ∈ map₂ (mulB B) W' ⊤ := by
    have : ∑ k, mulB B (w k) (bd χ (p' k) - q k) = x := by
      simp only [map_sub, Finset.sum_sub_distrib]
      rw [← hxy]; abel
    rw [this]; exact hx
  have hq := extract hw (fun k ↦ (hwB k).suppIn) hW' hdisj
    (fun k ↦ mem_offSp.mp (sub_mem (show bd χ (p' k) ∈ offSp B from (hp'off k).bd_supp)
      (show q k ∈ offSp B from hP _ (hPP' (hqP' k))))) hdiff
  have hcyc : ∀ k, bd χ (p' k) ∈ P' := fun k ↦ by
    have := hq k; rw [sub_eq_zero] at this; rw [this]; exact hqP' k
  choose s hsP hs using fun k ↦ hj (p' k) (hp'P k) (hp'j k) (hcyc k)
  refine ⟨∑ k, mulB B (w k) (s k),
    mem_sup_right ((mem_map₂_span_iff w P _).mpr ⟨s, hsP, rfl⟩), ?_⟩
  have : a' + ∑ k, mulB B (w k) (p' k) - bd χ (∑ k, mulB B (w k) (s k)) =
      a' + ∑ k, mulB B (w k) (p' k - bd χ (s k)) - ∑ k, mulB B (bd χ (w k)) (s k) := by
    rw [map_sum]
    simp only [bd_mulB χ (hwB _).suppIn (hP _ (hsP _)), map_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    abel
  rw [this]
  exact sub_mem (add_mem ha'A (sum_mem fun k _ ↦ hA2 k _ (hs k)))
    (sum_mem fun k _ ↦ hA1 k _ (hsP k))

theorem exactRel_block_low {w : ι → Ch F α} (hwB : ∀ k, IsDsp B (w k))
    {P A : Submodule F (Ch F α)} (hAg : Graded A) {J : ℕ} (hJ : J < B.card) :
    ExactRel χ (A ⊔ map₂ (mulB B) (span F (Set.range w)) P) A J := by
  apply exactRel_of_le
  intro z hz hzj
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_sup.mp hz
  obtain ⟨p, hpP, rfl⟩ := (mem_map₂_span_iff w P t).mp ht
  rw [← hzj.hp_eq, map_add, map_sum]
  simp only [hp_mulB_low ((hwB _).isHom) hJ, Finset.sum_const_zero, add_zero]
  exact hAg _ _ ha

/-- **Block lemma**, as a bound: `6 μ((A + W ⊗ P)/A) ≥ 6 μ(P/P') + 6 |B|`. -/
theorem bound_block {w : ι → Ch F α}
    (hw : LinearIndependent F w) (hwB : ∀ k, IsDsp B (w k)) {W' : Submodule F (Ch F α)}
    (hW' : ∀ T ∈ W', SuppIn B T) (hdisj : Disjoint (span F (Set.range w)) W')
    {P P' A : Submodule F (Ch F α)} (hP : ∀ T ∈ P, SuppOff B T) (hPP' : P' ≤ P)
    (hPg : Graded P) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P, mulB B (bd χ (w k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P', mulB B (w k) T ∈ A)
    (hA3 : ∀ T ∈ A, cut (fun m ↦ B ⊆ sel m) T ∈
      map₂ (mulB B) W' ⊤ ⊔ map₂ (mulB B) (span F (Set.range w)) P')
    {c : ℕ} (hc : Bound χ P P' c) :
    Bound χ (A ⊔ map₂ (mulB B) (span F (Set.range w)) P) A (c + 6 * B.card) := by
  intro J hJ
  by_cases hJB : J < B.card
  · exact exactRel_block_low hwB hAg hJB
  · obtain ⟨j, rfl⟩ : ∃ j, J = j + B.card := ⟨J - B.card, by omega⟩
    exact exactRel_block hw hwB hW' hdisj hP hPP' hPg hAg hAc hA1 hA2 hA3 (hc j (by omega))

/-! ### The cone of a surjection -/

variable {B1 B2 : Finset α}

/-- **Cone lemma.**  Let `w₂` be an independent family in `⨂_{i ∈ B₂} D_i` whose boundaries
are, modulo `A`, the members of an independent family `w₁` in `⨂_{i ∈ B₁} D_i`, where
`B₁ ⊂ B₂` and `|B₂| = |B₁| + 1`.  Then `(A + W₁ ⊗ P₁ + W₂ ⊗ P₂) / A` behaves like
`(W₁ ⊗ P₁/P₂)[|B₁|]`.  For `P₁ = P₂` it is exact (the cone of an isomorphism). -/
theorem exactRel_cone (hB : B1 ⊆ B2) (hcard : B2.card = B1.card + 1)
    {w1 w2 : ι → Ch F α} (hw1 : LinearIndependent F w1) (hw2 : LinearIndependent F w2)
    (hw1B : ∀ k, IsDsp B1 (w1 k)) (hw2B : ∀ k, IsDsp B2 (w2 k))
    {W1' W2' : Submodule F (Ch F α)} (hW1' : ∀ T ∈ W1', SuppIn B1 T)
    (hW2' : ∀ T ∈ W2', SuppIn B2 T)
    (hd1 : Disjoint (span F (Set.range w1)) W1') (hd2 : Disjoint (span F (Set.range w2)) W2')
    {P1 P2 A : Submodule F (Ch F α)} (hP1 : ∀ T ∈ P1, SuppOff B2 T) (hP21 : P2 ≤ P1)
    (hP1g : Graded P1) (hP2g : Graded P2) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P1, mulB B1 (bd χ (w1 k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P2, mulB B2 (bd χ (w2 k)) T - mulB B1 (w1 k) T ∈ A)
    (hA3 : ∀ T ∈ A, cut (fun m ↦ B2 ⊆ sel m) T ∈ map₂ (mulB B2) W2' ⊤)
    (hA4 : ∀ T ∈ A, cut (fun m ↦ sel m ∩ B2 = B1) T ∈ map₂ (mulB B1) W1' ⊤)
    {j : ℕ} (hj : ExactRel χ P1 P2 j) :
    ExactRel χ (A ⊔ map₂ (mulB B1) (span F (Set.range w1)) P1 ⊔
      map₂ (mulB B2) (span F (Set.range w2)) P2) A (j + B1.card) := by
  have hne : B1 ≠ B2 := fun h ↦ by rw [h] at hcard; omega
  have hP1' : ∀ T ∈ P1, SuppOff B1 T := fun T hT ↦ (hP1 T hT).mono hB
  intro z hz hzj hza
  obtain ⟨at1, hat1, t2, ht2, rfl⟩ := mem_sup.mp hz
  obtain ⟨a, ha, t1, ht1, rfl⟩ := mem_sup.mp hat1
  obtain ⟨t, htP, rfl⟩ := (mem_map₂_span_iff w1 P1 t1).mp ht1
  obtain ⟨s, hsP, rfl⟩ := (mem_map₂_span_iff w2 P2 t2).mp ht2
  set a' := hp (j + B1.card) a
  set t' : ι → Ch F α := fun k ↦ hp j (t k)
  set s' : ι → Ch F α := fun k ↦
    if B2.card ≤ j + B1.card then hp (j + B1.card - B2.card) (s k) else 0
  have hz' : a + ∑ k, mulB B1 (w1 k) (t k) + ∑ k, mulB B2 (w2 k) (s k) =
      a' + ∑ k, mulB B1 (w1 k) (t' k) + ∑ k, mulB B2 (w2 k) (s' k) := by
    rw [← hzj.hp_eq, map_add, map_add, map_sum, map_sum]
    simp only [hp_mulB ((hw1B _).isHom), hp_mulB' ((hw2B _).isHom) (j + B1.card), a', t', s']
  rw [hz'] at hza ⊢
  have ha'A : a' ∈ A := hAg _ _ ha
  have ht'P : ∀ k, t' k ∈ P1 := fun k ↦ hP1g _ _ (htP k)
  have ht'j : ∀ k, IsHom j (t' k) := fun k ↦ isHom_hp _ _
  have hs'P : ∀ k, s' k ∈ P2 := fun k ↦ by
    simp only [s']; split_ifs
    · exact hP2g _ _ (hsP k)
    · exact zero_mem _
  have ht'off : ∀ k, SuppOff B2 (t' k) := fun k ↦ hP1 _ (ht'P k)
  have hs'off : ∀ k, SuppOff B2 (s' k) := fun k ↦ hP1 _ (hP21 (hs'P k))
  -- the boundary, modulo `A`
  set R := bd χ (a' + ∑ k, mulB B1 (w1 k) (t' k) + ∑ k, mulB B2 (w2 k) (s' k)) - bd χ a' -
    ∑ k, mulB B1 (bd χ (w1 k)) (t' k) -
    ∑ k, (mulB B2 (bd χ (w2 k)) (s' k) - mulB B1 (w1 k) (s' k)) with hR
  have hRA : R ∈ A := by
    refine sub_mem (sub_mem (sub_mem hza (hAc _ ha'A)) (sum_mem fun k _ ↦ hA1 k _ (ht'P k)))
      (sum_mem fun k _ ↦ hA2 k _ (hs'P k))
  have hR' : R = ∑ k, mulB B1 (w1 k) (bd χ (t' k) + s' k) +
      ∑ k, mulB B2 (w2 k) (bd χ (s' k)) := by
    rw [hR, map_add, map_add, map_sum, map_sum]
    simp only [bd_mulB χ (hw1B _).suppIn ((ht'off _).mono hB),
      bd_mulB χ (hw2B _).suppIn (hs'off _), map_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  have hTs : ∀ k, SuppOff B2 (bd χ (t' k) + s' k) := fun k ↦
    mem_offSp.mp (add_mem (show bd χ (t' k) ∈ offSp B2 from (ht'off k).bd_supp)
      (show s' k ∈ offSp B2 from hs'off k))
  -- extraction at `B₂`
  have h2 : ∀ k, bd χ (s' k) = 0 := by
    apply extract hw2 (fun k ↦ (hw2B k).suppIn) hW2' hd2 (fun k ↦ (hs'off k).bd_supp)
    have := hA3 R hRA
    rw [hR', map_add, map_sum, map_sum] at this
    simpa only [fullCut_mulB_small hB hne (hw1B _).suppIn (hTs _),
      fullCut_mulB (hw2B _), Finset.sum_const_zero, zero_add] using this
  -- extraction at `B₁`
  have h1 : ∀ k, bd χ (t' k) + s' k = 0 := by
    apply extract hw1 (fun k ↦ (hw1B k).suppIn) hW1' hd1 (fun k ↦ (hTs k).mono hB)
    have := hA4 R hRA
    rw [hR'] at this
    simpa only [h2, map_zero, Finset.sum_const_zero, add_zero, map_sum,
      exCut_mulB hB (hw1B _) (hTs _)] using this
  have hs't : ∀ k, s' k = bd χ (t' k) := fun k ↦ by
    funext m
    have := congrFun (h1 k) m
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at this
    exact this.symm
  choose y hyP hy using fun k ↦ hj (t' k) (ht'P k) (ht'j k) (hs't k ▸ hs'P k)
  refine ⟨∑ k, mulB B1 (w1 k) (y k) + ∑ k, mulB B2 (w2 k) (t' k - bd χ (y k)),
    add_mem (mem_sup_left (mem_sup_right ((mem_map₂_span_iff w1 P1 _).mpr ⟨y, hyP, rfl⟩)))
      (mem_sup_right ((mem_map₂_span_iff w2 P2 _).mpr ⟨_, hy, rfl⟩)), ?_⟩
  have hyoff : ∀ k, SuppOff B2 (y k) := fun k ↦ hP1 _ (hyP k)
  have hdoff : ∀ k, SuppOff B2 (t' k - bd χ (y k)) := fun k ↦ hP1 _ (hP21 (hy k))
  have e : a' + ∑ k, mulB B1 (w1 k) (t' k) + ∑ k, mulB B2 (w2 k) (s' k) -
      bd χ (∑ k, mulB B1 (w1 k) (y k) + ∑ k, mulB B2 (w2 k) (t' k - bd χ (y k))) =
      a' - ∑ k, mulB B1 (bd χ (w1 k)) (y k) -
      ∑ k, (mulB B2 (bd χ (w2 k)) (t' k - bd χ (y k)) - mulB B1 (w1 k) (t' k - bd χ (y k))) := by
    have e1 : ∀ k, bd χ (mulB B1 (w1 k) (y k)) =
        mulB B1 (bd χ (w1 k)) (y k) + mulB B1 (w1 k) (bd χ (y k)) :=
      fun k ↦ bd_mulB χ (hw1B k).suppIn ((hyoff k).mono hB)
    have e2 : ∀ k, bd χ (mulB B2 (w2 k) (t' k - bd χ (y k))) =
        mulB B2 (bd χ (w2 k)) (t' k - bd χ (y k)) + mulB B2 (w2 k) (s' k) := fun k ↦ by
      rw [bd_mulB χ (hw2B k).suppIn (hdoff k), map_sub (bd χ), bd_bd, sub_zero, hs't]
    rw [map_add, map_sum, map_sum]
    simp only [e1, e2]
    simp only [Finset.sum_add_distrib, map_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact sub_mem (sub_mem ha'A (sum_mem fun k _ ↦ hA1 k _ (hyP k)))
    (sum_mem fun k _ ↦ hA2 k _ (hy k))

theorem exactRel_cone_low {w1 w2 : ι → Ch F α} (hcard : B2.card = B1.card + 1)
    (hw1B : ∀ k, IsDsp B1 (w1 k)) (hw2B : ∀ k, IsDsp B2 (w2 k))
    {P1 P2 A : Submodule F (Ch F α)} (hAg : Graded A) {J : ℕ} (hJ : J < B1.card) :
    ExactRel χ (A ⊔ map₂ (mulB B1) (span F (Set.range w1)) P1 ⊔
      map₂ (mulB B2) (span F (Set.range w2)) P2) A J := by
  apply exactRel_of_le
  intro z hz hzj
  obtain ⟨at1, hat1, t2, ht2, rfl⟩ := mem_sup.mp hz
  obtain ⟨a, ha, t1, ht1, rfl⟩ := mem_sup.mp hat1
  obtain ⟨t, htP, rfl⟩ := (mem_map₂_span_iff w1 P1 t1).mp ht1
  obtain ⟨s, hsP, rfl⟩ := (mem_map₂_span_iff w2 P2 t2).mp ht2
  rw [← hzj.hp_eq, map_add, map_add, map_sum, map_sum]
  simp only [hp_mulB_low ((hw1B _).isHom) hJ, hp_mulB_low ((hw2B _).isHom) (by omega : J < B2.card),
    Finset.sum_const_zero, add_zero]
  exact hAg _ _ ha

/-- **Cone lemma**, as a bound. -/
theorem bound_cone (hB : B1 ⊆ B2) (hcard : B2.card = B1.card + 1)
    {w1 w2 : ι → Ch F α} (hw1 : LinearIndependent F w1) (hw2 : LinearIndependent F w2)
    (hw1B : ∀ k, IsDsp B1 (w1 k)) (hw2B : ∀ k, IsDsp B2 (w2 k))
    {W1' W2' : Submodule F (Ch F α)} (hW1' : ∀ T ∈ W1', SuppIn B1 T)
    (hW2' : ∀ T ∈ W2', SuppIn B2 T)
    (hd1 : Disjoint (span F (Set.range w1)) W1') (hd2 : Disjoint (span F (Set.range w2)) W2')
    {P1 P2 A : Submodule F (Ch F α)} (hP1 : ∀ T ∈ P1, SuppOff B2 T) (hP21 : P2 ≤ P1)
    (hP1g : Graded P1) (hP2g : Graded P2) (hAg : Graded A) (hAc : IsSubcx χ A)
    (hA1 : ∀ k, ∀ T ∈ P1, mulB B1 (bd χ (w1 k)) T ∈ A)
    (hA2 : ∀ k, ∀ T ∈ P2, mulB B2 (bd χ (w2 k)) T - mulB B1 (w1 k) T ∈ A)
    (hA3 : ∀ T ∈ A, cut (fun m ↦ B2 ⊆ sel m) T ∈ map₂ (mulB B2) W2' ⊤)
    (hA4 : ∀ T ∈ A, cut (fun m ↦ sel m ∩ B2 = B1) T ∈ map₂ (mulB B1) W1' ⊤)
    {c : ℕ} (hc : Bound χ P1 P2 c) :
    Bound χ (A ⊔ map₂ (mulB B1) (span F (Set.range w1)) P1 ⊔
      map₂ (mulB B2) (span F (Set.range w2)) P2) A (c + 6 * B1.card) := by
  intro J hJ
  by_cases hJB : J < B1.card
  · exact exactRel_cone_low hcard hw1B hw2B hAg hJB
  · obtain ⟨j, rfl⟩ : ∃ j, J = j + B1.card := ⟨J - B1.card, by omega⟩
    exact exactRel_cone hB hcard hw1 hw2 hw1B hw2B hW1' hW2' hd1 hd2 hP1 hP21 hP1g hP2g hAg hAc
      hA1 hA2 hA3 hA4 (hc j (by omega))

end Block

end CompatibleDecompositions
end GraphPuzzles
