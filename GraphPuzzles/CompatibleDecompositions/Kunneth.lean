module

public import GraphPuzzles.CompatibleDecompositions.Ambient
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# The Künneth lower bound

For graded subcomplexes `Y` (living on a set `B` of positions) and `Z` (avoiding `B`), the
product complex `Y ⊗ Z = map₂ (mulB B) Y Z` satisfies `μ(Y ⊗ Z) ≥ μ(Y) + μ(Z)`
(the inequality of the Künneth formula used in Sections 3 and 6 of the paper).

The proof uses contracting homotopies: if `H_j(Y) = 0` for `j < k`, there is a linear map `h`
of degree `+1` preserving `Y` with `∂h + h∂ = id` on `Y_j` for `j < k` (`exists_homotopy`).
The operator `h ⊗ 1` (`tensOp B h`) satisfies the same identity on `Y_j ⊗ Z`, in characteristic
`2` without signs.  A cycle `z` of degree `n < k + l` of `Y ⊗ Z` is homologous to
`π z = z - ∂(h ⊗ 1) z`, which only has components `Y_d ⊗ Z_e` with `d ≥ k`, hence `e < l`;
there `1 ⊗ g` (`g` a homotopy of `Z`) contracts it.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Homogeneous chains as a submodule -/

/-- The chains of degree `j`. -/
def degSp (j : ℕ) : Submodule F (Ch F α) where
  carrier := {T | IsHom j T}
  add_mem' {S T} hS hT m h := by
    by_cases hS' : S m = 0
    · exact hT m (by simpa [hS'] using h)
    · exact hS m hS'
  zero_mem' m h := absurd rfl h
  smul_mem' c T hT m h := hT m (fun h' ↦ h (by simp [h']))

theorem mem_degSp {j : ℕ} {T : Ch F α} : T ∈ (degSp j : Submodule F (Ch F α)) ↔ IsHom j T :=
  Iff.rfl

theorem IsHom.zero (j : ℕ) : IsHom j (0 : Ch F α) := fun _ h ↦ absurd rfl h

theorem deg_le_card (m : Idx α) : deg m ≤ Fintype.card α := by
  rw [deg]; exact card_le_univ _

/-- Every chain is the sum of its homogeneous parts. -/
theorem sum_hp (T : Ch F α) : ∑ j ∈ range (Fintype.card α + 1), hp j T = T := by
  funext m
  rw [Finset.sum_apply]
  simp only [hp_apply]
  rw [Finset.sum_ite_eq]
  rw [ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (deg_le_card m)))]

theorem IsHom.hp_self {j : ℕ} {T : Ch F α} (h : IsHom j T) : hp j T = T := h.hp_eq

/-! ### Sections of surjections -/

/-- A linear section of a surjection between subspaces, extended to the whole space. -/
theorem exists_section (f : Ch F α →ₗ[F] Ch F α) (A Bs : Submodule F (Ch F α))
    (hsurj : ∀ b ∈ Bs, ∃ a ∈ A, f a = b) :
    ∃ s : Ch F α →ₗ[F] Ch F α, ∀ b ∈ Bs, s b ∈ A ∧ f (s b) = b := by
  set A' : Submodule F (Ch F α) := A ⊓ Bs.comap f
  let f' : A' →ₗ[F] Bs := (f.comp A'.subtype).codRestrict Bs (fun x ↦ (mem_inf.mp x.2).2)
  have hf' : LinearMap.range f' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨b, hb⟩ -
    obtain ⟨a, ha, rfl⟩ := hsurj b hb
    exact ⟨⟨a, mem_inf.mpr ⟨ha, hb⟩⟩, rfl⟩
  obtain ⟨g, hg⟩ := f'.exists_rightInverse_of_surjective hf'
  obtain ⟨s, hs⟩ := LinearMap.exists_extend (A'.subtype.comp g)
  refine ⟨s, fun b hb ↦ ?_⟩
  have e : s b = ((g ⟨b, hb⟩ : A') : Ch F α) := by
    have := congrArg (fun φ ↦ φ ⟨b, hb⟩) hs
    simpa using this
  rw [e]
  refine ⟨(mem_inf.mp (g ⟨b, hb⟩).2).1, ?_⟩
  have := congrArg (fun φ ↦ ((φ ⟨b, hb⟩ : Bs) : Ch F α)) hg
  exact this

/-! ### Contracting homotopies in low degrees -/

variable [CharP F 2] (χ : Fnl F α)

/-- If `H_j(Y) = 0` for `j < k`, there is a homotopy `h` of degree `+1` preserving `Y` with
`∂h + h∂ = id` on the homogeneous chains of `Y` of degree `< k`. -/
theorem exists_homotopy {Y : Submodule F (Ch F α)} (hYg : Graded Y) (hYc : IsSubcx χ Y) :
    ∀ k : ℕ, (∀ j < k, ExactRel χ Y ⊥ j) →
    ∃ h : Ch F α →ₗ[F] Ch F α, (∀ y ∈ Y, h y ∈ Y) ∧ (∀ j T, h (hp j T) = hp (j + 1) (h T)) ∧
      (∀ j, k ≤ j → ∀ T, h (hp j T) = 0) ∧
      ∀ j < k, ∀ y ∈ Y, IsHom j y → bd χ (h y) + h (bd χ y) = y := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, fun _ _ ↦ zero_mem _, fun j T ↦ by simp, fun _ _ _ ↦ rfl, fun j hj ↦ ?_⟩
    omega
  | succ k ih =>
    intro hex
    obtain ⟨h, h1, h2, h3, h4⟩ := ih fun j hj ↦ hex j (by omega)
    -- the degree-`k` cycles of `Y` and a section of `∂` over them
    set Zc : Submodule F (Ch F α) := Y ⊓ degSp k ⊓ LinearMap.ker (bd χ) with hZc
    obtain ⟨s, hs⟩ := exists_section (bd χ) (Y ⊓ degSp (k + 1)) Zc (by
      intro b hb
      obtain ⟨⟨hbY, hbk⟩, hb0⟩ := mem_inf.mp hb |>.imp_left mem_inf.mp
      obtain ⟨y, hy, hby⟩ := hex k (by omega) b hbY hbk (by
        rw [mem_bot]; exact LinearMap.mem_ker.mp hb0)
      rw [mem_bot, sub_eq_zero] at hby
      refine ⟨hp (k + 1) y, mem_inf.mpr ⟨hYg _ _ hy, isHom_hp _ _⟩, ?_⟩
      rw [bd_hp, ← hby, (show IsHom k b from hbk).hp_eq])
    -- the new component of the homotopy
    set g : Ch F α →ₗ[F] Ch F α :=
      hp (k + 1) ∘ₗ s ∘ₗ (hp k - h ∘ₗ bd χ ∘ₗ hp k) with hg
    have hg_apply : ∀ T, g T = hp (k + 1) (s (hp k T - h (bd χ (hp k T)))) := fun T ↦ rfl
    -- the argument of `s` is a degree-`k` cycle of `Y`
    have hx : ∀ y ∈ Y, hp k y - h (bd χ (hp k y)) ∈ Zc := by
      intro y hy
      have hyk : hp k y ∈ Y := hYg _ _ hy
      refine mem_inf.mpr ⟨mem_inf.mpr ⟨sub_mem hyk (h1 _ (hYc _ hyk)), ?_⟩, ?_⟩
      · rw [mem_degSp]
        refine fun m hm ↦ ?_
        cases k with
        | zero =>
          rw [bd_hp_zero, map_zero, sub_zero] at hm
          exact isHom_hp 0 y m hm
        | succ k' =>
          have e : hp (k' + 1) y - h (bd χ (hp (k' + 1) y)) = hp (k' + 1) (y - h (bd χ y)) := by
            rw [bd_hp, h2, map_sub]
          rw [e] at hm
          exact isHom_hp _ _ m hm
      · rw [LinearMap.mem_ker, map_sub]
        cases k with
        | zero => rw [bd_hp_zero, map_zero, map_zero, sub_zero]
        | succ k' =>
          have hb : bd χ (hp (k' + 1) y) ∈ Y := hYc _ hyk
          have hbh : IsHom k' (bd χ (hp (k' + 1) y)) := (isHom_hp _ _).bd_hom
          have := h4 k' (by omega) _ hb hbh
          rw [bd_bd, map_zero, add_zero] at this
          rw [this, sub_self]
    have hsx : ∀ y ∈ Y, s (hp k y - h (bd χ (hp k y))) ∈ Y ∧
        IsHom (k + 1) (s (hp k y - h (bd χ (hp k y)))) ∧
        bd χ (s (hp k y - h (bd χ (hp k y)))) = hp k y - h (bd χ (hp k y)) := by
      intro y hy
      obtain ⟨hmem, hbd⟩ := hs _ (hx y hy)
      exact ⟨(mem_inf.mp hmem).1, (mem_inf.mp hmem).2, hbd⟩
    have hg_hp : ∀ j T, j ≠ k → g (hp j T) = 0 := by
      intro j T hj
      rw [hg_apply, hp_hp_of_ne (Ne.symm hj), map_zero, map_zero, sub_zero, map_zero, map_zero]
    have hg_hpk : ∀ T, g (hp k T) = g T := by
      intro T
      rw [hg_apply, hg_apply]
      have : hp k (hp k T) = hp k T := (isHom_hp _ _).hp_eq
      rw [this]
    refine ⟨h + g, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [LinearMap.add_apply, hg_apply]
      refine add_mem (h1 y hy) ?_
      rw [(hsx y hy).2.1.hp_eq]
      exact (hsx y hy).1
    · intro j T
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add, h2]
      congr 1
      by_cases hj : j = k
      · subst hj
        rw [hg_hpk, hg_apply, (isHom_hp _ _).hp_eq]
      · rw [hg_hp j T hj, hg_apply, hp_hp_of_ne (by omega)]
    · intro j hj T
      rw [LinearMap.add_apply, h3 j (by omega), hg_hp j T (by omega), add_zero]
    · intro j hj y hy hyj
      simp only [LinearMap.add_apply, map_add]
      by_cases hjk : j = k
      · subst hjk
        have hhy : h y = 0 := by rw [← hyj.hp_eq, h3 j le_rfl]
        have hgb : g (bd χ y) = 0 := by
          cases j with
          | zero => rw [hyj.bd_zero, map_zero]
          | succ j' =>
            rw [← (hyj.bd_hom (χ := χ)).hp_eq, hg_hp j' _ (by omega)]
        rw [hhy, hgb, map_zero, zero_add, add_zero, hg_apply, (hsx y hy).2.1.hp_eq,
          (hsx y hy).2.2, hyj.hp_eq]
        abel
      · have hgy : g y = 0 := by rw [← hyj.hp_eq, hg_hp j _ hjk]
        have hgb : g (bd χ y) = 0 := by
          cases j with
          | zero => rw [hyj.bd_zero, map_zero]
          | succ j' =>
            rw [← (hyj.bd_hom (χ := χ)).hp_eq, hg_hp j' _ (by omega)]
        rw [hgy, hgb, map_zero, add_zero, add_zero]
        exact h4 j (by omega) y hy hyj

/-! ### The operator `ℓ ⊗ 1` -/

/-- `ℓ ⊗ 1`: apply `ℓ` to the `B`-part of a chain. -/
def tensOp (B : Finset α) (ℓ : Ch F α →ₗ[F] Ch F α) : Ch F α →ₗ[F] Ch F α where
  toFun T m := ℓ (sliceB B (restrN B m) T) (restr B m)
  map_add' T S := by funext m; simp only [map_add, Pi.add_apply]
  map_smul' c T := by
    funext m; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem restrN_restrN (B : Finset α) (m : Idx α) : restrN B (restrN B m) = restrN B m := by
  funext i; by_cases hi : i ∈ B <;> simp [restrN, hi]

theorem tensOp_mulB {B : Finset α} (ℓ : Ch F α →ₗ[F] Ch F α) {S : Ch F α} (hS : SuppIn B S)
    (T : Ch F α) : tensOp B ℓ (mulB B S T) = mulB B (ℓ S) T := by
  funext m
  simp only [tensOp, LinearMap.coe_mk, AddHom.coe_mk, mulB_apply]
  rw [sliceB_mulB _ hS, restrN_restrN, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `mulB B S T = mulB Bᶜ T S`. -/
theorem mulB_comm_compl (B : Finset α) (S T : Ch F α) : mulB B S T = mulB Bᶜ T S := by
  funext m
  simp only [mulB_apply]
  have h1 : restr Bᶜ m = restrN B m := by
    funext i; by_cases hi : i ∈ B <;> simp [restr, restrN, hi]
  have h2 : restrN Bᶜ m = restr B m := by
    funext i; by_cases hi : i ∈ B <;> simp [restr, restrN, hi]
  rw [h1, h2, mul_comm]

theorem suppIn_iff_suppOff_compl {B : Finset α} {T : Ch F α} : SuppIn B T ↔ SuppOff Bᶜ T := by
  constructor
  · intro h m hm i hi; exact h m hm i (Finset.mem_compl.mp hi)
  · intro h m hm i hi; exact h m hm i (Finset.mem_compl.mpr hi)

theorem suppOff_iff_suppIn_compl {B : Finset α} {T : Ch F α} : SuppOff B T ↔ SuppIn Bᶜ T := by
  constructor
  · intro h m hm i hi; exact h m hm i (by simpa using hi)
  · intro h m hm i hi; exact h m hm i (by simpa using hi)

/-- The homotopy identity passes to `ℓ ⊗ 1` (characteristic `2`: no signs). -/
theorem homotopy_mulB {B : Finset α} (ℓ : Ch F α →ₗ[F] Ch F α) {y w : Ch F α}
    (hy : SuppIn B y) (hℓy : SuppIn B (ℓ y)) (hw : SuppOff B w) :
    bd χ (tensOp B ℓ (mulB B y w)) + tensOp B ℓ (bd χ (mulB B y w)) =
      mulB B (bd χ (ℓ y) + ℓ (bd χ y)) w := by
  rw [tensOp_mulB ℓ hy, bd_mulB χ hℓy hw, bd_mulB χ hy hw, map_add, tensOp_mulB ℓ hy.bd_supp,
    tensOp_mulB ℓ hy, map_add, LinearMap.add_apply]
  have : ∀ x : Ch F α, x + x = 0 := fun x ↦ by funext m; exact CharTwo.add_self_eq_zero (x m)
  have e := this (mulB B (ℓ y) (bd χ w))
  calc mulB B (bd χ (ℓ y)) w + mulB B (ℓ y) (bd χ w) +
        (mulB B (ℓ (bd χ y)) w + mulB B (ℓ y) (bd χ w))
      = mulB B (bd χ (ℓ y)) w + mulB B (ℓ (bd χ y)) w +
        (mulB B (ℓ y) (bd χ w) + mulB B (ℓ y) (bd χ w)) := by abel
    _ = _ := by rw [e, add_zero]

/-! ### Bigraded pieces of a product -/

/-- The part of the product `Y ⊗ Z` of bidegree `(d, e)`. -/
def biPiece (B : Finset α) (Y Z : Submodule F (Ch F α)) (d e : ℕ) : Submodule F (Ch F α) :=
  map₂ (mulB B) (Y ⊓ degSp d) (Z ⊓ degSp e)

/-- The projection onto `B`-degree `d`. -/
abbrev hpB (B : Finset α) (d : ℕ) : Ch F α →ₗ[F] Ch F α := cut fun m ↦ deg (restr B m) = d

theorem hpB_mulB (B : Finset α) (d : ℕ) (S T : Ch F α) :
    hpB B d (mulB B S T) = mulB B (hp d S) T := by
  funext m
  rw [cut_apply, mulB_apply, mulB_apply, hp_apply]
  split_ifs <;> simp

theorem sum_hpB (B : Finset α) (T : Ch F α) :
    ∑ d ∈ range (Fintype.card α + 1), hpB B d T = T := by
  funext m
  rw [Finset.sum_apply]
  simp only [cut_apply]
  rw [Finset.sum_ite_eq]
  rw [ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (deg_le_card _)))]

/-- The `(d, e)`-projection maps `Y ⊗ Z` into its bidegree-`(d, e)` piece. -/
theorem bi_proj_mem {B : Finset α} {Y Z : Submodule F (Ch F α)} (hYg : Graded Y)
    (hZg : Graded Z) (d e : ℕ) {T : Ch F α} (hT : T ∈ map₂ (mulB B) Y Z) :
    hpB B d (hpB Bᶜ e T) ∈ biPiece B Y Z d e := by
  have : map₂ (mulB B) Y Z ≤ (biPiece B Y Z d e).comap (hpB B d ∘ₗ hpB Bᶜ e) := by
    rw [map₂_le]
    intro y hy w hw
    rw [mem_comap, LinearMap.comp_apply, mulB_comm_compl B y w, hpB_mulB, ← mulB_comm_compl,
      hpB_mulB]
    exact apply_mem_map₂ _ (mem_inf.mpr ⟨hYg _ _ hy, isHom_hp _ _⟩)
      (mem_inf.mpr ⟨hZg _ _ hw, isHom_hp _ _⟩)
  exact this hT

theorem bi_proj_zero {B : Finset α} {n d e : ℕ} (hde : d + e ≠ n) {T : Ch F α}
    (hT : IsHom n T) : hpB B d (hpB Bᶜ e T) = 0 := by
  funext m
  rw [cut_apply, cut_apply, Pi.zero_apply]
  split_ifs with h1 h2
  · by_contra hne
    have hd := hT m hne
    have := deg_restr_add B m
    have h3 : restr Bᶜ m = restrN B m := by
      funext i; by_cases hi : i ∈ B <;> simp [restr, restrN, hi]
    rw [h3] at h2
    omega
  · rfl
  · rfl

theorem sum_bi_proj (B : Finset α) (T : Ch F α) :
    ∑ d ∈ range (Fintype.card α + 1), ∑ e ∈ range (Fintype.card α + 1),
      hpB B d (hpB Bᶜ e T) = T := by
  conv_rhs => rw [← sum_hpB Bᶜ T]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  exact sum_hpB B _

/-! ### Gradedness and the Leibniz rule for products -/

theorem graded_map₂' {B : Finset α} {Y Z : Submodule F (Ch F α)} (hYg : Graded Y)
    (hZg : Graded Z) : Graded (map₂ (mulB B) Y Z) := by
  intro j T hT
  have : map₂ (mulB B) Y Z ≤ (map₂ (mulB B) Y Z).comap (hp j) := by
    rw [map₂_le]
    intro y hy w hw
    rw [mem_comap, ← sum_hp y, map_sum, LinearMap.sum_apply, map_sum]
    refine sum_mem fun d _ ↦ ?_
    rw [hp_mulB' (isHom_hp d y)]
    refine apply_mem_map₂ _ (hYg _ _ hy) ?_
    split_ifs
    · exact hZg _ _ hw
    · exact zero_mem _
  exact this hT

theorem isSubcx_map₂ {B : Finset α} {Y Z : Submodule F (Ch F α)} (hYB : Y ≤ inSp B)
    (hZB : Z ≤ offSp B) (hYc : IsSubcx χ Y) (hZc : IsSubcx χ Z) :
    IsSubcx χ (map₂ (mulB B) Y Z) := by
  intro T hT
  have : map₂ (mulB B) Y Z ≤ (map₂ (mulB B) Y Z).comap (bd χ) := by
    rw [map₂_le]
    intro y hy w hw
    rw [mem_comap, bd_mulB χ (hYB hy) (hZB hw)]
    exact add_mem (apply_mem_map₂ _ (hYc y hy) hw) (apply_mem_map₂ _ hy (hZc w hw))
  exact this hT

/-! ### The Künneth lower bound -/

/-- **Künneth lower bound.**  If `H_j(Y) = 0` for `j < k` and `H_j(Z) = 0` for `j < l`, then
`H_n(Y ⊗ Z) = 0` for `n < k + l`. -/
theorem kunneth {B : Finset α} {Y Z : Submodule F (Ch F α)} (hYB : Y ≤ inSp B)
    (hZB : Z ≤ offSp B) (hYg : Graded Y) (hZg : Graded Z) (hYc : IsSubcx χ Y)
    (hZc : IsSubcx χ Z) {k l : ℕ} (hY : ∀ j < k, ExactRel χ Y ⊥ j)
    (hZ : ∀ j < l, ExactRel χ Z ⊥ j) : ∀ n < k + l, ExactRel χ (map₂ (mulB B) Y Z) ⊥ n := by
  obtain ⟨h, h1, h2, -, h4⟩ := exists_homotopy χ hYg hYc k hY
  obtain ⟨g, g1, g2, -, g4⟩ := exists_homotopy χ hZg hZc l hZ
  set V := map₂ (mulB B) Y Z with hV
  set H := tensOp B h
  set H' := tensOp Bᶜ g
  -- degrees of the homotopies
  have hdeg : ∀ (ℓ : Ch F α →ₗ[F] Ch F α), (∀ j T, ℓ (hp j T) = hp (j + 1) (ℓ T)) →
      ∀ j y, IsHom j y → IsHom (j + 1) (ℓ y) := by
    intro ℓ hℓ j y hy
    rw [← hy.hp_eq, hℓ]; exact isHom_hp _ _
  have hYoff : ∀ y ∈ Y, SuppIn B y := fun y hy ↦ hYB hy
  have hZoff : ∀ w ∈ Z, SuppOff B w := fun w hw ↦ hZB hw
  -- `H` and `H'` preserve `V`
  have hHV : ∀ T ∈ V, H T ∈ V := by
    intro T hT
    have : V ≤ V.comap H := by
      rw [hV, map₂_le]
      intro y hy w hw
      rw [mem_comap, tensOp_mulB h (hYoff y hy)]
      exact apply_mem_map₂ _ (h1 y hy) hw
    exact this hT
  have hH'V : ∀ T ∈ V, H' T ∈ V := by
    intro T hT
    have : V ≤ V.comap H' := by
      rw [hV, map₂_le]
      intro y hy w hw
      rw [mem_comap, mulB_comm_compl, tensOp_mulB g (suppOff_iff_suppIn_compl.mp (hZoff w hw)),
        ← mulB_comm_compl]
      exact apply_mem_map₂ _ hy (g1 w hw)
    exact this hT
  have hVc : IsSubcx χ V := isSubcx_map₂ χ hYB hZB hYc hZc
  -- `π = id - ∂H - H∂`
  set π : Ch F α →ₗ[F] Ch F α := LinearMap.id - bd χ ∘ₗ H - H ∘ₗ bd χ with hπ
  have hπ_piece : ∀ d e, ∀ T ∈ biPiece B Y Z d e,
      (d < k → π T = 0) ∧ π T ∈ biPiece B Y Z d e := by
    intro d e T hT
    have hle : biPiece B Y Z d e ≤ ((if d < k then ⊥ else ⊤) ⊓ biPiece B Y Z d e).comap π := by
      rw [biPiece, map₂_le]
      intro y hy w hw
      obtain ⟨hyY, hyd⟩ := mem_inf.mp hy
      obtain ⟨hwZ, hwe⟩ := mem_inf.mp hw
      have key : π (mulB B y w) = mulB B (y - (bd χ (h y) + h (bd χ y))) w := by
        have := homotopy_mulB χ h (hYoff y hyY) (hYoff _ (h1 y hyY)) (hZoff w hwZ)
        rw [hπ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, sub_sub, this, map_sub,
          LinearMap.sub_apply]
      rw [mem_comap, key]
      refine mem_inf.mpr ⟨?_, ?_⟩
      · split_ifs with hdk
        · rw [h4 d hdk y hyY hyd, sub_self, map_zero, LinearMap.zero_apply]; exact zero_mem _
        · trivial
      · refine apply_mem_map₂ _ (mem_inf.mpr ⟨?_, ?_⟩) hw
        · exact sub_mem hyY (add_mem (hYc _ (h1 y hyY)) (h1 _ (hYc y hyY)))
        · refine (show _ ∈ (degSp d : Submodule F (Ch F α)) from ?_)
          refine sub_mem hyd (add_mem ?_ ?_)
          · exact (hdeg h h2 d y hyd).bd_hom
          · cases d with
            | zero => rw [hyd.bd_zero, map_zero]; exact zero_mem _
            | succ d' => exact hdeg h h2 d' _ (hyd.bd_hom)
    have := hle hT
    rw [mem_comap] at this
    obtain ⟨h1', h2'⟩ := mem_inf.mp this
    refine ⟨fun hdk ↦ ?_, h2'⟩
    rw [ite_eq_left hdk] at h1'
    exact (mem_bot F).mp h1'
  -- `∂H' + H'∂ = id` on the pieces of `Z`-degree `< l`
  have hH'_piece : ∀ d e, e < l → ∀ T ∈ biPiece B Y Z d e,
      bd χ (H' T) + H' (bd χ T) = T := by
    intro d e he T hT
    have hle : biPiece B Y Z d e ≤
        LinearMap.ker (bd χ ∘ₗ H' + H' ∘ₗ bd χ - LinearMap.id) := by
      rw [biPiece, map₂_le]
      intro y hy w hw
      obtain ⟨hyY, -⟩ := mem_inf.mp hy
      obtain ⟨hwZ, hwe⟩ := mem_inf.mp hw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.id_apply, mulB_comm_compl B y w]
      have hwin : SuppIn Bᶜ w := suppOff_iff_suppIn_compl.mp (hZoff w hwZ)
      have hgw : SuppIn Bᶜ (g w) := suppOff_iff_suppIn_compl.mp (hZoff _ (g1 w hwZ))
      have hyoff : SuppOff Bᶜ y := suppIn_iff_suppOff_compl.mp (hYoff y hyY)
      rw [homotopy_mulB χ g hwin hgw hyoff, g4 e he w hwZ hwe, sub_self]
    have := hle hT
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.id_apply, sub_eq_zero] at this
    exact this
  -- the main argument
  intro n hn z hz hzn hbz
  rw [mem_bot] at hbz
  set N := Fintype.card α + 1
  have hdecomp := sum_bi_proj B z
  -- `π z` is a sum of pieces of `Z`-degree `< l`
  have hπz : bd χ (H' (π z)) + H' (bd χ (π z)) = π z := by
    conv_rhs => rw [← hdecomp]
    conv_lhs => rw [← hdecomp]
    simp only [map_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    by_cases hde : d + e = n
    · by_cases hdk : d < k
      · rw [(hπ_piece d e _ (bi_proj_mem hYg hZg d e hz)).1 hdk, map_zero, map_zero, map_zero,
          add_zero]
      · exact hH'_piece d e (by omega) _ (hπ_piece d e _ (bi_proj_mem hYg hZg d e hz)).2
    · rw [bi_proj_zero hde hzn]; simp
  have hbπ : bd χ (π z) = 0 := by
    rw [hπ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, map_sub, map_sub, bd_bd, hbz, map_zero, map_zero, sub_zero,
      sub_zero]
  rw [hbπ, map_zero, add_zero] at hπz
  have hπV : π z ∈ V := by
    rw [hπ, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    exact sub_mem (sub_mem hz (hVc _ (hHV z hz))) (hHV _ (hVc z hz))
  refine ⟨H z + H' (π z), add_mem (hHV z hz) (hH'V _ hπV), ?_⟩
  rw [mem_bot, map_add, hπz]
  have : π z = z - bd χ (H z) - H (bd χ z) := by
    rw [hπ]; rfl
  rw [this, hbz, map_zero, sub_zero]
  abel

/-- The Künneth lower bound in the form `6μ(Y ⊗ Z) ≥ c₁ + c₂`. -/
theorem bound_tensor {B : Finset α} {Y Z : Submodule F (Ch F α)} (hYB : Y ≤ inSp B)
    (hZB : Z ≤ offSp B) (hYg : Graded Y) (hZg : Graded Z) (hYc : IsSubcx χ Y)
    (hZc : IsSubcx χ Z) {a b : ℕ} (hY : Bound χ Y ⊥ a) (hZ : Bound χ Z ⊥ b) :
    Bound χ (map₂ (mulB B) Y Z) ⊥ (a + b) := by
  intro n hn
  apply kunneth χ hYB hZB hYg hZg hYc hZc (k := (a + 5) / 6) (l := (b + 5) / 6)
    (fun j hj ↦ hY j (by omega)) (fun j hj ↦ hZ j (by omega))
  omega

end CompatibleDecompositions
end GraphPuzzles
