module

public import GraphPuzzles.CompatibleDecompositions.AlignedAlg
public import GraphPuzzles.CompatibleDecompositions.Wedges
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Products of vectors and the complex `X'` of an odd cycle (Sections 4 and 5)

* `vw I v` is the product `⋀_{i ∈ I} v_i` of arbitrary vectors `v_i ∈ D_i`; the wedge of a face
  is `wedge I p = vw I (pc ∘ p)`.  It is multilinear (`vw_update_add`, `vw_update_smul`) and
  `∂(⋀ v_i) = ∑_i χ_i(v_i) ⋀_{j ≠ i} v_j` (`bd_vw`).
* `Cfg3OK adj V I p`: rule (i) of Definition 2.2, runs of length at most `3`, at most one triple
  (equivalently, at most one selected position with two selected neighbours), and
  `oddSp adj V = X'_{≤ m+1}` (`2|I| ≤ n + 1`), the local complex `𝒞_C` of an odd cycle of length
  `n = 2m+1`.  These are the faces of Section 4 written with a centre condition; `oddSp` is
  contained in `CompatibleDecompositions.oddSp adj V m` of `OddWeights.lean`
  (`Aligned.oddSp_le` in `AlignedFinal.lean`), which is what the final statements use.
* `CycLabel adj V n`: a cyclic labelling `ZMod n → α` of a cycle; products along the labelling
  are `vz e S v`.  `vz_mem_oddSp` gives membership in `𝒞_C` from a check on `ZMod n`
  (`ZFace`), `vz_mem_of_free` expands arbitrary vectors at chosen positions into palettes.
* `transfer`: the transfer identity (4.1) for equal functionals.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions
namespace Aligned

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Products of vectors -/

/-- The product `⋀_{i ∈ I} v_i` of the vectors `v i ∈ D_i` at the positions of `I`. -/
def vw (I : Finset α) (v : α → Fin 3 → F) : Ch F α := fun m ↦
  if sel m = I then ∏ i ∈ I, (m i).elim 0 (v i) else 0

theorem wedge_eq_vw (I : Finset α) (p : α → Palette) :
    wedge (F := F) I p = vw I (fun i ↦ pc (p i)) := rfl

theorem vw_isDsp (I : Finset α) (v : α → Fin 3 → F) : IsDsp I (vw I v) := by
  intro m hm
  simp only [vw] at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

theorem vw_congr {I : Finset α} {v w : α → Fin 3 → F} (h : ∀ i ∈ I, v i = w i) :
    vw I v = vw I w := by
  funext m
  simp only [vw]
  split_ifs
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [h i hi]
  · rfl

theorem vw_update_add {I : Finset α} {i : α} (hi : i ∈ I) (v : α → Fin 3 → F)
    (x y : Fin 3 → F) :
    vw I (Function.update v i (x + y)) = vw I (Function.update v i x) +
      vw I (Function.update v i y) := by
  funext m
  simp only [vw, Pi.add_apply]
  split_ifs with h
  · rw [← Finset.mul_prod_erase I _ hi, ← Finset.mul_prod_erase I _ hi,
      ← Finset.mul_prod_erase I _ hi]
    have he : ∀ w : Fin 3 → F, ∏ j ∈ I.erase i, (m j).elim 0 (Function.update v i w j) =
        ∏ j ∈ I.erase i, (m j).elim 0 (v j) := fun w ↦
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he, he, he, ← add_mul]
    congr 1
    simp only [Function.update_self]
    cases m i <;> simp
  · simp

theorem vw_update_smul {I : Finset α} {i : α} (hi : i ∈ I) (v : α → Fin 3 → F) (t : F)
    (x : Fin 3 → F) :
    vw I (Function.update v i (t • x)) = t • vw I (Function.update v i x) := by
  funext m
  simp only [vw, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [← Finset.mul_prod_erase I _ hi, ← Finset.mul_prod_erase I _ hi, ← mul_assoc]
    have he : ∀ w : Fin 3 → F, ∏ j ∈ I.erase i, (m j).elim 0 (Function.update v i w j) =
        ∏ j ∈ I.erase i, (m j).elim 0 (v j) := fun w ↦
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he, he]
    congr 1
    simp only [Function.update_self]
    cases m i <;> simp
  · simp

/-- The slot map `x ↦ ⋀(v with x at i)`, linear for `i ∈ I`. -/
def vwLin {I : Finset α} {i : α} (hi : i ∈ I) (v : α → Fin 3 → F) :
    (Fin 3 → F) →ₗ[F] Ch F α where
  toFun x := vw I (Function.update v i x)
  map_add' x y := vw_update_add hi v x y
  map_smul' t x := vw_update_smul hi v t x

theorem vwLin_apply {I : Finset α} {i : α} (hi : i ∈ I) (v : α → Fin 3 → F) (x : Fin 3 → F) :
    vwLin hi v x = vw I (Function.update v i x) := rfl

theorem vw_eq_update {I : Finset α} {i : α} (v : α → Fin 3 → F) :
    vw I v = vw I (Function.update v i (v i)) := by
  rw [Function.update_eq_self]

/-- The contraction differential of a product of vectors. -/
theorem bd_vw (χ : Fnl F α) (I : Finset α) (v : α → Fin 3 → F) :
    bd χ (vw I v) = ∑ i ∈ I, ev (χ i) (v i) • vw (I.erase i) v := by
  funext m
  rw [bd_apply, Finset.sum_apply]
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hmx : m x = none
    · rw [ite_eq_left hmx]
      have hxs : x ∉ sel m := notMem_sel.mpr hmx
      have hcond : insert x (sel m) = I ↔ sel m = I.erase x := by
        constructor
        · rintro h; rw [← h, Finset.erase_insert hxs]
        · rintro h; rw [h, Finset.insert_erase hx]
      simp only [vw, sel_update_some]
      by_cases hc : sel m = I.erase x
      · simp only [hcond.mpr hc, ite_true, ite_eq_left hc]
        have hprod : ∀ a : Fin 3, ∏ i ∈ I, (Function.update m x (some a) i).elim 0 (v i) =
            v x a * ∏ i ∈ I.erase x, (m i).elim 0 (v i) := by
          intro a
          rw [← Finset.mul_prod_erase I _ hx]
          simp only [Function.update_self, Option.elim_some]
          congr 1
          exact Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [hprod, ev, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      · have hc' : ¬ insert x (sel m) = I := fun h ↦ hc (hcond.mp h)
        simp only [hc', ite_false, ite_eq_right hc]
        simp
    · rw [ite_eq_right hmx]
      simp only [vw]
      rw [ite_eq_right, mul_zero]
      intro h
      have : x ∈ sel m := mem_sel.mpr hmx
      rw [h] at this
      simp at this
  · intro x _ hx
    split_ifs with hmx
    · apply Finset.sum_eq_zero
      intro a _
      simp only [vw, sel_update_some]
      rw [ite_eq_right, mul_zero]
      intro h
      apply hx
      rw [← h]
      exact Finset.mem_insert_self x _
    · rfl

theorem vw_empty (v : α → Fin 3 → F) : vw ∅ v = one := by
  funext m
  simp only [vw, one, Finset.prod_empty, sel_eq_empty_iff]

/-! ### The complexes `X'` and `𝒞_C` of an odd cycle -/

/-- A selected position with two distinct selected neighbours (the middle of a triple). -/
def IsCentre (adj : α → α → Prop) (I : Finset α) (b : α) : Prop :=
  ∃ a ∈ I, ∃ c ∈ I, a ≠ c ∧ adj b a ∧ adj b c

/-- The configurations of `X'`: rule (i), runs of length at most `3`, at most one triple. -/
structure Cfg3OK (adj : α → α → Prop) (V I : Finset α) (p : α → Palette) : Prop where
  sub : I ⊆ V
  compl : ∀ i ∈ I, ∀ j ∈ I, adj i j → p j = (p i).compl
  centre : ∀ b ∈ I, ∀ b' ∈ I, IsCentre adj I b → IsCentre adj I b' → b = b'

/-- The local complex `𝒞_C = X'_{≤ m+1}` of an odd cycle of length `|V| = 2m + 1`. -/
def oddSp (adj : α → α → Prop) (V : Finset α) : Submodule F (Ch F α) :=
  span F {T | ∃ I p, Cfg3OK adj V I p ∧ 2 * I.card ≤ V.card + 1 ∧ T = wedge I p}

/-! ### Cyclic labellings -/

/-- A cyclic labelling `ZMod n → α` of a cycle `V`. -/
structure CycLabel (adj : α → α → Prop) (V : Finset α) (n : ℕ) [NeZero n] where
  e : ZMod n → α
  inj : Function.Injective e
  image_univ : (Finset.univ.image e : Finset α) = V
  adj_iff : ∀ i j : ZMod n, adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1

section Label

variable {n : ℕ} [NeZero n]

/-- The product of vectors along a labelling. -/
noncomputable def vz (e : ZMod n → α) (S : Finset (ZMod n)) (v : ZMod n → Fin 3 → F) :
    Ch F α :=
  vw (S.image e) (fun x ↦ v (Function.invFun e x))

variable {e : ZMod n → α} (he : Function.Injective e)
include he

theorem invFun_e (i : ZMod n) : Function.invFun e (e i) = i :=
  Function.leftInverse_invFun he i

theorem vz_congr {S : Finset (ZMod n)} {v w : ZMod n → Fin 3 → F} (h : ∀ i ∈ S, v i = w i) :
    vz (F := F) e S v = vz e S w := by
  apply vw_congr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  simp only [invFun_e he]
  exact h i hi

theorem vz_update_add {S : Finset (ZMod n)} {i : ZMod n} (hi : i ∈ S) (v : ZMod n → Fin 3 → F)
    (x y : Fin 3 → F) :
    vz e S (Function.update v i (x + y)) = vz e S (Function.update v i x) +
      vz e S (Function.update v i y) := by
  have hrw : ∀ w : Fin 3 → F, vz e S (Function.update v i w) =
      vw (S.image e) (Function.update (fun x ↦ v (Function.invFun e x)) (e i) w) := by
    intro w
    apply vw_congr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp only [invFun_e he]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne (he.ne hji), invFun_e he]
  rw [hrw, hrw, hrw]
  exact vw_update_add (Finset.mem_image_of_mem e hi) _ x y

theorem vz_update_smul {S : Finset (ZMod n)} {i : ZMod n} (hi : i ∈ S) (v : ZMod n → Fin 3 → F)
    (t : F) (x : Fin 3 → F) :
    vz e S (Function.update v i (t • x)) = t • vz e S (Function.update v i x) := by
  have hrw : ∀ w : Fin 3 → F, vz e S (Function.update v i w) =
      vw (S.image e) (Function.update (fun x ↦ v (Function.invFun e x)) (e i) w) := by
    intro w
    apply vw_congr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp only [invFun_e he]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne (he.ne hji), invFun_e he]
  rw [hrw, hrw]
  exact vw_update_smul (Finset.mem_image_of_mem e hi) _ t x

/-- The slot map of `vz`, linear for `i ∈ S`. -/
noncomputable def vzLin {S : Finset (ZMod n)} {i : ZMod n} (hi : i ∈ S)
    (v : ZMod n → Fin 3 → F) : (Fin 3 → F) →ₗ[F] Ch F α where
  toFun x := vz e S (Function.update v i x)
  map_add' x y := vz_update_add he hi v x y
  map_smul' t x := vz_update_smul he hi v t x

theorem vzLin_apply {S : Finset (ZMod n)} {i : ZMod n} (hi : i ∈ S) (v : ZMod n → Fin 3 → F)
    (x : Fin 3 → F) : vzLin he hi v x = vz e S (Function.update v i x) := rfl

/-- The contraction differential of a product along a labelling. -/
theorem bd_vz (χ : Fnl F α) (S : Finset (ZMod n)) (v : ZMod n → Fin 3 → F) :
    bd χ (vz e S v) = ∑ i ∈ S, ev (χ (e i)) (v i) • vz e (S.erase i) v := by
  rw [vz, bd_vw, Finset.sum_image (fun x _ y _ h ↦ he h)]
  apply Finset.sum_congr rfl
  intro i _
  rw [invFun_e he, vz, Finset.image_erase he]

theorem vz_isDsp (S : Finset (ZMod n)) (v : ZMod n → Fin 3 → F) :
    IsDsp (S.image e) (vz (F := F) e S v) := vw_isDsp _ _

/-! ### Membership in `𝒞_C` -/

/-- Faces on `ZMod n`: complementary palettes on consecutive selected positions and at most
one selected position with both neighbours selected. -/
def ZFace (S : Finset (ZMod n)) (Q : ZMod n → Palette) : Prop :=
  (∀ a ∈ S, a + 1 ∈ S → Q (a + 1) = (Q a).compl) ∧
  ∀ b ∈ S, ∀ b' ∈ S, b - 1 ∈ S → b + 1 ∈ S → b' - 1 ∈ S → b' + 1 ∈ S → b = b'

omit he in
theorem eq_of_adj {b a c : ZMod n} (hac : a ≠ c) (ha : a = b + 1 ∨ b = a + 1)
    (hc : c = b + 1 ∨ b = c + 1) :
    (a = b + 1 ∧ c = b - 1) ∨ (a = b - 1 ∧ c = b + 1) := by
  rcases ha with ha | ha <;> rcases hc with hc | hc
  · exact absurd (ha.trans hc.symm) hac
  · left; exact ⟨ha, by rw [hc]; ring⟩
  · right; exact ⟨by rw [ha]; ring, hc⟩
  · exact absurd (add_right_cancel (ha.symm.trans hc)) hac

theorem vz_mem_oddSp {adj : α → α → Prop} {V : Finset α} (L : CycLabel adj V n) (hLe : L.e = e)
    {S : Finset (ZMod n)} {Q : ZMod n → Palette} (hQ : ZFace S Q)
    (hcard : 2 * S.card ≤ n + 1) :
    vz (F := F) e S (fun t ↦ pc (Q t)) ∈ oddSp adj V := by
  subst hLe
  have hV : V.card = n := by
    rw [← L.image_univ, Finset.card_image_of_injective _ L.inj, Finset.card_univ, ZMod.card]
  refine subset_span ⟨S.image L.e, fun x ↦ Q (Function.invFun L.e x), ⟨?_, ?_, ?_⟩, ?_, rfl⟩
  · have hsub : S.image L.e ⊆ Finset.univ.image L.e :=
      Finset.image_subset_image (Finset.subset_univ _)
    rwa [L.image_univ] at hsub
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simp only [invFun_e he]
    rcases (L.adj_iff a b).mp hxy with rfl | rfl
    · exact hQ.1 a ha hb
    · rw [hQ.1 b hb ha, Palette.compl_compl]
  · intro x hx x' hx' hcx hcx'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hx'
    have key : ∀ β, IsCentre adj (S.image L.e) (L.e β) → β - 1 ∈ S ∧ β + 1 ∈ S := by
      intro β ⟨y, hy, z, hz, hyz, hby, hbz⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
      rw [L.adj_iff] at hby hbz
      rcases eq_of_adj (fun h ↦ hyz (by rw [h])) hby hbz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hc, ha⟩
      · exact ⟨ha, hc⟩
    obtain ⟨h1, h2⟩ := key b hcx
    obtain ⟨h1', h2'⟩ := key b' hcx'
    rw [hQ.2 b hb b' hb' h1 h2 h1' h2']
  · rw [Finset.card_image_of_injective _ L.inj, hV]; exact hcard

/-- Expansion of arbitrary vectors at the positions of `T` into basis palettes. -/
theorem vz_mem_of_free (Y : Submodule F (Ch F α)) {S : Finset (ZMod n)} :
    ∀ (T : Finset (ZMod n)), T ⊆ S → ∀ v : ZMod n → Fin 3 → F,
      (∀ r : ZMod n → Fin 3, vz e S (fun t ↦ if t ∈ T then pc (ePal (r t)) else v t) ∈ Y) →
      vz e S v ∈ Y := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ v h
    simpa using h (fun _ ↦ 0)
  | @insert j T hjT ih =>
    intro hTS v h
    have hjS : j ∈ S := hTS (Finset.mem_insert_self j T)
    have hv : v j = ∑ a, v j a • (pc (ePal a) : Fin 3 → F) := vec_eq_sum_pc (v j)
    have : vz e S v = ∑ a, v j a • vz e S (Function.update v j (pc (ePal a))) := by
      have h1 : vz e S v = vzLin he hjS v (v j) := by
        rw [vzLin_apply, Function.update_eq_self]
      have h2 : vzLin he hjS v (v j) = vzLin he hjS v (∑ a, v j a • pc (ePal a)) :=
        congrArg _ hv
      rw [h1, h2, map_sum]
      simp only [map_smul, vzLin_apply]
    rw [this]
    refine sum_mem fun a _ ↦ smul_mem _ _ (ih ((Finset.subset_insert j T).trans hTS) _ ?_)
    intro r
    have := h (Function.update r j a)
    convert this using 2
    funext t
    by_cases htj : t = j
    · subst htj; simp [hjT]
    · simp only [Function.update_of_ne htj, Finset.mem_insert, htj, false_or]

/-! ### The transfer identity -/

variable [CharP F 2]

/-- The transfer identity (4.1) for equal functionals `χ_i = c`: if the positions of `R` carry
kernel vectors and `p_i ∧ p⋆_j ∧ κ` is a chain of `Y`, then
`f_i(p) x(p⋆) = x(p) f_j(p⋆)`, with the slice forms `f_i, f_j` at `i` and `j`. -/
theorem transfer {χ : Fnl F α} {c : Fin 3 → F} (hχ : ∀ t, χ (e t) = c)
    {Y : Submodule F (Ch F α)} (ψ : Ch F α →ₗ[F] F) (hψ : ∀ y ∈ Y, ψ (bd χ y) = 0)
    {R : Finset (ZMod n)} {i j : ZMod n} (hi : i ∉ R) (hj : j ∉ R) (hij : i ≠ j)
    (v : ZMod n → Fin 3 → F) (hv : ∀ t ∈ R, ev c (v t) = 0) (p : Palette)
    (hmem : vz e (insert i (insert j R))
      (Function.update (Function.update v i (pc p)) j (pc p.compl)) ∈ Y) :
    ψ (vz e (insert i R) (Function.update v i (pc p))) * ev c (pc p.compl) =
      ev c (pc p) * ψ (vz e (insert j R) (Function.update v j (pc p.compl))) := by
  have h0 := hψ _ hmem
  rw [bd_vz he, Finset.sum_insert (by simp [hij, hi]), Finset.sum_insert hj, map_add, map_add,
    map_sum] at h0
  have hR : ∑ t ∈ R, ψ (ev (χ (e t)) (Function.update (Function.update v i (pc p)) j
      (pc p.compl) t) • vz e ((insert i (insert j R)).erase t)
        (Function.update (Function.update v i (pc p)) j (pc p.compl))) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hti : t ≠ i := fun h ↦ hi (h ▸ ht)
    have htj : t ≠ j := fun h ↦ hj (h ▸ ht)
    rw [Function.update_of_ne htj, Function.update_of_ne hti, hχ, hv t ht, zero_smul, map_zero]
  rw [hR, add_zero, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hχ, hχ,
    Function.update_of_ne hij, Function.update_self, Function.update_self] at h0
  have e1 : (insert i (insert j R)).erase i = insert j R := by
    rw [Finset.erase_insert (by simp [hij, hi])]
  have e2 : (insert i (insert j R)).erase j = insert i R := by
    rw [Finset.erase_insert_of_ne hij, Finset.erase_insert hj]
  rw [e1, e2] at h0
  have c1 : vz e (insert j R) (Function.update (Function.update v i (pc p)) j (pc p.compl)) =
      vz e (insert j R) (Function.update v j (pc p.compl)) := by
    apply vz_congr he
    intro t ht
    by_cases htj : t = j
    · subst htj; simp
    · have hti : t ≠ i := by
        rintro rfl
        rcases Finset.mem_insert.mp ht with h | h
        · exact htj h
        · exact hi h
      rw [Function.update_of_ne htj, Function.update_of_ne htj, Function.update_of_ne hti]
  have c2 : vz e (insert i R) (Function.update (Function.update v i (pc p)) j (pc p.compl)) =
      vz e (insert i R) (Function.update v i (pc p)) := by
    apply vz_congr he
    intro t ht
    have htj : t ≠ j := by
      rintro rfl
      rcases Finset.mem_insert.mp ht with h | h
      · exact hij h.symm
      · exact hj h
    rw [Function.update_of_ne htj]
  rw [c1, c2] at h0
  rw [mul_comm]
  exact (CharTwo.add_eq_zero.mp h0).symm

end Label

end Aligned
end CompatibleDecompositions
end GraphPuzzles
