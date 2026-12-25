module

public import GraphPuzzles.CompatibleDecompositions.AlignedSlice

@[expose] public section

/-!
# Proposition 5.3: aligned cycles of length seven

Positions are `ZMod 7` through a cyclic labelling `L`, all functionals equal `χ = c` (full) with
`σ = χ(u) ≠ 0`, and `ψ` is a cocycle of `𝒞_C` of degree `3`.

* `eq_product7`: (eq:product) for the placement `{i, i+2, i+4}`.  The outer positions `i`,
  `i+4` are next to the double gap `{i+5, i+6}`, so Lemma 5.1 applies directly; for the middle
  position `i+2` we move the vector at `i+4` to `i+5` (the two slice forms agree at `w` by
  Lemma 5.1, `slice_K_same`), after which `i+2` is next to the gap `{i+3, i+4}`.
* With `v(a)` the copies of `p_a/x(p_a)` (`p_0 = p`, `p_1 = p⋆`) and `z = v(0) + v(1) ∈ K`:
  `Z_i = z_i ∧ z_{i+2} ∧ z_{i+4}` has `ψ(Z_i) = h_i σ³` (`psi_Z`); the boundaries of
  `A_i(a) ∧ v_{i+3}(b) ∧ v_{i+5}(c)` give `ψ(Z_{i+1}) = ψ(Z_{i+3})` (`psi_Z_step`); the boundary
  of the chain `Y` gives `Σ_i ψ(Z_i) = 0` (`psi_Z_sum`).
* `len7_core`: every cocycle vanishes on the kernel products of the placements.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions
namespace Aligned

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Arithmetic of `ZMod 7` -/

theorem z7_sh_a : ∀ i : ZMod 7, DimerShape {i + 2, i + 4} i (i + 6) := by decide +kernel
theorem z7_sh_b : ∀ i : ZMod 7, DimerShape {i, i + 2} (i + 4) (i + 5) := by decide +kernel
theorem z7_sh_c : ∀ i : ZMod 7, DimerShape {i, i + 5} (i + 2) (i + 3) := by decide +kernel

theorem z7_set_b : ∀ i : ZMod 7, (insert (i + 4) {i, i + 2} : Finset (ZMod 7)) = {i, i + 2, i + 4} := by
  decide +kernel
theorem z7_set_c : ∀ i : ZMod 7,
    (insert (i + 5) {i, i + 2} : Finset (ZMod 7)) = insert (i + 2) {i, i + 5} := by
  decide +kernel
theorem z7_cases : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  decide
theorem z7_61 : ∀ i : ZMod 7, i + 6 + 1 = i := by decide
theorem z7_63 : ∀ i : ZMod 7, i + 6 + 3 = i + 2 := by decide

/-! ### Colourings of positions by `F₂` and the combinatorics of the chain `Y` -/

/-- `a` at `p`, `b` at `q`, `d` elsewhere. -/
def col3 (p q : ZMod 7) (a b d : Fin 2) (t : ZMod 7) : Fin 2 :=
  if t = p then a else if t = q then b else d

/-- `a` at `p`, `b` at `q`, `d` at `r`, `e` elsewhere. -/
def col4 (p q r : ZMod 7) (a b d e : Fin 2) (t : ZMod 7) : Fin 2 :=
  if t = p then a else if t = q then b else if t = r then d else e

/-- Faces of colourings: consecutive selected positions carry colours `a, a + 1`, no triple,
at most `4` positions. -/
def ColFace (S : Finset (ZMod 7)) (κ : ZMod 7 → Fin 2) : Prop :=
  (∀ x ∈ S, x + 1 ∈ S → κ (x + 1) = κ x + 1) ∧ (∀ b ∈ S, b - 1 ∈ S → b + 1 ∈ S → False) ∧
    2 * S.card ≤ 7 + 1

instance (S : Finset (ZMod 7)) (κ : ZMod 7 → Fin 2) : Decidable (ColFace S κ) := by
  unfold ColFace; infer_instance

/-- The chains `A_i(a) ∧ v_{i+3}(d) ∧ v_{i+4}(d+1)` (two dimers). -/
theorem g1_face : ∀ (i : ZMod 7) (a d : Fin 2),
    ColFace {i, i + 1, i + 3, i + 4} (col4 i (i + 1) (i + 3) a (1 + a) d (1 + d)) := by
  decide +kernel

/-- The chains `A_i(a) ∧ v_{i+3}(b) ∧ v_{i+5}(d)` (a dimer and two singletons). -/
theorem g2_face : ∀ (i : ZMod 7) (a b d : Fin 2),
    ColFace {i, i + 1, i + 3, i + 5} (col4 i (i + 1) (i + 3) a (1 + a) b d) := by
  decide +kernel

theorem g1_nm : ∀ i : ZMod 7, i ∉ ({i + 1, i + 3, i + 4} : Finset (ZMod 7)) ∧
    i + 1 ∉ ({i + 3, i + 4} : Finset (ZMod 7)) ∧ i + 3 ∉ ({i + 4} : Finset (ZMod 7)) := by
  decide +kernel

theorem g2_nm : ∀ i : ZMod 7, i ∉ ({i + 1, i + 3, i + 5} : Finset (ZMod 7)) ∧
    i + 1 ∉ ({i + 3, i + 5} : Finset (ZMod 7)) ∧ i + 3 ∉ ({i + 5} : Finset (ZMod 7)) := by
  decide +kernel

/-- Restricting a colouring to a face of the boundary. -/
def Restr (S S' : Finset (ZMod 7)) (κ κ' : ZMod 7 → Fin 2) : Prop :=
  S = S' ∧ ∀ t ∈ S', κ t = κ' t

instance (S S' : Finset (ZMod 7)) (κ κ' : ZMod 7 → Fin 2) : Decidable (Restr S S' κ κ') := by
  unfold Restr; infer_instance

theorem g1_d0 : ∀ (i : ZMod 7) (a d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 4} : Finset (ZMod 7)).erase i) {i + 3, i + 3 + 1, i + 1}
      (col4 i (i + 1) (i + 3) a (1 + a) d (1 + d)) (col3 (i + 3) (i + 3 + 1) d (1 + d) (1 + a)) := by
  decide +kernel
theorem g1_d1 : ∀ (i : ZMod 7) (a d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 4} : Finset (ZMod 7)).erase (i + 1)) {i + 3, i + 3 + 1, i}
      (col4 i (i + 1) (i + 3) a (1 + a) d (1 + d)) (col3 (i + 3) (i + 3 + 1) d (1 + d) a) := by
  decide +kernel
theorem g1_d3 : ∀ (i : ZMod 7) (a d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 4} : Finset (ZMod 7)).erase (i + 3)) {i, i + 1, i + 4}
      (col4 i (i + 1) (i + 3) a (1 + a) d (1 + d)) (col3 i (i + 1) a (1 + a) (1 + d)) := by
  decide +kernel
theorem g1_d4 : ∀ (i : ZMod 7) (a d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 4} : Finset (ZMod 7)).erase (i + 4)) {i, i + 1, i + 3}
      (col4 i (i + 1) (i + 3) a (1 + a) d (1 + d)) (col3 i (i + 1) a (1 + a) d) := by
  decide +kernel
theorem g2_d0 : ∀ (i : ZMod 7) (a b d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 5} : Finset (ZMod 7)).erase i) {i + 1, i + 1 + 2, i + 1 + 4}
      (col4 i (i + 1) (i + 3) a (1 + a) b d) (col3 (i + 1) (i + 1 + 2) (1 + a) b d) := by
  decide +kernel
theorem g2_d1 : ∀ (i : ZMod 7) (a b d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 5} : Finset (ZMod 7)).erase (i + 1)) {i + 3, i + 3 + 2, i + 3 + 4}
      (col4 i (i + 1) (i + 3) a (1 + a) b d) (col3 (i + 3) (i + 3 + 2) b d a) := by
  decide +kernel
theorem g2_d3 : ∀ (i : ZMod 7) (a b d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 5} : Finset (ZMod 7)).erase (i + 3)) {i, i + 1, i + 5}
      (col4 i (i + 1) (i + 3) a (1 + a) b d) (col3 i (i + 1) a (1 + a) d) := by
  decide +kernel
theorem g2_d5 : ∀ (i : ZMod 7) (a b d : Fin 2),
    Restr (({i, i + 1, i + 3, i + 5} : Finset (ZMod 7)).erase (i + 5)) {i, i + 1, i + 3}
      (col4 i (i + 1) (i + 3) a (1 + a) b d) (col3 i (i + 1) a (1 + a) b) := by
  decide +kernel

theorem z7_35 : ∀ i : ZMod 7, i + 3 + 5 = i + 1 := by decide
theorem z7_34 : ∀ i : ZMod 7, i + 3 + 4 = i := by decide

section Len7

variable {adj : α → α → Prop} {V : Finset α} (L : CycLabel adj V 7)

/-- `ψ(x_i ∧ y_{i+2} ∧ u_{i+4})`. -/
noncomputable def P3 (φ : Ch F α →ₗ[F] F) (i : ZMod 7) (x y u : Fin 3 → F) : F :=
  φ (vz L.e {i, i + 2, i + 4} (Function.update (Function.update (fun _ ↦ u) (i + 2) y) i x))

variable [CharP F 2] {χ : Fnl F α} {c : Fin 3 → F}

/-- (eq:product) for the placement `{i, i+2, i+4}` of the `7`-cycle. -/
theorem eq_product7 (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) {w : Fin 3 → F}
    (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) (i : ZMod 7) {k k' k'' : Fin 3 → F}
    (hk : ev c k = 0) (hk' : ev c k' = 0) (hk'' : ev c k'' = 0) :
    P3 L ψ i k k' k'' =
      P3 L ψ i w w w * ev (phi c) k * ev (phi c) k' * ev (phi c) k'' := by
  -- the slice at `i`
  have e1 : P3 L ψ i k k' k'' = P3 L ψ i w k' k'' * ev (phi c) k :=
    slice_K L.inj L rfl hc hχ ψ hψ (z7_sh_a i)
      (Function.update (fun _ ↦ k'') (i + 2) k') (fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simpa using hk'
        · simpa +decide [Function.update_apply] using hk'') hw hw1 hk
  -- the slice at `i + 4`
  have e2 : ∀ {y : Fin 3 → F}, ev c y = 0 → ∀ {u : Fin 3 → F}, ev c u = 0 →
      P3 L ψ i w y u = P3 L ψ i w y w * ev (phi c) u := by
    intro y hy u hu
    set v2 := Function.update (Function.update (fun _ ↦ u) (i + 2) y) i w
    have s2 := slice_K L.inj L rfl hc hχ ψ hψ (z7_sh_b i) v2 (fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simpa [v2] using hw
        · simpa +decide [v2, Function.update_apply] using hy) hw hw1 hu
    have c1 : P3 L ψ i w y u =
        ψ (vz L.e (insert (i + 4) {i, i + 2}) (Function.update v2 (i + 4) u)) := by
      simp only [P3]
      congr 1
      refine vz_eq_of L.inj (z7_set_b i).symm fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp +decide [v2]
    have c2 : P3 L ψ i w y w =
        ψ (vz L.e (insert (i + 4) {i, i + 2}) (Function.update v2 (i + 4) w)) := by
      simp only [P3]
      congr 1
      refine vz_eq_of L.inj (z7_set_b i).symm fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp +decide [v2]
    rw [c1, c2]; exact s2
  -- the middle slice: move from `i + 4` to `i + 5`, then use the gap `{i+3, i+4}`
  have hQ : ∀ {y : Fin 3 → F}, ev c y = 0 → P3 L ψ i w y w =
      ψ (vz L.e (insert (i + 2) {i, i + 5}) (Function.update (fun _ ↦ w) (i + 2) y)) := by
    intro y hy
    set v3 := Function.update (Function.update (fun _ ↦ w) (i + 2) y) i w
    have s3 := slice_K_same L.inj L rfl hc hχ ψ hψ (z7_sh_b i) v3 (fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simpa [v3] using hw
        · simpa +decide [v3, Function.update_apply] using hy) hw hw1
    have c1 : P3 L ψ i w y w =
        ψ (vz L.e (insert (i + 4) {i, i + 2}) (Function.update v3 (i + 4) w)) := by
      simp only [P3]
      congr 1
      refine vz_eq_of L.inj (z7_set_b i).symm fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp +decide [v3]
    have c2 : ψ (vz L.e (insert (i + 5) {i, i + 2}) (Function.update v3 (i + 5) w)) =
        ψ (vz L.e (insert (i + 2) {i, i + 5}) (Function.update (fun _ ↦ w) (i + 2) y)) := by
      congr 1
      refine vz_eq_of L.inj (z7_set_c i) fun t ht ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp +decide [v3]
    rw [c1, s3, c2]
  have e3 : P3 L ψ i w k' w = P3 L ψ i w w w * ev (phi c) k' := by
    rw [hQ hk', hQ hw]
    exact slice_K L.inj L rfl hc hχ ψ hψ (z7_sh_c i) (fun _ ↦ w) (fun _ _ ↦ hw) hw hw1 hk'
  rw [e1, e2 hk' hk'', e3]
  ring

/-! ### The cycles `Z_i` and the chain `Y` -/

/-- The palettes `p_0 = p`, `p_1 = p⋆`. -/
def pa (P : Palette) (a : Fin 2) : Palette := if a = 0 then P else P.compl

omit [CharP F 2] in
theorem pa_succ (P : Palette) (a : Fin 2) : pa P (a + 1) = (pa P a).compl := by
  fin_cases a <;> simp [pa, Palette.compl_compl]

omit [CharP F 2] in
theorem colFace_mem (c : Fin 3 → F) (P : Palette) {S : Finset (ZMod 7)} {κ : ZMod 7 → Fin 2}
    (h : ColFace S κ) :
    vz L.e S (fun t ↦ vv c (pa P (κ t))) ∈ (oddSp adj V : Submodule F (Ch F α)) := by
  refine vz_vv_mem L.inj L rfl c (Q := fun t ↦ pa P (κ t)) ⟨fun x hx hx1 ↦ ?_,
    fun b hb _ _ h1 h2 _ _ ↦ (h.2.1 b hb h1 h2).elim⟩ h.2.2
  simp only
  rw [h.1 x hx hx1, pa_succ]

/-- `g_j(a, b, d) = ψ(v_j(a) ∧ v_{j+2}(b) ∧ v_{j+4}(d))`. -/
noncomputable def gg (φ : Ch F α →ₗ[F] F) (c : Fin 3 → F) (P : Palette) (j : ZMod 7)
    (a b d : Fin 2) : F :=
  φ (vz L.e {j, j + 2, j + 4} (fun t ↦ vv c (pa P (col3 j (j + 2) a b d t))))

/-- `H(k, a, t, d) = ψ(A_k(a) ∧ v_t(d))`. -/
noncomputable def HH (φ : Ch F α →ₗ[F] F) (c : Fin 3 → F) (P : Palette) (k : ZMod 7) (a : Fin 2)
    (t : ZMod 7) (d : Fin 2) : F :=
  φ (vz L.e {k, k + 1, t} (fun s ↦ vv c (pa P (col3 k (k + 1) a (1 + a) d s))))

/-- The boundary of `A_i(a) ∧ v_{i+3}(d) ∧ v_{i+4}(d+1)`. -/
theorem rel_g1 (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) (P : Palette)
    (i : ZMod 7) (a d : Fin 2) :
    HH L ψ c P (i + 3) d (i + 1) (1 + a) + HH L ψ c P (i + 3) d i a +
      HH L ψ c P i a (i + 4) (1 + d) + HH L ψ c P i a (i + 3) d = 0 := by
  have hm := hψ _ (colFace_mem L c P (g1_face i a d))
  rw [bd_unit L.inj hχ _ _ (fun t _ ↦ ev_vv hc _), map_sum, Finset.sum_insert (g1_nm i).1,
    Finset.sum_insert (g1_nm i).2.1, Finset.sum_insert (g1_nm i).2.2, Finset.sum_singleton] at hm
  have r0 := g1_d0 i a d
  have r1 := g1_d1 i a d
  have r3 := g1_d3 i a d
  have r4 := g1_d4 i a d
  rw [vz_eq_of L.inj r0.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r0.2 t ht)),
    vz_eq_of L.inj r1.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r1.2 t ht)),
    vz_eq_of L.inj r3.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r3.2 t ht)),
    vz_eq_of L.inj r4.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r4.2 t ht))] at hm
  simp only [HH]
  linear_combination hm

/-- The boundary of `A_i(a) ∧ v_{i+3}(b) ∧ v_{i+5}(d)`. -/
theorem rel_g2 (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) (P : Palette)
    (i : ZMod 7) (a b d : Fin 2) :
    gg L ψ c P (i + 1) (1 + a) b d + gg L ψ c P (i + 3) b d a +
      HH L ψ c P i a (i + 5) d + HH L ψ c P i a (i + 3) b = 0 := by
  have hm := hψ _ (colFace_mem L c P (g2_face i a b d))
  rw [bd_unit L.inj hχ _ _ (fun t _ ↦ ev_vv hc _), map_sum, Finset.sum_insert (g2_nm i).1,
    Finset.sum_insert (g2_nm i).2.1, Finset.sum_insert (g2_nm i).2.2, Finset.sum_singleton] at hm
  have r0 := g2_d0 i a b d
  have r1 := g2_d1 i a b d
  have r3 := g2_d3 i a b d
  have r5 := g2_d5 i a b d
  rw [vz_eq_of L.inj r0.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r0.2 t ht)),
    vz_eq_of L.inj r1.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r1.2 t ht)),
    vz_eq_of L.inj r3.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r3.2 t ht)),
    vz_eq_of L.inj r5.1 (fun t ht ↦ congrArg (fun x ↦ vv c (pa P x)) (r5.2 t ht))] at hm
  simp only [HH, gg]
  linear_combination hm

omit [CharP F 2] in
/-- Multilinear expansion of `(u_0 + u_1) ∧ (u_0 + u_1) ∧ (u_0 + u_1)` on three positions. -/
theorem vz3_expand (U : Fin 2 → Fin 3 → F) {p q r : ZMod 7} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    vz L.e {p, q, r} (fun _ ↦ U 0 + U 1) =
      ∑ a, ∑ b, ∑ d, vz L.e {p, q, r} (fun t ↦ U (col3 p q a b d t)) := by
  have split : ∀ (v : ZMod 7 → Fin 3 → F) (x : ZMod 7), x ∈ ({p, q, r} : Finset (ZMod 7)) →
      v x = U 0 + U 1 → vz L.e {p, q, r} v = ∑ a, vz L.e {p, q, r} (Function.update v x (U a)) := by
    intro v x hx hv
    rw [Fin.sum_univ_two, ← vz_update_add L.inj hx, ← hv, Function.update_eq_self]
  rw [split _ p (by simp) rfl]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [split _ q (by simp) (by simp [Function.update_of_ne hpq.symm])]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [split _ r (by simp) (by simp [Function.update_of_ne hqr.symm, Function.update_of_ne hpr.symm])]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  apply vz_congr L.inj
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;>
    simp [col3, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]

/-- `Z_j = z_j ∧ z_{j+2} ∧ z_{j+4}` with `z = v(0) + v(1)`. -/
noncomputable def Zc (c : Fin 3 → F) (P : Palette) (j : ZMod 7) : Ch F α :=
  vz L.e {j, j + 2, j + 4} (fun _ ↦ vv c (pa P 0) + vv c (pa P 1))

omit [CharP F 2] in
theorem psi_Z_expand (ψ : Ch F α →ₗ[F] F) (c : Fin 3 → F) (P : Palette) (j : ZMod 7) :
    ψ (Zc L c P j) = ∑ a, ∑ b, ∑ d, gg L ψ c P j a b d := by
  rw [Zc, vz3_expand L (fun a ↦ vv c (pa P a)) (by simp +decide) (by simp +decide)
    (by simp +decide)]
  simp only [map_sum, gg]

theorem z_ker (hc : Full c) (P : Palette) : ev c (vv c (pa P 0) + vv c (pa P 1)) = 0 := by
  rw [ev_add, ev_vv hc, ev_vv hc]
  linear_combination two_eq_zero' (F := F)

theorem z_phi (hc : Full c) (P : Palette) :
    ev (phi c) (vv c (pa P 0) + vv c (pa P 1)) = sig c := by
  have h0 : pa P 0 = P := ite_eq_left rfl
  have h1 : pa P 1 = P.compl := ite_eq_right (by decide)
  rw [ev_add, phi_vv hc, phi_vv hc, h0, h1, ev_pc_compl]
  linear_combination ev c (pc P) * two_eq_zero' (F := F)

/-- `ψ(Z_j) = h_j σ³`. -/
theorem psi_Z (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) {w : Fin 3 → F}
    (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) (P : Palette) (j : ZMod 7) :
    ψ (Zc L c P j) = P3 L ψ j w w w * sig c ^ 3 := by
  have e := eq_product7 L hc hχ ψ hψ hw hw1 j (z_ker hc P) (z_ker hc P) (z_ker hc P)
  rw [z_phi hc P] at e
  have h : ψ (Zc L c P j) = P3 L ψ j (vv c (pa P 0) + vv c (pa P 1))
      (vv c (pa P 0) + vv c (pa P 1)) (vv c (pa P 0) + vv c (pa P 1)) := by
    simp only [Zc, P3]
    congr 1
    apply vz_congr L.inj
    intro t _
    simp only [Function.update_apply]
    split_ifs <;> rfl
  rw [h, e]; ring

/-- `Z_{i+1}` and `Z_{i+3}` are homologous: the boundary of `A_i ∧ z_{i+3} ∧ z_{i+5}`. -/
theorem psi_Z_step (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) (P : Palette)
    (i : ZMod 7) : ψ (Zc L c P (i + 1)) + ψ (Zc L c P (i + 3)) = 0 := by
  have hs : ∑ a : Fin 2, ∑ b : Fin 2, ∑ d : Fin 2, (gg L ψ c P (i + 1) (1 + a) b d +
      gg L ψ c P (i + 3) b d a + HH L ψ c P i a (i + 5) d + HH L ψ c P i a (i + 3) b) = 0 := by
    simp only [rel_g2 L hc hχ ψ hψ P i, Finset.sum_const_zero]
  rw [psi_Z_expand, psi_Z_expand]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceAdd, add_zero] at hs ⊢
  linear_combination hs - (HH L ψ c P i 0 (i + 5) 0 + HH L ψ c P i 0 (i + 3) 0 +
    HH L ψ c P i 0 (i + 5) 1 + HH L ψ c P i 0 (i + 3) 1 + HH L ψ c P i 1 (i + 5) 0 +
    HH L ψ c P i 1 (i + 3) 0 + HH L ψ c P i 1 (i + 5) 1 + HH L ψ c P i 1 (i + 3) 1) *
      two_eq_zero' (F := F)

omit [CharP F 2] in
theorem sum_shift7 (f : ZMod 7 → F) (k : ZMod 7) : ∑ i, f (i + k) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight k) _ _ (fun _ ↦ rfl)

/-- The boundary of the chain `Y`: `Σ_i ψ(Z_i) = 0`. -/
theorem psi_Z_sum (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) (P : Palette) :
    ∑ j, ψ (Zc L c P j) = 0 := by
  set Ge : ZMod 7 → F := fun j ↦ ∑ a : Fin 2, ∑ b : Fin 2, gg L ψ c P j a b (a + b) with hGe
  set Go : ZMod 7 → F := fun j ↦ ∑ a : Fin 2, ∑ b : Fin 2, gg L ψ c P j a b (1 + a + b)
    with hGo
  set SH : ZMod 7 → ZMod 7 → F := fun k t ↦ ∑ a : Fin 2, ∑ d : Fin 2, HH L ψ c P k a t d
    with hSH
  have hE : ∀ i, Ge (i + 1) + Go (i + 3) + SH (i + 3) (i + 1) + SH (i + 3) i + SH i (i + 4) +
      SH i (i + 3) + SH i (i + 5) + SH i (i + 3) = 0 := by
    intro i
    have h1 : ∑ a : Fin 2, ∑ d : Fin 2, (HH L ψ c P (i + 3) d (i + 1) (1 + a) +
        HH L ψ c P (i + 3) d i a + HH L ψ c P i a (i + 4) (1 + d) + HH L ψ c P i a (i + 3) d) =
        0 := by
      simp only [rel_g1 L hc hχ ψ hψ P i, Finset.sum_const_zero]
    have h2 : ∑ a : Fin 2, ∑ b : Fin 2, (gg L ψ c P (i + 1) (1 + a) b (1 + a + b) +
        gg L ψ c P (i + 3) b (1 + a + b) a + HH L ψ c P i a (i + 5) (1 + a + b) +
        HH L ψ c P i a (i + 3) b) = 0 := by
      simp only [rel_g2 L hc hχ ψ hψ P i, Finset.sum_const_zero]
    simp only [hGe, hGo, hSH, Fin.sum_univ_two, Fin.isValue, Fin.reduceAdd, add_zero,
      zero_add] at h1 h2 ⊢
    linear_combination h1 + h2
  have hS := Finset.sum_eq_zero (s := Finset.univ) (fun i _ ↦ hE i)
  simp only [Finset.sum_add_distrib] at hS
  rw [sum_shift7 Ge 1, sum_shift7 Go 3,
    show ∑ i, SH (i + 3) (i + 1) = ∑ i, SH i (i + 5) by
      rw [← sum_shift7 (fun k ↦ SH k (k + 5)) 3]; simp only [z7_35],
    show ∑ i, SH (i + 3) i = ∑ i, SH i (i + 4) by
      rw [← sum_shift7 (fun k ↦ SH k (k + 4)) 3]; simp only [z7_34]] at hS
  have hZ : ∀ j, ψ (Zc L c P j) = Ge j + Go j := by
    intro j
    rw [psi_Z_expand]
    simp only [hGe, hGo, Fin.sum_univ_two, Fin.isValue, Fin.reduceAdd, add_zero, zero_add]
    ring
  simp only [hZ, Finset.sum_add_distrib]
  linear_combination hS - (∑ i, SH i (i + 5) + ∑ i, SH i (i + 4) + ∑ i, SH i (i + 3)) *
    two_eq_zero' (F := F)

/-- **Proposition 5.3, core.**  On an aligned `7`-cycle (all functionals equal to a full `c`)
with `σ = χ(u) ≠ 0`, every cocycle of `𝒞_C` vanishes on the kernel products
`K_i ⊗ K_{i+2} ⊗ K_{i+4}` of every placement `{i, i+2, i+4}`. -/
theorem len7_core (hc : Full c) (hσ : sig c ≠ 0) (hχ : ∀ t, χ (L.e t) = c)
    (ψ : Ch F α →ₗ[F] F) (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0)
    (i : ZMod 7) {k k' k'' : Fin 3 → F} (hk : ev c k = 0) (hk' : ev c k' = 0)
    (hk'' : ev c k'' = 0) : P3 L ψ i k k' k'' = 0 := by
  obtain ⟨w, hw, hw1⟩ := exists_phi_eq_one hc
  set P : Palette := ePal 0
  have step2 : ∀ j, ψ (Zc L c P (j + 2)) = ψ (Zc L c P j) := by
    intro j
    have := psi_Z_step L hc hχ ψ hψ P (j + 6)
    rw [z7_61, z7_63] at this
    linear_combination this - ψ (Zc L c P j) * two_eq_zero' (F := F)
  have hall : ∀ j, ψ (Zc L c P j) = ψ (Zc L c P 0) := by
    intro j
    rcases z7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [show (1 : ZMod 7) = 0 + 2 + 2 + 2 + 2 by decide, step2, step2, step2, step2]
    · rw [show (2 : ZMod 7) = 0 + 2 by decide, step2]
    · rw [show (3 : ZMod 7) = 0 + 2 + 2 + 2 + 2 + 2 by decide, step2, step2, step2, step2, step2]
    · rw [show (4 : ZMod 7) = 0 + 2 + 2 by decide, step2, step2]
    · rw [show (5 : ZMod 7) = 0 + 2 + 2 + 2 + 2 + 2 + 2 by decide, step2, step2, step2, step2,
        step2, step2]
    · rw [show (6 : ZMod 7) = 0 + 2 + 2 + 2 by decide, step2, step2, step2]
  have hsum := psi_Z_sum L hc hχ ψ hψ P
  simp only [hall, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  have h0 : ψ (Zc L c P 0) = 0 := by
    linear_combination hsum - 3 * ψ (Zc L c P 0) * two_eq_zero' (F := F)
  have hZi := psi_Z L hc hχ ψ hψ hw hw1 P i
  rw [hall i, h0] at hZi
  have hh : P3 L ψ i w w w = 0 := by
    rcases mul_eq_zero.mp hZi.symm with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hσ
  rw [eq_product7 L hc hχ ψ hψ hw hw1 i hk hk' hk'', hh]
  ring

end Len7

end Aligned
end CompatibleDecompositions
end GraphPuzzles
