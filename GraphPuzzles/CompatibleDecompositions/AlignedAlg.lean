module

public import GraphPuzzles.CompatibleDecompositions.Weights
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Algebra of an aligned functional (Section 5)

In Section 5 all functionals of an aligned odd cycle equal one covector `χ ∈ D_F^∨`; it is given
by its values `c a = χ(e_{a+1})` on the basis `e_1, e_2, e_3` of the palettes that contain the
colour `4`.  We write `x(p) = χ(p) = ev c (pc p)`, `σ = χ(u) = ∑ₐ c a`, and `Φ` for the linear
form with `Φ(e_a) = X_a²` (`phi c`).  The functional is *full* if `x(p) ≠ 0` for all six
palettes.

* `ev_pc_compl`: `x(p⋆) = x(p) + σ`;  `ev_phi_pc`: `Φ(p) = x(p)²`.
* **Lemma 5.1** (`lem:common-line`), core: `common_line_core` — if two linear forms `f, g`
  satisfy `f(p) x(p⋆) = x(p) g(p⋆)` for all palettes (the transfer identity (4.1) for equal
  functionals), then `f = (β + γσ) χ + γ Φ`, i.e. `f/x = β + γ(σ + x)`.  The paper's form for a
  `⋆`-invariant space of functions on the palettes is `lemma_5_1`.  `exists_phi_eq_one`:
  `Φ|_K ≠ 0`.
* `bilin_decomp`: a bilinear form on `D_F × D_F` that vanishes on `K × K` is
  `β ⊗ χ + χ ⊗ γ` (used in Proposition 5.2).
* `quad_roots`: the final step of Proposition 5.2.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions
namespace Aligned

open Finset

variable {F : Type*} [Field F]

/-- A full covector: nonzero on all six palettes. -/
def Full (c : Fin 3 → F) : Prop := ∀ p : Palette, ev c (pc p) ≠ 0

/-- `σ = χ(u)`, `u = e_1 + e_2 + e_3`. -/
def sig (c : Fin 3 → F) : F := ∑ a, c a

/-- The linear form `Φ` with `Φ(e_a) = χ(e_a)²`. -/
def phi (c : Fin 3 → F) : Fin 3 → F := fun a ↦ c a ^ 2

theorem ev_three (c v : Fin 3 → F) : ev c v = c 0 * v 0 + c 1 * v 1 + c 2 * v 2 := by
  simp [ev, Fin.sum_univ_three]

theorem sig_three (c : Fin 3 → F) : sig c = c 0 + c 1 + c 2 := by
  simp [sig, Fin.sum_univ_three]

theorem ev_comm (c v : Fin 3 → F) : ev c v = ev v c := by
  simp only [ev, mul_comm]

theorem ev_add_left (c c' v : Fin 3 → F) : ev (c + c') v = ev c v + ev c' v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

theorem ev_smul_left (t : F) (c v : Fin 3 → F) : ev (t • c) v = t * ev c v := by
  simp [ev, Finset.mul_sum, mul_assoc]

theorem ev_single (c : Fin 3 → F) (a : Fin 3) : ev c (Pi.single a 1) = c a := by
  simp [ev, Pi.single_apply]

theorem ev_zero_right (c : Fin 3 → F) : ev c 0 = 0 := by simp [ev]

theorem ev_neg (c v : Fin 3 → F) : ev c (-v) = - ev c v := by
  simp [ev, Finset.sum_neg_distrib]

theorem ev_sub (c v w : Fin 3 → F) : ev c (v - w) = ev c v - ev c w := by
  rw [sub_eq_add_neg, ev_add, ev_neg, ← sub_eq_add_neg]

/-- A linear form on `F³` is `ev` of its values on the standard basis. -/
theorem lin_ev (f : (Fin 3 → F) →ₗ[F] F) (v : Fin 3 → F) :
    f v = ev (fun a ↦ f (Pi.single a 1)) v := by
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul, smul_eq_mul, ev]
  apply Finset.sum_congr rfl; intro a _
  rw [mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]

/-! ### Palettes in coordinates -/

/-- The basis palette `e_{a+1} = {a, 4}`. -/
def ePal (a : Fin 3) : Palette := Palette.withLast a.castSucc (Fin.castSucc_ne_last a)

theorem pc_ePal (a : Fin 3) : (pc (ePal a) : Fin 3 → F) = Pi.single a 1 := by
  funext b
  simp only [pc, ePal, Palette.withLast, Finset.mem_insert, Finset.mem_singleton,
    Pi.single_apply]
  by_cases h : b = a
  · subst h; simp
  · rw [ite_eq_right, ite_eq_right h]
    rintro (h' | h')
    · exact h (Fin.castSucc_injective _ h')
    · exact Fin.castSucc_ne_last b h'

theorem vec_eq_sum_pc (v : Fin 3 → F) : v = ∑ a, v a • (pc (ePal a) : Fin 3 → F) := by
  funext b
  simp [pc_ePal, Finset.sum_apply, Pi.single_apply]

variable [CharP F 2]

theorem pc_compl (p : Palette) : (pc p.compl : Fin 3 → F) = pc p + fun _ ↦ 1 := by
  funext a
  simp only [pc, Palette.compl_val, Finset.mem_sdiff, Finset.mem_univ, true_and, Pi.add_apply]
  by_cases h : a.castSucc ∈ p.1
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [h]

theorem ev_one (c : Fin 3 → F) : ev c (fun _ ↦ 1) = sig c := by simp [ev, sig]

/-- `x(p⋆) = x(p) + σ`. -/
theorem ev_pc_compl (c : Fin 3 → F) (p : Palette) :
    ev c (pc p.compl) = ev c (pc p) + sig c := by
  rw [pc_compl, ev_add, ev_one]

theorem pc_sq (p : Palette) (a : Fin 3) : (pc p a : F) ^ 2 = pc p a := by
  simp only [pc]; split_ifs <;> simp

/-- `Φ(p) = x(p)²` for every palette. -/
theorem ev_phi_pc (c : Fin 3 → F) (p : Palette) : ev (phi c) (pc p) = ev c (pc p) ^ 2 := by
  rw [ev, ev, CharTwo.sum_sq]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_pow, pc_sq]; rfl

theorem two_eq_zero' : (2 : F) = 0 := CharTwo.two_eq_zero

/-! ### Consequences of fullness -/

/-- The palettes `{a, b}` with `a, b < 3`, as complements of basis palettes. -/
theorem pc_compl_ePal (a : Fin 3) :
    (pc (ePal a).compl : Fin 3 → F) = Pi.single a 1 + fun _ ↦ 1 := by
  rw [pc_compl, pc_ePal]

theorem ev_compl_ePal (c : Fin 3 → F) (a : Fin 3) :
    ev c (pc (ePal a).compl) = c a + sig c := by
  rw [ev_pc_compl, pc_ePal, ev_single]

theorem Full.ne_zero {c : Fin 3 → F} (hc : Full c) (a : Fin 3) : c a ≠ 0 := by
  have := hc (ePal a); rwa [pc_ePal, ev_single] at this

theorem Full.compl_ne_zero {c : Fin 3 → F} (hc : Full c) (a : Fin 3) : c a + sig c ≠ 0 := by
  have := hc (ePal a).compl; rwa [ev_compl_ePal] at this

theorem Full.ne01 {c : Fin 3 → F} (hc : Full c) : c 0 ≠ c 1 := by
  intro h
  have := hc.compl_ne_zero 2
  apply this
  rw [sig_three, h]
  linear_combination (c 1 + c 2) * two_eq_zero' (F := F)

theorem Full.ne02 {c : Fin 3 → F} (hc : Full c) : c 0 ≠ c 2 := by
  intro h
  have := hc.compl_ne_zero 1
  apply this
  rw [sig_three, h]
  linear_combination (c 1 + c 2) * two_eq_zero' (F := F)

theorem Full.ne12 {c : Fin 3 → F} (hc : Full c) : c 1 ≠ c 2 := by
  intro h
  have := hc.compl_ne_zero 0
  apply this
  rw [sig_three, h]
  linear_combination (c 0 + c 2) * two_eq_zero' (F := F)

/-! ### Lemma 5.1 -/

/-- Quadratic interpolation at three distinct points. -/
theorem interp3 {X0 X1 X2 : F} (h01 : X0 ≠ X1) (h02 : X0 ≠ X2) (h12 : X1 ≠ X2)
    (G0 G1 G2 : F) : ∃ a b g : F, G0 = a + b * X0 + g * X0 ^ 2 ∧
      G1 = a + b * X1 + g * X1 ^ 2 ∧ G2 = a + b * X2 + g * X2 ^ 2 := by
  have h01' : X0 - X1 ≠ 0 := sub_ne_zero.mpr h01
  have h02' : X0 - X2 ≠ 0 := sub_ne_zero.mpr h02
  have h12' : X1 - X2 ≠ 0 := sub_ne_zero.mpr h12
  set g := ((G0 - G1) / (X0 - X1) - (G1 - G2) / (X1 - X2)) / (X0 - X2) with hg
  set b := (G0 - G1) / (X0 - X1) - g * (X0 + X1) with hb
  refine ⟨G0 - b * X0 - g * X0 ^ 2, b, g, by ring, ?_, ?_⟩
  · rw [hb]; field_simp; ring
  · rw [hb, hg]; field_simp; ring

/-- **Lemma 5.1** (`lem:common-line`), core.  Let `χ = c` be full and let `f, g` be linear forms
with `f(p) x(p⋆) = x(p) g(p⋆)` for every palette `p` (that is, `ρ = f/x` and `ρ⋆ = g/x`).  Then
`f = (β + γσ) χ + γ Φ` for some `β, γ ∈ F`. -/
theorem common_line_core {c : Fin 3 → F} (hc : Full c) {f g : Fin 3 → F}
    (h : ∀ p : Palette, ev f (pc p) * ev c (pc p.compl) = ev c (pc p) * ev g (pc p.compl)) :
    ∃ β γ : F, f = (β + γ * sig c) • c + γ • phi c := by
  obtain ⟨al, be, ga, hg0, hg1, hg2⟩ := interp3 hc.ne01 hc.ne02 hc.ne12 (g 0) (g 1) (g 2)
  refine ⟨be, ga, ?_⟩
  -- the transfer identity at `p = e_a`
  have key : ∀ a : Fin 3, f a * (c a + sig c) = c a * (g a + sig g) := by
    intro a
    have := h (ePal a)
    rwa [pc_ePal, ev_single, ev_compl_ePal, pc_compl_ePal, ev_add, ev_single, ev_one,
      ev_single] at this
  have hs := sig_three c
  have hsg := sig_three g
  have h2 := two_eq_zero' (F := F)
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, phi]
  fin_cases a
  · apply mul_right_cancel₀ (hc.compl_ne_zero 0)
    simp only [Fin.zero_eta, Fin.isValue]
    rw [key 0, hsg, hs, hg0, hg1, hg2]
    linear_combination (2 * c 0 * al - c 0 * ga * c 1 * c 2 - 2 * c 0 ^ 2 * ga * c 1 - 2 * c 0 ^ 2 * ga * c 2 - c 0 ^ 3 * ga) * h2
  · apply mul_right_cancel₀ (hc.compl_ne_zero 1)
    simp only [Fin.mk_one, Fin.isValue]
    rw [key 1, hsg, hs, hg0, hg1, hg2]
    linear_combination (2 * c 1 * al - c 1 * ga * c 0 * c 2 - 2 * c 1 ^ 2 * ga * c 0 - 2 * c 1 ^ 2 * ga * c 2 - c 1 ^ 3 * ga) * h2
  · apply mul_right_cancel₀ (hc.compl_ne_zero 2)
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [key 2, hsg, hs, hg0, hg1, hg2]
    linear_combination (2 * c 2 * al - c 2 * ga * c 0 * c 1 - 2 * c 2 ^ 2 * ga * c 0 - 2 * c 2 ^ 2 * ga * c 1 - c 2 ^ 3 * ga) * h2

/-- Lemma 5.1, the function `ρ = f/x`: `f(p) = x(p) (β + γ(σ + x(p)))`. -/
theorem common_line_rho {c f : Fin 3 → F} {β γ : F} (hf : f = (β + γ * sig c) • c + γ • phi c)
    (p : Palette) : ev f (pc p) = ev c (pc p) * (β + γ * (sig c + ev c (pc p))) := by
  rw [hf, ev_add_left, ev_smul_left, ev_smul_left, ev_phi_pc]; ring

/-- Lemma 5.1, restriction to `K`: `f|_K = γ Φ|_K`. -/
theorem common_line_ker {c f : Fin 3 → F} {β γ : F} (hf : f = (β + γ * sig c) • c + γ • phi c)
    {k : Fin 3 → F} (hk : ev c k = 0) : ev f k = γ * ev (phi c) k := by
  rw [hf, ev_add_left, ev_smul_left, ev_smul_left, hk]; ring

/-- **Lemma 5.1** (`lem:common-line`) in the paper's form.  Let `V` be a space of functions on
the palettes that contains the constants, is invariant under `ρ ↦ ρ⋆`, and whose elements are
`f/x` up to constants for linear forms `f` (the space `V_*` of Section 4 has these properties).
Then every `ρ ∈ V` has the form `ρ(p) = β + γ(σ + x(p))`. -/
theorem lemma_5_1 {c : Fin 3 → F} (hc : Full c) (V : Submodule F (Palette → F))
    (hconst : ∀ t : F, (fun _ ↦ t) ∈ V)
    (hrep : ∀ ρ ∈ V, ∃ f : Fin 3 → F, ∃ t : F, ∀ p, ρ p = ev f (pc p) / ev c (pc p) + t)
    (hstar : ∀ ρ ∈ V, (fun p ↦ ρ p.compl) ∈ V) :
    ∀ ρ ∈ V, ∃ β γ : F, ∀ p, ρ p = β + γ * (sig c + ev c (pc p)) := by
  intro ρ hρ
  obtain ⟨f, t, hft⟩ := hrep ρ hρ
  have hρ' : (fun p ↦ ρ p - t) ∈ V := sub_mem hρ (hconst t)
  obtain ⟨g, t', hgt⟩ := hrep _ (hstar _ hρ')
  -- `ρ - t = f/x` and `(ρ - t)⋆ = (g + t' χ)/x`
  have htr : ∀ p : Palette, ev f (pc p) * ev c (pc p.compl) =
      ev c (pc p) * ev (g + t' • c) (pc p.compl) := by
    intro p
    have h1 := hgt p.compl
    simp only [Palette.compl_compl] at h1
    have hx := hc p
    have hx' := hc p.compl
    rw [hft p] at h1
    rw [ev_add_left, ev_smul_left]
    field_simp at h1
    linear_combination h1
  obtain ⟨β, γ, hf⟩ := common_line_core hc htr
  refine ⟨β + t, γ, fun p ↦ ?_⟩
  rw [hft p, common_line_rho hf p]
  field_simp [hc p]
  ring

theorem Full.exists_one {c : Fin 3 → F} (hc : Full c) : ∃ w : Fin 3 → F, ev c w = 1 :=
  ⟨(c 0)⁻¹ • Pi.single 0 1, by rw [ev_smul, ev_single, inv_mul_cancel₀ (hc.ne_zero 0)]⟩

/-- `Φ|_K ≠ 0`: there is `w ∈ K` with `Φ(w) = 1`. -/
theorem exists_phi_eq_one {c : Fin 3 → F} (hc : Full c) :
    ∃ w : Fin 3 → F, ev c w = 0 ∧ ev (phi c) w = 1 := by
  have h0 := hc.ne_zero 0
  have h1 := hc.ne_zero 1
  have h01 : c 0 + c 1 ≠ 0 := by
    intro h; apply hc.ne01; linear_combination h - c 1 * two_eq_zero' (F := F)
  have hne : c 0 * c 1 * (c 0 + c 1) ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) h01
  refine ⟨(c 0 * c 1 * (c 0 + c 1))⁻¹ • ![c 1, c 0, 0], ?_, ?_⟩
  · rw [ev_smul, ev_three]
    simp
    right; linear_combination c 0 * c 1 * two_eq_zero' (F := F)
  · rw [ev_smul, ev_three]
    simp only [phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
    field_simp

/-- A linear form on `F³` that is `f k = f w Φ(k)` on `K` (the form in which Lemma 5.1 is used
for `(eq:product)`). -/
theorem slice_line {c : Fin 3 → F} (hc : Full c) (f g : (Fin 3 → F) →ₗ[F] F)
    (htr : ∀ p : Palette, f (pc p) * ev c (pc p.compl) = ev c (pc p) * g (pc p.compl))
    {w k : Fin 3 → F} (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) (hk : ev c k = 0) :
    f k = f w * ev (phi c) k := by
  obtain ⟨β, γ, hf⟩ := common_line_core hc (f := fun a ↦ f (Pi.single a 1))
    (g := fun a ↦ g (Pi.single a 1)) (fun p ↦ by rw [← lin_ev, ← lin_ev]; exact htr p)
  rw [lin_ev f k, lin_ev f w, common_line_ker hf hk, common_line_ker hf hw, hw1, mul_one]

/-- A bilinear form on `D_F × D_F` that vanishes on `K × K` has the form `β ⊗ χ + χ ⊗ γ`. -/
theorem bilin_decomp {c : Fin 3 → F} (hc : Full c)
    (B : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] F)
    (hB : ∀ k k', ev c k = 0 → ev c k' = 0 → B k k' = 0) :
    ∃ β γ : Fin 3 → F, ∀ v w, B v w = ev β v * ev c w + ev c v * ev γ w := by
  obtain ⟨w0, hw0⟩ := Full.exists_one hc
  refine ⟨fun a ↦ B (Pi.single a 1) w0 - c a * B w0 w0, fun a ↦ B w0 (Pi.single a 1),
    fun v w ↦ ?_⟩
  have hβ : ev (fun a ↦ B (Pi.single a 1) w0 - c a * B w0 w0) v =
      B v w0 - ev c v * B w0 w0 := by
    have : (fun a ↦ B (Pi.single a 1) w0 - c a * B w0 w0) =
        (fun a ↦ B.flip w0 (Pi.single a 1)) - (B w0 w0) • c := by
      funext a; simp [mul_comm]
    rw [this, sub_eq_add_neg, ev_add_left, ← neg_smul, ev_smul_left, ← lin_ev]
    simp; ring
  have hγ : ev (fun a ↦ B w0 (Pi.single a 1)) w = B w0 w := (lin_ev (B w0) w).symm
  rw [hβ, hγ]
  have hK := hB (v - ev c v • w0) (w - ev c w • w0)
    (by rw [ev_sub, ev_smul, hw0]; ring) (by rw [ev_sub, ev_smul, hw0]; ring)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hK
  linear_combination hK

/-- The final step of Proposition 5.2: the polynomial `h t² + hσ t + hσ² + k` has the three
distinct roots `X_1, X_2, X_3` only if `h = 0`. -/
theorem quad_roots {c : Fin 3 → F} (hc : Full c) {h k : F}
    (hroot : ∀ a : Fin 3, h * c a ^ 2 + h * sig c * c a + h * sig c ^ 2 + k = 0) : h = 0 := by
  have e0 := hroot 0
  have e1 := hroot 1
  rw [sig_three] at e0 e1
  have : h * ((c 0 - c 1) * c 2) = 0 := by
    linear_combination e0 - e1 + (h * c 1 ^ 2 - h * c 0 ^ 2) * two_eq_zero' (F := F)
  rcases mul_eq_zero.mp this with h' | h'
  · exact h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd (sub_eq_zero.mp h'') hc.ne01
    · exact absurd h'' (hc.ne_zero 2)

/-! ### Normalised palettes -/

/-- `v(p) = p / x(p)`, so that `χ(v(p)) = 1` and `Φ(v(p)) = x(p)`. -/
noncomputable def vv (c : Fin 3 → F) (p : Palette) : Fin 3 → F := (ev c (pc p))⁻¹ • pc p

theorem ev_vv {c : Fin 3 → F} (hc : Full c) (p : Palette) : ev c (vv c p) = 1 := by
  rw [vv, ev_smul, inv_mul_cancel₀ (hc p)]

theorem phi_vv {c : Fin 3 → F} (hc : Full c) (p : Palette) :
    ev (phi c) (vv c p) = ev c (pc p) := by
  rw [vv, ev_smul, ev_phi_pc]
  field_simp [hc p]

theorem x_ePal (c : Fin 3 → F) (a : Fin 3) : ev c (pc (ePal a)) = c a := by
  rw [pc_ePal, ev_single]

/-- Lemma 5.1 for a pair of slice forms related by the transfer identity: their restrictions to
`K` are the *same* multiple of `Φ|_K` (in the notation of Lemma 5.1, `ρ` and `ρ⋆` have the same
coefficient `γ`).  Normalised by `w ∈ K` with `Φ(w) = 1`: `f(w) = g(w)`. -/
theorem slice_same {c : Fin 3 → F} (hc : Full c) (f g : (Fin 3 → F) →ₗ[F] F)
    (htr : ∀ p : Palette, f (pc p) * ev c (pc p.compl) = ev c (pc p) * g (pc p.compl))
    {w : Fin 3 → F} (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) : f w = g w := by
  have htr' : ∀ p : Palette, ev (fun a ↦ f (Pi.single a 1)) (pc p) * ev c (pc p.compl) =
      ev c (pc p) * ev (fun a ↦ g (Pi.single a 1)) (pc p.compl) := fun p ↦ by
    rw [← lin_ev, ← lin_ev]; exact htr p
  have htr2 : ∀ p : Palette, ev (fun a ↦ g (Pi.single a 1)) (pc p) * ev c (pc p.compl) =
      ev c (pc p) * ev (fun a ↦ f (Pi.single a 1)) (pc p.compl) := fun p ↦ by
    have := htr' p.compl
    rw [Palette.compl_compl] at this
    linear_combination -this
  obtain ⟨β, γ, hf⟩ := common_line_core hc htr'
  obtain ⟨β', γ', hg⟩ := common_line_core hc htr2
  have hfw : f w = γ := by rw [lin_ev f w, common_line_ker hf hw, hw1, mul_one]
  have hgw : g w = γ' := by rw [lin_ev g w, common_line_ker hg hw, hw1, mul_one]
  rw [hfw, hgw]
  have key : ∀ p : Palette, β + γ * sig c + γ * ev c (pc p) = β' + γ' * ev c (pc p) := by
    intro p
    have h1 := htr' p
    rw [common_line_rho hf p, common_line_rho hg p.compl, ev_pc_compl] at h1
    have hx := hc p
    have hx' : ev c (pc p) + sig c ≠ 0 := by rw [← ev_pc_compl]; exact hc p.compl
    have h3 := mul_left_cancel₀ (mul_ne_zero hx hx')
      (show ev c (pc p) * (ev c (pc p) + sig c) * (β + γ * (sig c + ev c (pc p))) =
        ev c (pc p) * (ev c (pc p) + sig c) *
          (β' + γ' * (sig c + (ev c (pc p) + sig c))) by linear_combination h1)
    linear_combination h3 + γ' * sig c * two_eq_zero' (F := F)
  have e0 := key (ePal 0)
  have e1 := key (ePal 1)
  rw [x_ePal] at e0 e1
  have h4 : (γ - γ') * (c 0 - c 1) = 0 := by linear_combination e0 - e1
  rcases mul_eq_zero.mp h4 with h | h
  · linear_combination h
  · exact absurd (sub_eq_zero.mp h) hc.ne01

end Aligned
end CompatibleDecompositions
end GraphPuzzles
