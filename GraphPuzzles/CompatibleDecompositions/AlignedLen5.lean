module

public import GraphPuzzles.CompatibleDecompositions.AlignedSlice

@[expose] public section

/-!
# Proposition 5.2: aligned cycles of length five

Positions are `ZMod 5` through a cyclic labelling `L`, all functionals equal `χ = c` (full),
and `ψ` is a cocycle of `𝒞_C` of degree `2` (a linear form vanishing on `∂(𝒞_C)`).  With
`v(p) = p/x(p)`:

* `FF φ i p q = φ(v_i(p) ∧ v_{i+2}(q))`, `GG φ i p = φ(v_i(p) ∧ v_{i+1}(p⋆))`;
  `n5_1`, `n5_2` are the identities (5.1), (5.2) for every cocycle `φ`.
* `eq_product5`: (eq:product) for the placement `{i, i+2}`,
  `ψ(k ∧ k') = h_i Φ(k) Φ(k')` on `K_i ⊗ K_{i+2}`, from Lemma 5.1 (`slice_K`).
* `len5_core`: if `ψ` is nonzero on some kernel product on a placement, a contradiction.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions
namespace Aligned

open Finset Submodule

variable {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Arithmetic of `ZMod 5` -/

theorem z5_shape_a : ∀ i : ZMod 5, DimerShape {i + 2} i (i + 4) := by decide +kernel
theorem z5_shape_b : ∀ i : ZMod 5, DimerShape {i + 2} (i + 4) i := by decide +kernel
theorem z5_shape_c : ∀ i : ZMod 5, DimerShape {i} (i + 2) (i + 3) := by decide +kernel

theorem z5_triple_pairs : ∀ i : ZMod 5, ∀ a ∈ ({i, i + 1, i + 2} : Finset (ZMod 5)),
    a + 1 ∈ ({i, i + 1, i + 2} : Finset (ZMod 5)) → a = i ∨ a = i + 1 := by decide +kernel

theorem z5_triple_cent : ∀ i : ZMod 5, ∀ b ∈ ({i, i + 1, i + 2} : Finset (ZMod 5)),
    b - 1 ∈ ({i, i + 1, i + 2} : Finset (ZMod 5)) →
      b + 1 ∈ ({i, i + 1, i + 2} : Finset (ZMod 5)) → b = i + 1 := by decide +kernel

theorem z5_41 : ∀ i : ZMod 5, i + 4 + 1 = i := by decide
theorem z5_14 : ∀ i : ZMod 5, i + 1 + 4 = i := by decide
theorem z5_24 : ∀ i : ZMod 5, i + 2 + 4 = i + 1 := by decide
theorem z5_cases : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
theorem z5_32 : ∀ i : ZMod 5, i + 3 + 2 = i := by decide
theorem z5_42 : ∀ i : ZMod 5, i + 4 + 2 = i + 1 := by decide
theorem z5_222 : ∀ i : ZMod 5, i + 1 = i + 2 + 2 + 2 := by decide

/-! ### The algebra of Proposition 5.2 -/

/-- The computation of Proposition 5.2, for arbitrary functions satisfying the decomposition
`F_i(p,q) = b_i(p) + c_i(q) + h_i x(p) x(q)` and the identities (5.1), (5.2): all `h_i` are
equal to `h = h_0`, and `h(x² + σx + σ²)` is constant in `p`. -/
theorem alg5 [CharP F 2] {x : Palette → F} {σ : F} (hx : ∀ p, x p.compl = x p + σ)
    {p0 p1 : Palette} (h01 : x p0 ≠ x p1) (h : ZMod 5 → F) (b c G : ZMod 5 → Palette → F)
    (FF : ZMod 5 → Palette → Palette → F)
    (hA : ∀ i p q, FF i p q = b i p + c i q + h i * x p * x q)
    (hB : ∀ i p q, FF i p q + FF (i + 2) q p.compl + G (i + 4) p.compl = 0)
    (hC : ∀ i p, FF i p p + G i p + G (i + 1) p.compl = 0) :
    (∀ i, h i = h 0) ∧ ∃ K : F, ∀ p, h 0 * x p ^ 2 + h 0 * σ * x p + h 0 * σ ^ 2 + K = 0 := by
  have hB' : ∀ i p q, b i p + c i q + h i * x p * x q + b (i + 2) q + c (i + 2) p.compl +
      h (i + 2) * x q * (x p + σ) + G (i + 4) p.compl = 0 := by
    intro i p q
    have := hB i p q
    rw [hA, hA, hx] at this
    linear_combination this
  -- Step 1: `h_i = h_{i+2}` by the four-point trick.
  have h2 : ∀ i, h (i + 2) = h i := by
    intro i
    have e1 := hB' i p0 p0
    have e2 := hB' i p0 p1
    have e3 := hB' i p1 p0
    have e4 := hB' i p1 p1
    have hs : (h i + h (i + 2)) * (x p0 + x p1) ^ 2 = 0 := by
      linear_combination e1 + e2 + e3 + e4 - (b i p0 + b i p1 + c i p0 + c i p1 + b (i + 2) p0 +
        b (i + 2) p1 + c (i + 2) p0.compl + c (i + 2) p1.compl + σ * h (i + 2) * (x p0 + x p1) +
        G (i + 4) p0.compl + G (i + 4) p1.compl) * (two_eq_zero' (F := F))
    have hne : x p0 + x p1 ≠ 0 := fun h' ↦ h01 (by linear_combination h' - x p1 * (two_eq_zero' (F := F)))
    have hz : h i + h (i + 2) = 0 := by
      rcases mul_eq_zero.mp hs with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') hne
    linear_combination hz - h i * (two_eq_zero' (F := F))
  -- Step 2: all `h_i` are equal.
  have q1 : ∀ i : ZMod 5, h (i + 1) = h i := fun i ↦ by rw [z5_222, h2, h2, h2]
  have hall : ∀ i, h i = h 0 := by
    intro i
    rcases z5_cases i with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [show (1 : ZMod 5) = 0 + 1 by decide, q1]
    · rw [show (2 : ZMod 5) = 0 + 1 + 1 by decide, q1, q1]
    · rw [show (3 : ZMod 5) = 0 + 1 + 1 + 1 by decide, q1, q1, q1]
    · rw [show (4 : ZMod 5) = 0 + 1 + 1 + 1 + 1 by decide, q1, q1, q1, q1]
  refine ⟨hall, ?_⟩
  set H := h 0 with hH
  have hA' : ∀ i p q, FF i p q = b i p + c i q + H * x p * x q := fun i p q ↦ by
    rw [hA, hall]
  -- Step 3: `c_j(r) + b_{j+2}(r) + hσx(r)` is a constant `k_j`.
  set k : ZMod 5 → F := fun j ↦ c j p0 + b (j + 2) p0 + H * σ * x p0 with hk
  have hD : ∀ j r, c j r + b (j + 2) r + H * σ * x r = k j := by
    intro j r
    have e1 := hB' j p0 r
    have e2 := hB' j p0 p0
    rw [hall, hall (j + 2)] at e1 e2
    simp only [hk]
    linear_combination e1 - e2 - H * x p0 * (x r - x p0) * (two_eq_zero' (F := F))
  -- Step 4: the identity (5.2) with the `G`s eliminated.
  have key : ∀ i p, H * x p ^ 2 + H * σ * x p + H * σ ^ 2 +
      (k i + k (i + 1) + k (i + 2) + k (i + 3) + k (i + 4)) = 0 := by
    intro i p
    have eC := hC i p
    have eB1 := hB (i + 1) p.compl p0
    have eB2 := hB (i + 2) p p0
    rw [Palette.compl_compl, show i + 1 + 2 = i + 3 by ring, z5_14] at eB1
    rw [show i + 2 + 2 = i + 4 by ring, z5_24] at eB2
    have d1 := hD i p
    have d2 := hD (i + 3) p
    rw [z5_32] at d2
    have d3 := hD (i + 4) p.compl
    rw [z5_42, hx] at d3
    have d4 := hD (i + 1) p0
    rw [show i + 1 + 2 = i + 3 by ring] at d4
    have d5 := hD (i + 2) p0
    rw [show i + 2 + 2 = i + 4 by ring] at d5
    rw [hA', hA'] at eB1 eB2
    rw [hA'] at eC
    rw [hx] at eB1 eB2
    linear_combination eC - eB1 - eB2 + d1 + d2 + d3 + d4 + d5 + (-(H * x p * σ) +
      2 * H * x p * x p0 + (k i + k (i + 1) + k (i + 2) + k (i + 3) + k (i + 4)) - b i p -
      c i p) * (two_eq_zero' (F := F))
  exact ⟨_, key 0⟩

/-! ### The functions `F_i`, `G_i` and the identities (5.1), (5.2) -/

section Len5

variable {adj : α → α → Prop} {V : Finset α} (L : CycLabel adj V 5)

/-- `F_i(p, q) = φ(v_i(p) ∧ v_{i+2}(q))`. -/
noncomputable def FF (φ : Ch F α →ₗ[F] F) (c : Fin 3 → F) (i : ZMod 5) (p q : Palette) : F :=
  φ (vz L.e {i, i + 2} (a2 i (vv c p) (vv c q)))

/-- `G_i(p) = φ(v_i(p) ∧ v_{i+1}(p⋆))`. -/
noncomputable def GG (φ : Ch F α →ₗ[F] F) (c : Fin 3 → F) (i : ZMod 5) (p : Palette) : F :=
  φ (vz L.e {i, i + 1} (a2 i (vv c p) (vv c p.compl)))

/-- `ψ(v_i ∧ w_{i+2})` for arbitrary vectors. -/
noncomputable def B5 (φ : Ch F α →ₗ[F] F) (i : ZMod 5) (v w : Fin 3 → F) : F :=
  φ (vz L.e {i, i + 2} (a2 i v w))

variable [CharP F 2] {χ : Fnl F α} {c : Fin 3 → F}

/-- Identity (5.1): the boundary of `v_{i-1}(p⋆) ∧ v_i(p) ∧ v_{i+2}(q)`. -/
theorem n5_1 (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (φ : Ch F α →ₗ[F] F)
    (hφ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), φ (bd χ y) = 0) (i : ZMod 5)
    (p q : Palette) :
    FF L φ c i p q + FF L φ c (i + 2) q p.compl + GG L φ c (i + 4) p.compl = 0 := by
  set Q : ZMod 5 → Palette := fun t ↦ if t = i + 4 then p.compl else if t = i then p else q
    with hQdef
  obtain ⟨-, -, -, hpairs, hcent, hcard⟩ := z5_shape_b i
  have hmem : vz L.e {i + 4, i, i + 2} (fun t ↦ vv c (Q t)) ∈
      (oddSp adj V : Submodule F (Ch F α)) :=
    vz_vv_mem L.inj L rfl c (zface_dimer hpairs hcent (by simp +decide [Q])) hcard
  have h0 := hφ _ hmem
  rw [bd_three L.inj hχ (by simp +decide) (by simp +decide) (by simp +decide) _
    (fun t ↦ ev_vv hc (Q t)), map_add, map_add] at h0
  have t1 : vz L.e {i, i + 2} (fun t ↦ vv c (Q t)) = vz L.e {i, i + 2} (a2 i (vv c p) (vv c q)) :=
    vz_pair_eq L.inj (by simp +decide) _ (by simp +decide [Q]) (by simp +decide [Q])
  have t2 : vz L.e {i + 4, i + 2} (fun t ↦ vv c (Q t)) =
      vz L.e {i + 2, i + 2 + 2} (a2 (i + 2) (vv c q) (vv c p.compl)) := by
    rw [show i + 2 + 2 = i + 4 by ring, Finset.pair_comm]
    exact vz_pair_eq L.inj (by simp +decide) _ (by simp +decide [Q]) (by simp +decide [Q])
  have t3 : vz L.e {i + 4, i} (fun t ↦ vv c (Q t)) =
      vz L.e {i + 4, i + 4 + 1} (a2 (i + 4) (vv c p.compl) (vv c p.compl.compl)) := by
    rw [z5_41, Palette.compl_compl]
    exact vz_pair_eq L.inj (by simp +decide) _ (by simp +decide [Q]) (by simp +decide [Q])
  rw [t1, t2, t3] at h0
  simp only [FF, GG]
  linear_combination h0

/-- Identity (5.2): the boundary of the triple `v_i(p) ∧ v_{i+1}(p⋆) ∧ v_{i+2}(p)`. -/
theorem n5_2 (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (φ : Ch F α →ₗ[F] F)
    (hφ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), φ (bd χ y) = 0) (i : ZMod 5)
    (p : Palette) :
    FF L φ c i p p + GG L φ c i p + GG L φ c (i + 1) p.compl = 0 := by
  set Q : ZMod 5 → Palette := fun t ↦ if t = i + 1 then p.compl else p with hQdef
  have hface : ZFace {i, i + 1, i + 2} Q := by
    refine ⟨fun a ha ha1 ↦ ?_, fun b hb b' hb' h1 h2 h1' h2' ↦ ?_⟩
    · rcases z5_triple_pairs i a ha ha1 with rfl | rfl
      · simp +decide [Q]
      · simp +decide [Q, add_assoc]
    · rw [z5_triple_cent i b hb h1 h2, z5_triple_cent i b' hb' h1' h2']
  have hmem : vz L.e {i, i + 1, i + 2} (fun t ↦ vv c (Q t)) ∈
      (oddSp adj V : Submodule F (Ch F α)) :=
    vz_vv_mem L.inj L rfl c hface (by
      rw [Finset.card_insert_of_notMem (by simp +decide),
        Finset.card_pair (by simp +decide)])
  have h0 := hφ _ hmem
  rw [bd_three L.inj hχ (by simp +decide) (by simp +decide) (by simp +decide) _
    (fun t ↦ ev_vv hc (Q t)), map_add, map_add] at h0
  have t1 : vz L.e {i + 1, i + 2} (fun t ↦ vv c (Q t)) =
      vz L.e {i + 1, i + 1 + 1} (a2 (i + 1) (vv c p.compl) (vv c p.compl.compl)) := by
    rw [show i + 1 + 1 = i + 2 by ring, Palette.compl_compl]
    exact vz_pair_eq L.inj (by simp +decide) _ (by simp +decide [Q]) (by simp +decide [Q])
  have t2 : vz L.e {i, i + 2} (fun t ↦ vv c (Q t)) = vz L.e {i, i + 2} (a2 i (vv c p) (vv c p)) :=
    vz_pair_eq L.inj (by simp +decide) _ (by simp +decide [Q]) (by simp +decide [Q])
  have t3 : vz L.e {i, i + 1} (fun t ↦ vv c (Q t)) =
      vz L.e {i, i + 1} (a2 i (vv c p) (vv c p.compl)) :=
    vz_pair_eq L.inj (by simp +decide) _ (by simp +decide [Q]) (by simp +decide [Q])
  rw [t1, t2, t3] at h0
  simp only [FF, GG]
  linear_combination h0

/-- (eq:product) for the placement `{i, i+2}` of the 5-cycle: on `K_i ⊗ K_{i+2}`,
`ψ = h_i Φ ⊗ Φ` with `h_i = ψ(w ∧ w)`.  Both positions of the placement are next to its double
gap `{i+3, i+4}`, so Lemma 5.1 applies to both slice forms directly. -/
theorem eq_product5 (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) {w : Fin 3 → F}
    (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) (i : ZMod 5) {k k' : Fin 3 → F}
    (hk : ev c k = 0) (hk' : ev c k' = 0) :
    B5 L ψ i k k' = B5 L ψ i w w * ev (phi c) k * ev (phi c) k' := by
  have s1 := slice_K L.inj L rfl hc hχ ψ hψ (z5_shape_a i) (fun _ ↦ k')
    (fun _ _ ↦ hk') hw hw1 hk
  have s2 := slice_K L.inj L rfl hc hχ ψ hψ (z5_shape_c i) (fun _ ↦ w)
    (fun _ _ ↦ hw) hw hw1 hk'
  have hne : i ≠ i + 2 := by simp +decide
  have sw : ∀ x y : Fin 3 → F, B5 L ψ i x y =
      ψ (vz L.e (insert (i + 2) {i}) (Function.update (fun _ ↦ x) (i + 2) y)) := by
    intro x y
    simp only [B5]
    rw [vz_pair_swap L.inj hne]
    rfl
  have e1 : B5 L ψ i k k' = B5 L ψ i w k' * ev (phi c) k := s1
  rw [e1, sw w k', s2, ← sw w w]; ring

/-- `B_i` as a bilinear form. -/
noncomputable def B5L (ψ : Ch F α →ₗ[F] F) (i : ZMod 5) :
    (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] F :=
  LinearMap.mk₂ F (B5 L ψ i)
    (fun v v' w ↦ by
      simp only [B5, a2]; rw [vz_update_add L.inj (by simp), map_add])
    (fun t v w ↦ by
      simp only [B5, a2]; rw [vz_update_smul L.inj (by simp), map_smul, smul_eq_mul])
    (fun v w w' ↦ by
      have hne : i ≠ i + 2 := by simp +decide
      simp only [B5]
      rw [vz_pair_swap L.inj hne, vz_pair_swap L.inj hne, vz_pair_swap L.inj hne]
      simp only [a2]
      rw [vz_update_add L.inj (by simp), map_add])
    (fun t v w ↦ by
      have hne : i ≠ i + 2 := by simp +decide
      simp only [B5]
      rw [vz_pair_swap L.inj hne, vz_pair_swap L.inj hne]
      simp only [a2]
      rw [vz_update_smul L.inj (by simp), map_smul, smul_eq_mul])

theorem B5L_apply (ψ : Ch F α →ₗ[F] F) (i : ZMod 5) (v w : Fin 3 → F) :
    B5L L ψ i v w = B5 L ψ i v w := rfl

/-- The decomposition `ψ(v_i ∧ w_{i+2}) = β_i(v) χ(w) + χ(v) γ_i(w) + h_i Φ(v) Φ(w)`. -/
theorem decomp5 (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) {w : Fin 3 → F}
    (hw : ev c w = 0) (hw1 : ev (phi c) w = 1) (i : ZMod 5) :
    ∃ β γ : Fin 3 → F, ∀ v v', B5 L ψ i v v' =
      ev β v * ev c v' + ev c v * ev γ v' + B5 L ψ i w w * ev (phi c) v * ev (phi c) v' := by
  let PP : (Fin 3 → F) →ₗ[F] (Fin 3 → F) →ₗ[F] F :=
    LinearMap.mk₂ F (fun v v' ↦ ev (phi c) v * ev (phi c) v')
      (fun v v' w ↦ by rw [ev_add, add_mul])
      (fun t v w ↦ by rw [ev_smul, smul_eq_mul, mul_assoc])
      (fun v w w' ↦ by rw [ev_add, mul_add])
      (fun t v w ↦ by rw [ev_smul, smul_eq_mul, mul_left_comm])
  obtain ⟨β, γ, hβγ⟩ := bilin_decomp hc (B5L L ψ i - B5 L ψ i w w • PP) (fun k k' hk hk' ↦ by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, B5L_apply, PP, LinearMap.mk₂_apply,
      smul_eq_mul]
    rw [eq_product5 L hc hχ ψ hψ hw hw1 i hk hk']; ring)
  refine ⟨β, γ, fun v v' ↦ ?_⟩
  have := hβγ v v'
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, B5L_apply, PP, LinearMap.mk₂_apply,
    smul_eq_mul] at this
  linear_combination this

/-- **Proposition 5.2, core.**  On an aligned `5`-cycle (all functionals equal to a full `c`)
every cocycle of `𝒞_C` vanishes on the kernel products `K_i ⊗ K_{i+2}` of every placement
`{i, i+2}`. -/
theorem len5_core (hc : Full c) (hχ : ∀ t, χ (L.e t) = c) (ψ : Ch F α →ₗ[F] F)
    (hψ : ∀ y ∈ (oddSp adj V : Submodule F (Ch F α)), ψ (bd χ y) = 0) (i : ZMod 5)
    {k k' : Fin 3 → F} (hk : ev c k = 0) (hk' : ev c k' = 0) :
    ψ (vz L.e {i, i + 2} (a2 i k k')) = 0 := by
  obtain ⟨w, hw, hw1⟩ := exists_phi_eq_one hc
  choose β γ hβγ using fun j ↦ decomp5 L hc hχ ψ hψ hw hw1 j
  set hh : ZMod 5 → F := fun j ↦ B5 L ψ j w w with hhh
  have hA : ∀ j p q, FF L ψ c j p q = ev (β j) (vv c p) + ev (γ j) (vv c q) +
      hh j * ev c (pc p) * ev c (pc q) := by
    intro j p q
    have := hβγ j (vv c p) (vv c q)
    rw [ev_vv hc, ev_vv hc, phi_vv hc, phi_vv hc] at this
    show B5 L ψ j (vv c p) (vv c q) = _
    rw [this]; ring
  obtain ⟨hall, K, hK⟩ := alg5 (x := fun p ↦ ev c (pc p)) (σ := sig c)
    (fun p ↦ ev_pc_compl c p) (p0 := ePal 0) (p1 := ePal 1)
    (by simp only [x_ePal]; exact hc.ne01) hh (fun j p ↦ ev (β j) (vv c p))
    (fun j q ↦ ev (γ j) (vv c q)) (GG L ψ c) (FF L ψ c) hA (n5_1 L hc hχ ψ hψ)
    (n5_2 L hc hχ ψ hψ)
  have h0 : hh 0 = 0 := quad_roots hc (k := K) fun a ↦ by
    have := hK (ePal a)
    simp only [x_ePal] at this
    exact this
  have e := eq_product5 L hc hχ ψ hψ hw hw1 i hk hk'
  rw [B5] at e
  rw [e, show B5 L ψ i w w = hh i from rfl, hall i, h0]
  ring

end Len5

end Aligned
end CompatibleDecompositions
end GraphPuzzles
