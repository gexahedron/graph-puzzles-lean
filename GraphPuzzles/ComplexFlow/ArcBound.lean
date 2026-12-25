module

public import GraphPuzzles.ComplexFlow.Half
public import GraphPuzzles.ComplexFlow.Double
public import GraphPuzzles.ComplexFlow.Arcs

@[expose] public section

/-!
# Lemma 3.1 (arcbound)

For an arc whose first and last sides have deficits `p, q`, we prove `eq:single`
(`h ≥ g(p) + g(q)`) and `eq:double` (`h ≥ (min(p,10/3) + min(q,10/3))/3` if `p, q ≥ 1`), and
assemble them, for a polygon configuration, into the structure `ArcData` used by Lemma 3.2.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-! ### The corner bounds on `W` -/

theorem WW_box_one {x z : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 144 / 100) (hz1 : 1 ≤ z)
    (hz2 : z ≤ 123 / 100) : aa + 9 / 10 * UU < WW x z := by
  have hc := cos_box_one
  have hC : cosRule x z 1 ≤ 25865 / 35424 := by
    unfold cosRule
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hz1),
      mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hz2),
      mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hz2),
      mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hz1),
      mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2),
      mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hz2)]
  have hU := UU_pos; have := UU_lt; have := aa_lt; have := pi_gt'
  apply lt_arccos_of_lt_cos (by linarith [aa_pos]) (by nlinarith)
    (by have := cosRule_nonneg (x := x) (z := z) ⟨hx1, by linarith [RR_gt]⟩
          ⟨hz1, by linarith [RR_gt]⟩; linarith)
  linarith

theorem WW_box_two {x z : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 123 / 100) (hz1 : 1 ≤ z)
    (hz2 : z ≤ 123 / 100) : aa + 3 / 2 * UU < WW x z := by
  have hc := cos_box_two
  have hC : cosRule x z 1 ≤ 20258 / 30258 := by
    unfold cosRule
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hz1),
      mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hz2),
      mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hz2),
      mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hz1),
      mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx2),
      mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hz2)]
  have hU := UU_pos; have := UU_lt; have := aa_lt; have := pi_gt'
  apply lt_arccos_of_lt_cos (by linarith [aa_pos]) (by nlinarith)
    (by have := cosRule_nonneg (x := x) (z := z) ⟨hx1, by linarith [RR_gt]⟩
          ⟨hz1, by linarith [RR_gt]⟩; linarith)
  linarith

/-! ### Values of `g` and `T` used at the corners -/

theorem mem_one : (1 : ℝ) ∈ Icc 0 NN := ⟨zero_le_one, by linarith [MM_gt, NN_gt_MM]⟩
theorem mem_ten_thirds : (10 / 3 : ℝ) ∈ Icc 0 NN := ⟨by norm_num, by linarith [MM_gt, NN_gt_MM]⟩
theorem mem_NN : NN ∈ Icc 0 NN := ⟨NN_pos.le, le_rfl⟩

theorem Tp_sub_aa {p : ℝ} (hp : p ∈ Icc 0 NN) : Tp p - aa = UU * gg p / 2 := by
  rw [gg_of_nonneg hp.1 hp.2]; field_simp [UU_pos.ne']

theorem gg_one_gt : 11 / 30 < gg 1 := by
  have hsub : ConcaveOn ℝ (Icc 0 (3 / 2)) gg :=
    gg_concave_N.subset (Icc_subset_Icc le_rfl (by linarith [MM_gt, NN_gt_MM])) (convex_Icc _ _)
  have := concave_chord_le hsub (by norm_num) (x := 1) ⟨by norm_num, by norm_num⟩
  rw [gg_zero] at this
  have := gg_three_halves
  linarith

theorem gg_ten_thirds_gt : 11 / 12 < gg (10 / 3) := by
  have h := gg_mono ⟨by linarith [MM_gt], by linarith [MM_gt]⟩ ⟨by norm_num, by linarith [MM_gt]⟩
    (by linarith [MM_lt] : MM - 1 ≤ 10 / 3)
  have := gg_M_sub_one
  linarith

theorem rp_one_mem : 1 ≤ rp 1 ∧ rp 1 ≤ 144 / 100 :=
  ⟨(rp_InR mem_one).1, by have := mr_one_lt; exact this.le⟩

theorem rp_ten_thirds_mem : 1 ≤ rp (10 / 3) ∧ rp (10 / 3) ≤ 123 / 100 :=
  ⟨(rp_InR mem_ten_thirds).1, by have := mr_ten_thirds_lt; exact this.le⟩

theorem rp_NN_mem : 1 ≤ rp NN ∧ rp NN ≤ 123 / 100 := by rw [rp_NN]; norm_num

theorem Tp_eq_WW {p : ℝ} (hp : p ∈ Icc 0 NN) : Tp p = WW (rp p) RR := by
  have := alpha_mem hp
  exact mT_eq_WW (cc_pos.le.trans this.1) (this.2.trans gam_lt_pi.le)

/-! ### The three-point reduction -/

/-- A concave function minus `(U/3) min(p, 10/3)` attains its minimum over `[1, N]` at one of
`1, 10/3, N`. -/
theorem three_point {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Icc 0 NN) G) {p : ℝ} (hp : p ∈ Icc 1 NN) :
    min (min (G 1 - UU / 3 * 1) (G (10 / 3) - UU / 3 * (10 / 3))) (G NN - UU / 3 * (10 / 3)) ≤
      G p - UU / 3 * min p (10 / 3) := by
  have hN : (10 / 3 : ℝ) < NN := by linarith [MM_gt, NN_gt_MM]
  rcases le_or_gt p (10 / 3) with h | h
  · rw [min_eq_left h]
    have hsub : ConcaveOn ℝ (Icc 1 (10 / 3)) (fun p => G p - UU / 3 * p) := by
      have h1 := hG.subset (Icc_subset_Icc zero_le_one hN.le) (convex_Icc _ _)
      refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
      have := h1.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this ⊢
      have e : a * (G x - UU / 3 * x) + b * (G y - UU / 3 * y) =
          a * G x + b * G y - UU / 3 * (a * x + b * y) := by ring
      rw [e]; linarith
    have := concave_ge_min hsub ⟨hp.1, h⟩
    beta_reduce at this
    exact le_trans (min_le_left _ _) this
  · rw [min_eq_right h.le]
    have hsub : ConcaveOn ℝ (Icc (10 / 3) NN) G :=
      hG.subset (Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc _ _)
    have := concave_ge_min hsub ⟨h.le, hp.2⟩
    rw [min_le_iff, min_le_iff]
    rcases min_choice (G (10 / 3)) (G NN) with e | e
    · left; right; rw [e] at this; linarith
    · right; rw [e] at this; linarith

/-- The function `F(p, q) = T(p) + W(r(p), r(q)) + T(q) - 3a`. -/
noncomputable def FF (p q : ℝ) : ℝ := Tp p + WW (rp p) (rp q) + Tp q - 3 * aa

/-- The corner values of `F - (U/3)(min(p,10/3) + min(q,10/3))`. -/
theorem corner {p q : ℝ} (hp : p = 1 ∨ p = 10 / 3 ∨ p = NN) (hq : q = 1 ∨ q = 10 / 3 ∨ q = NN) :
    UU / 3 * (min p (10 / 3) + min q (10 / 3)) ≤ FF p q := by
  have hU := UU_pos
  have h1 := gg_one_gt
  have h2 := gg_ten_thirds_gt
  have h3 := gg_NN_gt
  have hm1 : min (1 : ℝ) (10 / 3) = 1 := by norm_num
  have hm2 : min (10 / 3 : ℝ) (10 / 3) = 10 / 3 := by norm_num
  have hm3 : min NN (10 / 3) = 10 / 3 := min_eq_right (by linarith [MM_gt, NN_gt_MM])
  have t1 := Tp_sub_aa mem_one
  have t2 := Tp_sub_aa mem_ten_thirds
  have t3 := Tp_sub_aa mem_NN
  have r1 := rp_one_mem
  have r2 := rp_ten_thirds_mem
  have r3 := rp_NN_mem
  -- large deficits: `T - a ≥ 0.37 U`
  have big : ∀ s, (s = 10 / 3 ∨ s = NN) →
      37 / 100 * UU ≤ Tp s - aa ∧ 1 ≤ rp s ∧ rp s ≤ 123 / 100 ∧ min s (10 / 3) = 10 / 3 := by
    rintro s (rfl | rfl)
    · refine ⟨by rw [t2]; nlinarith, r2.1, r2.2, hm2⟩
    · refine ⟨by rw [t3]; nlinarith, r3.1, r3.2, hm3⟩
  unfold FF
  rcases hp with rfl | hp
  · rcases hq with rfl | hq
    · -- `(1, 1)`: by `eq:cross`
      have hc := WW_cross (rp_InR mem_one) (rp_InR mem_one)
      rw [WW_comm RR, ← Tp_eq_WW mem_one] at hc
      rw [hm1]
      nlinarith
    · obtain ⟨b1, b2, b3, b4⟩ := big q hq
      have := WW_box_one r1.1 r1.2 b2 b3
      rw [hm1, b4]
      nlinarith
  · obtain ⟨a1, a2, a3, a4⟩ := big p hp
    rcases hq with rfl | hq
    · have := WW_box_one r1.1 r1.2 a2 a3
      rw [WW_comm] at this
      rw [hm1, a4]
      nlinarith
    · obtain ⟨b1, b2, b3, b4⟩ := big q hq
      have := WW_box_two a2 a3 b2 b3
      rw [a4, b4]
      nlinarith

/-- **The bound behind `eq:double`**: `F(p, q) ≥ (U/3)(min(p,10/3) + min(q,10/3))` on `[1,N]²`. -/
theorem FF_bound {p q : ℝ} (hp : p ∈ Icc 1 NN) (hq : q ∈ Icc 1 NN) :
    UU / 3 * (min p (10 / 3) + min q (10 / 3)) ≤ FF p q := by
  -- first reduce `p` to a corner, then `q`
  have red : ∀ p ∈ Icc 1 NN, ∀ q ∈ Icc 0 NN,
      ∃ p₀, (p₀ = 1 ∨ p₀ = 10 / 3 ∨ p₀ = NN) ∧
        FF p₀ q - UU / 3 * min p₀ (10 / 3) ≤ FF p q - UU / 3 * min p (10 / 3) := by
    intro p hp q hq
    have hG := Fp_concave (rp_InR hq)
    have := three_point hG hp
    have e : ∀ s, FF s q - UU / 3 * min s (10 / 3) =
        (Tp s + WW (rp s) (rp q) - UU / 3 * min s (10 / 3)) + (Tp q - 3 * aa) := by
      intro s; unfold FF; ring
    simp only [min_le_iff] at this
    rcases this with (h | h) | h
    · exact ⟨1, Or.inl rfl, by rw [e, e, min_eq_left (by norm_num : (1 : ℝ) ≤ 10 / 3)]; linarith⟩
    · exact ⟨10 / 3, Or.inr (Or.inl rfl), by rw [e, e, min_self]; linarith⟩
    · refine ⟨NN, Or.inr (Or.inr rfl), ?_⟩
      rw [e, e, min_eq_right (by linarith [MM_gt, NN_gt_MM] : (10 / 3 : ℝ) ≤ NN)]; linarith
  have symm : ∀ p q, FF p q = FF q p := by intro p q; unfold FF; rw [WW_comm]; ring
  have mem : ∀ s, (s = 1 ∨ s = 10 / 3 ∨ s = NN) → s ∈ Icc 0 NN := by
    rintro s (rfl | rfl | rfl)
    · exact mem_one
    · exact mem_ten_thirds
    · exact mem_NN
  obtain ⟨p₀, hp₀, h1⟩ := red p hp q ⟨by linarith [hq.1], hq.2⟩
  obtain ⟨q₀, hq₀, h2⟩ := red q hq p₀ (mem p₀ hp₀)
  rw [symm q₀ p₀, symm q p₀] at h2
  have := corner hp₀ hq₀
  linarith

/-! ### The arc estimates -/

section Arc

variable {y₁ x₁ ℓ₁ y₂ x₂ ℓ₂ m : ℝ} (S₁ : Outer y₁ x₁ ℓ₁) (S₂ : Outer y₂ x₂ ℓ₂)
  (hm : WW x₁ x₂ ≤ m)
include S₁ S₂ hm

/-- **`eq:single`** (angle form). -/
theorem arc_single :
    3 * aa + UU * (gg ((gam - tri y₁ ℓ₁ x₁) / UU) + gg ((gam - tri y₂ ℓ₂ x₂) / UU)) ≤
      tri y₁ x₁ ℓ₁ + m + tri y₂ x₂ ℓ₂ := by
  have h1 := S₁.half
  have h2 := S₂.half
  have hc := WW_cross S₁.hx S₂.hx
  rw [WW_comm RR] at hc
  nlinarith

/-- Equality in `eq:single` with nonnegative deficits forces equality in Lemma 4.1 on both
outer sides. -/
theorem arc_single_eq (hp₁ : tri y₁ ℓ₁ x₁ ≤ gam) (hp₂ : tri y₂ ℓ₂ x₂ ≤ gam)
    (heq : tri y₁ x₁ ℓ₁ + m + tri y₂ x₂ ℓ₂ ≤
      3 * aa + UU * (gg ((gam - tri y₁ ℓ₁ x₁) / UU) + gg ((gam - tri y₂ ℓ₂ x₂) / UU))) :
    (tri y₁ x₁ ℓ₁ = mT (tri y₁ ℓ₁ x₁) ∧ x₁ = mr (tri y₁ ℓ₁ x₁) ∧ ℓ₁ = 1 ∧ y₁ = RR) ∧
    (tri y₂ x₂ ℓ₂ = mT (tri y₂ ℓ₂ x₂) ∧ x₂ = mr (tri y₂ ℓ₂ x₂) ∧ ℓ₂ = 1 ∧ y₂ = RR) := by
  have h1 := S₁.half
  have h2 := S₂.half
  have hc := WW_cross S₁.hx S₂.hx
  rw [WW_comm RR] at hc
  have e1 := S₁.replace hp₁ InR_RR
  have e2 := S₂.replace hp₂ InR_RR
  rw [← mT_eq_WW S₁.al_pos.le S₁.al_lt_pi.le] at e1
  rw [← mT_eq_WW S₂.al_pos.le S₂.al_lt_pi.le] at e2
  -- `2a + U g(p) = 2 T` for `p ≥ 0`
  have hg : ∀ {y x ℓ : ℝ}, Outer y x ℓ → tri y ℓ x ≤ gam →
      2 * aa + UU * gg ((gam - tri y ℓ x) / UU) = 2 * mT (tri y ℓ x) := by
    intro y x ℓ S hp
    have hU := UU_pos
    have hc := S.cc_le_al
    have hp0 : 0 ≤ (gam - tri y ℓ x) / UU := div_nonneg (by linarith) hU.le
    have hpN : (gam - tri y ℓ x) / UU ≤ NN := by rw [div_le_iff₀ hU, NN_eq]; linarith
    rw [gg_of_nonneg hp0 hpN, Tp]
    have e : gam - UU * ((gam - tri y ℓ x) / UU) = tri y ℓ x := by field_simp; ring
    rw [e]; field_simp; ring
  have g1 := hg S₁ hp₁
  have g2 := hg S₂ hp₂
  exact ⟨e1.2 (by linarith), e2.2 (by linarith)⟩

/-- **`eq:double`** (angle form). -/
theorem arc_double (hp₁ : 1 ≤ (gam - tri y₁ ℓ₁ x₁) / UU) (hp₂ : 1 ≤ (gam - tri y₂ ℓ₂ x₂) / UU) :
    3 * aa + UU / 3 * (min ((gam - tri y₁ ℓ₁ x₁) / UU) (10 / 3) +
      min ((gam - tri y₂ ℓ₂ x₂) / UU) (10 / 3)) ≤ tri y₁ x₁ ℓ₁ + m + tri y₂ x₂ ℓ₂ := by
  have hU := UU_pos
  set p₁ := (gam - tri y₁ ℓ₁ x₁) / UU with hp₁d
  set p₂ := (gam - tri y₂ ℓ₂ x₂) / UU with hp₂d
  have ea₁ : tri y₁ ℓ₁ x₁ = gam - UU * p₁ := by rw [hp₁d]; field_simp; ring
  have ea₂ : tri y₂ ℓ₂ x₂ = gam - UU * p₂ := by rw [hp₂d]; field_simp; ring
  have hc₁ := S₁.cc_le_al
  have hc₂ := S₂.cc_le_al
  have hN₁ : p₁ ≤ NN := by rw [hp₁d, div_le_iff₀ hU, NN_eq]; linarith
  have hN₂ : p₂ ≤ NN := by rw [hp₂d, div_le_iff₀ hU, NN_eq]; linarith
  have hg₁ : tri y₁ ℓ₁ x₁ ≤ gam := by rw [ea₁]; nlinarith
  have hg₂ : tri y₂ ℓ₂ x₂ ≤ gam := by rw [ea₂]; nlinarith
  have r₁ : InR (rp p₁) := rp_InR ⟨by linarith, hN₁⟩
  -- Lemma 4.1 on the first side with `z = |X_{i+1}|`, then on the last side with `z = r(p)`
  have e1 := (S₁.replace hg₁ S₂.hx).1
  have e2 := (S₂.replace hg₂ r₁).1
  rw [ea₁] at e1
  rw [ea₂] at e2
  have hb := FF_bound ⟨hp₁, hN₁⟩ ⟨hp₂, hN₂⟩
  unfold FF at hb
  simp only [Tp, rp] at hb e1 e2 r₁
  rw [WW_comm x₂] at e2
  rw [WW_comm (mr (gam - UU * p₁))] at hb
  nlinarith

end Arc

/-! ### Assembly for a polygon configuration -/

namespace PolyConf

variable {X Y Z : Fin 3 → ℂ} (P : PolyConf X Y Z)
include P

/-- The first side `Y_i Z_i` of arc `i` is an outer side. -/
theorem outer_first (i : Fin 3) : Outer ‖Y i‖ ‖Z i‖ ‖Z i - Y i‖ :=
  ⟨P.nY i, P.nZ i, P.sYZ i, by
    rw [← abs_arg_div (P.Y_ne i) (P.Z_ne i), abs_of_pos (P.pYZ i)]; exact (P.upper i).2.1⟩

/-- The last side `X_{i+1} Y_{i+1}` of arc `i` is an outer side. -/
theorem outer_last (i : Fin 3) : Outer ‖Y (i + 1)‖ ‖X (i + 1)‖ ‖Y (i + 1) - X (i + 1)‖ :=
  ⟨P.nY (i + 1), P.nX (i + 1), P.sXY (i + 1), by
    rw [tri_comm, ← abs_arg_div (P.X_ne (i + 1)) (P.Y_ne (i + 1)), abs_of_pos (P.pXY (i + 1))]
    exact (P.upper (i + 1)).1⟩

theorem t_first (i : Fin 3) :
    Complex.arg (Z i / Y i) = tri ‖Y i‖ ‖Z i‖ ‖Z i - Y i‖ := by
  rw [← abs_arg_div (P.Y_ne i) (P.Z_ne i), abs_of_pos (P.pYZ i)]

theorem t_last (i : Fin 3) :
    Complex.arg (Y (i + 1) / X (i + 1)) = tri ‖Y (i + 1)‖ ‖X (i + 1)‖ ‖Y (i + 1) - X (i + 1)‖ := by
  rw [tri_comm, ← abs_arg_div (P.X_ne (i + 1)) (P.Y_ne (i + 1)), abs_of_pos (P.pXY (i + 1))]

theorem al_first (i : Fin 3) : alZ Y Z (i - 1) = tri ‖Y i‖ ‖Z i - Y i‖ ‖Z i‖ := by
  rw [alZ, sub_add_cancel, abs_arg_div (P.Y_ne i) (P.Y_ne i |> fun _ => by
    rw [← norm_ne_zero_iff, norm_sub_rev]; exact (P.sYZ i).ne_zero_of_norm |>
      fun h => norm_ne_zero_iff.2 h), norm_sub_rev, show Y i - Z i - Y i = -Z i by ring, norm_neg]

theorem al_last (i : Fin 3) :
    alX X Y (i + 1) = tri ‖Y (i + 1)‖ ‖Y (i + 1) - X (i + 1)‖ ‖X (i + 1)‖ := by
  rw [alX, abs_arg_div (P.Y_ne (i + 1)) (P.sXY (i + 1)).ne_zero_of_norm,
    show Y (i + 1) - X (i + 1) - Y (i + 1) = -X (i + 1) by ring, norm_neg]

theorem mid (i : Fin 3) : WW ‖Z i‖ ‖X (i + 1)‖ ≤ Complex.arg (X (i + 1) / Z i) := by
  rw [← abs_of_pos (P.pZX i), abs_arg_div (P.Z_ne i) (P.X_ne (i + 1))]
  exact WW_le_tri (P.nZ i).pos (P.nX (i + 1)).pos (P.sZX i).1

theorem H_split (i : Fin 3) : H X Y Z i =
    tri ‖Y i‖ ‖Z i‖ ‖Z i - Y i‖ + Complex.arg (X (i + 1) / Z i) +
      tri ‖Y (i + 1)‖ ‖X (i + 1)‖ ‖Y (i + 1) - X (i + 1)‖ := by
  rw [H, P.t_first, P.t_last]

/-- **Lemma 3.1** for a polygon configuration, in the form used by Lemma 3.2. -/
theorem arcData : ArcData gg MM (hh X Y Z) (AX X Y) (BZ Y Z) where
  h_nonneg := P.hh_nonneg
  h_sum := P.hh_sum
  chord := P.deficit_sum
  single i := by
    have h := arc_single (P.outer_first i) (P.outer_last i) (P.mid i)
    rw [← P.al_first, ← P.al_last, ← P.H_split] at h
    rw [hh, le_div_iff₀ UU_pos]
    unfold AX BZ
    linarith
  double i h1 h2 := by
    unfold BZ at h1
    unfold AX at h2
    rw [P.al_first] at h1
    rw [P.al_last] at h2
    have h := arc_double (P.outer_first i) (P.outer_last i) (P.mid i) h1 h2
    rw [← P.H_split] at h
    rw [hh, le_div_iff₀ UU_pos]
    unfold AX BZ
    rw [P.al_first, P.al_last]
    nlinarith [UU_pos]

end PolyConf

end GraphPuzzles.ComplexFlow
