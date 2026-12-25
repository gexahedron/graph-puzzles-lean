module

public import GraphPuzzles.ComplexFlow.ModelNum
public import GraphPuzzles.ComplexFlow.Balance

@[expose] public section

/-!
# §4: the function `g` of Lemma 3.1 and its properties

`T(p) = T(γ - U p)` and `r(p) = r(γ - U p)` in the deficit `p`, and
`g(p) = 0.35 min (-p/λ, 1)` for `p < 0`, `g(p) = 2 (T(p) - a)/U` for `0 ≤ p ≤ N`,
`g(p) = g(N)` for `p > N`.  We prove all the properties listed in Lemma 3.1 that Lemma 3.2 uses
(the structure `GProps` of `Balance.lean`), including `eq:tail`.
-/

namespace GraphPuzzles.ComplexFlow

open Real Set

/-- `T` as a function of the deficit. -/
noncomputable def Tp (p : ℝ) : ℝ := mT (gam - UU * p)

/-- `r` as a function of the deficit. -/
noncomputable def rp (p : ℝ) : ℝ := mr (gam - UU * p)

/-- The function `g` of Lemma 3.1. -/
noncomputable def gg (p : ℝ) : ℝ :=
  if p < 0 then 35 / 100 * min (-p / lam) 1 else 2 * (Tp (min p NN) - aa) / UU

theorem NN_pos : 0 < NN := by have := MM_gt; have := NN_gt_MM; linarith

theorem lam_pos : 0 < lam := by have := lam_gt; linarith

theorem alpha_mem {p : ℝ} (hp : p ∈ Icc 0 NN) : gam - UU * p ∈ Icc cc gam := by
  have hU := UU_pos
  have hN := NN_eq
  constructor
  · have : UU * p ≤ UU * NN := mul_le_mul_of_nonneg_left hp.2 hU.le
    linarith [mul_comm UU NN]
  · nlinarith [hp.1]

theorem Icc_cc_gam_sub : Icc cc gam ⊆ Icc 0 π :=
  Icc_subset_Icc cc_pos.le gam_lt_pi.le

theorem Tp_concave : ConcaveOn ℝ (Icc 0 NN) Tp := by
  have h : ConcaveOn ℝ (Icc (gam - UU * NN) (gam - UU * 0)) mT := by
    rw [mul_zero, sub_zero, mul_comm, NN_eq, sub_sub_cancel]
    exact mT_concave.subset Icc_cc_gam_sub (convex_Icc _ _)
  exact concave_comp_affine UU_pos h

theorem Tp_zero : Tp 0 = aa := by rw [Tp, mul_zero, sub_zero, mT_gam]

theorem gam_sub_MM : gam - UU * MM = alM := by
  rw [mul_comm, MM_eq, gam, alM, bb]; ring

theorem gam_sub_NN : gam - UU * NN = cc := by rw [mul_comm, NN_eq]; ring

theorem Tp_MM : Tp MM = bb := by rw [Tp, gam_sub_MM, mT_alM]

theorem Tp_NN : Tp NN = cc := by rw [Tp, gam_sub_NN, mT_cc]

theorem rp_NN : rp NN = 1 := by rw [rp, gam_sub_NN, mr_cc]

theorem rp_zero : rp 0 = RR := by rw [rp, mul_zero, sub_zero, mr_gam]

theorem cc_lt_bb : cc < bb := by
  have := cc_lt; have := aa_lt; have := pi_gt'; rw [bb]; linarith

theorem aa_lt_cc : aa < cc := by have := cc_gt; have := aa_lt; linarith

theorem Tp_ge {p : ℝ} (hp : p ∈ Icc 0 NN) : aa ≤ Tp p := by
  have := concave_ge_min Tp_concave hp
  rw [Tp_zero, Tp_NN, min_eq_left aa_lt_cc.le] at this
  exact this

theorem Tp_le (p : ℝ) : Tp p ≤ bb := mT_le_bb _

theorem rp_InR {p : ℝ} (hp : p ∈ Icc 0 NN) : InR (rp p) := mr_InR (alpha_mem hp).1 (alpha_mem hp).2

theorem gg_of_nonneg {p : ℝ} (hp : 0 ≤ p) (hpN : p ≤ NN) : gg p = 2 * (Tp p - aa) / UU := by
  rw [gg, ite_eq_right (not_lt.2 hp), min_eq_left hpN]

theorem gg_of_gt {p : ℝ} (hp : NN < p) : gg p = 2 * (cc - aa) / UU := by
  rw [gg, ite_eq_right (by linarith [NN_pos]), min_eq_right hp.le, Tp_NN]

theorem gg_neg {ν : ℝ} (hν : 0 ≤ ν) : gg (-ν) = 35 / 100 * min (ν / lam) 1 := by
  rcases eq_or_lt_of_le hν with h | h
  · rw [← h, neg_zero, gg_of_nonneg le_rfl NN_pos.le, Tp_zero, zero_div, min_eq_left zero_le_one]
    simp
  · rw [gg, ite_eq_left (by linarith), neg_neg]

theorem gg_zero : gg 0 = 0 := by
  rw [gg_of_nonneg le_rfl NN_pos.le, Tp_zero]; simp

theorem gg_MM : gg MM = 1 := by
  rw [gg_of_nonneg (by linarith [MM_gt]) NN_gt_MM.le, Tp_MM, ← UU_eq_two_mul,
    div_self UU_pos.ne']

theorem gg_NN : gg NN = 2 * (cc - aa) / UU := by
  rw [gg_of_nonneg NN_pos.le le_rfl, Tp_NN]

/-- A positive multiple of a concave function minus a constant is concave. -/
theorem concave_scale {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) {k m : ℝ} (hk : 0 ≤ k) :
    ConcaveOn ℝ s (fun p => k * (f p - m)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  have := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at this ⊢
  have e : a * (k * (f x - m)) + b * (k * (f y - m)) = k * (a * f x + b * f y) - k * m * (a + b) := by
    ring
  rw [e, hab, mul_one, mul_sub]
  have := mul_le_mul_of_nonneg_left this hk
  linarith

theorem gg_concave_N : ConcaveOn ℝ (Icc 0 NN) gg := by
  have h := concave_scale Tp_concave (k := 2 / UU) (m := aa) (by have := UU_pos; positivity)
  refine h.congr fun p hp => ?_
  simp only
  rw [gg_of_nonneg hp.1 hp.2]; ring

theorem gg_le_one (p : ℝ) : gg p ≤ 1 := by
  unfold gg
  split_ifs with h
  · have : min (-p / lam) 1 ≤ 1 := min_le_right _ _
    linarith
  · have := Tp_le (min p NN)
    have hU := UU_pos
    rw [div_le_one hU, UU_eq_two_mul]
    linarith

theorem gg_nonneg (p : ℝ) : 0 ≤ gg p := by
  unfold gg
  split_ifs with h
  · have : 0 ≤ min (-p / lam) 1 :=
      le_min (div_nonneg (by linarith) lam_pos.le) zero_le_one
    linarith
  · push Not at h
    have := Tp_ge (p := min p NN) ⟨le_min h NN_pos.le, min_le_right _ _⟩
    have hU := UU_pos
    apply div_nonneg _ hU.le
    linarith

theorem gg_antitoneNeg : AntitoneOn gg (Iic 0) := by
  intro x hx y hy hxy
  simp only [mem_Iic] at hx hy
  rcases eq_or_lt_of_le hy with h | h
  · rw [h, gg_zero]; exact gg_nonneg x
  · have hx' : x < 0 := lt_of_le_of_lt hxy h
    rw [gg, gg, ite_eq_left h, ite_eq_left hx']
    have : -y / lam ≤ -x / lam := div_le_div_of_nonneg_right (by linarith) lam_pos.le
    have := min_le_min_right 1 this
    linarith

theorem gg_mono : MonotoneOn gg (Icc 0 MM) := by
  have hM : MM ∈ Icc 0 NN := ⟨by linarith [MM_gt], NN_gt_MM.le⟩
  have := concave_mono_of_max gg_concave_N hM (fun x _ => by rw [gg_MM]; exact gg_le_one x)
  exact this

theorem gg_three_halves : 11 / 20 < gg (3 / 2) := by
  rw [gg_of_nonneg (by norm_num) (by linarith [MM_gt, NN_gt_MM])]
  have h := mT_three_halves
  have hU := UU_pos
  have := UU_lt
  have := aa_lt
  rw [lt_div_iff₀ hU, Tp]
  nlinarith

theorem gg_M_sub_one : 11 / 12 < gg (MM - 1) := by
  rw [gg_of_nonneg (by linarith [MM_gt]) (by linarith [NN_gt_MM])]
  have h := mT_M_sub_one
  have hU := UU_pos
  have := UU_lt
  have := aa_lt
  rw [lt_div_iff₀ hU, Tp]
  nlinarith

theorem gg_NN_gt : 741 / 1000 < gg NN := by
  rw [gg_NN, lt_div_iff₀ UU_pos]
  have := gN_gt; norm_num at this ⊢; linarith

theorem gg_tail_ge {p : ℝ} (hp : MM ≤ p) : 74 / 100 ≤ gg p := by
  rcases le_or_gt p NN with h | h
  · have hsub : ConcaveOn ℝ (Icc MM NN) gg :=
      gg_concave_N.subset (Icc_subset_Icc (by linarith [MM_gt]) le_rfl) (convex_Icc _ _)
    have := concave_ge_min hsub ⟨hp, h⟩
    rw [gg_MM] at this
    have := gg_NN_gt
    have : gg NN ≤ 1 := gg_le_one _
    rw [min_eq_right this] at *
    linarith
  · rw [gg_of_gt h, ← gg_NN]; have := gg_NN_gt; linarith

/-- `1 - g (M + s) ≤ (1 - g(N)) min (s/λ, 1)` for `s ≥ 0`. -/
theorem one_sub_gg_le {s : ℝ} (hs : 0 ≤ s) :
    1 - gg (MM + s) ≤ (1 - gg NN) * min (s / lam) 1 := by
  have hl := lam_pos
  have hgN := gg_le_one NN
  rcases le_or_gt s lam with h | h
  · have hsub : ConcaveOn ℝ (Icc MM NN) gg :=
      gg_concave_N.subset (Icc_subset_Icc (by linarith [MM_gt]) le_rfl) (convex_Icc _ _)
    have hN : NN = MM + lam := by rw [lam]; ring
    have := concave_chord_le hsub NN_gt_MM (x := MM + s) ⟨by linarith, by linarith⟩
    rw [gg_MM, show MM + s - MM = s by ring, show NN - MM = lam by rw [hN]; ring] at this
    rw [min_eq_left ((div_le_one hl).2 h)]
    linarith
  · have hgt : NN < MM + s := by rw [lam] at h; linarith
    rw [gg_of_gt hgt, ← gg_NN, min_eq_right ((one_le_div hl).2 h.le)]
    linarith

theorem min_add_le {μ ν : ℝ} (hμ : 0 ≤ μ) (_hν : 0 ≤ ν) :
    min ((μ + ν) / lam) 1 ≤ μ / lam + min (ν / lam) 1 := by
  have hl := lam_pos
  have h1 : 0 ≤ μ / lam := div_nonneg hμ hl.le
  rcases le_or_gt (ν / lam) 1 with h | h
  · rw [min_eq_left h, add_div]; exact min_le_left _ _
  · rw [min_eq_right h.le]; have := min_le_right ((μ + ν) / lam) 1; linarith

theorem gg_tail {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    1 - gg (MM + μ + ν) ≤ μ / 6 + 3 / 4 * gg (-ν) ∧
    (0 < μ + ν → 1 - gg (MM + μ + ν) < μ / 6 + 3 / 4 * gg (-ν)) := by
  have hl := lam_pos
  have hlg : (166 : ℝ) / 100 < lam := by have := lam_gt; norm_num at this ⊢; linarith
  have h1 := one_sub_gg_le (s := μ + ν) (by linarith)
  rw [← add_assoc] at h1
  have h2 := min_add_le hμ hν
  have hgN := gg_NN_gt
  have hgN1 := gg_le_one NN
  rw [gg_neg hν]
  have hm0 : 0 ≤ min (ν / lam) 1 := le_min (div_nonneg hν hl.le) zero_le_one
  have hmu : 0 ≤ μ / lam := div_nonneg hμ hl.le
  have hk : (1 - gg NN) * min ((μ + ν) / lam) 1 ≤ (1 - gg NN) * (μ / lam + min (ν / lam) 1) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have hμl : μ / lam ≤ μ / (166 / 100) := div_le_div_of_nonneg_left hμ (by norm_num) hlg.le
  constructor
  · nlinarith
  · intro hpos
    have hpos' : 0 < μ / lam + min (ν / lam) 1 := by
      rcases eq_or_lt_of_le hμ with h | h
      · have hν' : 0 < ν := by linarith
        have : 0 < min (ν / lam) 1 := lt_min (div_pos hν' hl) one_pos
        linarith
      · have : 0 < μ / lam := div_pos h hl
        linarith
    have : (1 - gg NN) * (μ / lam + min (ν / lam) 1) <
        259 / 1000 * (μ / lam + min (ν / lam) 1) :=
      mul_lt_mul_of_pos_right (by linarith) hpos'
    nlinarith

/-- **The properties of `g` used in Lemma 3.2.** -/
theorem gg_props : GProps gg MM where
  nonneg := gg_nonneg
  le_one := gg_le_one
  zero := gg_zero
  antitoneNeg := gg_antitoneNeg
  mono := gg_mono
  concave := gg_concave_N.subset (Icc_subset_Icc le_rfl NN_gt_MM.le) (convex_Icc _ _)
  M_gt := MM_gt
  M_lt := MM_lt
  g_three_halves := gg_three_halves
  g_M_sub_one := gg_M_sub_one
  g_M := gg_MM
  tail_ge := fun p hp => by have := gg_tail_ge hp; norm_num at this ⊢; linarith
  tail := fun μ ν hμ hν => (gg_tail hμ hν).1
  tail_strict := fun μ ν hμ hν h => (gg_tail hμ hν).2 h

end GraphPuzzles.ComplexFlow
