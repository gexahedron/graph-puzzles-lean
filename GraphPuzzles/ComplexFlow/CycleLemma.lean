module

public import GraphPuzzles.ComplexFlow.SignCheck
public import GraphPuzzles.ComplexFlow.Turn
public import GraphPuzzles.ComplexFlow.MR26

@[expose] public section

/-!
# Lemma 2.1 (a cycle with nine positive turns)

For a normalised dart flow `F` on the Petersen graph we find an automorphism `π` such that the
pulled back flow `G x y = F (π x) (π y)` has positive turns along the paper's nine-cycle
`u₀v₀w₀u₁v₁w₁u₂v₂w₂`, its three pentagons `u_i w_{i-1} v_{i+1} u_{i+1} s` and its hexagon
`v₀w₁v₁w₂v₂w₀`, and the turns along each of these five cycles sum to `2π`.

Step 1 (no pentagon with a `4 : 1` sign split) is proved analytically from `eq:basic` and
[MR26, Lemma 2]; Steps 2 and 3 are the finite check `signCheck_all_bools`.
-/

namespace GraphPuzzles.ComplexFlow

open Real

variable {F : Fin 10 → Fin 10 → ℂ}

/-! ### Turns at arbitrary neighbours -/

theorem nb_of_adj {c x : Fin 10} (h : adjB c x = true) : ∃ i, nb c i = x := (adjB_iff c x).1 h

theorem turn_bounds' (hF : DartFlow F) (hN : Normed F) {x c y : Fin 10} (hx : adjB c x = true)
    (hy : adjB c y = true) (hxy : x ≠ y) :
    aa ≤ |turn F x c y| ∧ |turn F x c y| ≤ bet := by
  obtain ⟨i, rfl⟩ := nb_of_adj hx
  obtain ⟨j, rfl⟩ := nb_of_adj hy
  exact turn_bounds hF hN c (fun h => hxy (by rw [h]))

/-- The unsigned turn is an angle of the flow triangle at `c`. -/
theorem abs_turn_eq (hF : DartFlow F) (hN : Normed F) {x c y : Fin 10} (hx : adjB c x = true)
    (hy : adjB c y = true) (hxy : x ≠ y) :
    |turn F x c y| = tri ‖F x c‖ ‖F c y‖ ‖F c y - F x c‖ ∧ InR ‖F c y - F x c‖ := by
  refine ⟨abs_arg_div (hN.ne_zero (by rw [adjB_symm]; exact hx)) (hN.ne_zero hy), ?_⟩
  obtain ⟨i, rfl⟩ := nb_of_adj hx
  obtain ⟨j, rfl⟩ := nb_of_adj hy
  have hij : i ≠ j := fun h => hxy (by rw [h])
  rw [hF.anti _ _ (adjB_nb c i)]
  have : F c (nb c j) - -F c (nb c i) = -F c (nb c (third i j)) := by
    rw [hF.third_eq c hij]; ring
  rw [this, norm_neg]
  exact hN _ _ (adjB_nb c _)

/-! ### The sign pattern of a flow -/

/-- `σ c` records whether the turn along `nb c 0 → c → nb c 1` is positive. -/
noncomputable def sigmaOf (F : Fin 10 → Fin 10 → ℂ) (c : Fin 10) : Bool :=
  decide (cross (F c (nb c 0)) (F c (nb c 1)) < 0)

theorem cross_cyc (hF : DartFlow F) (c : Fin 10) :
    cross (F c (nb c 1)) (F c (nb c 2)) = cross (F c (nb c 0)) (F c (nb c 1)) ∧
      cross (F c (nb c 2)) (F c (nb c 0)) = cross (F c (nb c 0)) (F c (nb c 1)) := by
  have h : F c (nb c 2) = -F c (nb c 0) - F c (nb c 1) := by
    have := hF.cons3 c; linear_combination this
  rw [h]
  constructor <;> (simp only [cross, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im]; ring)

theorem succPair_nb : ∀ c : Fin 10,
    succPair (nb c 0) c (nb c 1) = true ∧ succPair (nb c 1) c (nb c 2) = true ∧
    succPair (nb c 2) c (nb c 0) = true ∧ succPair (nb c 1) c (nb c 0) = false ∧
    succPair (nb c 2) c (nb c 1) = false ∧ succPair (nb c 0) c (nb c 2) = false := by
  decide

theorem decide_neg_lt {X : ℝ} (h : X ≠ 0) : decide (-X < 0) = !decide (X < 0) := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [h, h.le]
  · simp [h, not_lt.2 h.le]

/-- The sign rule: the turn signs at `c` are determined by `σ c`. -/
theorem turnPos_eq (hF : DartFlow F) (hN : Normed F) (c : Fin 10) {i j : Fin 3} (hij : i ≠ j) :
    turnPos (sigmaOf F) (nb c i) c (nb c j) = decide (0 < turn F (nb c i) c (nb c j)) := by
  rw [decide_eq_decide.2 (turn_pos_iff hF hN c hij)]
  obtain ⟨h01, h12, h20, h10, h21, h02⟩ := succPair_nb c
  obtain ⟨e12, e20⟩ := cross_cyc hF c
  have hne := cross_ne_zero hF hN c (show (0 : Fin 3) ≠ 1 by decide)
  have c01 : turnPos (sigmaOf F) (nb c 0) c (nb c 1) =
      decide (cross (F c (nb c 0)) (F c (nb c 1)) < 0) := by
    rw [turnPos, h01, ite_eq_left rfl]; rfl
  have c12 : turnPos (sigmaOf F) (nb c 1) c (nb c 2) =
      decide (cross (F c (nb c 1)) (F c (nb c 2)) < 0) := by
    rw [turnPos, h12, ite_eq_left rfl, e12]; rfl
  have c20 : turnPos (sigmaOf F) (nb c 2) c (nb c 0) =
      decide (cross (F c (nb c 2)) (F c (nb c 0)) < 0) := by
    rw [turnPos, h20, ite_eq_left rfl, e20]; rfl
  have c10 : turnPos (sigmaOf F) (nb c 1) c (nb c 0) =
      decide (cross (F c (nb c 1)) (F c (nb c 0)) < 0) := by
    rw [cross_anti, decide_neg_lt hne, turnPos, h10]; rfl
  have c21 : turnPos (sigmaOf F) (nb c 2) c (nb c 1) =
      decide (cross (F c (nb c 2)) (F c (nb c 1)) < 0) := by
    rw [cross_anti, e12, decide_neg_lt hne, turnPos, h21]; rfl
  have c02 : turnPos (sigmaOf F) (nb c 0) c (nb c 2) =
      decide (cross (F c (nb c 0)) (F c (nb c 2)) < 0) := by
    rw [cross_anti, e20, decide_neg_lt hne, turnPos, h02]; rfl
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact c01 | exact c12 | exact c20 | exact c10 | exact c21 | exact c02

theorem turnPos_eq' (hF : DartFlow F) (hN : Normed F) {x c y : Fin 10} (hx : adjB c x = true)
    (hy : adjB c y = true) (hxy : x ≠ y) :
    turnPos (sigmaOf F) x c y = decide (0 < turn F x c y) := by
  obtain ⟨i, rfl⟩ := nb_of_adj hx
  obtain ⟨j, rfl⟩ := nb_of_adj hy
  exact turnPos_eq hF hN c (fun h => hxy (by rw [h]))

/-! ### Turn sums along closed walks -/

theorem arg_prod_angle {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ i ∈ s, z i ≠ 0) :
    ((Complex.arg (∏ i ∈ s, z i) : ℝ) : Real.Angle) = ∑ i ∈ s, ((Complex.arg (z i) : ℝ) : Real.Angle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : z a ≠ 0 := hz a (Finset.mem_insert_self a s)
    have h2 : ∏ i ∈ s, z i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi => hz i (Finset.mem_insert_of_mem hi)
    rw [Complex.arg_mul_coe_angle h1 h2, ih fun i hi => hz i (Finset.mem_insert_of_mem hi)]

theorem coe_sum_angle {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : Real.Angle) = ∑ i ∈ s, ((f i : ℝ) : Real.Angle) :=
  map_sum Real.Angle.coeHom f s

/-- The sum of the turns along a closed walk. -/
noncomputable def cycSum (F : Fin 10 → Fin 10 → ℂ) {n : ℕ} [NeZero n] (cyc : Fin n → Fin 10) : ℝ :=
  ∑ k, turn F (cyc (k - 1)) (cyc k) (cyc (k + 1))

/-- The turns along a closed walk sum to a multiple of `2π`. -/
theorem cycSum_mem {n : ℕ} [NeZero n] (cyc : Fin n → Fin 10)
    (hne : ∀ k, F (cyc k) (cyc (k + 1)) ≠ 0) : ∃ m : ℤ, cycSum F cyc = m * (2 * π) := by
  set z : Fin n → ℂ := fun k => F (cyc k) (cyc (k + 1)) / F (cyc (k - 1)) (cyc k) with hz
  have hne' : ∀ k, F (cyc (k - 1)) (cyc k) ≠ 0 := fun k => by
    have := hne (k - 1); rwa [sub_add_cancel] at this
  have hz0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), z k ≠ 0 := fun k _ => div_ne_zero (hne k) (hne' k)
  have hprod : ∏ k, z k = 1 := by
    rw [hz, Finset.prod_div_distrib]
    have : ∏ k : Fin n, F (cyc (k - 1)) (cyc k) = ∏ k : Fin n, F (cyc k) (cyc (k + 1)) := by
      exact Fintype.prod_equiv (Equiv.subRight 1) _ _ (fun k => by simp)
    rw [this, div_self (Finset.prod_ne_zero_iff.2 fun k _ => hne k)]
  have h := arg_prod_angle Finset.univ z hz0
  rw [hprod, Complex.arg_one, Real.Angle.coe_zero, ← coe_sum_angle] at h
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.1 h.symm
  refine ⟨m, ?_⟩
  have e : cycSum F cyc = ∑ i, Complex.arg (z i) := rfl
  rw [e, ← hm, zsmul_eq_mul]

theorem third_ne : ∀ i j : Fin 3, i ≠ j → third i j ≠ i ∧ third i j ≠ j := by decide

/-- Three positive turns at a vertex sum to `π` (they are the angles of its flow triangle). -/
theorem vertex_sum (hF : DartFlow F) (hN : Normed F) (c : Fin 10) {i j : Fin 3} (hij : i ≠ j)
    (h1 : 0 < turn F (nb c i) c (nb c j)) (h2 : 0 < turn F (nb c j) c (nb c (third i j)))
    (h3 : 0 < turn F (nb c (third i j)) c (nb c i)) :
    turn F (nb c i) c (nb c j) + turn F (nb c j) c (nb c (third i j)) +
      turn F (nb c (third i j)) c (nb c i) = π := by
  set x := nb c i
  set y := nb c j
  set z := nb c (third i j)
  have hx : adjB c x = true := adjB_nb c i
  have hy : adjB c y = true := adjB_nb c j
  have hz : adjB c z = true := adjB_nb c _
  have px : F c x ≠ 0 := hN.ne_zero hx
  have py : F c y ≠ 0 := hN.ne_zero hy
  have pz : F c z ≠ 0 := hN.ne_zero hz
  have ax : F x c = -F c x := hF.anti _ _ hx
  have ay : F y c = -F c y := hF.anti _ _ hy
  have az : F z c = -F c z := hF.anti _ _ hz
  have q1 : F c y / F x c ≠ 0 := div_ne_zero py (by rw [ax]; exact neg_ne_zero.2 px)
  have q2 : F c z / F y c ≠ 0 := div_ne_zero pz (by rw [ay]; exact neg_ne_zero.2 py)
  have q3 : F c x / F z c ≠ 0 := div_ne_zero px (by rw [az]; exact neg_ne_zero.2 pz)
  have hprod : F c y / F x c * (F c z / F y c) * (F c x / F z c) = -1 := by
    rw [ax, ay, az]; field_simp
  have hA : ((turn F x c y + turn F y c z + turn F z c x : ℝ) : Real.Angle) = (π : ℝ) := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, turn, turn, turn,
      ← Complex.arg_mul_coe_angle q1 q2, ← Complex.arg_mul_coe_angle (mul_ne_zero q1 q2) q3,
      hprod, Complex.arg_neg_one]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  have hji : j ≠ i := Ne.symm hij
  have b1 := (turn_bounds hF hN c hij).2
  have b2 : |turn F y c z| ≤ bet := (turn_bounds' hF hN hy hz (fun h =>
    (third_ne i j hij).2 (nb_inj c _ _ h).symm)).2
  have b3 : |turn F z c x| ≤ bet := (turn_bounds' hF hN hz hx (fun h =>
    (third_ne i j hij).1 (nb_inj c _ _ h))).2
  rw [abs_of_pos h1] at b1
  rw [abs_of_pos h2] at b2
  rw [abs_of_pos h3] at b3
  have hb := bet_lt_pi
  have hp := pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc; push Not at hc
    have : 2 * π * 1 ≤ 2 * π * k := by gcongr
    linarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc; push Not at hc
    have : 2 * π * k ≤ 2 * π * (-1) := by gcongr
    linarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  simp at hk
  linarith

/-- `vertex_sum` with the three neighbours named explicitly. -/
theorem vertex_sum' (hF : DartFlow F) (hN : Normed F) (c x y z : Fin 10) (i j : Fin 3)
    (hij : i ≠ j) (hx : nb c i = x) (hy : nb c j = y) (hz : nb c (third i j) = z)
    (h1 : 0 < turn F x c y) (h2 : 0 < turn F y c z) (h3 : 0 < turn F z c x) :
    turn F x c y + turn F y c z + turn F z c x = π := by
  subst hx hy hz
  exact vertex_sum hF hN c hij h1 h2 h3

/-! ### Step 1 -/

theorem noSplit5_cases_aux : ∀ b0 b1 b2 b3 b4 : Bool, noSplit5 ![b0, b1, b2, b3, b4] = false →
    (∃ k, ![b0, b1, b2, b3, b4] k = false ∧ ∀ j, j ≠ k → ![b0, b1, b2, b3, b4] j = true) ∨
      (∃ k, ![b0, b1, b2, b3, b4] k = true ∧ ∀ j, j ≠ k → ![b0, b1, b2, b3, b4] j = false) := by
  decide

theorem noSplit5_cases (b : Fin 5 → Bool) (hb : noSplit5 b = false) :
    (∃ k, b k = false ∧ ∀ j, j ≠ k → b j = true) ∨
      (∃ k, b k = true ∧ ∀ j, j ≠ k → b j = false) := by
  have e : b = ![b 0, b 1, b 2, b 3, b 4] := by funext k; fin_cases k <;> rfl
  rw [e] at hb ⊢
  exact noSplit5_cases_aux _ _ _ _ _ hb

theorem fin5_shifts : ∀ k : Fin 5, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 3 ≠ k ∧ k + 4 ≠ k := by decide

theorem fin5_shifts' : ∀ k : Fin 5,
    k + 2 ≠ k + 1 ∧ k + 3 ≠ k + 1 ∧ k + 4 ≠ k + 1 := by decide

theorem sum_fin5_rot (t : Fin 5 → ℝ) (k : Fin 5) :
    ∑ j, t j = t k + t (k + 1) + t (k + 2) + t (k + 3) + t (k + 4) := by
  rw [← Fintype.sum_equiv (Equiv.addLeft k) (fun j => t (k + j)) t (fun j => rfl)]
  simp [Fin.sum_univ_five]

/-- The numerical heart of Step 1: `4a - β > 0` and `θ* + 3β < 2π`. -/
theorem step1_numbers : 0 < 4 * aa - bet ∧ thetaStar + 3 * bet < 2 * π := by
  have := aa_gt; have := bet_lt; have := thetaStar_lt; have := pi_lt'
  constructor <;> linarith

/-- **Step 1 of Lemma 2.1**, in terms of the five turns of a pentagon. -/
theorem step1_real (t : Fin 5 → ℝ) (m : ℤ) (hsum : ∑ k, t k = m * (2 * π))
    (hb : ∀ k, aa ≤ |t k| ∧ |t k| ≤ bet)
    (hmr : ∀ k, |t (k + 1)| - |t k| ≤ thetaStar ∧ |t k| - |t (k + 1)| ≤ thetaStar) :
    noSplit5 (fun k => decide (0 < t k)) = true := by
  by_contra hc
  rw [Bool.not_eq_true] at hc
  have hne : ∀ k, t k ≠ 0 := fun k h => by
    have := (hb k).1; rw [h, abs_zero] at this; linarith [aa_pos]
  obtain ⟨n1, n2⟩ := step1_numbers
  have hp := pi_pos
  have ha := aa_pos
  have hbl : ∀ k, -bet ≤ t k ∧ t k ≤ bet := fun k => abs_le.1 (hb k).2
  rcases noSplit5_cases _ hc with ⟨k, hk, hj⟩ | ⟨k, hk, hj⟩
  · have tk : t k < 0 := lt_of_le_of_ne (by simpa using hk) (hne k)
    have tj : ∀ j, j ≠ k → aa ≤ t j := fun j h => by
      have : 0 < t j := by simpa using hj j h
      have := (hb j).1; rwa [abs_of_pos ‹0 < t j›] at this
    obtain ⟨d1, d2, d3, d4⟩ := fin5_shifts k
    have e := sum_fin5_rot t k
    have a1 := tj _ d1
    have a2 := tj _ d2
    have a3 := tj _ d3
    have a4 := tj _ d4
    have hpos : 0 < ∑ j, t j := by
      rw [e]; have := (hbl k).1; linarith
    have hm1 : (0 : ℝ) < m := by
      rw [hsum] at hpos; by_contra h; push Not at h; nlinarith
    have hm2 : (m : ℝ) < 1 := by
      have hmr1 := (hmr k).1
      rw [abs_of_neg tk, abs_of_pos (by linarith : 0 < t (k + 1))] at hmr1
      have hlt : ∑ j, t j < 2 * π := by
        rw [e]
        have := (hbl (k + 2)).2; have := (hbl (k + 3)).2; have := (hbl (k + 4)).2
        linarith
      rw [hsum] at hlt
      by_contra h; push Not at h; nlinarith
    have : (0 : ℤ) < m := by exact_mod_cast hm1
    have : m < 1 := by exact_mod_cast hm2
    omega
  · have tk : 0 < t k := by simpa using hk
    have tj : ∀ j, j ≠ k → t j ≤ -aa := fun j h => by
      have h' : ¬ 0 < t j := by simpa using hj j h
      push Not at h'
      have hl : t j < 0 := lt_of_le_of_ne h' (hne j)
      have := (hb j).1; rw [abs_of_neg hl] at this; linarith
    obtain ⟨d1, d2, d3, d4⟩ := fin5_shifts k
    have e := sum_fin5_rot t k
    have a1 := tj _ d1
    have a2 := tj _ d2
    have a3 := tj _ d3
    have a4 := tj _ d4
    have hneg : ∑ j, t j < 0 := by
      rw [e]; have := (hbl k).2; linarith
    have hm1 : (m : ℝ) < 0 := by
      rw [hsum] at hneg; by_contra h; push Not at h; nlinarith
    have hm2 : (-1 : ℝ) < m := by
      have hmr1 := (hmr k).1
      rw [abs_of_pos tk, abs_of_neg (by linarith : t (k + 1) < 0)] at hmr1
      have hlt : -(2 * π) < ∑ j, t j := by
        rw [e]
        have := (hbl (k + 2)).1; have := (hbl (k + 3)).1; have := (hbl (k + 4)).1
        linarith
      rw [hsum] at hlt
      by_contra h; push Not at h; nlinarith
    have : m < (0 : ℤ) := by exact_mod_cast hm1
    have : (-1 : ℤ) < m := by exact_mod_cast hm2
    omega

/-- Step 1 for a pentagon of the Petersen graph. -/
theorem step1 (hF : DartFlow F) (hN : Normed F) (P : Fin 5 → Fin 10)
    (hadj : ∀ k, adjB (P k) (P (k + 1)) = true) (hd : ∀ k, P (k - 1) ≠ P (k + 1)) :
    noSplit5 (fun k => decide (0 < turn F (P (k - 1)) (P k) (P (k + 1)))) = true := by
  have hadj' : ∀ k, adjB (P k) (P (k - 1)) = true := fun k => by
    have := hadj (k - 1); rwa [sub_add_cancel, adjB_symm] at this
  obtain ⟨m, hm⟩ := cycSum_mem P (fun k => hN.ne_zero (hadj k))
  apply step1_real _ m hm
  · exact fun k => turn_bounds' hF hN (hadj' k) (hadj k) (hd k)
  · intro k
    obtain ⟨e0, h0⟩ := abs_turn_eq hF hN (hadj' k) (hadj k) (hd k)
    obtain ⟨e1, h1⟩ := abs_turn_eq hF hN (hadj' (k + 1)) (hadj (k + 1)) (hd (k + 1))
    simp only [add_sub_cancel_right] at e1 h1 ⊢
    have hc : InR ‖F (P k) (P (k + 1))‖ := hN _ _ (hadj k)
    have hx0 : InR ‖F (P (k - 1)) (P k)‖ := by
      have := hN _ _ (hadj (k - 1)); rwa [sub_add_cancel] at this
    have hx1 : InR ‖F (P (k + 1)) (P (k + 1 + 1))‖ := hN _ _ (hadj (k + 1))
    rw [e0, e1, tri_comm (‖F (P (k - 1)) (P k)‖)]
    exact ⟨mr26 hc hx1 h1 hx0 h0, mr26 hc hx0 h0 hx1 h1⟩

/-! ### Automorphisms -/

/-- A graph automorphism of the Petersen graph, as a vertex map. -/
def IsAut (φ : Fin 10 → Fin 10) : Prop :=
  Function.Injective φ ∧ ∀ x y, adjB (φ x) (φ y) = adjB x y

/-- Boolean version of `IsAut`. -/
def autB (φ : Fin 10 → Fin 10) : Bool :=
  (List.finRange 10).all fun x => (List.finRange 10).all fun y =>
    (adjB (φ x) (φ y) == adjB x y) && (!(φ x == φ y) || (x == y))

theorem IsAut_of_autB {φ : Fin 10 → Fin 10} (h : autB φ = true) : IsAut φ := by
  simp only [autB, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  refine ⟨fun x y hxy => ?_, fun x y => (h x y).1⟩
  rcases (h x y).2 with h' | h'
  · exact absurd hxy h'
  · exact h'

theorem auts_autB : auts.all autB = true := by decide +kernel

theorem auts_isAut {φ : Fin 10 → Fin 10} (h : φ ∈ auts) : IsAut φ :=
  IsAut_of_autB (List.all_eq_true.1 auts_autB φ h)

theorem IsAut.bijective {φ : Fin 10 → Fin 10} (h : IsAut φ) : Function.Bijective φ :=
  Finite.injective_iff_bijective.1 h.1

/-- The pull-back of a dart flow by an automorphism. -/
def pullF (F : Fin 10 → Fin 10 → ℂ) (φ : Fin 10 → Fin 10) : Fin 10 → Fin 10 → ℂ :=
  fun x y => F (φ x) (φ y)

theorem DartFlow.pull (hF : DartFlow F) {φ : Fin 10 → Fin 10} (hφ : IsAut φ) :
    DartFlow (pullF F φ) where
  anti x y h := hF.anti _ _ (by rw [hφ.2]; exact h)
  cons x := by
    have : ∑ y, (if adjB x y = true then pullF F φ x y else 0) =
        ∑ y, (fun y' => if adjB (φ x) y' = true then F (φ x) y' else 0) (φ y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [pullF, hφ.2]
    rw [this, hφ.bijective.sum_comp (fun y' => if adjB (φ x) y' = true then F (φ x) y' else 0)]
    exact hF.cons (φ x)

theorem Normed.pull (hN : Normed F) {φ : Fin 10 → Fin 10} (hφ : IsAut φ) :
    Normed (pullF F φ) := fun x y h => hN _ _ (by rw [hφ.2]; exact h)

theorem turn_pull (φ : Fin 10 → Fin 10) (x c y : Fin 10) :
    turn (pullF F φ) x c y = turn F (φ x) (φ c) (φ y) := rfl

/-! ### Finite facts about the five cycles -/

/-- Boolean form of `pentF_ok`. -/
def pentFB : Bool :=
  pentF.all fun P => (List.finRange 5).all fun k => adjB (P k) (P (k + 1)) && (P (k - 1) != P (k + 1))

theorem pentFB_eq : pentFB = true := by decide +kernel

theorem pentF_ok : ∀ P ∈ pentF, ∀ k, adjB (P k) (P (k + 1)) = true ∧ P (k - 1) ≠ P (k + 1) := by
  intro P hP k
  have h := List.all_eq_true.1 (List.all_eq_true.1 pentFB_eq P hP) k (List.mem_finRange k)
  simpa using h

/-- Boolean form of `stdTriples_ok`. -/
def stdTriplesB : Bool :=
  stdTriples.all fun t => adjB t.2.1 t.1 && adjB t.2.1 t.2.2 && (t.1 != t.2.2)

theorem stdTriplesB_eq : stdTriplesB = true := by decide +kernel

theorem stdTriples_ok : ∀ t ∈ stdTriples, adjB t.2.1 t.1 = true ∧ adjB t.2.1 t.2.2 = true ∧
    t.1 ≠ t.2.2 := by
  intro t ht
  have h := List.all_eq_true.1 stdTriplesB_eq t ht
  simpa [and_assoc] using h

theorem mem_triplesOf {n : ℕ} [NeZero n] (cyc : Fin n → Fin 10) (k : Fin n) :
    (cyc (k - 1), cyc k, cyc (k + 1)) ∈ triplesOf cyc :=
  List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩

theorem cyc_adj_nine : ∀ k, adjB (nineC k) (nineC (k + 1)) = true := by decide
theorem cyc_adj_pentA : ∀ k, adjB (pentA k) (pentA (k + 1)) = true := by decide
theorem cyc_adj_pentB : ∀ k, adjB (pentB k) (pentB (k + 1)) = true := by decide
theorem cyc_adj_pentC : ∀ k, adjB (pentC k) (pentC (k + 1)) = true := by decide
theorem cyc_adj_hex : ∀ k, adjB (hexC k) (hexC (k + 1)) = true := by decide

/-- A closed walk whose turns are positive has a positive turn sum. -/
theorem cycSum_pos {n : ℕ} [NeZero n] (cyc : Fin n → Fin 10)
    (h : ∀ k, 0 < turn F (cyc (k - 1)) (cyc k) (cyc (k + 1))) : 0 < cycSum F cyc :=
  Finset.sum_pos (fun k _ => h k) Finset.univ_nonempty

theorem int_eq_one_of {m : ℤ} (h1 : (0 : ℝ) < m * (2 * π)) : 1 ≤ m := by
  have : (0 : ℝ) < m := by
    by_contra h; push Not at h; nlinarith [pi_pos]
  have : (0 : ℤ) < m := by exact_mod_cast this
  omega

end GraphPuzzles.ComplexFlow
