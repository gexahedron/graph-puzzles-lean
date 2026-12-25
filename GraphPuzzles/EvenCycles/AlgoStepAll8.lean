module

public import GraphPuzzles.EvenCycles.AlgoStepAll7

@[expose] public section

/-!
# Theorem 1.3, step `allMk`, part 8: the cost bound

On a valid instance of `CaseAll`, with `n = |I|`, `m = |cds| ≤ 3n` edges of `K` and
`L ≤ 2m` circuits (`length_msV_le`: every circuit has an edge, every edge lies in two
circuits), masks of width `m` (`cdcT_lt`) and exchange bits of width `L + m + 1`, the cost
of `allStep` is at most Lemma 7.2's `19000 (n + 2m + 8)^13` plus a polynomial of degree `4`
in `n`; in all `≤ 2·10^16 (μ + nm + 1)^13` (`cost_allStep_bound`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Pres GraphPuzzles.EvenCycles.Frame Timed

open scoped BigOperators

section Cover

variable {I : Inst} (hF : FrameOK I) (hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d)
  (D : (Kof I hF).OrdinaryCycleDoubleCover)

/-- **At most `2m` circuits**: a circuit is determined by one of its edges and whether it is
the first or the second circuit through that edge. -/
theorem length_Lof_le : (Lof hF hc D).length ≤ 2 * (cdsV I).length := by
  classical
  have hL := idx_Lof hF hc D
  have hx : ∀ j : Fin (Lof hF hc D).length, ∃ x, x ∈ ((Lof hF hc D).get j).edges :=
    fun j => ((Lof hF hc D).get j).nonempty
  choose x hx using hx
  let f : Fin (Lof hF hc D).length → (mkFrame I hF).EK × Bool :=
    fun j => (x j, decide (j = jA hL (x j)))
  have hinj : Function.Injective f := by
    intro j j' h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← h1, decide_eq_decide] at h2
    have hj : j = jA hL (x j) ∨ j = jB hL (x j) :=
      (mem_idx_iff hL).mp ((mem_idx (Lof hF hc D)).mpr (hx j))
    have hj' : j' = jA hL (x j) ∨ j' = jB hL (x j) := by
      rw [h1]; exact (mem_idx_iff hL).mp ((mem_idx (Lof hF hc D)).mpr (hx j'))
    by_cases hja : j = jA hL (x j)
    · exact hja.trans (h2.mp hja).symm
    · have hj'a : ¬ j' = jA hL (x j) := fun h => hja (h2.mpr h)
      exact (hj.resolve_left hja).trans (hj'.resolve_left hj'a).symm
  have := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    ← Fintype.card_congr (eEquiv hF hc), Fintype.card_fin] at this
  omega

variable (hD : D.circuits.map (·.edges) = (msV I).map (edgeSetOf (cdsV I).length))
include hc hD

theorem length_msV_le : (msV I).length ≤ 2 * (cdsV I).length := by
  rw [length_msV hF hc D hD]; exact length_Lof_le hF hc D

end Cover

/-- The polynomial part of the cost, in one variable `Y`. -/
theorem poly_bound (Y a b n m L Z0 Zc : ℕ) (hY : 1 ≤ Y) (hn : n + 3 ≤ Y) (hm : m + 1 ≤ Y)
    (hL : L + 2 ≤ Y) (hZ0 : Z0 ≤ 6 * Y ^ 2) (hZc : Zc ≤ 6 * Y ^ 2) (hb : b ≤ 30 * Y ^ 3 + 10) :
    3 * (n + 1) * (n + 3) + (m + 1) * (6 * n + 6) + a + 2 * (L + 1) +
        (m + 1) * (3 * (L + 1) * (L + 1) + Z0) + L * (46 * (m + 1) * Z0 + 1) +
        ((L + 1) * (3 * L + 6) + L * (3 * m)) + b + L * (46 * (m + 1) * Zc + 1) ≤
      a + 1000 * Y ^ 4 := by
  have e1 : 3 * (n + 1) * (n + 3) ≤ 3 * Y * Y :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) hn
  have e2 : (m + 1) * (6 * n + 6) ≤ Y * (6 * Y) := Nat.mul_le_mul hm (by omega)
  have e4 : (m + 1) * (3 * (L + 1) * (L + 1) + Z0) ≤ Y * (3 * Y * Y + 6 * Y ^ 2) :=
    Nat.mul_le_mul hm (Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)) hZ0)
  have e5 : L * (46 * (m + 1) * Z0 + 1) ≤ Y * (46 * Y * (6 * Y ^ 2) + 1) :=
    Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 46 hm) hZ0) 1)
  have e6 : (L + 1) * (3 * L + 6) + L * (3 * m) ≤ Y * (3 * Y) + Y * (3 * Y) :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega))
      (Nat.mul_le_mul (by omega) (by omega))
  have e7 : L * (46 * (m + 1) * Zc + 1) ≤ Y * (46 * Y * (6 * Y ^ 2) + 1) :=
    Nat.mul_le_mul (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 46 hm) hZc) 1)
  have p2 : Y ≤ Y ^ 2 := by nlinarith
  have p3 : Y ^ 2 ≤ Y ^ 3 := by nlinarith
  have p4 : Y ^ 3 ≤ Y ^ 4 := by nlinarith
  nlinarith

/-- **The cost bound of `allStep`** on a valid instance of `CaseAll`. -/
theorem cost_allStep_bound {I : Inst} (hV : ValidI I) (hA : CaseAll I) (rec : Inst → Timed Out) :
    (allStep rec I).cost ≤ 20000000000000000 * (μI I + nmI I + 1) ^ 13 := by
  obtain ⟨hF, hcon, -, -, -⟩ := hV
  obtain ⟨hcub, h3, -⟩ := hA
  have hlen := length_le_μI hF
  rw [frameI_eq hF] at hcon hcub h3
  have hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d := hcub
  have hn0 : 0 < I.length := length_pos hcon.1
  obtain ⟨D, hD⟩ := cdcT_spec (Kof I hF) (Kof_loopless hF hc) (Kof_cubic hF hc) hn0
    (threeEC_Kof hF hc h3)
  rw [encode_Kof] at hD
  change D.circuits.map (·.edges) = (msV I).map (edgeSetOf (cdsV I).length) at hD
  -- sizes
  have hm : (cdsV I).length ≤ 3 * I.length := length_cdsV_le
  have hL : (msV I).length ≤ 2 * (cdsV I).length := length_msV_le hF hc D hD
  obtain ⟨X, hX⟩ : ∃ X, X = μI I + nmI I + 1 := ⟨_, rfl⟩
  rw [← hX]
  have hnX : I.length + 1 ≤ X := by omega
  have hmask : ∀ M ∈ msV I, M < 2 ^ (cdsV I).length := by
    have := cdcT_lt (esV I (cdsV I)) I.length
    rwa [esV, List.length_map] at this
  have hbits : ((msV I).map fun M => bitLen M + 1).sum ≤
      (msV I).length * ((cdsV I).length + 2) :=
    sum_map_le _ _ _ fun M hM => by
      have := bitLen_le_of_lt_two_pow (lt_of_lt_of_le (hmask M hM)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))) (by omega)
      omega
  -- the linear system
  obtain ⟨W, hW⟩ : ∃ W, W = (msV I).length + (cdsV I).length + 1 := ⟨_, rfl⟩
  have hcols : ∀ a ∈ colsV (msV I) (cdsV I).length, a < 2 ^ W := fun a ha =>
    lt_of_lt_of_le (cols_lt _ a ha) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hrhs : rhsV I (cdsV I) (msV I) < 2 ^ W :=
    lt_of_lt_of_le (rhs_lt (I := I)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hk : (colsV (msV I) (cdsV I).length).length ≤ W := by simp [colsV]; omega
  have hsolc : bitLen (solV I (cdsV I) (msV I)) ≤ W := by
    unfold solV
    cases hs : (solveF2 (colsV (msV I) (cdsV I).length) (rhsV I (cdsV I) (msV I))).val with
    | none => simp [bitLen]; omega
    | some c =>
      exact bitLen_le_of_lt_two_pow (solveF2_lt _ _ c W hcols hk hrhs hs) (by omega)
  have hsol := cost_solveF2_le (colsV (msV I) (cdsV I).length) (rhsV I (cdsV I) (msV I)) W
    (by omega) hcols hk hrhs
  have hcdc : (cdcT (esV I (cdsV I)) I.length).cost ≤
      19000 * (I.length + 2 * (cdsV I).length + 8) ^ 13 := by
    rw [← encode_Kof hF]; exact cost_cdcT_le (Kof I hF) (Kof_loopless hF hc) (Kof_cubic hF hc) hn0
  -- the units
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 10 * X := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by omega
  have h1 : (msV I).length * ((cdsV I).length + 2) ≤ Y * Y :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : Y ≤ Y * Y := Nat.le_mul_of_pos_right Y (by omega)
  have hsq : Y ^ 2 = Y * Y := sq Y
  have hb0 : bitLen 0 = 1 := by simp [bitLen]
  have hu0 : unitW I (cdsV I) (msV I) 0 = I.length + (cdsV I).length + (msV I).length +
      ((msV I).map fun M => bitLen M + 1).sum + bitLen 0 + 1 := rfl
  have huc : unitW I (cdsV I) (msV I) (solV I (cdsV I) (msV I)) = I.length + (cdsV I).length +
      (msV I).length + ((msV I).map fun M => bitLen M + 1).sum +
      bitLen (solV I (cdsV I) (msV I)) + 1 := rfl
  have hZ0 : unitW I (cdsV I) (msV I) 0 ≤ 6 * Y ^ 2 := by rw [hu0, hsq]; omega
  have hZc : unitW I (cdsV I) (msV I) (solV I (cdsV I) (msV I)) ≤ 6 * Y ^ 2 := by
    rw [huc, hsq]; omega
  have hb : (solveF2 (colsV (msV I) (cdsV I).length) (rhsV I (cdsV I) (msV I))).cost ≤
      30 * Y ^ 3 + 10 := by
    have hWY : W ≤ Y := by omega
    have h3 : W * W * W ≤ Y * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul hWY hWY) hWY
    have h4 : 30 * W * W * W = 30 * (W * W * W) := by ring
    have h5 : Y ^ 3 = Y * Y * Y := by ring
    rw [h4] at hsol
    rw [h5]
    omega
  have hpoly := poly_bound Y (cdcT (esV I (cdsV I)) I.length).cost
    (solveF2 (colsV (msV I) (cdsV I).length) (rhsV I (cdsV I) (msV I))).cost I.length
    (cdsV I).length (msV I).length
    (unitW I (cdsV I) (msV I) 0) (unitW I (cdsV I) (msV I) (solV I (cdsV I) (msV I)))
    (by omega) (by omega) (by omega) (by omega) hZ0 hZc hb
  have h8 : I.length + 2 * (cdsV I).length + 8 ≤ 8 * X := by omega
  have h13 : X ^ 4 ≤ X ^ 13 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hcdc' : (cdcT (esV I (cdsV I)) I.length).cost ≤ 19000 * (8 * X) ^ 13 :=
    le_trans hcdc (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h8 _))
  have hY4 : 1000 * Y ^ 4 = 10000000 * X ^ 4 := by rw [hY]; ring
  have hX13 : 19000 * (8 * X) ^ 13 = 19000 * 8 ^ 13 * X ^ 13 := by ring
  have hfin : 19000 * 8 ^ 13 * X ^ 13 + 10000000 * X ^ 13 ≤ 20000000000000000 * X ^ 13 := by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have htot := cost_allStep_le rec I
  have h10 : 10000000 * X ^ 4 ≤ 10000000 * X ^ 13 := Nat.mul_le_mul_left _ h13
  omega

end GraphPuzzles.EvenCycles.Algo.StepAll
