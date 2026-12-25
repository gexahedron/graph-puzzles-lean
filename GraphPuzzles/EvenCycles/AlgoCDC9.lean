module

public import GraphPuzzles.EvenCycles.AlgoKaiserT3

@[expose] public section

/-!
# Lemma 7.2: the whole algorithm

`cdcT (encode K) n`: step (i) (`treesT`: three spanning trees with empty common intersection,
by Kaiser's exchange in the doubled graph and projection), then steps (ii)–(iv)
(`cdcFromTreesT`). `cdcT_spec`: the output is the circuit list of an ordinary cycle double
cover of every loopless 3-edge-connected cubic `K`; `cost_cdcT_le`: at most
`19000 (n + 2m + 8)¹³` steps.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean CDCLean.FiniteGraph GraphPuzzles

variable {n m : ℕ}

/-! ### Doubling and projection, timed -/

/-- `dbl`, timed (`j / 2` is index arithmetic). -/
def dblT (es : List (ℕ × ℕ)) : Timed (List (ℕ × ℕ)) := do
  let r ← trange (2 * es.length)
  tmap (fun j => tget es (j / 2) (0, 0)) r

@[simp] theorem val_dblT (es : List (ℕ × ℕ)) : (dblT es).val = dbl es := by simp [dblT, dbl]

theorem cost_dblT_le (es : List (ℕ × ℕ)) : (dblT es).cost ≤ 2 * es.length * (es.length + 3) + 1 := by
  simp only [dblT, cost_bind, cost_trange, val_trange]
  have := cost_tmap_le (fun j => tget es (j / 2) (0, 0)) (es.length + 1)
    (List.range (2 * es.length)) (fun j _ => by simp)
  rw [List.length_range] at this
  have h : 2 * es.length * (es.length + 3) = 2 * es.length * (es.length + 1 + 1) + 2 * es.length := by
    ring
  omega

/-- `projV`, timed. -/
def projT (m U : ℕ) : Timed ℕ := do
  let r ← trange m
  let js ← tfilterG (fun e => do
    let a ← ttest U (2 * e)
    let b ← ttest U (2 * e + 1)
    pure (a || b)) r
  maskT js

@[simp] theorem val_projT (m U : ℕ) : (projT m U).val = projV m U := by
  simp [projT, projV, val_maskT]

theorem projV_lt (m U : ℕ) : projV m U < 2 ^ m :=
  maskOf_lt _ _ (fun _ hj => List.mem_range.mp (List.mem_filter.mp hj).1)

theorem cost_projT_le (m U W : ℕ) (hW : 1 ≤ W) (hm : m ≤ W) (hU : U < 2 ^ W) :
    (projT m U).cost ≤ 10 * W ^ 2 := by
  simp only [projT, cost_bind, cost_trange, val_trange, val_tfilterG]
  have hb := bitLen_le_of_lt_two_pow hU hW
  have h1 := cost_tfilterG_le (fun e => do
    let a ← ttest U (2 * e)
    let b ← ttest U (2 * e + 1)
    pure (a || b)) (2 * W) (List.range m) (fun e _ => by
      simp only [cost_bind, cost_ttest, cost_pure]; omega)
  rw [List.length_range] at h1
  set js := (List.range m).filter _
  have h2 := cost_maskT_le js W hW (fun j hj => by
    have := List.mem_range.mp (List.mem_filter.mp hj).1; omega)
  have h3 : js.length ≤ W := (List.length_filter_le _ _).trans (by simp; omega)
  have h4 := Nat.mul_le_mul_right (3 * W + 2) h3
  have h5 := Nat.mul_le_mul_right (2 * W + 1) hm
  have h6 : W * (3 * W + 2) = 3 * W ^ 2 + 2 * W := by ring
  have h7 : W * (2 * W + 1) = 2 * W ^ 2 + W := by ring
  have h8 := pw hW (show 1 ≤ 2 by omega)
  have h9 := pw hW (show 0 ≤ 2 by omega)
  simp only [pow_one, pow_zero] at h8 h9
  omega

/-- **Step (i)**, timed. -/
def treesT (es : List (ℕ × ℕ)) (n : ℕ) : Timed (List ℕ) := do
  let ds ← dblT es
  let Us ← packT ds n
  tmap (projT es.length) Us

@[simp] theorem val_treesT (es : List (ℕ × ℕ)) (n : ℕ) : (treesT es n).val = treesV es n := by
  simp [treesT, treesV]

theorem packV_maskOK (ds : List (ℕ × ℕ)) (n : ℕ) : MaskOK ds.length (packV ds n) ∧
    (packV ds n).length = 3 := by
  have r1 := roundV_maskOK ds n []
  have r2 := roundV_maskOK ds n (roundV ds n [])
  have r3 := roundV_maskOK ds n (roundV ds n (roundV ds n []))
  refine ⟨r3.1, ?_⟩
  unfold packV; rw [r3.2, r2.2, r1.2]; rfl

theorem dsOK_dbl (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) :
    DsOK n (dbl (encode K)) := dsOK_of_GEnc (dblEnc K hloop)

theorem cost_treesT_le (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hn : 0 < n) :
    (treesT (encode K) n).cost ≤ 14740 * (n + 2 * m + 8) ^ 13 := by
  set V := n + 2 * m + 8 with hV
  have hV1 : 1 ≤ V := by omega
  simp only [treesT, cost_bind, val_dblT, val_packT]
  have h1 := cost_dblT_le (encode K)
  rw [length_encode] at h1
  have h2 := cost_packT_le (dbl (encode K)) n V hn (by omega) (by omega)
    (by rw [length_dbl, length_encode]; omega) (dsOK_dbl K hloop)
  obtain ⟨hok, hlen⟩ := packV_maskOK (dbl (encode K)) n
  have h3 := cost_tmap_le (projT (encode K).length) (10 * V ^ 2) (packV (dbl (encode K)) n)
    (fun U hU => cost_projT_le _ U V hV1 (by rw [length_encode]; omega)
      (lt_of_lt_of_le (hok U hU) (Nat.pow_le_pow_right (by omega)
        (by rw [length_dbl, length_encode]; omega))))
  rw [hlen] at h3
  have h4 : 2 * m * (m + 3) + 1 ≤ 2 * V ^ 2 := by
    have : 2 * m * (m + 3) + 1 ≤ V * V + V := by
      have := Nat.mul_le_mul (show 2 * m ≤ V by omega) (show m + 3 ≤ V by omega)
      omega
    have h : V * V = V ^ 2 := by ring
    have := pw hV1 (show 1 ≤ 2 by omega)
    simp only [pow_one] at this
    omega
  have h5 := pw hV1 (show 2 ≤ 13 by omega)
  have h6 := pw hV1 (show 0 ≤ 13 by omega)
  simp only [pow_zero] at h6
  omega

/-! ### The algorithm of Lemma 7.2 -/

/-- **The algorithm of Lemma 7.2**: trees, then even sets, labels and layers. -/
def cdcT (es : List (ℕ × ℕ)) (n : ℕ) : Timed (List ℕ) := do
  let Ys ← treesT es n
  let Y₀ ← tget Ys 0 0
  let Y₁ ← tget Ys 1 0
  let Y₂ ← tget Ys 2 0
  cdcFromTreesT es n Y₀ Y₁ Y₂

theorem cdcT_spec (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (hn : 0 < n) (h3 : (toFG K hloop).IsThreeEdgeConnected) :
    ∃ D : K.OrdinaryCycleDoubleCover,
      D.circuits.map (·.edges) = (cdcT (encode K) n).val.map (edgeSetOf m) := by
  obtain ⟨T, hT, hcov, hY⟩ := treesV_spec K hloop hn h3
  obtain ⟨D, hD⟩ := cdcFromTrees_spec K hloop hcub hn T hT hcov
  refine ⟨D, ?_⟩
  rw [hD]
  have h0 : (treesV (encode K) n).getD 0 0 = treeMask (T 0) := hY 0
  have h1 : (treesV (encode K) n).getD 1 0 = treeMask (T 1) := hY 1
  have h2 : (treesV (encode K) n).getD 2 0 = treeMask (T 2) := hY 2
  simp only [cdcT, val_bind, val_tget, val_treesT, h0, h1, h2]

theorem pos_m_of_cubic (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3)
    (hn : 0 < n) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have := hcub ⟨0, hn⟩
    unfold LoopMultigraph.degree at this
    rw [Fintype.card_eq_zero_iff.mpr ⟨fun x => Fin.elim0 x.1.1⟩] at this
    omega
  · exact h

theorem cost_cdcT_le (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (hn : 0 < n) :
    (cdcT (encode K) n).cost ≤ 19000 * (n + 2 * m + 8) ^ 13 := by
  have hm := pos_m_of_cubic K hcub hn
  set V := n + 2 * m + 8 with hV
  have hV1 : 1 ≤ V := by omega
  simp only [cdcT, cost_bind, cost_tget, val_tget, val_treesT]
  have h1 := cost_treesT_le K hloop hn
  rw [← hV] at h1
  have hlen : (treesV (encode K) n).length = 3 := by
    unfold treesV; rw [List.length_map]; exact (packV_maskOK _ n).2
  have hY : ∀ i, (treesV (encode K) n).getD i 0 < 2 ^ m := by
    intro i
    apply getD_lt_of_forall _ _ _ (Nat.two_pow_pos m)
    intro y hy
    unfold treesV at hy
    rw [List.mem_map] at hy
    obtain ⟨U, _, rfl⟩ := hy
    rw [length_encode]
    exact projV_lt _ _
  have h2 := cost_cdcFromTreesT_le K hn hm _ _ _ (hY 0) (hY 1) (hY 2)
  have h3 : (n + m + 8) ^ 4 ≤ V ^ 13 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (pw hV1 (by omega))
  have h4 := pw hV1 (show 0 ≤ 13 by omega)
  simp only [pow_zero] at h4
  rw [hlen]
  omega

end GraphPuzzles.EvenCycles.Algo
