module

public import GraphPuzzles.EvenCycles.AlgoStepAll5

@[expose] public section

/-!
# Theorem 1.3, step `allMk`, part 6: correctness of the output

The two entries through an edge take complementary paths through its mark (`pair_bD`); the
exchange bits `c` change the parity of entry `j` by their sum over its edges (`sgn_bD`). The
parities of the entries with `c = 0` sum to `σ(H) = 0`, so a `T`-join of the graph `Γ` of the
cover (as in `Pres.lemma_4_1`) gives bits `c₀` with all parities even; Gaussian elimination
(`solveF2`) then finds such bits (`solV_spec`), and the computed cycles are an even-cycle
decomposition of `H` (`outV_good`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Pres GraphPuzzles.EvenCycles.Frame

open scoped BigOperators

variable {I : Inst} (hF : FrameOK I) (hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d)
  (hP : WF (mkFrame I hF) (presI I))
  (hM : ∀ d : Dart ℕ, d.1 ∈ (mkFrame I hF).vs → (mkFrame I hF).mkd d = true)
  (D : (Kof I hF).OrdinaryCycleDoubleCover)
  (hD : D.circuits.map (·.edges) = (msV I).map (edgeSetOf (cdsV I).length))

include hP hM hD in
/-- **Complementary paths**: the two entries through an edge `x` take complementary paths
through its mark. -/
theorem pair_bD (c : ℕ) (x : (mkFrame I hF).EK) :
    (presI I).markPart x (bD I c (jA (idx_Lof hF hc D) x) x.1)
        (rD I c (jA (idx_Lof hF hc D) x) x.1) +
      (presI I).markPart x (bD I c (jB (idx_Lof hF hc D) x) x.1)
        (rD I c (jB (idx_Lof hF hc D) x) x.1) =
      hm (mkFrame I hF) (presI I) x.1 + hm (mkFrame I hF) (presI I) ((mkFrame I hF).mate x.1) := by
  have hA := roleV_jA hF hc D hD x
  have hB := roleV_jB hF hc D hD x
  unfold bD rD
  rw [hA, hB]
  generalize bitF (c.testBit (eidV I (cdsV I) x.1)) = β
  cases hcx : canonV I x.1
  · simp only [Bool.false_eq_true, ite_false, add_zero]
    by_cases hk0 : kpI I x.1 = 0
    · simp only [hk0, ite_true]
      exact markPart_pair_swap hP hM x β hk0
    · simp only [hk0, ite_false]
      rw [markPart_kp1 x _ β 0 hk0, markPart_kp1 x _ (β + 1) 1 hk0]
      exact markPart_pair hP hM x (1 + β)
  · simp only [ite_true, add_zero]
    exact markPart_pair hP hM x β

omit hc hP hM in
/-- **The exchange bits change the parity** of a mark path by the bit of its edge. -/
theorem sgn_bD (c j : ℕ) (x : (mkFrame I hF).EK) :
    sgn ((presI I).markPart x (bD I c j x.1) (rD I c j x.1)) =
      bitF (c.testBit (eidV I (cdsV I) x.1)) +
        sgn ((presI I).markPart x (bD I 0 j x.1) (rD I 0 j x.1)) := by
  rw [sgn_markPart, sgn_markPart, show (presI I).kp x.1 = kpI I x.1 from rfl]
  unfold bD rD
  simp only [Nat.zero_testBit, bitF_false, zero_add]
  generalize bitF (c.testBit (eidV I (cdsV I) x.1)) = β
  generalize roleV (msV I) j (eidV I (cdsV I) x.1) = ρ
  split_ifs <;> ring

/-! ### Selections of edges and the linear system -/

omit hP hM in
include hD in
/-- The bits of `c` summed over the edges of entry `j`. -/
theorem sum_sel (c : ℕ) (j : Fin (Lof hF hc D).length) :
    ∑ e ∈ Finset.range (cdsV I).length,
        bitF (c.testBit e && ((msV I).getD j 0).testBit e) =
      ∑ x ∈ ((Lof hF hc D).get j).edges, bitF (c.testBit (eidV I (cdsV I) x.1)) := by
  classical
  rw [edges_Lof hF hc D hD, LoopMultigraph.EndpointIso.mapEdges, Finset.sum_map]
  have h1 : ∀ e : Fin (cdsV I).length,
      eidV I (cdsV I) ((isoK hF hc).edgeEquiv.toEmbedding e).1 = e := by
    intro e
    have := eEquiv_symm hF hc (eEquiv hF hc e) (eEquiv hF hc e).2.1
    rw [Equiv.symm_apply_apply] at this
    exact (congrArg Fin.val this).symm
  simp only [h1]
  rw [Finset.sum_range (fun e => bitF (c.testBit e && ((msV I).getD j 0).testBit e))]
  unfold edgeSetOf
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases (c.testBit e) <;> cases (((msV I).getD j 0).testBit e) <;> simp

omit hD in
theorem bitF_inj {a b : Bool} (h : bitF a = bitF b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bitF_beq (y : F₂) : bitF (y == 1) = y := by
  rcases F₂_cases y with rfl | rfl <;> rfl

omit hD in
theorem cols_lt (m : ℕ) : ∀ a ∈ colsV (msV I) m, a < 2 ^ ((msV I).length + m) := by
  intro a ha
  simp only [colsV, List.mem_map, List.mem_range] at ha
  obtain ⟨e, -, rfl⟩ := ha
  apply maskOf_lt
  intro j hj
  simp only [List.mem_filter, List.mem_range] at hj
  omega

omit hD in
theorem rhs_lt : rhsV I (cdsV I) (msV I) < 2 ^ ((msV I).length + (cdsV I).length) := by
  apply maskOf_lt
  intro j hj
  simp only [List.mem_filter, List.mem_range] at hj
  omega

omit hP hM in
include hD in
/-- The bit `j` of the selection of the columns by `c` is the sum of the bits of `c` over
entry `j`. -/
theorem xorSel_cols (c : ℕ) (j : Fin (Lof hF hc D).length) :
    bitF ((xorSel (colsV (msV I) (cdsV I).length) c).testBit j) =
      ∑ x ∈ ((Lof hF hc D).get j).edges, bitF (c.testBit (eidV I (cdsV I) x.1)) := by
  have hj : j.1 < (msV I).length := by rw [length_msV hF hc D hD]; exact j.2
  rw [xorSel_bitF, ← sum_sel hF hc D hD c j]
  have hlen : (colsV (msV I) (cdsV I).length).length = (cdsV I).length := by simp [colsV]
  rw [hlen]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  congr 2
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact he)]
  simp only [colsV, List.getElem_map, List.getElem_range, testBit_maskOf, List.mem_filter,
    List.mem_range, hj, true_and]
  cases ((msV I).getD j 0).testBit e <;> rfl

omit hP hM hD in
theorem xorSel_cols_high (c v : ℕ) (hv : (msV I).length ≤ v) :
    (xorSel (colsV (msV I) (cdsV I).length) c).testBit v = false := by
  apply bitF_inj
  rw [xorSel_bitF]
  apply Finset.sum_eq_zero
  intro e he
  rw [Finset.mem_range] at he
  have hlen : (colsV (msV I) (cdsV I).length).length = (cdsV I).length := by simp [colsV]
  rw [List.getD_eq_getElem _ _ he]
  simp only [colsV, List.getElem_map, List.getElem_range, testBit_maskOf, List.mem_filter,
    List.mem_range]
  have : ¬ v < (msV I).length := by omega
  simp [this]

theorem rhs_bit (v : ℕ) :
    (rhsV I (cdsV I) (msV I)).testBit v =
      (decide (v < (msV I).length) && (parV (cycV I (cdsV I) (msV I) 0 v) == 1)) := by
  simp only [rhsV, testBit_maskOf, List.mem_filter, List.mem_range]
  by_cases hv : v < (msV I).length
  · simp only [hv, true_and, decide_true, Bool.true_and]
    cases (parV (cycV I (cdsV I) (msV I) 0 v) == 1) <;> rfl
  · simp [hv]

/-! ### Correctness -/

variable (hcub : (mkFrame I hF).Cubic)
  (T : ∀ j : Fin (Lof hF hc D).length, ((Lof hF hc D).get j).restricted.EulerTour)
  (hT : ∀ j : Fin (Lof hF hc D).length, tourV I (cdsV I) ((msV I).getD j 0) = (List.finRange ((T j).n + 1)).map (δP (T j)))

/-- The lifted cycle of entry `j` with exchange bits `c`. -/
noncomputable def cycL (c : ℕ) (j : Fin (Lof hF hc D).length) : SCycle ℕ :=
  lift hcub hP hM (T j) (fun x => bD I c j x.1) (fun x => rD I c j x.1)

include hD hT in
theorem cycL_steps (c : ℕ) (j : Fin (Lof hF hc D).length) :
    (cycL hF hc hP hM D hcub T c j).steps = cycV I (cdsV I) (msV I) c j :=
  (cycV_eq_lift hF hc hP hM D hD hcub j (T j) (hT j) c).symm

include hD in
theorem sum_cycL (c : ℕ) : ∑ j, (cycL hF hc hP hM D hcub T c j).edges = HH (mkFrame I hF) (presI I) :=
  sum_edges_gen hcub hP hM (idx_Lof hF hc D) T (fun j x => bD I c j x.1) (fun j x => rD I c j x.1)
    (pair_bD hF hc hP hM D hD c)

theorem parity_cycL (c : ℕ) (j : Fin (Lof hF hc D).length) :
    (cycL hF hc hP hM D hcub T c j).parity =
      ∑ x ∈ ((Lof hF hc D).get j).edges, bitF (c.testBit (eidV I (cdsV I) x.1)) +
        (cycL hF hc hP hM D hcub T 0 j).parity := by
  rw [← SCycle.sgn_edges, ← SCycle.sgn_edges]
  exact sgn_lift_gen hcub hP hM (T j) _ _ _ _ _ (fun x => sgn_bD hF c j x)

include hD hT in
theorem parity_cycL_zero (j : Fin (Lof hF hc D).length) :
    (cycL hF hc hP hM D hcub T 0 j).parity = parV (cycV I (cdsV I) (msV I) 0 j) := by
  rw [SCycle.parity, cycL_steps hF hc hP hM D hD hcub T hT]
  rfl

include hD hT in
/-- **The exchange bits found by Gaussian elimination make every entry even.** -/
theorem solV_spec (hcon : (mkFrame I hF).Connected) (hs : sgn (HH (mkFrame I hF) (presI I)) = 0)
    (j : Fin (Lof hF hc D).length) :
    ∑ x ∈ ((Lof hF hc D).get j).edges,
        bitF ((solV I (cdsV I) (msV I)).testBit (eidV I (cdsV I) x.1)) =
      (cycL hF hc hP hM D hcub T 0 j).parity := by
  classical
  have hL := idx_Lof hF hc D
  set d : Fin (Lof hF hc D).length → F₂ := fun j => (cycL hF hc hP hM D hcub T 0 j).parity
    with hd
  have hsum0 : ∑ j, d j = 0 := by
    simp only [d, ← SCycle.sgn_edges]
    rw [← sgn_finset_sum, sum_cycL hF hc hP hM D hD hcub T 0, hs]
  obtain ⟨J, -, hJ⟩ := (Γ hL).exists_boundary_eq Finset.univ d (by
    intro c hc'
    have hc'' : ∀ e, c (jA hL e) = c (jB hL e) := fun e => hc' e (Finset.mem_univ _)
    rcases isEmpty_or_nonempty (Fin (Lof hF hc D).length) with hE | ⟨⟨j0⟩⟩
    · simp
    · have : ∀ j, c j = c j0 := fun j => const_on_entries hL hcub hcon c hc'' j j0
      simp only [this]
      rw [← Finset.mul_sum, hsum0, mul_zero])
  -- the bits of the `T`-join
  set c₀ := maskOf (J.toList.map fun x => eidV I (cdsV I) x.1) with hc₀
  have hbit : ∀ x : (mkFrame I hF).EK,
      bitF (c₀.testBit (eidV I (cdsV I) x.1)) = if x ∈ J then 1 else 0 := by
    intro x
    rw [hc₀, testBit_maskOf]
    have : (eidV I (cdsV I) x.1 ∈ J.toList.map fun x => eidV I (cdsV I) x.1) ↔ x ∈ J := by
      simp only [List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨y, hy, he⟩
        have h1 := eEquiv_symm hF hc x x.2.1
        have h2 := eEquiv_symm hF hc y y.2.1
        have : (eEquiv hF hc).symm x = (eEquiv hF hc).symm y := by
          rw [h1, h2]; exact Fin.ext he.symm
        rw [(eEquiv hF hc).symm.injective this]; exact hy
      · intro hx; exact ⟨x, hx, rfl⟩
    by_cases hx : x ∈ J
    · simp [this.mpr hx, hx]
    · simp [show ¬ _ from fun h => hx (this.mp h), hx]
  have hc₀sol : xorSel (colsV (msV I) (cdsV I).length) c₀ = rhsV I (cdsV I) (msV I) := by
    apply Nat.eq_of_testBit_eq
    intro v
    by_cases hv : v < (msV I).length
    · have hvL : v < (Lof hF hc D).length := by rw [← length_msV hF hc D hD]; exact hv
      apply bitF_inj
      have := xorSel_cols hF hc D hD c₀ ⟨v, hvL⟩
      simp only at this
      rw [this, rhs_bit, decide_eq_true hv, Bool.true_and, bitF_beq]
      simp only [hbit]
      rw [← parity_cycL_zero hF hc hP hM D hD hcub T hT ⟨v, hvL⟩]
      change _ = d ⟨v, hvL⟩
      rw [← hJ ⟨v, hvL⟩, LoopMultigraph.boundary]
      simp only [Γ_edgeIncidence]
      rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_comm]
    · rw [xorSel_cols_high (I := I) c₀ v (by omega), rhs_bit, decide_eq_false hv,
        Bool.false_and]
  obtain ⟨hsound, hcomp⟩ := solveF2_spec (colsV (msV I) (cdsV I).length) (rhsV I (cdsV I) (msV I))
    ((msV I).length + (cdsV I).length) (cols_lt _) (by simp [colsV])
  obtain ⟨c, hcs⟩ := hcomp ⟨c₀, hc₀sol⟩
  have hsol : solV I (cdsV I) (msV I) = c := by
    unfold solV; rw [hcs]; rfl
  have hj : j.1 < (msV I).length := by rw [length_msV hF hc D hD]; exact j.2
  rw [hsol, ← xorSel_cols hF hc D hD c j, hsound c hcs, rhs_bit, decide_eq_true hj,
    Bool.true_and, bitF_beq, parity_cycL_zero hF hc hP hM D hD hcub T hT]

omit hF hc hP hM D hD in
/-- **Correctness of the output of `allMk`**: on a valid instance of the case "cubic,
`3`-edge-connected, every edge marked", the output is the list of the step lists of an
even-cycle decomposition of `H`. -/
theorem outV_good (hV : ValidI I) (hA : CaseAll I) : GoodI I (outV I) := by
  obtain ⟨hF, hcon, -, hP, hs⟩ := hV
  obtain ⟨hcub, h3, hM⟩ := hA
  unfold HHI at hs
  unfold GoodI HHI
  rw [frameI_eq hF] at hcon hP hs hcub h3 hM ⊢
  have hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d := hcub
  have hn : 0 < I.length := length_pos hcon.1
  obtain ⟨D, hD⟩ := cdcT_spec (Kof I hF) (Kof_loopless hF hc) (Kof_cubic hF hc) hn
    (threeEC_Kof hF hc h3)
  rw [encode_Kof] at hD
  change D.circuits.map (·.edges) = (msV I).map (edgeSetOf (cdsV I).length) at hD
  choose T hT using exists_tour_j hF hc D hD hcub
  set c := solV I (cdsV I) (msV I) with hcdef
  refine ⟨List.ofFn (cycL hF hc hP hM D hcub T c), ?_, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [List.length_map, List.length_ofFn, outV, List.length_range]
      exact (length_msV hF hc D hD).symm
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, outV, List.getElem_range]
      exact cycL_steps hF hc hP hM D hD hcub T hT c _
  · show ((List.ofFn _).map SCycle.edges).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    exact sum_cycL hF hc hP hM D hD hcub T c
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    rw [parity_cycL, solV_spec hF hc hP hM D hD hcub T hT hcon hs j]
    exact CharTwo.add_self_eq_zero _

end GraphPuzzles.EvenCycles.Algo.StepAll
