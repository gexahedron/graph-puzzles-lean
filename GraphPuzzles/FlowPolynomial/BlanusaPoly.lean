module

public import GraphPuzzles.FlowPolynomial.Blanusa
public import GraphPuzzles.FlowPolynomial.Multipole

@[expose] public section

/-!
# The flow polynomial of the first Blanuša snark

The paper (proof of Corollary 336) states that the Blanuša snark of order `18` whose automorphism
group has order `8` has the flow polynomial
`(q-1)(q-2)(q-3)(q-4)(q^6 - 17q^5 + 128q^4 - 549q^3 + 1423q^2 - 2126q + 1440)`.

The flow polynomial of a multigraph has degree at most its cycle rank `b₁`
(`natDegree_flowPoly_le_b1`, by deletion–contraction), and `b₁ = 27 - 18 + 1 = 10` for the
connected graph `blanusa`.  So eleven values determine it: `F(0)`, `F(8)` (`Blanusa.lean`),
`F(1) = … = F(4) = 0` (Lemma small), and `F(5), F(6), F(7), F(9), F(10)`, computed here by the
verified evaluator with the same table of 18 subcomputations, evaluated at the new points.

That `blanusa` is the Blanuša snark whose automorphism group has order `8` is proved in
`BlanusaAut.lean` (`Claims.blanusa_identification`).
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

universe uV uE

/-! ### The degree is at most the cycle rank -/

theorem natDegree_flowPoly_le_b1_aux {V : Type uV} [Fintype V] [DecidableEq V] (n : ℕ) :
    ∀ {E : Type uE} [Fintype E] [DecidableEq E] (G : LoopMultigraph V E),
      Fintype.card E = n → (flowPoly G).natDegree ≤ b1 G := by
  induction n with
  | zero =>
    intro E _ _ G hE
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
    simp [flowPoly_of_isEmpty]
  | succ n ih =>
    intro E _ _ G hE
    obtain ⟨e⟩ : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {x // x ≠ e} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hE]; rfl
    have hd := ih (deleteEdge G e) hcard
    by_cases hloop : G.endAt e 0 = G.endAt e 1
    · rw [flowPoly_loop G e hloop]
      refine natDegree_mul_le.trans ?_
      have : (X - 1 : Polynomial ℤ).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (by simp)
      have := b1_loop G e hloop
      omega
    · rw [flowPoly_delete_contract G e hloop]
      refine (natDegree_sub_le _ _).trans ?_
      have hc := ih (contractEdge G e) hcard
      rw [b1_contract G e hloop] at hc
      have hdel : b1 (deleteEdge G e) ≤ b1 G := by
        by_cases hz : ∃ z : E → F₂, IsFlow G z ∧ z e = 1
        · have := b1_delete_add_one G e hz
          omega
        · push Not at hz
          exact (b1_delete_of_vanish G e fun z hz' ↦ by
            have := hz z hz'
            revert this; generalize z e = a; revert a; decide).le
      omega

/-- The flow polynomial has degree at most the cycle rank `b₁`. -/
theorem natDegree_flowPoly_le_b1 {V : Type uV} {E : Type uE} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : LoopMultigraph V E) : (flowPoly G).natDegree ≤ b1 G :=
  natDegree_flowPoly_le_b1_aux _ G rfl

/-! ### `b₁(blanusa) = 10` -/

theorem blanusa_connected : blanusa.IsConnected := by
  intro c hc
  have h : ∀ k : Fin 27, c (blanusa.endAt k 0) = c (blanusa.endAt k 1) := hc
  have c8 : c 8 = c 0 := h 2
  have c4 : c 4 = c 0 := (h 3).symm
  have c12 : c 12 = c 0 := (h 18).symm
  have c9 : c 9 = c 0 := (h 1).trans c8
  have c3 : c 3 = c 0 := (h 6).symm.trans c8
  have c11 : c 11 = c 0 := (h 0).symm.trans c9
  have c2 : c 2 = c 0 := (h 4).symm.trans c9
  have c5 : c 5 = c 0 := (h 7).symm.trans c4
  have c7 : c 7 = c 0 := (h 9).symm.trans c2
  have c6 : c 6 = c 0 := (h 11).symm.trans c7
  have c10 : c 10 = c 0 := (h 12).symm.trans c11
  have c1 : c 1 = c 0 := (h 14).symm.trans c6
  have c14 : c 14 = c 0 := (h 15).symm.trans c5
  have c15 : c 15 = c 0 := (h 17).symm.trans c14
  have c13 : c 13 = c 0 := (h 20).symm.trans c11
  have c16 : c 16 = c 0 := (h 22).symm.trans c1
  have c17 : c 17 = c 0 := (h 24).symm.trans c10
  have key : ∀ v, c v = c 0 := by
    intro v
    fin_cases v
    · rfl
    all_goals assumption
  intro u w
  rw [key u, key w]

theorem b1_blanusa : b1 blanusa = 10 := by
  have := b1_add_card_of_connected blanusa blanusa_connected
  simp only [Fintype.card_fin] at this
  omega

/-! ### Five more values -/

/-- The new evaluation points. -/
def blanusaPoints2 : List ℤ := [5, 6, 7, 9, 10]

set_option maxRecDepth 100000 in
theorem blanusaLeaf0_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf0 = [10368, 164160, 1344000, 30820608, 105896448] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf1_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf1 = [2544, 32580, 223200, 3848544, 11758824] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf2_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf2 = [2544, 32580, 223200, 3848544, 11758824] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf3_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf3 = [720, 7200, 40800, 522144, 1411200] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf4_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf4 = [2736, 33840, 228000, 3880800, 11825856] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf5_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf5 = [600, 6360, 36600, 476112, 1295280] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf6_eval2 : fpEvalV blanusaPoints2 19 blanusaLeaf6 = [2856, 34680, 232200, 3926832, 11941776] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf7_eval2 : fpEvalV blanusaPoints2 19 blanusaLeaf7 = [912, 8340, 45120, 551712, 1473192] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf8_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf8 = [624, 6300, 36000, 469728, 1280664] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf9_eval2 : fpEvalV blanusaPoints2 20 blanusaLeaf9 = [1800, 25440, 183000, 3332784, 10362240] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf10_eval2 : fpEvalV blanusaPoints2 22 blanusaLeaf10 = [2184, 27300, 189000, 3366384, 10428264] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf11_eval2 : fpEvalV blanusaPoints2 19 blanusaLeaf11 = [2544, 32700, 223680, 3851232, 11763864] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf12_eval2 : fpEvalV blanusaPoints2 19 blanusaLeaf12 = [600, 6360, 36600, 476112, 1295280] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf13_eval2 : fpEvalV blanusaPoints2 22 blanusaLeaf13 = [624, 6300, 36000, 469728, 1280664] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf14_eval2 : fpEvalV blanusaPoints2 22 blanusaLeaf14 = [8736, 136500, 1134000, 26931072, 93854376] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf15_eval2 : fpEvalV blanusaPoints2 22 blanusaLeaf15 = [2184, 27300, 189000, 3366384, 10428264] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf16_eval2 : fpEvalV blanusaPoints2 21 blanusaLeaf16 = [2184, 27300, 189000, 3366384, 10428264] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem blanusaLeaf17_eval2 : fpEvalV blanusaPoints2 21 blanusaLeaf17 = [936, 8400, 45000, 548016, 1463616] := by
  decide +kernel

/-- The table of subcomputations at the new points. -/
def blanusaMemo2 : Memo :=
  [((20, blanusaLeaf0), [10368, 164160, 1344000, 30820608, 105896448]),
   ((20, blanusaLeaf1), [2544, 32580, 223200, 3848544, 11758824]),
   ((20, blanusaLeaf2), [2544, 32580, 223200, 3848544, 11758824]),
   ((20, blanusaLeaf3), [720, 7200, 40800, 522144, 1411200]),
   ((20, blanusaLeaf4), [2736, 33840, 228000, 3880800, 11825856]),
   ((20, blanusaLeaf5), [600, 6360, 36600, 476112, 1295280]),
   ((19, blanusaLeaf6), [2856, 34680, 232200, 3926832, 11941776]),
   ((19, blanusaLeaf7), [912, 8340, 45120, 551712, 1473192]),
   ((20, blanusaLeaf8), [624, 6300, 36000, 469728, 1280664]),
   ((20, blanusaLeaf9), [1800, 25440, 183000, 3332784, 10362240]),
   ((22, blanusaLeaf10), [2184, 27300, 189000, 3366384, 10428264]),
   ((19, blanusaLeaf11), [2544, 32700, 223680, 3851232, 11763864]),
   ((19, blanusaLeaf12), [600, 6360, 36600, 476112, 1295280]),
   ((22, blanusaLeaf13), [624, 6300, 36000, 469728, 1280664]),
   ((22, blanusaLeaf14), [8736, 136500, 1134000, 26931072, 93854376]),
   ((22, blanusaLeaf15), [2184, 27300, 189000, 3366384, 10428264]),
   ((21, blanusaLeaf16), [2184, 27300, 189000, 3366384, 10428264]),
   ((21, blanusaLeaf17), [936, 8400, 45000, 548016, 1463616])]

theorem blanusaMemo2_valid : ∀ x ∈ blanusaMemo2, fpEvalV blanusaPoints2 x.1.1 x.1.2 = x.2 :=
  memo_valid_cons blanusaLeaf0_eval2 <|
  memo_valid_cons blanusaLeaf1_eval2 <|
  memo_valid_cons blanusaLeaf2_eval2 <|
  memo_valid_cons blanusaLeaf3_eval2 <|
  memo_valid_cons blanusaLeaf4_eval2 <|
  memo_valid_cons blanusaLeaf5_eval2 <|
  memo_valid_cons blanusaLeaf6_eval2 <|
  memo_valid_cons blanusaLeaf7_eval2 <|
  memo_valid_cons blanusaLeaf8_eval2 <|
  memo_valid_cons blanusaLeaf9_eval2 <|
  memo_valid_cons blanusaLeaf10_eval2 <|
  memo_valid_cons blanusaLeaf11_eval2 <|
  memo_valid_cons blanusaLeaf12_eval2 <|
  memo_valid_cons blanusaLeaf13_eval2 <|
  memo_valid_cons blanusaLeaf14_eval2 <|
  memo_valid_cons blanusaLeaf15_eval2 <|
  memo_valid_cons blanusaLeaf16_eval2 <|
  memo_valid_cons blanusaLeaf17_eval2 <|
  memo_valid_nil _

set_option maxRecDepth 100000 in
theorem blanusa_evalM2 : fpEvalM blanusaPoints2 blanusaMemo2 27 blanusaList = [6240, 201600, 2604960, 108803520, 464123520] := by
  decide +kernel

theorem blanusa_evalV2 : fpEvalV blanusaPoints2 27 blanusaList = [6240, 201600, 2604960, 108803520, 464123520] := by
  rw [← fpEvalM_eq _ _ blanusaMemo2_valid]
  exact blanusa_evalM2

/-- The polynomial of the paper. -/
noncomputable def blanusaPoly : Polynomial ℤ :=
  (X - 1) * (X - 2) * (X - 3) * (X - 4) *
    (X ^ 6 - 17 * X ^ 5 + 128 * X ^ 4 - 549 * X ^ 3 + 1423 * X ^ 2 - 2126 * X + 1440)

theorem blanusaPoly_eval (q : ℤ) : blanusaPoly.eval q = (q - 1) * (q - 2) * (q - 3) * (q - 4) *
    (q ^ 6 - 17 * q ^ 5 + 128 * q ^ 4 - 549 * q ^ 3 + 1423 * q ^ 2 - 2126 * q + 1440) := by
  simp [blanusaPoly]

/-- **The flow polynomial of the first Blanuša snark** (proof of Corollary 336). -/
theorem flowPoly_blanusa : flowPoly blanusa = blanusaPoly := by
  have h2 := blanusa_evalV2
  rw [fpEvalV_eq] at h2
  simp only [blanusaPoints2, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
  simp only [← eval_flowPoly_blanusa] at h2
  obtain ⟨h0, -, h8⟩ := flowPoly_blanusa_evals
  obtain ⟨Q, hQ⟩ := small_dvd blanusa blanusa_cubic blanusa_not_colourable
  have hsmall : ∀ q : ℤ, q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 → (flowPoly blanusa).eval q = 0 := by
    intro q hq
    rw [hQ]
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_ofNat]
    rcases hq with rfl | rfl | rfl | rfl <;> ring
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin 11 ↦ ((i : ℕ) : ℤ))
    (fun a b h ↦ Fin.ext (by simpa using h)) (fun i ↦ ?_) ?_
  · rw [blanusaPoly_eval]
    fin_cases i
    · show (flowPoly blanusa).eval 0 = _; rw [h0]; norm_num
    · show (flowPoly blanusa).eval 1 = _; rw [hsmall 1 (by norm_num)]; norm_num
    · show (flowPoly blanusa).eval 2 = _; rw [hsmall 2 (by norm_num)]; norm_num
    · show (flowPoly blanusa).eval 3 = _; rw [hsmall 3 (by norm_num)]; norm_num
    · show (flowPoly blanusa).eval 4 = _; rw [hsmall 4 (by norm_num)]; norm_num
    · show (flowPoly blanusa).eval 5 = _; rw [h2.1]; norm_num
    · show (flowPoly blanusa).eval 6 = _; rw [h2.2.1]; norm_num
    · show (flowPoly blanusa).eval 7 = _; rw [h2.2.2.1]; norm_num
    · show (flowPoly blanusa).eval 8 = _; rw [h8]; norm_num
    · show (flowPoly blanusa).eval 9 = _; rw [h2.2.2.2.1]; norm_num
    · show (flowPoly blanusa).eval 10 = _; rw [h2.2.2.2.2]; norm_num
  · have h1 := natDegree_flowPoly_le_b1 blanusa
    rw [b1_blanusa] at h1
    have h2 : blanusaPoly.natDegree ≤ 10 := by
      unfold blanusaPoly
      compute_degree
    simp only [Fintype.card_fin]
    omega

end GraphPuzzles.FlowPolynomial
