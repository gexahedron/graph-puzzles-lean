module

public import GraphPuzzles.FlowPolynomial.Petersen

@[expose] public section

/-!
# The first Blanuša snark

`blanusa` is the Blanuša snark of order `18` whose automorphism group has order `8`.
Its edges are listed in an order that keeps the deletion–contraction tree small.

We compute `F(0) = 34560`, `F(4) = 0` and `F(8) = 1680 · 11896` by the verified evaluator of
`Evaluator.lean`.  The computation visits about `1.75 · 10⁵` nodes; it is split into a table of
18 kernel-checked subcomputations (`blanusaLeaf_*`), which the final computation `fpEvalM`
consults (soundness: `fpEvalM_eq`).  The table and the edge order were produced by a script; every
entry is checked by `decide +kernel`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph Polynomial

/-- The first Blanuša snark. -/
def blanusa : LoopMultigraph (Fin 18) (Fin 27) :=
  ⟨![![9, 11], ![9, 8], ![8, 0], ![0, 4], ![9, 2], ![4, 2],
     ![8, 3], ![4, 5], ![3, 5], ![2, 7], ![3, 7], ![7, 6],
     ![11, 10], ![6, 10], ![6, 1], ![5, 14], ![1, 14], ![14, 15],
     ![0, 12], ![15, 12], ![11, 13], ![12, 13], ![1, 16], ![13, 16],
     ![10, 17], ![15, 17], ![16, 17]]⟩

/-- The edges of `blanusa`, in the same order. -/
def blanusaList : List (ℕ × ℕ) :=
  [(9, 11), (9, 8), (8, 0), (0, 4), (9, 2), (4, 2), (8, 3), (4, 5), (3, 5), (2, 7),
   (3, 7), (7, 6), (11, 10), (6, 10), (6, 1), (5, 14), (1, 14), (14, 15), (0, 12),
   (15, 12), (11, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17), (16, 17)]

theorem blanusaList_valid : Valid 18 blanusaList := by decide

/-- `blanusa` is the graph of `blanusaList`. -/
def blanusaRelabel : Relabel blanusa (listGraph 18 blanusaList blanusaList_valid) :=
  Relabel.ofEdgeEquiv (finCongr rfl) (by decide)

theorem blanusa_cubic (v : Fin 18) : blanusa.degree v = 3 := by
  fin_cases v <;> decide

/-- The evaluation points. -/
def blanusaPoints : List ℤ := [0, 4, 8]

/-- Subcomputation 0 (7645 nodes). -/
def blanusaLeaf0 : List (ℕ × ℕ) :=
  [(3, 5), (3, 5), (3, 7), (3, 7), (7, 6), (3, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (3, 12), (15, 12), (3, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf0_eval : fpEvalV blanusaPoints 20 blanusaLeaf0 = [-1512, 168, 7371000] := by
  decide +kernel

/-- Subcomputation 1 (6672 nodes). -/
def blanusaLeaf1 : List (ℕ × ℕ) :=
  [(2, 5), (3, 5), (2, 7), (3, 7), (7, 6), (2, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (2, 12), (15, 12), (2, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf1_eval : fpEvalV blanusaPoints 20 blanusaLeaf1 = [1314, 54, 1051050] := by
  decide +kernel

/-- Subcomputation 2 (6670 nodes). -/
def blanusaLeaf2 : List (ℕ × ℕ) :=
  [(2, 5), (3, 5), (2, 7), (3, 7), (7, 6), (3, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (3, 12), (15, 12), (3, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf2_eval : fpEvalV blanusaPoints 20 blanusaLeaf2 = [1314, 54, 1051050] := by
  decide +kernel

/-- Subcomputation 3 (1877 nodes). -/
def blanusaLeaf3 : List (ℕ × ℕ) :=
  [(2, 5), (3, 5), (2, 7), (3, 7), (7, 6), (0, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (0, 12), (15, 12), (0, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf3_eval : fpEvalV blanusaPoints 20 blanusaLeaf3 = [-360, 24, 163800] := by
  decide +kernel

/-- Subcomputation 4 (5662 nodes). -/
def blanusaLeaf4 : List (ℕ × ℕ) :=
  [(4, 5), (3, 5), (3, 7), (3, 7), (7, 6), (3, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (4, 12), (15, 12), (3, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf4_eval : fpEvalV blanusaPoints 20 blanusaLeaf4 = [1116, 60, 1064700] := by
  decide +kernel

/-- Subcomputation 5 (3955 nodes). -/
def blanusaLeaf5 : List (ℕ × ℕ) :=
  [(4, 5), (3, 5), (2, 7), (3, 7), (7, 6), (2, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (4, 12), (15, 12), (2, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf5_eval : fpEvalV blanusaPoints 20 blanusaLeaf5 = [-780, 12, 148260] := by
  decide +kernel

/-- Subcomputation 6 (7775 nodes). -/
def blanusaLeaf6 : List (ℕ × ℕ) :=
  [(3, 5), (5, 7), (3, 7), (7, 6), (3, 10), (6, 10), (6, 1), (5, 14), (1, 14), (14, 15),
   (5, 12), (15, 12), (3, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf6_eval : fpEvalV blanusaPoints 19 blanusaLeaf6 = [1536, 72, 1080240] := by
  decide +kernel

/-- Subcomputation 7 (3127 nodes). -/
def blanusaLeaf7 : List (ℕ × ℕ) :=
  [(3, 5), (2, 7), (3, 7), (7, 6), (3, 10), (6, 10), (6, 1), (5, 14), (1, 14), (14, 15),
   (2, 12), (15, 12), (3, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf7_eval : fpEvalV blanusaPoints 19 blanusaLeaf7 = [-618, 42, 176190] := by
  decide +kernel

/-- Subcomputation 8 (3377 nodes). -/
def blanusaLeaf8 : List (ℕ × ℕ) :=
  [(2, 5), (3, 5), (2, 7), (3, 7), (7, 6), (8, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (2, 12), (15, 12), (8, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf8_eval : fpEvalV blanusaPoints 20 blanusaLeaf8 = [-666, 18, 145950] := by
  decide +kernel

/-- Subcomputation 9 (7909 nodes). -/
def blanusaLeaf9 : List (ℕ × ℕ) :=
  [(3, 5), (3, 5), (2, 7), (3, 7), (7, 6), (2, 10), (6, 10), (6, 1), (5, 14), (1, 14),
   (14, 15), (3, 12), (15, 12), (2, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17),
   (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf9_eval : fpEvalV blanusaPoints 20 blanusaLeaf9 = [1560, 24, 889560] := by
  decide +kernel

/-- Subcomputation 10 (7880 nodes). -/
def blanusaLeaf10 : List (ℕ × ℕ) :=
  [(4, 2), (4, 3), (4, 5), (3, 5), (2, 7), (3, 7), (7, 6), (11, 10), (6, 10), (6, 1),
   (5, 14), (1, 14), (14, 15), (4, 12), (15, 12), (11, 13), (12, 13), (1, 16), (13, 16),
   (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf10_eval : fpEvalV blanusaPoints 22 blanusaLeaf10 = [1554, 54, 904890] := by
  decide +kernel

/-- Subcomputation 11 (6949 nodes). -/
def blanusaLeaf11 : List (ℕ × ℕ) :=
  [(3, 5), (5, 7), (3, 7), (7, 6), (5, 10), (6, 10), (6, 1), (5, 14), (1, 14), (14, 15),
   (3, 12), (15, 12), (5, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf11_eval : fpEvalV blanusaPoints 19 blanusaLeaf11 = [1374, 42, 1052310] := by
  decide +kernel

/-- Subcomputation 12 (3954 nodes). -/
def blanusaLeaf12 : List (ℕ × ℕ) :=
  [(3, 5), (2, 7), (3, 7), (7, 6), (2, 10), (6, 10), (6, 1), (5, 14), (1, 14), (14, 15),
   (3, 12), (15, 12), (2, 13), (12, 13), (1, 16), (13, 16), (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf12_eval : fpEvalV blanusaPoints 19 blanusaLeaf12 = [-780, 12, 148260] := by
  decide +kernel

/-- Subcomputation 13 (3378 nodes). -/
def blanusaLeaf13 : List (ℕ × ℕ) :=
  [(4, 2), (0, 3), (4, 5), (3, 5), (2, 7), (3, 7), (7, 6), (11, 10), (6, 10), (6, 1),
   (5, 14), (1, 14), (14, 15), (0, 12), (15, 12), (11, 13), (12, 13), (1, 16), (13, 16),
   (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf13_eval : fpEvalV blanusaPoints 22 blanusaLeaf13 = [-666, 18, 145950] := by
  decide +kernel

/-- Subcomputation 14 (7880 nodes). -/
def blanusaLeaf14 : List (ℕ × ℕ) :=
  [(2, 2), (2, 3), (2, 5), (3, 5), (2, 7), (3, 7), (7, 6), (11, 10), (6, 10), (6, 1),
   (5, 14), (1, 14), (14, 15), (2, 12), (15, 12), (11, 13), (12, 13), (1, 16), (13, 16),
   (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf14_eval : fpEvalV blanusaPoints 22 blanusaLeaf14 = [-1554, 162, 6334230] := by
  decide +kernel

/-- Subcomputation 15 (7880 nodes). -/
def blanusaLeaf15 : List (ℕ × ℕ) :=
  [(4, 2), (2, 3), (4, 5), (3, 5), (2, 7), (3, 7), (7, 6), (11, 10), (6, 10), (6, 1),
   (5, 14), (1, 14), (14, 15), (2, 12), (15, 12), (11, 13), (12, 13), (1, 16), (13, 16),
   (10, 17), (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf15_eval : fpEvalV blanusaPoints 22 blanusaLeaf15 = [1554, 54, 904890] := by
  decide +kernel

/-- Subcomputation 16 (7879 nodes). -/
def blanusaLeaf16 : List (ℕ × ℕ) :=
  [(2, 3), (2, 5), (3, 5), (2, 7), (3, 7), (7, 6), (11, 10), (6, 10), (6, 1), (5, 14),
   (1, 14), (14, 15), (2, 12), (15, 12), (11, 13), (12, 13), (1, 16), (13, 16), (10, 17),
   (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf16_eval : fpEvalV blanusaPoints 21 blanusaLeaf16 = [1554, 54, 904890] := by
  decide +kernel

/-- Subcomputation 17 (2255 nodes). -/
def blanusaLeaf17 : List (ℕ × ℕ) :=
  [(2, 3), (4, 5), (3, 5), (2, 7), (3, 7), (7, 6), (11, 10), (6, 10), (6, 1), (5, 14),
   (1, 14), (14, 15), (4, 12), (15, 12), (11, 13), (12, 13), (1, 16), (13, 16), (10, 17),
   (15, 17), (16, 17)]

set_option maxRecDepth 100000 in
theorem blanusaLeaf17_eval : fpEvalV blanusaPoints 21 blanusaLeaf17 = [-444, 36, 175140] := by
  decide +kernel

/-- The table of subcomputations. -/
def blanusaMemo : Memo :=
  [((20, blanusaLeaf0), [-1512, 168, 7371000]),
   ((20, blanusaLeaf1), [1314, 54, 1051050]),
   ((20, blanusaLeaf2), [1314, 54, 1051050]),
   ((20, blanusaLeaf3), [-360, 24, 163800]),
   ((20, blanusaLeaf4), [1116, 60, 1064700]),
   ((20, blanusaLeaf5), [-780, 12, 148260]),
   ((19, blanusaLeaf6), [1536, 72, 1080240]),
   ((19, blanusaLeaf7), [-618, 42, 176190]),
   ((20, blanusaLeaf8), [-666, 18, 145950]),
   ((20, blanusaLeaf9), [1560, 24, 889560]),
   ((22, blanusaLeaf10), [1554, 54, 904890]),
   ((19, blanusaLeaf11), [1374, 42, 1052310]),
   ((19, blanusaLeaf12), [-780, 12, 148260]),
   ((22, blanusaLeaf13), [-666, 18, 145950]),
   ((22, blanusaLeaf14), [-1554, 162, 6334230]),
   ((22, blanusaLeaf15), [1554, 54, 904890]),
   ((21, blanusaLeaf16), [1554, 54, 904890]),
   ((21, blanusaLeaf17), [-444, 36, 175140])]

theorem memo_valid_nil (qs : List ℤ) : ∀ x ∈ ([] : Memo), fpEvalV qs x.1.1 x.1.2 = x.2 := by
  simp

theorem memo_valid_cons {qs : List ℤ} {k : ℕ} {l : List (ℕ × ℕ)} {v : List ℤ} {m : Memo}
    (h : fpEvalV qs k l = v) (hm : ∀ x ∈ m, fpEvalV qs x.1.1 x.1.2 = x.2) :
    ∀ x ∈ ((k, l), v) :: m, fpEvalV qs x.1.1 x.1.2 = x.2 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hm x hx

theorem blanusaMemo_valid : ∀ x ∈ blanusaMemo, fpEvalV blanusaPoints x.1.1 x.1.2 = x.2 :=
  memo_valid_cons blanusaLeaf0_eval <|
  memo_valid_cons blanusaLeaf1_eval <|
  memo_valid_cons blanusaLeaf2_eval <|
  memo_valid_cons blanusaLeaf3_eval <|
  memo_valid_cons blanusaLeaf4_eval <|
  memo_valid_cons blanusaLeaf5_eval <|
  memo_valid_cons blanusaLeaf6_eval <|
  memo_valid_cons blanusaLeaf7_eval <|
  memo_valid_cons blanusaLeaf8_eval <|
  memo_valid_cons blanusaLeaf9_eval <|
  memo_valid_cons blanusaLeaf10_eval <|
  memo_valid_cons blanusaLeaf11_eval <|
  memo_valid_cons blanusaLeaf12_eval <|
  memo_valid_cons blanusaLeaf13_eval <|
  memo_valid_cons blanusaLeaf14_eval <|
  memo_valid_cons blanusaLeaf15_eval <|
  memo_valid_cons blanusaLeaf16_eval <|
  memo_valid_cons blanusaLeaf17_eval <|
  memo_valid_nil _

set_option maxRecDepth 100000 in
theorem blanusa_evalM : fpEvalM blanusaPoints blanusaMemo 27 blanusaList = [34560, 0, 19985280] := by
  decide +kernel

theorem blanusa_evalV : fpEvalV blanusaPoints 27 blanusaList = [34560, 0, 19985280] := by
  rw [← fpEvalM_eq _ _ blanusaMemo_valid]
  exact blanusa_evalM

theorem eval_flowPoly_blanusa (q : ℤ) : (flowPoly blanusa).eval q = fpEvalF q 27 blanusaList := by
  rw [flowPoly_eq_of_relabel blanusaRelabel]
  exact eval_flowPoly_listGraph' q _

theorem flowPoly_blanusa_evals :
    (flowPoly blanusa).eval 0 = 34560 ∧ (flowPoly blanusa).eval 4 = 0 ∧
      (flowPoly blanusa).eval 8 = 1680 * 11896 := by
  have h := blanusa_evalV
  rw [fpEvalV_eq] at h
  simp only [blanusaPoints, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  rw [eval_flowPoly_blanusa, eval_flowPoly_blanusa, eval_flowPoly_blanusa]
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The first Blanuša snark has no proper `3`-edge-colouring. -/
theorem blanusa_not_colourable : ¬ ∃ g : Fin 27 → Color, blanusa.ProperOff ∅ g :=
  not_colourable_of_eval_four blanusa blanusa_cubic flowPoly_blanusa_evals.2.1

end GraphPuzzles.FlowPolynomial
