module

public import GraphPuzzles.EvenCycles.AlgoKaiser4

@[expose] public section

/-!
# Lemma 7.2, step (i): three spanning trees with empty common intersection

The route of cdc_lean's `exists_three_spanningTrees_omitting_each_edge` (Jaeger, Kilpatrick):
pack three edge-disjoint spanning trees in the graph with every edge doubled (it satisfies the
Nash-Williams–Tutte condition for `3` when the graph is 3-edge-connected), and project them.

* `dbl es`: the doubled edge list, the copy `(e, i)` at position `i + 2e`;
* `projV m U`: the projection of a bit vector over the doubled edges;
* `treesV es n`: the three projected trees; `treesV_spec` is their correctness.
-/

namespace GraphPuzzles.EvenCycles.Algo

open CDCLean CDCLean.FiniteGraph

variable {n m : ℕ}

/-- The doubled edge list. -/
def dbl (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (2 * es.length)).map fun j => es.getD (j / 2) (0, 0)

theorem length_dbl (es : List (ℕ × ℕ)) : (dbl es).length = 2 * es.length := by simp [dbl]

/-- The encoding of the doubled graph. -/
def dblEnc (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) :
    GEnc ((toFG K hloop).doubleGraph) where
  ds := dbl (encode K)
  idx := finProdFinEquiv.trans (finCongr (by rw [length_dbl, length_encode, Nat.mul_comm]))
  ends := by
    rintro ⟨e, i⟩
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    unfold dbl
    rw [getD_map_range' _ _ _ _ (by rw [length_encode]; have := i.2; have := e.2; omega)]
    have : ((i : ℕ) + 2 * (e : ℕ)) / 2 = e := by have := i.2; omega
    rw [this, getD_encode]
    rfl

theorem dblEnc_idx (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (e : Fin m) (i : Fin 2) : ((dblEnc K hloop).idx (e, i) : ℕ) = i + 2 * e := rfl

/-- The projection of a set of doubled edges. -/
def projV (m U : ℕ) : ℕ :=
  maskOf ((List.range m).filter fun e => U.testBit (2 * e) || U.testBit (2 * e + 1))

theorem projV_eq (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (U : ℕ) : projV m U = treeMask ((eset (dblEnc K hloop) U).image Prod.fst) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · rw [show j = ((⟨j, hj⟩ : Fin m) : ℕ) from rfl, testBit_treeMask]
    unfold projV
    rw [testBit_maskOf]
    simp only [List.mem_filter, List.mem_range, hj, true_and, Finset.mem_image, mem_eset,
      Prod.exists, exists_and_right, exists_eq_right, decide_eq_decide]
    simp only [dblEnc_idx]
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa [Nat.add_comm] using h⟩
    · rintro ⟨i, hi⟩
      apply Bool.or_eq_true_iff.mpr
      fin_cases i
      · left; simpa using hi
      · right; simpa [Nat.add_comm] using hi
  · have h1 : (projV m U).testBit j = false := by
      unfold projV; rw [testBit_maskOf]; simp [hj]
    have h2 : (treeMask ((eset (dblEnc K hloop) U).image Prod.fst)).testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (treeMask_lt _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

/-- **Step (i)**: three spanning trees, every edge outside one of them. -/
def treesV (es : List (ℕ × ℕ)) (n : ℕ) : List ℕ := (packV (dbl es) n).map (projV es.length)

theorem getD_map_of_lt (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem treesV_spec (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hn : 0 < n) (h3 : (toFG K hloop).IsThreeEdgeConnected) :
    ∃ T : Fin 3 → Finset (Fin m), (∀ i, (toFG K hloop).IsSpanningTree (T i)) ∧
      (∀ e, ∃ i, e ∉ T i) ∧ ∀ i : Fin 3, (treesV (encode K) n).getD i 0 = treeMask (T i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set H := toFG K hloop
  set C := dblEnc K hloop
  have hcond := H.doubleGraph_satisfiesTreePackingCondition_of_threeEdgeConnected h3
  obtain ⟨hpack, hlen⟩ := packV_spec C hn hcond
  have hlen' : (packV (dbl (encode K)) n).length = 3 := hlen
  let U : Fin 3 → Finset (Fin m × Fin 2) := fun i => eset C ((packV C.ds n).getD i 0)
  have hU : ∀ i, H.doubleGraph.IsSpanningTree (U i) := fun i =>
    hpack.1 i (by rw [hlen]; exact i.2)
  have hUd : ∀ i j, i ≠ j → Disjoint (U i) (U j) := fun i j hij =>
    hpack.2 i j (by rw [hlen]; exact i.2) (by rw [hlen]; exact j.2) (fun h => hij (Fin.ext h))
  obtain ⟨hT, hcov⟩ := projected_trees H U hU hUd
  refine ⟨fun i => (U i).image Prod.fst, hT, hcov, fun i => ?_⟩
  unfold treesV
  rw [getD_map_of_lt _ _ _ (by rw [hlen']; exact i.2), length_encode]
  exact projV_eq K hloop _

end GraphPuzzles.EvenCycles.Algo
