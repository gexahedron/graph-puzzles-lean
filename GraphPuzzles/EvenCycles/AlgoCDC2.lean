module

public import GraphPuzzles.EvenCycles.AlgoCDC1
public import CDCLean.JaegerKilpatrick

@[expose] public section

/-!
# Lemma 7.2, step (ii): the even set containing the complement of a spanning tree

Given a spanning tree `T` (a bit vector `Y` over the edges), `evenSetT` solves the linear
system "every vertex has even degree, every edge outside `T` is chosen" by Gaussian
elimination (`solveF2`): the unknowns are the tree edges, the column of a tree edge is its
incidence vector, and the right-hand side is the sum of the incidence vectors of the edges
outside `T`. The system is solvable by cdc_lean's
`exists_even_superset_compl_of_spanningTree` (the symmetric difference of the fundamental
cycles, which is in fact the unique solution); the result is an even edge set containing
`E ∖ T` (`evenSetT_spec`).
-/

-- Use the simplified test when splitting on the result of a `Timed` computation.
set_option backward.split false

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean GraphPuzzles

open scoped BigOperators

/-! ### The program -/

/-- The incidence vector of the pair `p` of ends. -/
def incV (p : ℕ × ℕ) : ℕ := 2 ^ p.1 ^^^ 2 ^ p.2

/-- The column of edge `j`: its incidence vector if `j` is a tree edge, `0` otherwise. -/
def colIIV (es : List (ℕ × ℕ)) (Y j : ℕ) : ℕ :=
  if Y.testBit j then incV (es.getD j (0, 0)) else 0

/-- One step of the right-hand side: add the incidence vector of a non-tree edge. -/
def rhsIIV (es : List (ℕ × ℕ)) (Y acc j : ℕ) : ℕ :=
  if Y.testBit j then acc else acc ^^^ incV (es.getD j (0, 0))

/-- The incidence vector, charged. -/
def incT (p : ℕ × ℕ) : Timed ℕ := do
  let x ← tsingle p.1
  let y ← tsingle p.2
  txor x y

theorem val_incT (p : ℕ × ℕ) : (incT p).val = incV p := rfl

def colII (es : List (ℕ × ℕ)) (Y j : ℕ) : Timed ℕ := do
  let p ← tget es j (0, 0)
  let t ← ttest Y j
  if t then incT p else pure 0

def rhsII (es : List (ℕ × ℕ)) (Y acc j : ℕ) : Timed ℕ := do
  let p ← tget es j (0, 0)
  let t ← ttest Y j
  if t then pure acc
  else
    let x ← incT p
    txor acc x

theorem val_colII (es : List (ℕ × ℕ)) (Y j : ℕ) : (colII es Y j).val = colIIV es Y j := by
  unfold colII colIIV; simp only [val_bind, val_tget, val_ttest]; split <;> rfl

theorem val_rhsII (es : List (ℕ × ℕ)) (Y acc j : ℕ) :
    (rhsII es Y acc j).val = rhsIIV es Y acc j := by
  unfold rhsII rhsIIV; simp only [val_bind, val_tget, val_ttest]; split <;> rfl

/-- **Step (ii)**: the even edge set containing all non-tree edges, as a bit vector. -/
def evenSetT (es : List (ℕ × ℕ)) (Y : ℕ) : Timed ℕ := do
  let m ← tlength es
  let js ← trange m
  let cols ← tmap (colII es Y) js
  let b ← tfold (rhsII es Y) 0 js
  let c ← solveF2 cols b
  let full ← tfull m
  let nY ← txor full Y
  let u ← tor nY (c.getD 0)
  tand full u

/-- The columns of the system. -/
def colsII (es : List (ℕ × ℕ)) (Y : ℕ) : List ℕ := (List.range es.length).map (colIIV es Y)

/-- The right-hand side of the system. -/
def rhsIIval (es : List (ℕ × ℕ)) (Y : ℕ) : ℕ := (List.range es.length).foldl (rhsIIV es Y) 0

theorem val_evenSetT (es : List (ℕ × ℕ)) (Y : ℕ) :
    (evenSetT es Y).val =
      (2 ^ es.length - 1) &&& ((2 ^ es.length - 1) ^^^ Y |||
        ((solveF2 (colsII es Y) (rhsIIval es Y)).val.getD 0)) := by
  unfold evenSetT colsII rhsIIval
  simp only [val_bind, val_tlength, val_trange, val_tmap, val_colII, val_tfold, val_rhsII,
    val_tfull, val_txor, val_tor, val_tand]

/-! ### Bits of the system -/

variable {n m : ℕ}

theorem testBit_incV (a b v : ℕ) : (incV (a, b)).testBit v = (decide (a = v) ^^ decide (b = v)) := by
  simp [incV, Nat.testBit_xor, Nat.testBit_two_pow]

theorem bitF_incV_encode (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (e : Fin m) (v : Fin n) :
    bitF ((incV ((encode K).getD e (0, 0))).testBit v) = (toFG K hloop).edgeIncidence v e := by
  rw [getD_encode, testBit_incV, bitF_xor, bitF_decide, bitF_decide]
  simp [FiniteGraph.edgeIncidence, toFG, Fin.ext_iff]

theorem incV_lt {a b w : ℕ} (ha : a < w) (hb : b < w) : incV (a, b) < 2 ^ w :=
  Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by omega) ha) (Nat.pow_lt_pow_right (by omega) hb)

theorem getD_map_range (f : ℕ → ℕ) (k j : ℕ) (hj : j < k) :
    ((List.range k).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem rhsIIval_succ (es : List (ℕ × ℕ)) (Y k : ℕ) :
    (List.range (k + 1)).foldl (rhsIIV es Y) 0 =
      rhsIIV es Y ((List.range k).foldl (rhsIIV es Y) 0) k := by
  rw [List.range_succ, List.foldl_append]; rfl

/-- The bits of the right-hand side. -/
theorem bitF_rhs (es : List (ℕ × ℕ)) (Y v : ℕ) (k : ℕ) :
    bitF (((List.range k).foldl (rhsIIV es Y) 0).testBit v) =
      ∑ j ∈ Finset.range k, bitF (!(Y.testBit j)) * bitF ((incV (es.getD j (0, 0))).testBit v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rhsIIval_succ, Finset.sum_range_succ, ← ih]
    unfold rhsIIV
    split
    · next h => simp [h]
    · next h => simp [h, Nat.testBit_xor, bitF_xor]

/-- The bits of a selection of the columns. -/
theorem bitF_cols (es : List (ℕ × ℕ)) (Y c v : ℕ) :
    bitF ((xorSel (colsII es Y) c).testBit v) =
      ∑ j ∈ Finset.range es.length,
        bitF (c.testBit j) * (bitF (Y.testBit j) * bitF ((incV (es.getD j (0, 0))).testBit v)) := by
  rw [xorSel_bitF]
  unfold colsII
  rw [List.length_map, List.length_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [getD_map_range _ _ _ (Finset.mem_range.mp hj)]
  unfold colIIV
  split
  · next h => simp [h, bitF_and]
  · next h => simp [h]

/-- The tree as a bit vector. -/
def treeMask (T : Finset (Fin m)) : ℕ :=
  maskOf (((List.finRange m).filter fun e => e ∈ T).map Fin.val)

theorem testBit_treeMask (T : Finset (Fin m)) (e : Fin m) : (treeMask T).testBit e = decide (e ∈ T) := by
  unfold treeMask
  rw [testBit_maskOf]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_decide]
  constructor
  · rintro ⟨a, ha, h⟩; rw [← Fin.ext h]; simpa using ha
  · intro he; exact ⟨e, by simpa using he, rfl⟩

theorem treeMask_lt (T : Finset (Fin m)) : treeMask T < 2 ^ m :=
  maskOf_lt _ _ (by simp)

/-- The sum of a function over `Fin m`, as a sum over `range m`. -/
theorem sum_fin_eq_range (f : ℕ → CDCLean.F₂) : ∑ e : Fin m, f e = ∑ j ∈ Finset.range m, f j :=
  Fin.sum_univ_eq_sum_range f m

theorem F₂_add_self (x : CDCLean.F₂) : x + x = 0 := by
  fin_cases x <;> decide

/-- **Solvability.** The system has a solution, by cdc_lean. -/
theorem exists_solution_II (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (T : Finset (Fin m))
    (hT : (toFG K hloop).IsSpanningTree T) (hn : 0 < n) :
    ∃ c₀, xorSel (colsII (encode K) (treeMask T)) c₀ = rhsIIval (encode K) (treeMask T) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨F, hF, hsup⟩ := (toFG K hloop).exists_even_superset_compl_of_spanningTree T hT
  refine ⟨treeMask (T ∩ F), ?_⟩
  apply Nat.eq_of_testBit_eq
  intro v
  by_cases hv : v < n
  · apply bitF_inj
    rw [bitF_cols, rhsIIval, bitF_rhs, length_encode, ← sum_fin_eq_range, ← sum_fin_eq_range]
    have hv' := hF ⟨v, hv⟩
    have hsplit : ∑ e : Fin m, (if e ∈ F then (toFG K hloop).edgeIncidence ⟨v, hv⟩ e else 0) = 0 := by
      rw [← Finset.sum_filter]; simpa using hv'
    simp only [testBit_treeMask, bitF_decide, Finset.mem_inter]
    have key : ∀ e : Fin m,
        (if e ∈ T ∧ e ∈ F then (1 : CDCLean.F₂) else 0) *
            ((if e ∈ T then 1 else 0) * bitF ((incV ((encode K).getD e (0, 0))).testBit v)) =
          (if e ∈ F then (toFG K hloop).edgeIncidence ⟨v, hv⟩ e else 0) +
            bitF (!decide (e ∈ T)) * bitF ((incV ((encode K).getD e (0, 0))).testBit v) := by
      intro e
      have hinc := bitF_incV_encode K hloop e ⟨v, hv⟩
      simp only at hinc
      rw [hinc]
      by_cases heT : e ∈ T
      · by_cases heF : e ∈ F <;> simp [heT, heF]
      · have heF := hsup e heT
        simp [heT, heF, F₂_add_self]
    simp_rw [key]
    rw [Finset.sum_add_distrib, hsplit, zero_add]
  · have h1 : xorSel (colsII (encode K) (treeMask T)) (treeMask (T ∩ F)) < 2 ^ n := by
      apply xorSel_lt
      intro a ha
      unfold colsII at ha
      rw [List.mem_map] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      unfold colIIV; split
      · have hj' : j < m := by simpa using hj
        have := getD_encode K ⟨j, hj'⟩
        simp only at this
        rw [this]
        exact incV_lt (K.endAt _ 0).2 (K.endAt _ 1).2
      · exact Nat.two_pow_pos n
    have h2 : rhsIIval (encode K) (treeMask T) < 2 ^ n := by
      unfold rhsIIval
      have : ∀ k ≤ m, (List.range k).foldl (rhsIIV (encode K) (treeMask T)) 0 < 2 ^ n := by
        intro k
        induction k with
        | zero => intro _; exact Nat.two_pow_pos n
        | succ k ih =>
          intro hk
          rw [rhsIIval_succ]; unfold rhsIIV; split
          · exact ih (by omega)
          · apply Nat.xor_lt_two_pow (ih (by omega))
            have := getD_encode K ⟨k, by omega⟩
            simp only at this
            rw [this]
            exact incV_lt (K.endAt _ 0).2 (K.endAt _ 1).2
      exact this _ (by simp)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- The edge set of a bit vector. -/
def edgeSetOf (m : ℕ) (F : ℕ) : Finset (Fin m) := Finset.univ.filter fun e => F.testBit e

theorem colsII_lt (K : LoopMultigraph (Fin n) (Fin m)) (Y : ℕ) :
    ∀ a ∈ colsII (encode K) Y, a < 2 ^ n := by
  intro a ha
  unfold colsII at ha
  rw [List.mem_map] at ha
  obtain ⟨j, hj, rfl⟩ := ha
  unfold colIIV; split
  · have hj' : j < m := by simpa using hj
    have := getD_encode K ⟨j, hj'⟩
    simp only at this
    rw [this]
    exact incV_lt (K.endAt _ 0).2 (K.endAt _ 1).2
  · exact Nat.two_pow_pos n

/-- **Specification of step (ii).** For a spanning tree `T`, `evenSetT` returns an even edge
set containing every edge outside `T`. -/
theorem evenSetT_spec (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (T : Finset (Fin m))
    (hT : (toFG K hloop).IsSpanningTree T) (hn : 0 < n) :
    (toFG K hloop).IsEvenEdgeSet (edgeSetOf m (evenSetT (encode K) (treeMask T)).val) ∧
      ∀ e, e ∉ T → e ∈ edgeSetOf m (evenSetT (encode K) (treeMask T)).val := by
  obtain ⟨c₀, hc₀⟩ := exists_solution_II K hloop T hT hn
  have hW := solveF2_spec (colsII (encode K) (treeMask T)) (rhsIIval (encode K) (treeMask T))
    (n + m) (fun a ha => lt_of_lt_of_le (colsII_lt K _ a ha)
      (Nat.pow_le_pow_right (by omega) (by omega))) (by simp [colsII])
  obtain ⟨c, hc⟩ := hW.2 ⟨c₀, hc₀⟩
  have hsol := hW.1 c hc
  have hmem : ∀ e : Fin m, e ∈ edgeSetOf m (evenSetT (encode K) (treeMask T)).val ↔
      (e ∉ T ∨ c.testBit e) := by
    intro e
    simp only [edgeSetOf, Finset.mem_filter, Finset.mem_univ, true_and, val_evenSetT, hc,
      Option.getD_some, length_encode, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, testBit_treeMask, e.2, decide_true, Bool.true_and,
      Bool.true_xor, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨?_, fun e he => (hmem e).mpr (Or.inl he)⟩
  intro v
  have hb := congrArg (fun x => bitF (x.testBit v)) hsol
  rw [bitF_cols, rhsIIval, bitF_rhs, length_encode, ← sum_fin_eq_range, ← sum_fin_eq_range] at hb
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e => e ∈ T) ] at hb
  have hsum : ∑ e ∈ edgeSetOf m (evenSetT (encode K) (treeMask T)).val,
      (toFG K hloop).edgeIncidence v e =
        ∑ e : Fin m, (if e ∉ T ∨ c.testBit e then (toFG K hloop).edgeIncidence v e else 0) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e; simp [hmem]
  rw [hsum]
  have key : ∀ e : Fin m,
      (if e ∉ T ∨ c.testBit e then (toFG K hloop).edgeIncidence v e else 0) =
        bitF (c.testBit e) * (bitF ((treeMask T).testBit e) *
          bitF ((incV ((encode K).getD e (0, 0))).testBit v)) +
        bitF (!((treeMask T).testBit e)) * bitF ((incV ((encode K).getD e (0, 0))).testBit v) := by
    intro e
    rw [bitF_incV_encode K hloop e v, testBit_treeMask]
    by_cases heT : e ∈ T <;> cases c.testBit e <;> simp [heT]
  simp_rw [key]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_filter_add_sum_filter_not] at hb
  have hb' : ∑ e : Fin m, bitF (c.testBit e) * (bitF ((treeMask T).testBit e) *
      bitF ((incV ((encode K).getD e (0, 0))).testBit v)) =
      ∑ e : Fin m, bitF (!((treeMask T).testBit e)) *
        bitF ((incV ((encode K).getD e (0, 0))).testBit v) := hb
  rw [hb', F₂_add_self]

/-! ### Cost -/

theorem cost_incT_le {p : ℕ × ℕ} {w : ℕ} (ha : p.1 < w) (hb : p.2 < w) : (incT p).cost ≤ 4 * w := by
  have h1 := bitLen_le_of_lt_two_pow (Nat.pow_lt_pow_right (by omega) ha : 2 ^ p.1 < 2 ^ w) (by omega)
  have h2 := bitLen_le_of_lt_two_pow (Nat.pow_lt_pow_right (by omega) hb : 2 ^ p.2 < 2 ^ w) (by omega)
  unfold incT
  simp only [cost_bind, cost_tsingle, val_tsingle, cost_txor]
  omega

theorem incV_lt' {p : ℕ × ℕ} {w : ℕ} (ha : p.1 < w) (hb : p.2 < w) : incV p < 2 ^ w :=
  incV_lt ha hb

theorem rhsII_lt (K : LoopMultigraph (Fin n) (Fin m)) (Y : ℕ) :
    ∀ k ≤ m, (List.range k).foldl (rhsIIV (encode K) Y) 0 < 2 ^ n := by
  intro k
  induction k with
  | zero => intro _; exact Nat.two_pow_pos n
  | succ k ih =>
    intro hk
    rw [rhsIIval_succ]; unfold rhsIIV; split
    · exact ih (by omega)
    · have := getD_encode K ⟨k, by omega⟩
      simp only at this
      rw [this]
      exact Nat.xor_lt_two_pow (ih (by omega)) (incV_lt (K.endAt _ 0).2 (K.endAt _ 1).2)

theorem cost_evenSetT_le (K : LoopMultigraph (Fin n) (Fin m)) (Y : ℕ) (hY : Y < 2 ^ m)
    (hn : 0 < n) (hm : 0 < m) :
    (evenSetT (encode K) Y).cost ≤ 40 * (n + m) ^ 3 + 40 := by
  set W := n + m with hWdef
  have hW1 : 1 ≤ W := by omega
  have hpow : ∀ {x : ℕ}, x < 2 ^ n → x < 2 ^ W := fun h =>
    lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
  have hpowm : ∀ {x : ℕ}, x < 2 ^ m → x < 2 ^ W := fun h =>
    lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
  have hends : ∀ j < m, ((encode K).getD j (0, 0)).1 < n ∧ ((encode K).getD j (0, 0)).2 < n := by
    intro j hj
    have := getD_encode K ⟨j, hj⟩
    simp only at this
    rw [this]; exact ⟨(K.endAt _ 0).2, (K.endAt _ 1).2⟩
  have hYb := bitLen_le_of_lt_two_pow (hpowm hY) hW1
  have hcol : ∀ j ∈ List.range m, (colII (encode K) Y j).cost ≤ 6 * W := by
    intro j hj
    have hj' : j < m := by simpa using hj
    obtain ⟨h1, h2⟩ := hends j hj'
    have := cost_incT_le (w := W) (by omega : ((encode K).getD j (0, 0)).1 < W) (by omega)
    unfold colII
    simp only [cost_bind, cost_tget, val_tget, cost_ttest, val_ttest, length_encode]
    split
    · omega
    · simp only [cost_pure]; omega
  have hrhs : (tfold (rhsII (encode K) Y) 0 (List.range m)).cost ≤ m * (8 * W + 1) := by
    have h := cost_tfold_le (rhsII (encode K) Y) (fun acc => acc < 2 ^ n) (8 * W) (List.range m)
      (by
        intro acc hacc j hj
        rw [val_rhsII]; unfold rhsIIV; split
        · exact hacc
        · have hj' : j < m := by simpa using hj
          obtain ⟨h1, h2⟩ := hends j hj'
          exact Nat.xor_lt_two_pow hacc (incV_lt' h1 h2))
      (by
        intro acc hacc j hj
        have hj' : j < m := by simpa using hj
        obtain ⟨h1, h2⟩ := hends j hj'
        have hab := bitLen_le_of_lt_two_pow (hpow hacc) hW1
        have hinc := bitLen_le_of_lt_two_pow (hpow (incV_lt' h1 h2)) hW1
        have := cost_incT_le (w := W) (by omega : ((encode K).getD j (0, 0)).1 < W) (by omega)
        unfold rhsII
        simp only [cost_bind, cost_tget, val_tget, cost_ttest, val_ttest, length_encode]
        split
        · simp only [cost_pure]; omega
        · simp only [cost_bind, cost_txor]; rw [val_incT] at *; omega)
      0 (Nat.two_pow_pos n)
    rwa [List.length_range] at h
  have hcols := cost_tmap_le (colII (encode K) Y) (6 * W) (List.range m) hcol
  rw [List.length_range] at hcols
  have hv1 : (tmap (colII (encode K) Y) (List.range m)).val = colsII (encode K) Y := by
    simp [colsII, val_colII]
  have hv2 : (tfold (rhsII (encode K) Y) 0 (List.range m)).val = rhsIIval (encode K) Y := by
    simp [rhsIIval, val_tfold, val_rhsII]
  have hcolsW : ∀ a ∈ colsII (encode K) Y, a < 2 ^ W := fun a ha => hpow (colsII_lt K _ a ha)
  have hlen : (colsII (encode K) Y).length ≤ W := by simp [colsII]; omega
  have hbW : rhsIIval (encode K) Y < 2 ^ W := hpow (by
    unfold rhsIIval; rw [length_encode]; exact rhsII_lt K Y m le_rfl)
  have hsolve := cost_solveF2_le _ _ W hW1 hcolsW hlen hbW
  have hc : ((solveF2 (colsII (encode K) Y) (rhsIIval (encode K) Y)).val.getD 0) < 2 ^ W := by
    cases hs : (solveF2 (colsII (encode K) Y) (rhsIIval (encode K) Y)).val with
    | none => exact Nat.two_pow_pos W
    | some c => exact solveF2_lt _ _ c W hcolsW hlen hbW hs
  have hfull : 2 ^ m - 1 < 2 ^ W := hpowm (by omega)
  have hnY : (2 ^ m - 1) ^^^ Y < 2 ^ W := Nat.xor_lt_two_pow hfull (hpowm hY)
  have hu : (2 ^ m - 1) ^^^ Y ||| ((solveF2 (colsII (encode K) Y) (rhsIIval (encode K) Y)).val.getD 0)
      < 2 ^ W := Nat.or_lt_two_pow hnY hc
  have b1 := bitLen_le_of_lt_two_pow hfull hW1
  have b2 := bitLen_le_of_lt_two_pow hnY hW1
  have b3 := bitLen_le_of_lt_two_pow hc hW1
  have b4 := bitLen_le_of_lt_two_pow hu hW1
  unfold evenSetT
  simp only [cost_bind, cost_tlength, val_tlength, cost_trange, val_trange,
    cost_tfull, val_tfull, cost_txor, val_txor, cost_tor, val_tor, cost_tand, length_encode]
  rw [hv1, hv2]
  have hm' : m ≤ W := by omega
  have hWW : W ≤ W * W := Nat.le_mul_of_pos_right W (by omega)
  have hWWW : W * W ≤ W * W * W := Nat.le_mul_of_pos_right (W * W) (by omega)
  have hcube : W ^ 3 = W * W * W := by ring
  have hm6 : m * (6 * W + 1) ≤ W * (6 * W + 1) := Nat.mul_le_mul_right _ hm'
  have hm8 : m * (8 * W + 1) ≤ W * (8 * W + 1) := Nat.mul_le_mul_right _ hm'
  rw [hcube]
  nlinarith

end GraphPuzzles.EvenCycles.Algo
