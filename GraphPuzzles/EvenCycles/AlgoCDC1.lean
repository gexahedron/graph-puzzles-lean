module

public import GraphPuzzles.EvenCycles.AlgoF2
public import GraphPuzzles.EvenCycles.AlgoGraph
public import GraphPuzzles.Graph.Model
public import CDCLean.EvenCover
public import CDCLean.CubicBridge
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

/-!
# Lemma 7.2, preliminaries: encodings, slots, and bit vectors as `F₂`-vectors

* `encode K`: the input encoding of a multigraph `K` on `Fin n` with edges `Fin m`, the list of
  the pairs of ends.
* `halfList K v`: the half-edges at `v` in increasing order; for a cubic `K` it has length `3`
  and defines the *slots* of `v`. `cubicOf K` is the cdc_lean `CubicGraph` with these slots,
  so that the cdc_lean labeling theorems apply to the slots computed by the programs.
* `bitF`, `xorSel_bitF`: the bit vectors of `AlgoF2` read as `F₂`-vectors.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean GraphPuzzles

open scoped BigOperators

/-! ### Bits as elements of `F₂` -/

/-- A Boolean as an element of `F₂`. -/
def bitF (b : Bool) : CDCLean.F₂ := if b then 1 else 0

@[simp] theorem bitF_true : bitF true = 1 := rfl
@[simp] theorem bitF_false : bitF false = 0 := rfl

theorem bitF_xor (a b : Bool) : bitF (a ^^ b) = bitF a + bitF b := by
  cases a <;> cases b <;> decide

theorem bitF_and (a b : Bool) : bitF (a && b) = bitF a * bitF b := by
  cases a <;> cases b <;> decide

theorem bitF_inj {a b : Bool} (h : bitF a = bitF b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem bitF_decide (p : Prop) [Decidable p] : bitF (decide p) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp, bitF]

/-- **Bits of a selection of columns** as a sum over `F₂`. -/
theorem xorSel_bitF (l : List ℕ) (c v : ℕ) :
    bitF ((xorSel l c).testBit v) =
      ∑ j ∈ Finset.range l.length, bitF (c.testBit j && (l.getD j 0).testBit v) := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    rw [xorSel_cons, Nat.testBit_xor, bitF_xor, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.testBit_div_two]
    rw [add_comm]
    congr 1
    cases c.testBit 0 <;> simp

/-! ### Masks of lists of indices -/

/-- The bit vector with the bits listed in `l`. -/
def maskOf (l : List ℕ) : ℕ := l.foldl (fun acc j => acc ||| 2 ^ j) 0

theorem testBit_foldl_or (l : List ℕ) (acc i : ℕ) :
    (l.foldl (fun acc j => acc ||| 2 ^ j) acc).testBit i = (acc.testBit i || decide (i ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [List.mem_cons]
    by_cases h1 : i = a <;> simp [h1, eq_comm]

theorem testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = decide (i ∈ l) := by
  unfold maskOf; rw [testBit_foldl_or]; simp

theorem maskOf_lt (l : List ℕ) (w : ℕ) (h : ∀ j ∈ l, j < w) : maskOf l < 2 ^ w := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp only [decide_eq_false_iff_not]
  intro hm
  have := h i hm
  omega

/-! ### The encoding -/

variable {n m : ℕ}

/-- **The input encoding** of a multigraph on `Fin n` with edges `Fin m`: edge `e` becomes the
pair of the numbers of its ends. -/
def encode (K : LoopMultigraph (Fin n) (Fin m)) : List (ℕ × ℕ) :=
  List.ofFn fun e : Fin m => ((K.endAt e 0 : ℕ), (K.endAt e 1 : ℕ))

@[simp] theorem length_encode (K : LoopMultigraph (Fin n) (Fin m)) : (encode K).length = m := by
  simp [encode]

theorem getD_encode (K : LoopMultigraph (Fin n) (Fin m)) (e : Fin m) :
    (encode K).getD e (0, 0) = ((K.endAt e 0 : ℕ), (K.endAt e 1 : ℕ)) := by
  simp [encode, List.getD_eq_getElem?_getD]

theorem encode_lt (K : LoopMultigraph (Fin n) (Fin m)) :
    ∀ p ∈ encode K, p.1 < n ∧ p.2 < n := by
  intro p hp
  simp only [encode, List.mem_ofFn] at hp
  obtain ⟨e, rfl⟩ := hp
  exact ⟨(K.endAt e 0).2, (K.endAt e 1).2⟩

/-- The cdc_lean multigraph of a loopless `K`. -/
def toFG (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) :
    FiniteGraph (Fin n) (Fin m) :=
  ⟨K.endAt, hloop⟩

/-! ### Half-edges and slots -/

/-- All half-edges, in the order `(0,0), (0,1), (1,0), …`. -/
def allHalf (m : ℕ) : List (Fin m × Fin 2) := (List.finRange m).flatMap fun e => [(e, 0), (e, 1)]

theorem mem_allHalf (h : Fin m × Fin 2) : h ∈ allHalf m := by
  obtain ⟨e, j⟩ := h
  simp only [allHalf, List.mem_flatMap, List.mem_finRange, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false, true_and]
  refine ⟨e, ?_⟩
  fin_cases j <;> simp

theorem allHalf_nodup (m : ℕ) : (allHalf m).Nodup := by
  unfold allHalf
  rw [List.nodup_flatMap]
  refine ⟨fun e _ => by simp, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange m)
  intro a b _ _ hab
  simp [Function.onFun, Ne.symm hab]

/-- The half-edges at `v`, in increasing order. -/
def halfList (K : LoopMultigraph (Fin n) (Fin m)) (v : Fin n) : List (Fin m × Fin 2) :=
  (allHalf m).filter fun h => K.endAt h.1 h.2 = v

theorem mem_halfList (K : LoopMultigraph (Fin n) (Fin m)) (v : Fin n) (h : Fin m × Fin 2) :
    h ∈ halfList K v ↔ K.endAt h.1 h.2 = v := by
  simp [halfList, mem_allHalf]

theorem halfList_nodup (K : LoopMultigraph (Fin n) (Fin m)) (v : Fin n) : (halfList K v).Nodup :=
  (allHalf_nodup m).filter _

theorem length_halfList (K : LoopMultigraph (Fin n) (Fin m)) (v : Fin n) :
    (halfList K v).length = K.degree v := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt
  rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup (halfList_nodup K v)]
  congr 1
  ext h
  rw [List.mem_toFinset, mem_halfList, Finset.mem_filter]
  exact ⟨fun hv => ⟨Finset.mem_univ _, hv⟩, And.right⟩

/-- The three slots of `v` in a cubic `K`, as an equivalence with the half-edges at `v`. -/
def slotEquiv (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3) (v : Fin n) :
    Fin 3 ≃ K.halfEdgesAt v :=
  (finCongr (show 3 = (halfList K v).length by rw [length_halfList, hcub])).trans
    ((List.Nodup.getEquiv (halfList K v) (halfList_nodup K v)).trans
      (Equiv.subtypeEquivRight fun h => by
        rw [mem_halfList]; rfl))

/-- The incidence equivalence of `cubicOf`. -/
def incidenceOf (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3) :
    (Fin n × Fin 3) ≃ (Fin m × Fin 2) :=
  (Equiv.sigmaEquivProd (Fin n) (Fin 3)).symm.trans
    ((Equiv.sigmaCongrRight fun v => slotEquiv K hcub v).trans
      (Equiv.sigmaFiberEquiv fun h : Fin m × Fin 2 => K.vertex h))

theorem incidenceOf_apply (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3)
    (v : Fin n) (i : Fin 3) :
    incidenceOf K hcub (v, i) = (halfList K v)[i.1]'(by rw [length_halfList, hcub]; exact i.2) := by
  simp [incidenceOf, slotEquiv, List.Nodup.getEquiv, Equiv.sigmaFiberEquiv]
  rfl

theorem vertex_incidenceOf (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3)
    (p : Fin n × Fin 3) : K.endAt (incidenceOf K hcub p).1 (incidenceOf K hcub p).2 = p.1 := by
  obtain ⟨v, i⟩ := p
  rw [incidenceOf_apply]
  exact (mem_halfList K v _).mp (List.getElem_mem _)

theorem incidenceOf_symm_fst (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3)
    (h : Fin m × Fin 2) : ((incidenceOf K hcub).symm h).1 = K.endAt h.1 h.2 := by
  have := vertex_incidenceOf K hcub ((incidenceOf K hcub).symm h)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- **The cubic graph of the slots**: cdc_lean's `CubicGraph` structure on a loopless cubic
`K`, whose slot `i` at `v` is the `i`-th half-edge at `v` in increasing order. -/
def cubicOf (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) : CubicGraph (Fin n) (Fin m) where
  incidence := incidenceOf K hcub
  loopless e := by
    rw [incidenceOf_symm_fst, incidenceOf_symm_fst]
    exact hloop e

theorem cubicOf_endAt (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (e : Fin m) (j : Fin 2) :
    (cubicOf K hloop hcub).endAt e j = K.endAt e j :=
  incidenceOf_symm_fst K hcub (e, j)

theorem cubicOf_edgeAt (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (v : Fin n) (i : Fin 3) :
    (cubicOf K hloop hcub).edgeAt v i =
      ((halfList K v)[i.1]'(by rw [length_halfList, hcub]; exact i.2)).1 := by
  unfold CubicGraph.edgeAt cubicOf
  rw [incidenceOf_apply]

theorem cubicOf_toFiniteGraph (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hcub : ∀ v, K.degree v = 3) :
    (cubicOf K hloop hcub).toFiniteGraph = toFG K hloop := by
  unfold CubicGraph.toFiniteGraph toFG
  congr 1

/-! ### Computing the slots from the encoding -/

/-- The end number `j` of edge `e` in an encoding. -/
def endN (es : List (ℕ × ℕ)) (e j : ℕ) : ℕ := if j = 0 then (es.getD e (0, 0)).1 else (es.getD e (0, 0)).2

/-- All half-edges `(e, j)` of an encoding with `m` edges, in increasing order. -/
def allHalfN (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun e => [(e, 0), (e, 1)]

/-- The half-edges at `v` (pure form). -/
def halfN (es : List (ℕ × ℕ)) (v : ℕ) : List (ℕ × ℕ) :=
  (allHalfN es.length).filter fun h => endN es h.1 h.2 = v

theorem allHalfN_eq (m : ℕ) : allHalfN m = (allHalf m).map fun h => ((h.1 : ℕ), (h.2 : ℕ)) := by
  unfold allHalfN allHalf
  rw [List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1

theorem halfN_encode (K : LoopMultigraph (Fin n) (Fin m)) (v : Fin n) :
    halfN (encode K) v = (halfList K v).map fun h => ((h.1 : ℕ), (h.2 : ℕ)) := by
  unfold halfN halfList
  rw [length_encode, allHalfN_eq, List.filter_map]
  congr 1
  congr 1
  funext h
  obtain ⟨e, j⟩ := h
  simp only [Function.comp, endN, getD_encode]
  fin_cases j <;> simp [Fin.ext_iff]

/-- The pair (edge at slot `0`, edge at slot `1`) of every vertex `v < n`, computed by a scan
of all half-edges for each vertex. -/
def slot01T (es : List (ℕ × ℕ)) (n : ℕ) : Timed (List (ℕ × ℕ)) := do
  let vs ← trange n
  tmap (fun v => charge (2 * es.length * (es.length + 1) + 3)
    (((halfN es v).getD 0 (0, 0)).1, ((halfN es v).getD 1 (0, 0)).1)) vs

theorem val_slot01T (es : List (ℕ × ℕ)) (n : ℕ) :
    (slot01T es n).val =
      (List.range n).map fun v => (((halfN es v).getD 0 (0, 0)).1, ((halfN es v).getD 1 (0, 0)).1) := by
  simp [slot01T]

theorem cost_slot01T_le (es : List (ℕ × ℕ)) (n : ℕ) :
    (slot01T es n).cost ≤ n + 1 + n * (2 * es.length * (es.length + 1) + 3 + 1) := by
  unfold slot01T
  simp only [cost_bind, cost_trange, val_trange]
  have := cost_tmap_le (fun v => charge (2 * es.length * (es.length + 1) + 3)
    (((halfN es v).getD 0 (0, 0)).1, ((halfN es v).getD 1 (0, 0)).1)) (2 * es.length * (es.length + 1) + 3)
    (List.range n) (fun _ _ => le_rfl)
  simp only [List.length_range] at this
  omega

/-- The slot data computed from the encoding agree with `cubicOf`. -/
theorem slot01_encode (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (v : Fin n) :
    ((halfN (encode K) v).getD 0 (0, 0)).1 = ((cubicOf K hloop hcub).edgeAt v 0 : ℕ) ∧
      ((halfN (encode K) v).getD 1 (0, 0)).1 = ((cubicOf K hloop hcub).edgeAt v 1 : ℕ) := by
  have hl : (halfList K v).length = 3 := by rw [length_halfList, hcub]
  rw [halfN_encode, cubicOf_edgeAt, cubicOf_edgeAt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp

end GraphPuzzles.EvenCycles.Algo
