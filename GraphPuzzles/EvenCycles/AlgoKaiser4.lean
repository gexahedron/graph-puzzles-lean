module

public import GraphPuzzles.EvenCycles.AlgoKaiser3

@[expose] public section

/-!
# Lemma 7.2, step (i): the tree packing algorithm and its correctness

* `stepV`: the first swap of two edges that keeps the prefix trees and lowers
  (residual components, minimal superfluous level) lexicographically; by Kaiser's exchange
  (`exists_improving_swap`) one exists while the residual class is disconnected.
* `kloopV`: iterate `stepV` until the residual class is connected; the measure
  `rc·(n+1) + msl ≤ n(n+1) + n` bounds the number of steps (`kloopV_spec`).
* `pruneV`: one pass deleting cyclic edges turns a connected edge set into a spanning tree
  (`pruneV_spec`).
* `roundV`: from `k` disjoint spanning trees to `k + 1` (`roundV_spec`), and `packV`: three
  rounds (`packV_spec`), under the Nash-Williams–Tutte partition condition.
-/

namespace GraphPuzzles.EvenCycles.Algo

open CDCLean CDCLean.FiniteGraph

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {G : FiniteGraph (Fin n) E}

/-! ### Swaps -/

/-- Swap the colours of positions `x` and `y`. -/
def swapL (cols : List ℕ) (x y : ℕ) : List ℕ := (cols.set x (cols.getD y 0)).set y (cols.getD x 0)

theorem length_swapL (cols : List ℕ) (x y : ℕ) : (swapL cols x y).length = cols.length := by
  simp [swapL]

theorem getD_swapL (cols : List ℕ) {x y : ℕ} (hx : x < cols.length) (hy : y < cols.length)
    (j : ℕ) : (swapL cols x y).getD j 0 =
      if j = y then cols.getD x 0 else if j = x then cols.getD y 0 else cols.getD j 0 := by
  unfold swapL
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : y = j
  · subst h1; simp [hy]
  · by_cases h2 : x = j
    · subst h2; simp [hx, h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem colsOK_swapL {cols : List ℕ} {K : ℕ} (h : ColsOK cols K) (hK : 0 < K) (x y : ℕ) :
    ColsOK (swapL cols x y) K := by
  intro z hz
  unfold swapL at hz
  rcases List.mem_or_eq_of_mem_set hz with hz | hz
  · rcases List.mem_or_eq_of_mem_set hz with hz | hz
    · exact h z hz
    · rw [hz]; exact getD_cols_lt h hK y
  · rw [hz]; exact getD_cols_lt h hK x

theorem chiK_swap (C : GEnc G) (cols : List ℕ) (k : ℕ) (hlen : cols.length = C.ds.length)
    (e e' : E) : chiK C (swapL cols (C.idx e) (C.idx e')) k = swapColor (chiK C cols k) e e' := by
  funext x
  apply Fin.ext
  have hg := getD_swapL cols (by rw [hlen]; exact (C.idx e).2) (by rw [hlen]; exact (C.idx e').2)
    (C.idx x)
  simp only [swapColor, Function.update_apply, chiK, chi, hg]
  have h1 : ((C.idx x : ℕ) = C.idx e') ↔ x = e' :=
    ⟨fun h => C.idx.injective (Fin.ext h), fun h => h ▸ rfl⟩
  have h2 : ((C.idx x : ℕ) = C.idx e) ↔ x = e :=
    ⟨fun h => C.idx.injective (Fin.ext h), fun h => h ▸ rfl⟩
  by_cases a : x = e' <;> by_cases b : x = e
  · simp [a]
  · simp [a]
  · have a' : ¬ e = e' := b ▸ a
    have a'' : ¬ (C.idx e : ℕ) = C.idx e' := fun h => a' (C.idx.injective (Fin.ext h))
    subst b
    simp [a', a'']
  · simp [a, b, h1, h2]

/-! ### One improving swap, and the loop -/

/-- All colourings one swap away. -/
def candV (cols : List ℕ) (M : ℕ) : List (List ℕ) :=
  (List.range M).flatMap fun x => (List.range M).map fun y => swapL cols x y

/-- Does `c` keep the prefix trees and improve on `(rc, msl)`? -/
def improvesV (ds : List (ℕ × ℕ)) (n k rc msl : ℕ) (c : List ℕ) : Bool :=
  prefixV ds n c k && (decide (rcV ds n (classMask c ds.length k) < rc) ||
    (rcV ds n (classMask c ds.length k) == rc && decide (mslV ds n c k < msl)))

/-- The first improving swap. -/
def stepV (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : Option (List ℕ) :=
  (candV cols ds.length).find?
    (improvesV ds n k (rcV ds n (classMask cols ds.length k)) (mslV ds n cols k))

/-- Kaiser's search: swap until the residual class is connected. -/
def kloopV (ds : List (ℕ × ℕ)) (n k : ℕ) : ℕ → List ℕ → List ℕ
  | 0, cols => cols
  | f + 1, cols =>
    if (connectsT (pairsOf ds (classMask cols ds.length k)) n).val then cols
    else match stepV ds n cols k with
      | none => cols
      | some c => kloopV ds n k f c

theorem rcV_le (ds : List (ℕ × ℕ)) (n R : ℕ) : rcV ds n R ≤ n := by
  unfold rcV; exact (List.length_filter_le _ _).trans (by simp)

theorem mslV_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : mslV ds n cols k ≤ n := by
  unfold mslV
  cases h : (List.range n).find? (supAtV ds n cols k) with
  | none => simp
  | some t =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]; omega

/-- The invariant of the search. -/
def KInv (C : GEnc G) (cols : List ℕ) (k : ℕ) : Prop :=
  cols.length = C.ds.length ∧ ColsOK cols (k + 1) ∧ G.PrefixTrees (chiK C cols k)

/-- The measure of the search. -/
def kmeasure (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : ℕ :=
  rcV ds n (classMask cols ds.length k) * (n + 1) + mslV ds n cols k

theorem kmeasure_lt (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) :
    kmeasure ds n cols k < (n + 1) * (n + 1) + 1 := by
  unfold kmeasure
  have h1 := rcV_le ds n (classMask cols ds.length k)
  have h2 := mslV_le ds n cols k
  have : rcV ds n (classMask cols ds.length k) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ h1
  have h3 : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := Nat.succ_mul _ _
  omega

omit [DecidableEq E] in
theorem residual_connects_iff (C : GEnc G) (cols : List ℕ) (k : ℕ) (hc : ColsOK cols (k + 1))
    (hn : 0 < n) :
    (connectsT (pairsOf C.ds (classMask cols C.ds.length k)) n).val = true ↔
      G.Connects (residualClass (chiK C cols k)) := by
  rw [residual_eq C cols k hc, val_connectsT G _ _ (lists_pairsOf C _) hn]

theorem kloopV_spec (C : GEnc G) (k : ℕ) (hn : 0 < n)
    (hcond : G.SatisfiesTreePackingCondition (k + 1)) :
    ∀ f cols, KInv C cols k → kmeasure C.ds n cols k < f →
      KInv C (kloopV C.ds n k f cols) k ∧
        G.Connects (residualClass (chiK C (kloopV C.ds n k f cols) k)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro f
  induction f with
  | zero => intro cols _ h; omega
  | succ f ih =>
    intro cols hinv hμ
    simp only [kloopV]
    split_ifs with hconn
    · exact ⟨hinv, (residual_connects_iff C cols k hinv.2.1 hn).1 hconn⟩
    · have hdisc : ¬ G.Connects (residualClass (chiK C cols k)) := fun h =>
        hconn ((residual_connects_iff C cols k hinv.2.1 hn).2 h)
      obtain ⟨e, e', hpre, himp⟩ :=
        exists_improving_swap G hcond (chiK C cols k) hinv.2.2 hdisc
      have hc0mem : swapL cols (C.idx e) (C.idx e') ∈ candV cols C.ds.length := by
        unfold candV
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨C.idx e, (C.idx e).2, C.idx e', (C.idx e').2, rfl⟩
      have hc0ok := colsOK_swapL hinv.2.1 k.succ_pos (C.idx e) (C.idx e')
      have hc0imp : improvesV C.ds n k (rcV C.ds n (classMask cols C.ds.length k))
          (mslV C.ds n cols k) (swapL cols (C.idx e) (C.idx e')) = true := by
        unfold improvesV
        rw [rcV_residual C _ k hc0ok, rcV_residual C _ k hinv.2.1, mslV_eq C _ k hc0ok,
          mslV_eq C _ k hinv.2.1, chiK_swap C cols k hinv.1]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨(prefixV_iff C _ k hc0ok hn).2 ?_, himp⟩
        rw [chiK_swap C cols k hinv.1]; exact hpre
      split
      · rename_i hs
        exfalso
        unfold stepV at hs
        rw [List.find?_eq_none] at hs
        exact hs _ hc0mem hc0imp
      · rename_i c hs
        have hcmem := List.mem_of_find?_eq_some hs
        have hcimp := List.find?_some hs
        unfold candV at hcmem
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hcmem
        obtain ⟨x, hx, y, hy, rfl⟩ := hcmem
        have hcok := colsOK_swapL hinv.2.1 k.succ_pos x y
        unfold improvesV at hcimp
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcimp
        have hcinv : KInv C (swapL cols x y) k :=
          ⟨by rw [length_swapL, hinv.1], hcok, (prefixV_iff C _ k hcok hn).1 hcimp.1⟩
        apply ih _ hcinv
        unfold kmeasure at hμ ⊢
        have hm := mslV_le C.ds n (swapL cols x y) k
        rcases hcimp.2 with h | ⟨h1, h2⟩
        · have := Nat.mul_le_mul_right (n + 1) h
          rw [Nat.succ_mul] at this
          omega
        · rw [h1]; omega

/-! ### Pruning a connected set to a spanning tree -/

/-- Delete `x` from `S` if it is a cyclic edge of `S`. -/
def pruneStep (ds : List (ℕ × ℕ)) (n S x : ℕ) : ℕ := if cycV ds n S x then S ^^^ 2 ^ x else S

/-- One pass of deletions of cyclic edges. -/
def pruneV (ds : List (ℕ × ℕ)) (n R : ℕ) : ℕ := (List.range ds.length).foldl (pruneStep ds n) R

/-- The invariant of the pass. -/
def PInv (C : GEnc G) (R S : ℕ) (D : ℕ → Prop) : Prop :=
  eset C S ⊆ eset C R ∧ G.Connects (eset C S) ∧ ∀ e, D (C.idx e) → ¬ G.IsCyclicEdge (eset C S) e

theorem pInv_mono {C : GEnc G} {R S : ℕ} {D D' : ℕ → Prop} (h : PInv C R S D)
    (hD : ∀ z, D' z → D z) : PInv C R S D' :=
  ⟨h.1, h.2.1, fun e he => h.2.2 e (hD _ he)⟩

theorem pInv_step (C : GEnc G) (hn : 0 < n) {R S : ℕ} {D : ℕ → Prop} (e0 : E)
    (h : PInv C R S D) :
    PInv C R (pruneStep C.ds n S (C.idx e0)) (fun z => D z ∨ z = C.idx e0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold pruneStep
  split_ifs with hc
  · have hcyc := (cycV_iff C S e0).1 hc
    have hbit : S.testBit (C.idx e0) = true := by
      unfold cycV at hc; rw [Bool.and_eq_true] at hc; exact hc.1
    rw [PInv, eset_xor C S e0 hbit]
    refine ⟨(Finset.erase_subset _ _).trans h.1, G.connects_erase_of_cyclic hcyc h.2.1, ?_⟩
    rintro e (hd | heq) hcyc'
    · exact h.2.2 e hd (G.isCyclicEdge_mono (Finset.erase_subset _ _) hcyc')
    · have : e = e0 := C.idx.injective (Fin.ext heq)
      subst this
      exact Finset.notMem_erase e (eset C S) hcyc'.1
  · refine ⟨h.1, h.2.1, ?_⟩
    rintro e (hd | heq)
    · exact h.2.2 e hd
    · have : e = e0 := C.idx.injective (Fin.ext heq)
      subst this
      rw [← cycV_iff C S e]; simpa using hc

theorem pInv_fold (C : GEnc G) (hn : 0 < n) (R : ℕ) :
    ∀ (l : List ℕ) (S : ℕ) (D : ℕ → Prop), (∀ x ∈ l, x < C.ds.length) → PInv C R S D →
      PInv C R (l.foldl (pruneStep C.ds n) S) (fun z => D z ∨ z ∈ l) := by
  intro l
  induction l with
  | nil => intro S D _ h; exact pInv_mono h (fun z hz => by simpa using hz)
  | cons a l ih =>
    intro S D hl h
    obtain ⟨e0, rfl⟩ : ∃ e0, (C.idx e0 : ℕ) = a :=
      ⟨C.idx.symm ⟨a, hl a (by simp)⟩, by simp⟩
    have h1 := pInv_step C hn e0 h
    have h2 := ih _ _ (fun x hx => hl x (by simp [hx])) h1
    rw [List.foldl_cons]
    refine pInv_mono h2 ?_
    intro z hz
    simp only [List.mem_cons] at hz
    tauto

theorem pruneV_spec (C : GEnc G) (hn : 0 < n) (R : ℕ) (hR : G.Connects (eset C R)) :
    eset C (pruneV C.ds n R) ⊆ eset C R ∧ G.IsSpanningTree (eset C (pruneV C.ds n R)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 : PInv C R R (fun _ => False) := ⟨subset_rfl, hR, fun _ h => h.elim⟩
  have h := pInv_fold C hn R (List.range C.ds.length) R _ (fun x hx => List.mem_range.mp hx) h0
  refine ⟨h.1, isSpanningTree_of_no_cyclic G _ h.2.1 fun e _ => h.2.2 e ?_⟩
  exact Or.inr (List.mem_range.mpr (C.idx e).2)

/-! ### Packings -/

/-- `Us` lists pairwise disjoint spanning trees. -/
def PackInv (C : GEnc G) (Us : List ℕ) : Prop :=
  (∀ i < Us.length, G.IsSpanningTree (eset C (Us.getD i 0))) ∧
    ∀ i j, i < Us.length → j < Us.length → i ≠ j →
      Disjoint (eset C (Us.getD i 0)) (eset C (Us.getD j 0))

/-- The colouring of a packing: an edge of tree `i` gets colour `i`, other edges colour `k`. -/
def colsOf (Us : List ℕ) (M : ℕ) : List ℕ :=
  (List.range M).map fun x =>
    ((List.range Us.length).find? fun i => (Us.getD i 0).testBit x).getD Us.length

theorem length_colsOf (Us : List ℕ) (M : ℕ) : (colsOf Us M).length = M := by simp [colsOf]

theorem colsOK_colsOf (Us : List ℕ) (M : ℕ) : ColsOK (colsOf Us M) (Us.length + 1) := by
  intro z hz
  unfold colsOf at hz
  rw [List.mem_map] at hz
  obtain ⟨x, _, rfl⟩ := hz
  cases h : (List.range Us.length).find? fun i => (Us.getD i 0).testBit x with
  | none => simp
  | some i =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]; omega

omit [DecidableEq E] in
theorem colsOf_getD_iff (C : GEnc G) (Us : List ℕ) (h : PackInv C Us) (e : E) (i : ℕ)
    (hi : i < Us.length) :
    (colsOf Us C.ds.length).getD (C.idx e) 0 = i ↔ (Us.getD i 0).testBit (C.idx e) = true := by
  unfold colsOf
  rw [getD_map_range' _ _ _ _ (C.idx e).2]
  constructor
  · intro hv
    cases hf : (List.range Us.length).find? fun j => (Us.getD j 0).testBit (C.idx e) with
    | none => rw [hf] at hv; simp at hv; omega
    | some j =>
      rw [hf] at hv
      simp only [Option.getD_some] at hv
      have := List.find?_some hf
      rw [← hv]; exact this
  · intro hb
    have hf : (List.range Us.length).find? (fun j => (Us.getD j 0).testBit (C.idx e)) = some i := by
      rw [List.find?_range_eq_some]
      refine ⟨hb, List.mem_range.mpr hi, fun j hj => ?_⟩
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun hj' => by
        have := h.2 j i (by omega) hi (by omega)
        exact Finset.disjoint_left.mp this ((mem_eset C _ e).2 hj') ((mem_eset C _ e).2 hb)
    rw [hf]; rfl

omit [DecidableEq E] in
theorem eset_classMask_colsOf (C : GEnc G) (Us : List ℕ) (h : PackInv C Us) (i : ℕ)
    (hi : i < Us.length) :
    eset C (classMask (colsOf Us C.ds.length) C.ds.length i) = eset C (Us.getD i 0) := by
  ext e
  rw [mem_eset, mem_eset, testBit_classMask, ← colsOf_getD_iff C Us h e i hi]
  simp [(C.idx e).2]

omit [DecidableEq E] in
theorem kInv_colsOf (C : GEnc G) (Us : List ℕ) (h : PackInv C Us) :
    KInv C (colsOf Us C.ds.length) Us.length := by
  refine ⟨length_colsOf _ _, colsOK_colsOf _ _, fun i => ?_⟩
  rw [chiK, ← eset_classMask C _ _ _ (colsOK_colsOf _ _)]
  have := eset_classMask_colsOf C Us h i i.2
  simp only [Fin.val_castSucc]
  rw [this]
  exact h.1 i i.2

omit [DecidableEq E] in
theorem classMask_disjoint (C : GEnc G) (cols : List ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (eset C (classMask cols C.ds.length i)) (eset C (classMask cols C.ds.length j)) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_eset, testBit_classMask] at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact hij (h1.2.symm.trans h2.2)

/-- One round: from `k` disjoint spanning trees to `k + 1`. -/
def roundV (ds : List (ℕ × ℕ)) (n : ℕ) (Us : List ℕ) : List ℕ :=
  (List.range Us.length).map
      (fun i => classMask (kloopV ds n Us.length ((n + 1) * (n + 1) + 1) (colsOf Us ds.length))
        ds.length i) ++
    [pruneV ds n (classMask (kloopV ds n Us.length ((n + 1) * (n + 1) + 1) (colsOf Us ds.length))
      ds.length Us.length)]

theorem getD_round (f : ℕ → ℕ) (k p i : ℕ) :
    ((List.range k).map f ++ [p]).getD i 0 = if i < k then f i else if i = k then p else 0 := by
  by_cases h : i < k
  · rw [List.getD_append _ _ _ _ (by simpa using h), getD_map_range' _ _ _ _ h, ite_eq_left h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), ite_eq_right h]
    simp only [List.length_map, List.length_range]
    by_cases h' : i = k
    · subst h'; simp
    · rw [ite_eq_right h']
      have : i - k ≠ 0 := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
      rw [hj]; simp

theorem roundV_spec (C : GEnc G) (hn : 0 < n) (Us : List ℕ)
    (hcond : G.SatisfiesTreePackingCondition (Us.length + 1)) (h : PackInv C Us) :
    PackInv C (roundV C.ds n Us) ∧ (roundV C.ds n Us).length = Us.length + 1 := by
  set k := Us.length
  set cols := kloopV C.ds n k ((n + 1) * (n + 1) + 1) (colsOf Us C.ds.length) with hcols
  have hloop := kloopV_spec C k hn hcond ((n + 1) * (n + 1) + 1) (colsOf Us C.ds.length)
    (kInv_colsOf C Us h) (kmeasure_lt _ _ _ _)
  rw [← hcols] at hloop
  have hres : G.Connects (eset C (classMask cols C.ds.length k)) := by
    rw [← residual_eq C cols k hloop.1.2.1]; exact hloop.2
  have hpr := pruneV_spec C hn _ hres
  have hlen : (roundV C.ds n Us).length = k + 1 := by simp [roundV, k]
  have hget : ∀ i, (roundV C.ds n Us).getD i 0 = if i < k then classMask cols C.ds.length i
      else if i = k then pruneV C.ds n (classMask cols C.ds.length k) else 0 := by
    intro i; unfold roundV; rw [getD_round]
  have htree : ∀ i, i < k → G.IsSpanningTree (eset C (classMask cols C.ds.length i)) := by
    intro i hi
    have := hloop.1.2.2 ⟨i, hi⟩
    rw [chiK, ← eset_classMask C _ _ _ hloop.1.2.1] at this
    exact this
  refine ⟨⟨fun i hi => ?_, fun i j hi hj hij => ?_⟩, hlen⟩
  · rw [hlen] at hi
    rw [hget i]
    by_cases h1 : i < k
    · rw [ite_eq_left h1]; exact htree i h1
    · rw [ite_eq_right h1, ite_eq_left (by omega)]; exact hpr.2
  · rw [hlen] at hi hj
    rw [hget i, hget j]
    by_cases h1 : i < k <;> by_cases h2 : j < k
    · rw [ite_eq_left h1, ite_eq_left h2]; exact classMask_disjoint C cols hij
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega)]
      exact (classMask_disjoint C cols (by omega : i ≠ k)).mono_right hpr.1
    · rw [ite_eq_right h1, ite_eq_left (by omega), ite_eq_left h2]
      exact (classMask_disjoint C cols (by omega : k ≠ j)).mono_left hpr.1
    · omega

/-- Three rounds: three disjoint spanning trees. -/
def packV (ds : List (ℕ × ℕ)) (n : ℕ) : List ℕ := roundV ds n (roundV ds n (roundV ds n []))

theorem packV_spec (C : GEnc G) (hn : 0 < n) (hcond : G.SatisfiesTreePackingCondition 3) :
    PackInv C (packV C.ds n) ∧ (packV C.ds n).length = 3 := by
  have h0 : PackInv C [] := ⟨fun i hi => by simp at hi, fun i j hi => by simp at hi⟩
  have h1 := roundV_spec C hn [] (G.satisfiesTreePackingCondition_mono (by simp) hcond) h0
  have h2 := roundV_spec C hn _ (G.satisfiesTreePackingCondition_mono (by rw [h1.2]; simp) hcond)
    h1.1
  have h3 := roundV_spec C hn _ (G.satisfiesTreePackingCondition_mono
    (by rw [h2.2, h1.2]; simp) hcond) h2.1
  refine ⟨h3.1, ?_⟩
  unfold packV
  rw [h3.2, h2.2, h1.2]; rfl

end GraphPuzzles.EvenCycles.Algo
