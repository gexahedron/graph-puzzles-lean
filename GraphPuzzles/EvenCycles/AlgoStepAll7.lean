module

public import GraphPuzzles.EvenCycles.AlgoStepAll6

@[expose] public section

/-!
# Theorem 1.3, step `allMk`, part 7: the program

`allStep` computes, in the cost model of `AlgoCost.lean`:

1. the canonical darts `cds` (one per edge of `K`, in name order) and the edge list `es` of
   the loopless cubic multigraph `K` (`encode_Kof`);
2. a cycle double cover of `K` by Lemma 7.2's program `cdcT es n`, as edge masks `ms`;
3. for each circuit `j` its lifted cycle with exchange bits `0` (`cycT … 0 j`): the walk
   `tourV` around the circuit (the dart sequence of an Euler tour), then along each edge the
   path through the mark (the role of the circuit, first or second through the edge, selects
   the path) and the triangle edge at the far end;
4. the parities of these cycles (`rhs`), and by Gaussian elimination over `F₂` (`solveF2`)
   exchange bits `c` with `∑_{e ∈ C_j} c_e = parity_j` for every circuit `j` (a `T`-join of
   the graph of the cover, as in Lemma 4.1);
5. the lifted cycles with exchange bits `c` (`cycT … c j`), all even.

There is no recursive call. The charges are bulk charges for first-order list computations;
each is documented at its definition. A lookup in the instance costs `|I| + 1` (`look` is a
linear search), a search in `cds` costs `|cds| + 1`, a bit test of a mask `M` costs
`bitLen M`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles Timed

/-- **The unit of work** of the walks and segments. Each elementary operation of a walk or a
segment costs at most one unit: a lookup in the instance (`|I| + 1`), the edge index of a dart
(two lookups and a search in `cds`, at most `|I| + 1 + |cds| + 1` after the lookup), reading
a mask from `ms` (`|ms| + 1`), the role of a circuit (`findIdx` over `ms`, one bit test per
mask: `∑ (bitLen M + 1)`), and a bit test of `c` (`bitLen c`). -/
def unitW (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c : ℕ) : ℕ :=
  I.length + cds.length + ms.length + (ms.map fun M => bitLen M + 1).sum + bitLen c + 1

/-- **One segment** (`segV`): the mate, the next dart (`nextV`: a mate, an edge index, a bit
test), the sign `τ`, the role and the exchange bit of the edge (an edge index each), the
lookups `κ`, `ν`, `μ`, `ν ∘ mate`, `ε ∘ rep` and the canonical test: fewer than `30` units. -/
def segT (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) (d : Dart ℕ) :
    Timed (List (ℕ × F₂)) :=
  charge (30 * unitW I cds ms c) (segV I cds ms c j d)

/-- **The walk around a circuit** (`tourV`): the edge list of the mask (`|cds|` bit tests),
its length, the start dart (a read of `cds`) and at most `|cds|` steps of `nextV` (each a
mate, an edge index and a bit test): fewer than `10` units per edge. -/
def tourT (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c M : ℕ) : Timed (List (Dart ℕ)) :=
  charge ((cds.length + 1) * (10 * unitW I cds ms c)) (tourV I cds M)

/-- **The lifted cycle of circuit `j`** with exchange bits `c`: the walk, one segment per
dart, and the concatenation of the segments (at most three steps each). -/
def cycT (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) : Timed (List (ℕ × F₂)) := do
  let M ← tget ms j 0
  let tour ← tourT I cds ms c M
  let segs ← tmap (segT I cds ms c j) tour
  charge (4 * tour.length + 1) segs.flatten

/-- The cost of the right-hand side: for each circuit a read of its cycle, its parity (one
step per step of the cycle), a comparison and one step of `maskOf` (at most `2 |ms| + 2`
bits). -/
def rhsCost (c0s : List (List (ℕ × F₂))) : ℕ :=
  (c0s.length + 1) * (3 * c0s.length + 6) + (c0s.map List.length).sum

/-- **Step `allMk`** (Lemma 4.1, `CaseAll`). No recursive call. -/
def allStep (_rec : Inst → Timed Out) (I : Inst) : Timed Out := do
  -- the darts (`3 |I|`), each tested canonical (one lookup and a comparison)
  let cds ← charge (3 * (I.length + 1) * (I.length + 3)) (cdsV I)
  -- per canonical dart: a lookup and two positions (`posV`, a map and a search of `I`)
  let es ← charge ((cds.length + 1) * (6 * I.length + 6)) (esV I cds)
  -- Lemma 7.2
  let ms ← cdcT es I.length
  let L ← tlength ms
  let js ← trange L
  -- per edge: per circuit a read of its mask and a bit test, then `maskOf`
  let cols ← charge ((cds.length + 1) * (3 * (L + 1) * (L + 1) + unitW I cds ms 0))
    (colsV ms cds.length)
  let c0s ← tmap (cycT I cds ms 0) js
  let rhs ← charge (rhsCost c0s)
    (maskOf ((List.range c0s.length).filter fun j => parV (c0s.getD j []) == 1))
  let sol ← solveF2 cols rhs
  tmap (cycT I cds ms (sol.getD 0)) js

/-! ### The value -/

theorem val_cycT (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) :
    (cycT I cds ms c j).val = cycV I cds ms c j := by
  simp only [cycT, tourT, segT, val_bind, val_tget, val_charge, val_tmap, cycV]
  rw [List.flatMap_def]

theorem val_rhs (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) :
    maskOf ((List.range ((List.range ms.length).map fun j => cycV I cds ms 0 j).length).filter
        fun j => parV (((List.range ms.length).map fun j => cycV I cds ms 0 j).getD j []) == 1) =
      rhsV I cds ms := by
  unfold rhsV
  congr 1
  rw [List.length_map, List.length_range]
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

theorem val_allStep (rec : Inst → Timed Out) (I : Inst) : (allStep rec I).val = outV I := by
  simp only [allStep, val_bind, val_charge, val_tlength, val_trange, val_tmap, val_cycT]
  rw [val_rhs]
  simp only [outV, msV, solV]

/-! ### Sizes and costs -/

theorem length_walkV (I : Inst) (cds : List (Dart ℕ)) (M : ℕ) :
    ∀ k d, (walkV I cds M k d).length = k := by
  intro k
  induction k with
  | zero => intro d; rfl
  | succ k ih => intro d; simp [walkV, ih]

theorem length_tourV_le (I : Inst) (cds : List (Dart ℕ)) (M : ℕ) :
    (tourV I cds M).length ≤ cds.length := by
  unfold tourV
  rw [length_walkV]
  unfold edgeListV
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem length_segV_le (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) (d : Dart ℕ) :
    (segV I cds ms c j d).length ≤ 3 := by
  unfold segV segW
  split_ifs <;> simp

theorem length_flatMap_le {α β : Type*} (f : α → List β) (l : List α) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    rw [Nat.mul_succ]
    omega

theorem length_cycV_le (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) :
    (cycV I cds ms c j).length ≤ 3 * cds.length := by
  unfold cycV
  exact le_trans (length_flatMap_le _ _ 3 fun d _ => length_segV_le I cds ms c j d)
    (Nat.mul_le_mul_left _ (length_tourV_le I cds _))

theorem cost_cycT_le (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) :
    (cycT I cds ms c j).cost ≤ 46 * (cds.length + 1) * unitW I cds ms c := by
  have hZ : ms.length + 1 ≤ unitW I cds ms c := by unfold unitW; omega
  have ht := length_tourV_le I cds (ms.getD j 0)
  have hseg := cost_tmap_le (segT I cds ms c j) (30 * unitW I cds ms c)
    (tourV I cds (ms.getD j 0)) (fun _ _ => le_refl _)
  simp only [cycT, cost_bind, cost_tget, val_tget, tourT, cost_charge, val_charge]
  generalize unitW I cds ms c = Z at hZ hseg ⊢
  generalize (tmap (segT I cds ms c j) (tourV I cds (ms.getD j 0))).cost = a at hseg ⊢
  generalize (tourV I cds (ms.getD j 0)).length = t at ht hseg ⊢
  generalize cds.length = m at ht ⊢
  have h1 : a ≤ m * (30 * Z + 1) := le_trans hseg (Nat.mul_le_mul_right _ ht)
  have h2 : m ≤ m * Z := Nat.le_mul_of_pos_right m (by omega)
  nlinarith

/-- The masks of Lemma 7.2's output have width `|es|`. -/
theorem cdcT_lt (es : List (ℕ × ℕ)) (n : ℕ) : ∀ M ∈ (cdcT es n).val, M < 2 ^ es.length := by
  intro M hM
  simp only [cdcT, cdcFromTreesT, val_bind, val_cyclesT] at hM
  unfold cyclesV at hM
  rcases mem_foldl_append _ _ M [] hM with h | ⟨s, -, h⟩
  · simp at h
  · unfold emitV at h
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
    unfold compV
    apply maskOf_lt
    intro f hf
    simp only [List.mem_filter, List.mem_range] at hf
    exact hf.1

theorem sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (k : ℕ) (h : ∀ a ∈ l, f a ≤ k) :
    (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **The cost of `allStep`**, piece by piece. -/
theorem cost_allStep_le (rec : Inst → Timed Out) (I : Inst) :
    (allStep rec I).cost ≤
      3 * (I.length + 1) * (I.length + 3) + ((cdsV I).length + 1) * (6 * I.length + 6) +
      (cdcT (esV I (cdsV I)) I.length).cost + 2 * ((msV I).length + 1) +
      ((cdsV I).length + 1) * (3 * ((msV I).length + 1) * ((msV I).length + 1) +
        unitW I (cdsV I) (msV I) 0) +
      (msV I).length * (46 * ((cdsV I).length + 1) * unitW I (cdsV I) (msV I) 0 + 1) +
      (((msV I).length + 1) * (3 * (msV I).length + 6) + (msV I).length * (3 * (cdsV I).length)) +
      (solveF2 (colsV (msV I) (cdsV I).length) (rhsV I (cdsV I) (msV I))).cost +
      (msV I).length * (46 * ((cdsV I).length + 1) *
        unitW I (cdsV I) (msV I) (solV I (cdsV I) (msV I)) + 1) := by
  simp only [allStep, cost_bind, cost_charge, val_charge, cost_tlength, val_tlength,
    cost_trange, val_trange, val_tmap, val_cycT]
  rw [val_rhs, show (cdcT (esV I (cdsV I)) I.length).val = msV I from rfl,
    show ((solveF2 (colsV (msV I) (cdsV I).length) (rhsV I (cdsV I) (msV I))).val).getD 0 =
      solV I (cdsV I) (msV I) from rfl]
  have hT0 := cost_tmap_le (cycT I (cdsV I) (msV I) 0) _ (List.range (msV I).length)
    (fun j _ => cost_cycT_le I (cdsV I) (msV I) 0 j)
  have hTc := cost_tmap_le (cycT I (cdsV I) (msV I) (solV I (cdsV I) (msV I))) _
    (List.range (msV I).length)
    (fun j _ => cost_cycT_le I (cdsV I) (msV I) (solV I (cdsV I) (msV I)) j)
  rw [List.length_range] at hT0 hTc
  have hR : rhsCost ((List.range (msV I).length).map fun j => cycV I (cdsV I) (msV I) 0 j) ≤
      ((msV I).length + 1) * (3 * (msV I).length + 6) + (msV I).length * (3 * (cdsV I).length) := by
    unfold rhsCost
    rw [List.length_map, List.length_range, List.map_map]
    have := sum_map_le (List.range (msV I).length) _ (3 * (cdsV I).length)
      (fun j _ => length_cycV_le I (cdsV I) (msV I) 0 j)
    rw [List.length_range] at this
    simp only [Function.comp_def]
    omega
  omega

end GraphPuzzles.EvenCycles.Algo.StepAll
