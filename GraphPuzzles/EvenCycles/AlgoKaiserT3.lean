module

public import GraphPuzzles.EvenCycles.AlgoKaiserT2

@[expose] public section

/-!
# Lemma 7.2, step (i), timed: the search, pruning, rounds

Timed versions of the functions of `AlgoKaiser4` with `val_… = …V` and cost bounds:
`stepT ≤ 920 W¹¹`, `kloopT f ≤ f · 960 W¹¹`, `roundT ≤ 4900 W¹³`, `packT ≤ 14700 W¹³`
(`W ≥ n, |ds|, 3`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean CDCLean.FiniteGraph

/-! ### Swaps and candidates -/

/-- `swapL`, timed. -/
def swapT (cols : List ℕ) (x y : ℕ) : Timed (List ℕ) := do
  let a ← tget cols x 0
  let b ← tget cols y 0
  let c1 ← tset cols x b
  tset c1 y a

@[simp] theorem val_swapT (cols : List ℕ) (x y : ℕ) : (swapT cols x y).val = swapL cols x y := by
  simp [swapT, swapL]

theorem cost_swapT (cols : List ℕ) (x y : ℕ) : (swapT cols x y).cost = 4 * (cols.length + 1) := by
  simp [swapT]; ring

/-- `candV`, timed. -/
def candT (cols : List ℕ) (M : ℕ) : Timed (List (List ℕ)) := do
  let r ← trange M
  let rows ← tmap (fun x => tmap (fun y => swapT cols x y) r) r
  charge (M * M + 1) rows.flatten

@[simp] theorem val_candT (cols : List ℕ) (M : ℕ) : (candT cols M).val = candV cols M := by
  simp [candT, candV, List.flatMap_def]

theorem length_candV (cols : List ℕ) (M : ℕ) : (candV cols M).length = M * M := by
  simp [candV, List.length_flatMap, List.map_const', List.sum_replicate]

theorem mem_candV {cols c : List ℕ} {M : ℕ} (h : c ∈ candV cols M) :
    ∃ x y, x < M ∧ y < M ∧ c = swapL cols x y := by
  unfold candV at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨x, y, hx, hy, rfl⟩

theorem cost_candT_le (cols : List ℕ) (M W : ℕ) (hW : 1 ≤ W) (hM : M ≤ W)
    (hlen : cols.length = M) : (candT cols M).cost ≤ 15 * W ^ 3 := by
  simp only [candT, cost_bind, cost_trange, val_trange, cost_charge]
  have hin : ∀ x ∈ List.range M, (tmap (fun y => swapT cols x y) (List.range M)).cost ≤
      5 * W ^ 2 + 4 * W := by
    intro x _
    have := cost_tmap_le (fun y => swapT cols x y) (4 * (W + 1)) (List.range M) (fun y _ => by
      rw [cost_swapT, hlen]; omega)
    rw [List.length_range] at this
    have h2 := Nat.mul_le_mul_right (4 * (W + 1) + 1) hM
    have h3 : W * (4 * (W + 1) + 1) = 4 * W ^ 2 + 5 * W := by ring
    have h4 := pw hW (show 1 ≤ 2 by omega)
    simp only [pow_one] at h4
    omega
  have h1 := cost_tmap_le _ (5 * W ^ 2 + 4 * W) (List.range M) hin
  rw [List.length_range] at h1
  have h2 := Nat.mul_le_mul_right (5 * W ^ 2 + 4 * W + 1) hM
  have h3 : W * (5 * W ^ 2 + 4 * W + 1) = 5 * W ^ 3 + 4 * W ^ 2 + W := by ring
  have h4 := Nat.mul_le_mul hM hM
  have h5 : W * W = W ^ 2 := by ring
  have h6 := pw hW (show 1 ≤ 2 by omega)
  have h7 := pw hW (show 2 ≤ 3 by omega)
  have h8 := pw hW (show 0 ≤ 3 by omega)
  simp only [pow_one, pow_zero] at h6 h8
  omega

/-! ### One improving swap -/

/-- `improvesV`, timed. -/
def improvesT (ds : List (ℕ × ℕ)) (n k rc msl : ℕ) (c : List ℕ) : Timed Bool := do
  let p ← prefixT ds n c k
  let S ← classMaskT c ds.length k
  let r ← rcT ds n S
  let m ← mslT ds n c k
  let l1 ← tlt r rc
  let e ← teqb r rc
  let l2 ← tlt m msl
  pure (p && (l1 || (e && l2)))

@[simp] theorem val_improvesT (ds : List (ℕ × ℕ)) (n k rc msl : ℕ) (c : List ℕ) :
    (improvesT ds n k rc msl c).val = improvesV ds n k rc msl c := by
  simp [improvesT, improvesV]

theorem cost_improvesT_le (ds : List (ℕ × ℕ)) (n k rc msl W : ℕ) (c : List ℕ) (hn : 0 < n)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hkW : k + 1 ≤ W) (hrc : rc ≤ W)
    (hmsl : msl ≤ W) (hlen : c.length = ds.length) (hc : ColsOK c (k + 1)) (hds : DsOK n ds) :
    (improvesT ds n k rc msl c).cost ≤ 480 * W ^ 9 := by
  simp only [improvesT, cost_bind, cost_tlt, cost_teqb, cost_pure, val_classMaskT, val_rcT,
    val_mslT]
  have h1 := cost_prefixT_le ds n c k W hn hW hnW hM hkW hlen hc hds
  have h2 := cost_classMaskT_le c ds.length k (k + 1) W hW hM hlen hc (by omega) hkW (by omega)
  have h3 := cost_rcT_le ds n (classMask c ds.length k) W hW hnW hM (classMask_lt _ _ _) hds
  have h4 := cost_mslT_le ds n c k W hn hW hnW hM hkW hlen hc hds
  have h5 := bitLen_le_succ (rcV ds n (classMask c ds.length k))
  have h6 := rcV_le ds n (classMask c ds.length k)
  have h7 := bitLen_le_succ (mslV ds n c k)
  have h8 := mslV_le ds n c k
  have h9 := bitLen_le_succ rc
  have h10 := bitLen_le_succ msl
  have h11 := pw hW (show 4 ≤ 9 by omega)
  have h12 := pw hW (show 2 ≤ 9 by omega)
  have h13 := pw hW (show 1 ≤ 9 by omega)
  have h14 := pw hW (show 0 ≤ 9 by omega)
  simp only [pow_one, pow_zero] at h13 h14
  omega

/-- `stepV`, timed. -/
def stepT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : Timed (Option (List ℕ)) := do
  let S ← classMaskT cols ds.length k
  let rc ← rcT ds n S
  let msl ← mslT ds n cols k
  let cs ← candT cols ds.length
  tfindT (improvesT ds n k rc msl) cs

@[simp] theorem val_stepT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) :
    (stepT ds n cols k).val = stepV ds n cols k := by
  simp [stepT, stepV]

theorem cost_stepT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k W : ℕ) (hn : 0 < n)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hkW : k + 1 ≤ W)
    (hlen : cols.length = ds.length) (hc : ColsOK cols (k + 1)) (hds : DsOK n ds) :
    (stepT ds n cols k).cost ≤ 920 * W ^ 11 := by
  simp only [stepT, cost_bind, val_classMaskT, val_rcT, val_mslT, val_candT]
  have h1 := cost_classMaskT_le cols ds.length k (k + 1) W hW hM hlen hc (by omega) hkW
    (by omega)
  have h2 := cost_rcT_le ds n (classMask cols ds.length k) W hW hnW hM (classMask_lt _ _ _) hds
  have h3 := cost_mslT_le ds n cols k W hn hW hnW hM hkW hlen hc hds
  have h4 := cost_candT_le cols ds.length W hW hM hlen
  have h5 := cost_tfindT_le (improvesT ds n k (rcV ds n (classMask cols ds.length k))
    (mslV ds n cols k)) (480 * W ^ 9) (candV cols ds.length) (fun c hc' => by
      obtain ⟨x, y, _, _, rfl⟩ := mem_candV hc'
      exact cost_improvesT_le ds n k _ _ W _ hn hW hnW hM hkW
        ((rcV_le _ _ _).trans hnW) ((mslV_le _ _ _ _).trans hnW)
        (by rw [length_swapL, hlen]) (colsOK_swapL hc k.succ_pos x y) hds)
  rw [length_candV] at h5
  have h6 : ds.length * ds.length * (480 * W ^ 9 + 1) ≤ W * W * (480 * W ^ 9 + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hM hM)
  have h7 : W * W * (480 * W ^ 9 + 1) = 480 * W ^ 11 + W ^ 2 := by ring
  have h8 := pw hW (show 9 ≤ 11 by omega)
  have h9 := pw hW (show 4 ≤ 11 by omega)
  have h10 := pw hW (show 3 ≤ 11 by omega)
  have h11 := pw hW (show 2 ≤ 11 by omega)
  have h12 := pw hW (show 0 ≤ 11 by omega)
  simp only [pow_zero] at h12
  omega

/-! ### The loop -/

/-- `kloopV`, timed. -/
def kloopT (ds : List (ℕ × ℕ)) (n k : ℕ) : ℕ → List ℕ → Timed (List ℕ)
  | 0, cols => pure cols
  | f + 1, cols => do
    let S ← classMaskT cols ds.length k
    let ps ← pairsOfT ds S
    let b ← connectsT ps n
    if b then pure cols else do
      let o ← stepT ds n cols k
      match o with
      | none => pure cols
      | some c => kloopT ds n k f c

@[simp] theorem val_kloopT (ds : List (ℕ × ℕ)) (n k f : ℕ) (cols : List ℕ) :
    (kloopT ds n k f cols).val = kloopV ds n k f cols := by
  induction f generalizing cols with
  | zero => rfl
  | succ f ih =>
    simp only [kloopT, kloopV, val_bind, val_classMaskT, val_pairsOfT]
    split_ifs
    · rfl
    · simp only [val_bind, val_stepT]
      cases stepV ds n cols k with
      | none => rfl
      | some c => exact ih c

theorem cost_kloopT_le (ds : List (ℕ × ℕ)) (n k W : ℕ) (hn : 0 < n) (hW : 1 ≤ W) (hnW : n ≤ W)
    (hM : ds.length ≤ W) (hkW : k + 1 ≤ W) (hds : DsOK n ds) :
    ∀ f cols, cols.length = ds.length → ColsOK cols (k + 1) →
      (kloopT ds n k f cols).cost ≤ f * (960 * W ^ 11) := by
  intro f
  induction f with
  | zero => intro cols _ _; simp [kloopT]
  | succ f ih =>
    intro cols hlen hc
    simp only [kloopT, cost_bind, val_classMaskT, val_pairsOfT]
    have h1 := cost_classMaskT_le cols ds.length k (k + 1) W hW hM hlen hc (by omega) hkW
      (by omega)
    have h2 := cost_pairsOfT_le ds (classMask cols ds.length k) W hW hM (classMask_lt _ _ _)
    have h3 := cost_connectsT_le (pairsOf ds (classMask cols ds.length k)) n W hn hW hnW
      ((length_pairsOf_le _ _).trans hM) (pairsOf_ok hds hn _)
    have h4 := pw hW (show 2 ≤ 11 by omega)
    have h5 := pw hW (show 3 ≤ 11 by omega)
    rw [Nat.succ_mul]
    split_ifs
    · simp only [cost_pure]; omega
    · simp only [cost_bind, val_stepT]
      have h6 := cost_stepT_le ds n cols k W hn hW hnW hM hkW hlen hc hds
      cases hs : stepV ds n cols k with
      | none => simp only [cost_pure]; omega
      | some c =>
        simp only
        obtain ⟨x, y, _, _, rfl⟩ := mem_candV (List.mem_of_find?_eq_some hs)
        have := ih _ (by rw [length_swapL, hlen]) (colsOK_swapL hc k.succ_pos x y)
        omega

theorem kloopV_len_ok (ds : List (ℕ × ℕ)) (n k : ℕ) :
    ∀ f cols, cols.length = ds.length → ColsOK cols (k + 1) →
      (kloopV ds n k f cols).length = ds.length ∧ ColsOK (kloopV ds n k f cols) (k + 1) := by
  intro f
  induction f with
  | zero => intro cols h1 h2; exact ⟨h1, h2⟩
  | succ f ih =>
    intro cols hlen hc
    simp only [kloopV]
    split_ifs
    · exact ⟨hlen, hc⟩
    · cases hs : stepV ds n cols k with
      | none => exact ⟨hlen, hc⟩
      | some c =>
        simp only
        obtain ⟨x, y, _, _, rfl⟩ := mem_candV (List.mem_of_find?_eq_some hs)
        exact ih _ (by rw [length_swapL, hlen]) (colsOK_swapL hc k.succ_pos x y)

/-! ### Pruning -/

/-- `pruneStep`, timed. -/
def pruneStepT (ds : List (ℕ × ℕ)) (n S x : ℕ) : Timed ℕ := do
  let c ← cycT ds n S x
  if c then do
    let s ← tsingle x
    txor S s
  else pure S

@[simp] theorem val_pruneStepT (ds : List (ℕ × ℕ)) (n S x : ℕ) :
    (pruneStepT ds n S x).val = pruneStep ds n S x := by
  unfold pruneStepT pruneStep
  simp only [val_bind, val_cycT]
  split_ifs <;> simp

theorem pruneStep_lt (ds : List (ℕ × ℕ)) (n S x : ℕ) (hS : S < 2 ^ ds.length)
    (hx : x < ds.length) : pruneStep ds n S x < 2 ^ ds.length := by
  unfold pruneStep
  split_ifs
  · exact xor_lt_two_pow' hS (Nat.pow_lt_pow_right (by omega) hx)
  · exact hS

theorem cost_pruneStepT_le (ds : List (ℕ × ℕ)) (n S x W : ℕ) (hn : 0 < n) (hW : 1 ≤ W)
    (hnW : n ≤ W) (hM : ds.length ≤ W) (hS : S < 2 ^ ds.length) (hx : x < ds.length)
    (hds : DsOK n ds) : (pruneStepT ds n S x).cost ≤ 34 * W ^ 3 := by
  unfold pruneStepT
  simp only [cost_bind, val_cycT]
  have h1 := cost_cycT_le ds n S x W hn hW hnW hM hS hx hds
  have h2 := bitLen_le_W hS hM hW
  have h3 : bitLen (2 ^ x) ≤ W := bitLen_le_W (Nat.pow_lt_pow_right (by omega) hx) hM hW
  have h4 := pw hW (show 1 ≤ 3 by omega)
  have h5 := pw hW (show 0 ≤ 3 by omega)
  simp only [pow_one, pow_zero] at h4 h5
  split_ifs
  · simp only [cost_bind, cost_tsingle, cost_txor, val_tsingle]; omega
  · simp only [cost_pure]; omega

/-- `pruneV`, timed. -/
def pruneT (ds : List (ℕ × ℕ)) (n R : ℕ) : Timed ℕ := do
  let r ← trange ds.length
  tfold (pruneStepT ds n) R r

@[simp] theorem val_pruneT (ds : List (ℕ × ℕ)) (n R : ℕ) : (pruneT ds n R).val = pruneV ds n R := by
  simp [pruneT, pruneV, val_tfold]

theorem pruneV_lt (ds : List (ℕ × ℕ)) (n R : ℕ) (hR : R < 2 ^ ds.length) :
    pruneV ds n R < 2 ^ ds.length := by
  unfold pruneV
  have : ∀ (l : List ℕ) (S : ℕ), (∀ x ∈ l, x < ds.length) → S < 2 ^ ds.length →
      l.foldl (pruneStep ds n) S < 2 ^ ds.length := by
    intro l
    induction l with
    | nil => intro S _ h; exact h
    | cons a l ih =>
      intro S hl hS
      rw [List.foldl_cons]
      exact ih _ (fun x hx => hl x (by simp [hx])) (pruneStep_lt ds n S a hS (hl a (by simp)))
  exact this _ R (fun x hx => List.mem_range.mp hx) hR

theorem cost_pruneT_le (ds : List (ℕ × ℕ)) (n R W : ℕ) (hn : 0 < n) (hW : 1 ≤ W)
    (hnW : n ≤ W) (hM : ds.length ≤ W) (hR : R < 2 ^ ds.length) (hds : DsOK n ds) :
    (pruneT ds n R).cost ≤ 37 * W ^ 4 := by
  simp only [pruneT, cost_bind, cost_trange, val_trange]
  have h1 := cost_tfold_le (pruneStepT ds n) (fun S => S < 2 ^ ds.length) (34 * W ^ 3)
    (List.range ds.length)
    (fun S hS x hx => by rw [val_pruneStepT]; exact pruneStep_lt ds n S x hS (List.mem_range.mp hx))
    (fun S hS x hx => cost_pruneStepT_le ds n S x W hn hW hnW hM hS (List.mem_range.mp hx) hds)
    R hR
  rw [List.length_range] at h1
  have h2 := bnd_mul 4 hW hM (le_refl (34 * W ^ 3)) (by norm_num)
  have h3 := pw hW (show 1 ≤ 4 by omega)
  have h4 := pw hW (show 0 ≤ 4 by omega)
  simp only [pow_one, pow_zero] at h3 h4
  omega

/-! ### Rounds -/

/-- `colsOf`, timed. -/
def colsOfT (Us : List ℕ) (M : ℕ) : Timed (List ℕ) := do
  let r ← trange M
  tmap (fun x => do
    let r2 ← trange Us.length
    let o ← tfindT (fun i => do let U ← tget Us i 0; ttest U x) r2
    pure (o.getD Us.length)) r

@[simp] theorem val_colsOfT (Us : List ℕ) (M : ℕ) : (colsOfT Us M).val = colsOf Us M := by
  simp [colsOfT, colsOf]

/-- Masks over `M` edges. -/
def MaskOK (M : ℕ) (Us : List ℕ) : Prop := ∀ U ∈ Us, U < 2 ^ M

theorem cost_colsOfT_le (Us : List ℕ) (M W : ℕ) (hW : 1 ≤ W) (hM : M ≤ W) (hU : Us.length ≤ W)
    (hok : MaskOK M Us) : (colsOfT Us M).cost ≤ 10 * W ^ 3 := by
  simp only [colsOfT, cost_bind, cost_trange, val_trange]
  have hin : ∀ x ∈ List.range M, (do
      let r2 ← trange Us.length
      let o ← tfindT (fun i => do let U ← tget Us i 0; ttest U x) r2
      pure (o.getD Us.length) : Timed ℕ).cost ≤ 7 * W ^ 2 := by
    intro x _
    simp only [cost_bind, cost_trange, val_trange, cost_pure]
    have h1 := cost_tfindT_le (fun i => do let U ← tget Us i 0; ttest U x) (2 * W + 1)
      (List.range Us.length) (fun i _ => by
        simp only [cost_bind, cost_tget, cost_ttest, val_tget]
        have := bitLen_le_W (getD_lt_of_forall Us _ i (Nat.two_pow_pos M) hok) hM hW
        omega)
    rw [List.length_range] at h1
    have h2 := Nat.mul_le_mul_right (2 * W + 1 + 1) hU
    have h3 : W * (2 * W + 1 + 1) = 2 * W ^ 2 + 2 * W := by ring
    have h4 := pw hW (show 1 ≤ 2 by omega)
    have h5 := pw hW (show 0 ≤ 2 by omega)
    simp only [pow_one, pow_zero] at h4 h5
    omega
  have h1 := cost_tmap_le _ (7 * W ^ 2) (List.range M) hin
  rw [List.length_range] at h1
  have h2 := bnd_mul 3 hW hM (le_refl (7 * W ^ 2)) (by norm_num)
  have h3 := pw hW (show 1 ≤ 3 by omega)
  have h4 := pw hW (show 0 ≤ 3 by omega)
  simp only [pow_one, pow_zero] at h3 h4
  omega

/-- `roundV`, timed. -/
def roundT (ds : List (ℕ × ℕ)) (n : ℕ) (Us : List ℕ) : Timed (List ℕ) := do
  let cols0 ← colsOfT Us ds.length
  let cols ← kloopT ds n Us.length ((n + 1) * (n + 1) + 1) cols0
  let r ← trange Us.length
  let trees ← tmap (fun i => classMaskT cols ds.length i) r
  let S ← classMaskT cols ds.length Us.length
  let T ← pruneT ds n S
  tappend trees [T]

@[simp] theorem val_roundT (ds : List (ℕ × ℕ)) (n : ℕ) (Us : List ℕ) :
    (roundT ds n Us).val = roundV ds n Us := by
  simp [roundT, roundV]

theorem roundV_maskOK (ds : List (ℕ × ℕ)) (n : ℕ) (Us : List ℕ) :
    MaskOK ds.length (roundV ds n Us) ∧ (roundV ds n Us).length = Us.length + 1 := by
  refine ⟨fun U hU => ?_, by simp [roundV]⟩
  unfold roundV at hU
  rw [List.mem_append, List.mem_map, List.mem_singleton] at hU
  rcases hU with ⟨i, _, rfl⟩ | rfl
  · exact classMask_lt _ _ _
  · exact pruneV_lt _ _ _ (classMask_lt _ _ _)

theorem cost_roundT_le (ds : List (ℕ × ℕ)) (n W : ℕ) (Us : List ℕ) (hn : 0 < n) (hW : 1 ≤ W)
    (hnW : n ≤ W) (hM : ds.length ≤ W) (hkW : Us.length + 1 ≤ W) (hok : MaskOK ds.length Us)
    (hds : DsOK n ds) : (roundT ds n Us).cost ≤ 4900 * W ^ 13 := by
  simp only [roundT, cost_bind, val_colsOfT, val_kloopT, cost_trange, val_trange, cost_tappend,
    val_tmap, val_classMaskT]
  set k := Us.length
  have hc0 := colsOK_colsOf Us ds.length
  have hl0 := length_colsOf Us ds.length
  set cols := kloopV ds n k ((n + 1) * (n + 1) + 1) (colsOf Us ds.length)
  have hcl := kloopV_len_ok ds n k ((n + 1) * (n + 1) + 1) (colsOf Us ds.length) hl0 hc0
  have h1 := cost_colsOfT_le Us ds.length W hW hM (by omega) hok
  have h2 := cost_kloopT_le ds n k W hn hW hnW hM hkW hds ((n + 1) * (n + 1) + 1)
    (colsOf Us ds.length) hl0 hc0
  have h3 := cost_tmap_le (fun i => classMaskT cols ds.length i) (12 * W ^ 2) (List.range k)
    (fun i hi => cost_classMaskT_le cols ds.length i (k + 1) W hW hM hcl.1 hcl.2 (by omega) hkW
      (by have := List.mem_range.mp hi; omega))
  rw [List.length_range] at h3
  have h4 := cost_classMaskT_le cols ds.length k (k + 1) W hW hM hcl.1 hcl.2 (by omega) hkW
    (by omega)
  have h5 := cost_pruneT_le ds n (classMask cols ds.length k) W hn hW hnW hM (classMask_lt _ _ _)
    hds
  have h6 : (n + 1) * (n + 1) + 1 ≤ 5 * W ^ 2 := by
    have := Nat.mul_le_mul (show n + 1 ≤ W + 1 by omega) (show n + 1 ≤ W + 1 by omega)
    have h : (W + 1) * (W + 1) = W ^ 2 + 2 * W + 1 := by ring
    have := pw hW (show 1 ≤ 2 by omega)
    have := pw hW (show 0 ≤ 2 by omega)
    simp only [pow_one, pow_zero] at *
    omega
  have h7 := Nat.mul_le_mul_right (960 * W ^ 11) h6
  have h8 : 5 * W ^ 2 * (960 * W ^ 11) = 4800 * W ^ 13 := by ring
  have h9 := bnd_mul 13 hW (show k ≤ W by omega) (le_refl (12 * W ^ 2)) (by norm_num)
  have h10 := pw hW (show 3 ≤ 13 by omega)
  have h11 := pw hW (show 2 ≤ 13 by omega)
  have h12 := pw hW (show 4 ≤ 13 by omega)
  have h13 := pw hW (show 0 ≤ 13 by omega)
  have h14 := pw hW (show 1 ≤ 13 by omega)
  simp only [pow_zero, pow_one, List.length_map, List.length_range] at h13 h14 ⊢
  omega

/-- `packV`, timed. -/
def packT (ds : List (ℕ × ℕ)) (n : ℕ) : Timed (List ℕ) := do
  let U1 ← roundT ds n []
  let U2 ← roundT ds n U1
  roundT ds n U2

@[simp] theorem val_packT (ds : List (ℕ × ℕ)) (n : ℕ) : (packT ds n).val = packV ds n := by
  simp [packT, packV]

theorem cost_packT_le (ds : List (ℕ × ℕ)) (n W : ℕ) (hn : 0 < n) (hW : 3 ≤ W) (hnW : n ≤ W)
    (hM : ds.length ≤ W) (hds : DsOK n ds) : (packT ds n).cost ≤ 14700 * W ^ 13 := by
  simp only [packT, cost_bind, val_roundT]
  have hW1 : 1 ≤ W := by omega
  have r1 := roundV_maskOK ds n []
  have r2 := roundV_maskOK ds n (roundV ds n [])
  have h1 := cost_roundT_le ds n W [] hn hW1 hnW hM (by simp; omega) (fun _ h => by simp at h) hds
  have h2 := cost_roundT_le ds n W (roundV ds n []) hn hW1 hnW hM (by rw [r1.2]; simp; omega)
    r1.1 hds
  have h3 := cost_roundT_le ds n W (roundV ds n (roundV ds n [])) hn hW1 hnW hM
    (by rw [r2.2, r1.2]; simp; omega) r2.1 hds
  omega

end GraphPuzzles.EvenCycles.Algo
