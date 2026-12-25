module

public import GraphPuzzles.EvenCycles.AlgoKaiserT1

@[expose] public section

/-!
# Lemma 7.2, step (i), timed: Kaiser's quantities

Timed versions of the functions of `AlgoKaiser3` with `val_… = …V` and cost bounds
`≤ c · W^d` (`W ≥ n, |ds|, k + 1`, `W ≥ 1`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean CDCLean.FiniteGraph

theorem bitLen_le_succ (a : ℕ) : bitLen a ≤ a + 1 :=
  bitLen_le_of_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by omega) (by omega))) (by omega)

theorem cost_connectsT_le (ps : List (ℕ × ℕ)) (n W : ℕ) (hn : 0 < n) (hW : 1 ≤ W) (hnW : n ≤ W)
    (hL : ps.length ≤ W) (hps : DsOK n ps) : (connectsT ps n).cost ≤ 15 * W ^ 3 := by
  unfold connectsT
  simp only [cost_bind, cost_tfull, cost_teqb, val_tfull, val_reachFromT]
  have h1 := cost_reachFromT_le ps n 0 hn hps
  have h2 : bitLen (closureV ps n (2 ^ 0)) ≤ W :=
    bitLen_le_W (closureV_lt_of ps n n hps (Nat.pow_lt_pow_right (by omega) hn)) hnW hW
  have h3 : bitLen (2 ^ n - 1) ≤ W :=
    bitLen_le_W (Nat.sub_lt (Nat.two_pow_pos n) one_pos) hnW hW
  have h4 : n * (ps.length * (8 * n + 1) + 1) + n ≤ W * (W * (8 * W + 1) + 1) + W :=
    Nat.add_le_add (Nat.mul_le_mul hnW (Nat.add_le_add_right
      (Nat.mul_le_mul hL (by omega)) 1)) hnW
  have h5 : W * (W * (8 * W + 1) + 1) + W = 8 * W ^ 3 + W ^ 2 + 2 * W := by ring
  have h6 := pw hW (show 1 ≤ 2 by omega)
  have h7 := pw hW (show 2 ≤ 3 by omega)
  simp only [pow_one] at h6
  omega

/-! ### Spanning trees and prefix trees -/

/-- `cardV`, timed. -/
def cardT (M S : ℕ) : Timed ℕ := do
  let r ← trange M
  let js ← tfilterG (fun j => ttest S j) r
  tlength js

@[simp] theorem val_cardT (M S : ℕ) : (cardT M S).val = cardV M S := by simp [cardT, cardV]

theorem cost_cardT_le (M S W : ℕ) (hW : 1 ≤ W) (hM : M ≤ W) (hS : S < 2 ^ M) :
    (cardT M S).cost ≤ 6 * W ^ 2 := by
  simp only [cardT, cost_bind, cost_trange, val_trange, cost_tlength, val_tfilterG, val_ttest]
  have h1 := cost_tfilterG_le (fun j => ttest S j) W (List.range M)
    (fun j _ => by simp only [cost_ttest]; exact bitLen_le_W hS hM hW)
  rw [List.length_range] at h1
  have h2 : ((List.range M).filter fun j => S.testBit j).length ≤ M :=
    (List.length_filter_le _ _).trans (by simp)
  have h3 := Nat.mul_le_mul_right (W + 1) hM
  have h4 : W * (W + 1) = W ^ 2 + W := by ring
  have h5 := pw hW (show 1 ≤ 2 by omega)
  have h6 := pw hW (show 0 ≤ 2 by omega)
  simp only [pow_one, pow_zero] at h5 h6
  omega

/-- `treeV`, timed. -/
def treeT (ds : List (ℕ × ℕ)) (n S : ℕ) : Timed Bool := do
  let ps ← pairsOfT ds S
  let c ← connectsT ps n
  let k ← cardT ds.length S
  let e ← teqb (k + 1) n
  pure (c && e)

@[simp] theorem val_treeT (ds : List (ℕ × ℕ)) (n S : ℕ) : (treeT ds n S).val = treeV ds n S := by
  simp [treeT, treeV]

theorem cardV_le (M S : ℕ) : cardV M S ≤ M := (List.length_filter_le _ _).trans (by simp)

theorem cost_treeT_le (ds : List (ℕ × ℕ)) (n S W : ℕ) (hn : 0 < n) (hW : 1 ≤ W) (hnW : n ≤ W)
    (hM : ds.length ≤ W) (hS : S < 2 ^ ds.length) (hds : DsOK n ds) :
    (treeT ds n S).cost ≤ 35 * W ^ 3 := by
  simp only [treeT, cost_bind, cost_teqb, cost_pure, val_pairsOfT, val_cardT]
  have h1 := cost_pairsOfT_le ds S W hW hM hS
  have h2 := cost_connectsT_le (pairsOf ds S) n W hn hW hnW
    ((length_pairsOf_le ds S).trans hM) (pairsOf_ok hds hn S)
  have h3 := cost_cardT_le ds.length S W hW hM hS
  have h4 := bitLen_le_succ (cardV ds.length S + 1)
  have h5 := cardV_le ds.length S
  have h6 := bitLen_le_succ n
  have h7 := pw hW (show 1 ≤ 3 by omega)
  have h8 := pw hW (show 2 ≤ 3 by omega)
  simp only [pow_one] at h7
  omega

/-- `prefixV`, timed. -/
def prefixT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : Timed Bool := do
  let r ← trange k
  tallT (fun i => do
    let S ← classMaskT cols ds.length i
    treeT ds n S) r

@[simp] theorem val_prefixT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) :
    (prefixT ds n cols k).val = prefixV ds n cols k := by
  simp [prefixT, prefixV]

theorem cost_prefixT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k W : ℕ) (hn : 0 < n)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hkW : k + 1 ≤ W)
    (hlen : cols.length = ds.length) (hc : ColsOK cols (k + 1)) (hds : DsOK n ds) :
    (prefixT ds n cols k).cost ≤ 55 * W ^ 4 := by
  simp only [prefixT, cost_bind, cost_trange, val_trange]
  have h1 := cost_tallT_le (fun i => do
    let S ← classMaskT cols ds.length i
    treeT ds n S) (47 * W ^ 3) (List.range k) (fun i hi => by
      simp only [cost_bind, val_classMaskT]
      have := cost_classMaskT_le cols ds.length i (k + 1) W hW hM hlen hc (by omega) hkW
        (by have := List.mem_range.mp hi; omega)
      have := cost_treeT_le ds n (classMask cols ds.length i) W hn hW hnW hM (classMask_lt _ _ _)
        hds
      have := pw hW (show 2 ≤ 3 by omega)
      omega)
  rw [List.length_range] at h1
  have h2 := Nat.mul_le_mul_right (47 * W ^ 3 + 2) (show k ≤ W by omega)
  have h3 : W * (47 * W ^ 3 + 2) = 47 * W ^ 4 + 2 * W := by ring
  have h4 := pw hW (show 1 ≤ 4 by omega)
  have h5 := pw hW (show 0 ≤ 4 by omega)
  simp only [pow_one, pow_zero] at h4 h5
  omega

/-! ### Cyclic edges and components -/

/-- `cycV`, timed. -/
def cycT (ds : List (ℕ × ℕ)) (n R x : ℕ) : Timed Bool := do
  let b ← ttest R x
  let p ← tget ds x (0, 0)
  let s ← tsingle x
  let R' ← txor R s
  let ps ← pairsOfT ds R'
  let C ← reachFromT ps n p.1
  let t ← ttest C p.2
  pure (b && t)

@[simp] theorem val_cycT (ds : List (ℕ × ℕ)) (n R x : ℕ) : (cycT ds n R x).val = cycV ds n R x := by
  simp [cycT, cycV, val_reachFromT]

theorem cost_cycT_le (ds : List (ℕ × ℕ)) (n R x W : ℕ) (hn : 0 < n) (hW : 1 ≤ W) (hnW : n ≤ W)
    (hM : ds.length ≤ W) (hR : R < 2 ^ ds.length) (hx : x < ds.length) (hds : DsOK n ds) :
    (cycT ds n R x).cost ≤ 30 * W ^ 3 := by
  simp only [cycT, cost_bind, cost_ttest, cost_tget, cost_tsingle, cost_txor, val_tget,
    val_tsingle, val_txor, val_pairsOfT, cost_pure, val_reachFromT]
  have hR' : R ^^^ 2 ^ x < 2 ^ ds.length :=
    xor_lt_two_pow' hR (Nat.pow_lt_pow_right (by omega) hx)
  have hp := ds_getD_ok hds hn x
  have h1 := bitLen_le_W hR hM hW
  have h2 : bitLen (2 ^ x) ≤ W := bitLen_le_W (Nat.pow_lt_pow_right (by omega) hx) hM hW
  have h3 := cost_pairsOfT_le ds (R ^^^ 2 ^ x) W hW hM hR'
  have h4 := cost_reachFromT_le (pairsOf ds (R ^^^ 2 ^ x)) n _ hp.1 (pairsOf_ok hds hn _)
  have h5 := length_pairsOf_le ds (R ^^^ 2 ^ x)
  set L := (pairsOf ds (R ^^^ 2 ^ x)).length
  have h6 : n * (L * (8 * n + 1) + 1) + n ≤ W * (W * (8 * W + 1) + 1) + W :=
    Nat.add_le_add (Nat.mul_le_mul hnW (Nat.add_le_add_right
      (Nat.mul_le_mul (by omega) (by omega)) 1)) hnW
  have h7 : W * (W * (8 * W + 1) + 1) + W = 8 * W ^ 3 + W ^ 2 + 2 * W := by ring
  have h8 : bitLen (closureV (pairsOf ds (R ^^^ 2 ^ x)) n (2 ^ (ds.getD x (0, 0)).1)) ≤ W :=
    bitLen_le_W (closureV_lt_of _ n n (pairsOf_ok hds hn _)
      (Nat.pow_lt_pow_right (by omega) hp.1)) hnW hW
  have h9 := pw hW (show 1 ≤ 2 by omega)
  have h10 := pw hW (show 2 ≤ 3 by omega)
  simp only [pow_one] at h9
  omega

/-- `isRootV`, timed. -/
def isRootT (ds : List (ℕ × ℕ)) (n R u : ℕ) : Timed Bool := do
  let ps ← pairsOfT ds R
  let C ← reachFromT ps n u
  let r ← trange u
  tallT (fun v => do let t ← ttest C v; pure !t) r

@[simp] theorem val_isRootT (ds : List (ℕ × ℕ)) (n R u : ℕ) :
    (isRootT ds n R u).val = isRootV ds n R u := by
  simp [isRootT, isRootV, val_reachFromT]

theorem cost_isRootT_le (ds : List (ℕ × ℕ)) (n R u W : ℕ) (hu : u < n) (hW : 1 ≤ W)
    (hnW : n ≤ W) (hM : ds.length ≤ W) (hR : R < 2 ^ ds.length) (hds : DsOK n ds) :
    (isRootT ds n R u).cost ≤ 25 * W ^ 3 := by
  have hn : 0 < n := by omega
  simp only [isRootT, cost_bind, cost_trange, val_trange, val_pairsOfT]
  have h1 := cost_pairsOfT_le ds R W hW hM hR
  have h2 := cost_reachFromT_le (pairsOf ds R) n u hu (pairsOf_ok hds hn R)
  have h3 := length_pairsOf_le ds R
  have hC : bitLen ((reachFromT (pairsOf ds R) n u).val) ≤ W := by
    rw [val_reachFromT]
    exact bitLen_le_W (closureV_lt_of _ n n (pairsOf_ok hds hn _)
      (Nat.pow_lt_pow_right (by omega) hu)) hnW hW
  have h4 := cost_tallT_le (fun v => do let t ← ttest (reachFromT (pairsOf ds R) n u).val v; pure !t)
    W (List.range u) (fun v _ => by simp only [cost_bind, cost_ttest, cost_pure]; omega)
  rw [List.length_range] at h4
  set L := (pairsOf ds R).length
  have h6 : n * (L * (8 * n + 1) + 1) + n ≤ W * (W * (8 * W + 1) + 1) + W :=
    Nat.add_le_add (Nat.mul_le_mul hnW (Nat.add_le_add_right
      (Nat.mul_le_mul (by omega) (by omega)) 1)) hnW
  have h7 : W * (W * (8 * W + 1) + 1) + W = 8 * W ^ 3 + W ^ 2 + 2 * W := by ring
  have h8 := Nat.mul_le_mul_right (W + 2) (show u ≤ W by omega)
  have h9 : W * (W + 2) = W ^ 2 + 2 * W := by ring
  have h10 := pw hW (show 1 ≤ 2 by omega)
  have h11 := pw hW (show 2 ≤ 3 by omega)
  simp only [pow_one] at h10
  omega

/-- `rcV`, timed. -/
def rcT (ds : List (ℕ × ℕ)) (n R : ℕ) : Timed ℕ := do
  let r ← trange n
  let js ← tfilterG (isRootT ds n R) r
  tlength js

@[simp] theorem val_rcT (ds : List (ℕ × ℕ)) (n R : ℕ) : (rcT ds n R).val = rcV ds n R := by
  simp [rcT, rcV]

theorem cost_rcT_le (ds : List (ℕ × ℕ)) (n R W : ℕ) (hW : 1 ≤ W) (hnW : n ≤ W)
    (hM : ds.length ≤ W) (hR : R < 2 ^ ds.length) (hds : DsOK n ds) :
    (rcT ds n R).cost ≤ 30 * W ^ 4 := by
  simp only [rcT, cost_bind, cost_trange, val_trange, cost_tlength, val_tfilterG]
  have h1 := cost_tfilterG_le (isRootT ds n R) (25 * W ^ 3) (List.range n) (fun u hu =>
    cost_isRootT_le ds n R u W (List.mem_range.mp hu) hW hnW hM hR hds)
  rw [List.length_range] at h1
  have h2 := bnd_mul 4 hW hnW (le_refl (25 * W ^ 3)) (by norm_num)
  have h3 : ((List.range n).filter fun u => (isRootT ds n R u).val).length ≤ n :=
    (List.length_filter_le _ _).trans (by simp)
  have h4 := pw hW (show 1 ≤ 4 by omega)
  simp only [pow_one] at h4
  omega

/-! ### Levels and the minimal superfluous level -/

/-- `sameV`, timed. -/
def sameT (lab : List ℕ) (p : ℕ × ℕ) : Timed Bool := do
  let a ← tget lab p.1 0
  let b ← tget lab p.2 0
  teqb a b

@[simp] theorem val_sameT (lab : List ℕ) (p : ℕ × ℕ) : (sameT lab p).val = sameV lab p := by
  simp [sameT, sameV]

theorem cost_sameT_le {n : ℕ} (lab : List ℕ) (p : ℕ × ℕ) (W : ℕ) (hW : 1 ≤ W) (hnW : n ≤ W)
    (hlab : LabOK n lab) : (sameT lab p).cost ≤ 6 * W := by
  simp only [sameT, cost_bind, cost_tget, cost_teqb, val_tget]
  have := bitLen_le_W (lab_getD_lt hlab p.1) hnW hW
  have := bitLen_le_W (lab_getD_lt hlab p.2) hnW hW
  rw [hlab.1]
  omega

/-- `levelV`, timed. -/
def levelT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k x : ℕ) : Timed (Option ℕ) := do
  let p ← tget ds x (0, 0)
  let r ← trange n
  tfindT (fun t => do
    let L ← kpLabT ds n cols (k + 1) t
    let L' ← kpLabT ds n cols (k + 1) (t + 1)
    let s1 ← sameT L p
    let s2 ← sameT L' p
    pure (s1 && !s2)) r

@[simp] theorem val_levelT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k x : ℕ) :
    (levelT ds n cols k x).val = levelV ds n cols k x := by
  simp [levelT, levelV]

theorem cost_levelT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k x W : ℕ) (hn : 0 < n)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hkW : k + 1 ≤ W)
    (hlen : cols.length = ds.length) (hc : ColsOK cols (k + 1)) (hds : DsOK n ds) :
    (levelT ds n cols k x).cost ≤ 310 * W ^ 7 := by
  simp only [levelT, cost_bind, cost_tget, cost_trange, val_trange, val_tget]
  have hkp : ∀ t, t ≤ W → (kpLabT ds n cols (k + 1) t).cost ≤ 142 * W ^ 6 := by
    intro t ht
    have := cost_kpLabT_le ds n cols (k + 1) W hW hnW hM hkW (by omega) hlen hc hds hn t
    have h1 := Nat.mul_le_mul_right (140 * W ^ 5) ht
    have h2 : W * (140 * W ^ 5) = 140 * W ^ 6 := by ring
    have h3 := pw hW (show 1 ≤ 6 by omega)
    have h4 := pw hW (show 0 ≤ 6 by omega)
    simp only [pow_one, pow_zero] at h3 h4
    omega
  have h1 := cost_tfindT_le (fun t => do
    let L ← kpLabT ds n cols (k + 1) t
    let L' ← kpLabT ds n cols (k + 1) (t + 1)
    let s1 ← sameT L (ds.getD x (0, 0))
    let s2 ← sameT L' (ds.getD x (0, 0))
    pure (s1 && !s2)) (300 * W ^ 6) (List.range n) (fun t ht => by
      have ht' := List.mem_range.mp ht
      simp only [cost_bind, cost_pure, val_kpLabT]
      have := hkp t (by omega)
      have := hkp (t + 1) (by omega)
      have := cost_sameT_le (kpLab ds n cols (k + 1) t) (ds.getD x (0, 0)) W hW hnW
        (kpLab_ok hds hn cols _ t)
      have := cost_sameT_le (kpLab ds n cols (k + 1) (t + 1)) (ds.getD x (0, 0)) W hW hnW
        (kpLab_ok hds hn cols _ (t + 1))
      have := pw hW (show 1 ≤ 6 by omega)
      simp only [pow_one] at this
      omega)
  rw [List.length_range] at h1
  have h2 := bnd_mul 7 hW hnW (le_refl (300 * W ^ 6)) (by norm_num)
  have h3 := pw hW (show 1 ≤ 7 by omega)
  have h4 := pw hW (show 0 ≤ 7 by omega)
  simp only [pow_one, pow_zero] at h3 h4
  omega

/-- `supAtV`, timed. -/
def supAtT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k t : ℕ) : Timed Bool := do
  let R ← classMaskT cols ds.length k
  let r ← trange ds.length
  tanyT (fun x => do
    let c ← cycT ds n R x
    let l ← levelT ds n cols k x
    let e ← charge (t + 1) (l == some t)
    pure (c && e)) r

@[simp] theorem val_supAtT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k t : ℕ) :
    (supAtT ds n cols k t).val = supAtV ds n cols k t := by
  simp [supAtT, supAtV]

theorem cost_supAtT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k t W : ℕ) (hn : 0 < n)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hkW : k + 1 ≤ W) (ht : t < n)
    (hlen : cols.length = ds.length) (hc : ColsOK cols (k + 1)) (hds : DsOK n ds) :
    (supAtT ds n cols k t).cost ≤ 365 * W ^ 8 := by
  simp only [supAtT, cost_bind, cost_trange, val_trange, val_classMaskT]
  have h0 := cost_classMaskT_le cols ds.length k (k + 1) W hW hM hlen hc (by omega) hkW (by omega)
  have h1 := cost_tanyT_le (fun x => do
    let c ← cycT ds n (classMask cols ds.length k) x
    let l ← levelT ds n cols k x
    let e ← charge (t + 1) (l == some t)
    pure (c && e)) (345 * W ^ 7) (List.range ds.length) (fun x hx => by
      simp only [cost_bind, cost_charge, cost_pure]
      have := cost_cycT_le ds n (classMask cols ds.length k) x W hn hW hnW hM (classMask_lt _ _ _)
        (List.mem_range.mp hx) hds
      have := cost_levelT_le ds n cols k x W hn hW hnW hM hkW hlen hc hds
      have := pw hW (show 3 ≤ 7 by omega)
      have := pw hW (show 1 ≤ 7 by omega)
      simp only [pow_one] at this
      omega)
  rw [List.length_range] at h1
  have h2 := Nat.mul_le_mul_right (345 * W ^ 7 + 2) hM
  have h3 : W * (345 * W ^ 7 + 2) = 345 * W ^ 8 + 2 * W := by ring
  have h4 := pw hW (show 1 ≤ 8 by omega)
  have h5 := pw hW (show 0 ≤ 8 by omega)
  have h6 := pw hW (show 2 ≤ 8 by omega)
  simp only [pow_one, pow_zero] at h4 h5
  omega

/-- `mslV`, timed. -/
def mslT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) : Timed ℕ := do
  let r ← trange n
  let o ← tfindT (supAtT ds n cols k) r
  pure (o.getD 0)

@[simp] theorem val_mslT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k : ℕ) :
    (mslT ds n cols k).val = mslV ds n cols k := by
  simp [mslT, mslV]

theorem cost_mslT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (k W : ℕ) (hn : 0 < n)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hkW : k + 1 ≤ W)
    (hlen : cols.length = ds.length) (hc : ColsOK cols (k + 1)) (hds : DsOK n ds) :
    (mslT ds n cols k).cost ≤ 370 * W ^ 9 := by
  simp only [mslT, cost_bind, cost_trange, val_trange, cost_pure]
  have h1 := cost_tfindT_le (supAtT ds n cols k) (365 * W ^ 8) (List.range n) (fun t ht =>
    cost_supAtT_le ds n cols k t W hn hW hnW hM hkW (List.mem_range.mp ht) hlen hc hds)
  rw [List.length_range] at h1
  have h2 := bnd_mul 9 hW hnW (le_refl (365 * W ^ 8)) (by norm_num)
  have h3 := pw hW (show 1 ≤ 9 by omega)
  have h4 := pw hW (show 0 ≤ 9 by omega)
  simp only [pow_one, pow_zero] at h3 h4
  omega

end GraphPuzzles.EvenCycles.Algo
