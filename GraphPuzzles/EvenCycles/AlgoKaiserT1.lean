module

public import GraphPuzzles.EvenCycles.AlgoKaiser5

@[expose] public section

/-!
# Lemma 7.2, step (i), timed: generic combinators and Kaiser's partitions

Timed versions of the functions of `AlgoKaiser2`, each with `val_… = …` and a cost bound
`≤ c · W^d` for a size parameter `W ≥ n, |ds|, K` (`W ≥ 1`), under the data invariants
`DsOK` (ends `< n`), `LabOK` (labels `< 2^n`), masks `< 2^|ds|`, colours `< K`.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean CDCLean.FiniteGraph

universe u

variable {α : Type u}

/-! ### Arithmetic of the bounds -/

theorem pw {W : ℕ} (hW : 1 ≤ W) {a b : ℕ} (h : a ≤ b) : W ^ a ≤ W ^ b :=
  Nat.pow_le_pow_right hW h

theorem bnd_lift {c d d' W : ℕ} (hW : 1 ≤ W) (h : d ≤ d') : c * W ^ d ≤ c * W ^ d' :=
  Nat.mul_le_mul_left _ (pw hW h)

theorem bnd_mul' {L x c d W : ℕ} (hW : 1 ≤ W) (hL : L ≤ W) (hx : x ≤ c * W ^ d) :
    L * (x + 1) ≤ (c + 1) * W ^ (d + 1) := by
  have h1 : L * (x + 1) ≤ W * (c * W ^ d + 1) := Nat.mul_le_mul hL (by omega)
  have h2 : W ≤ W ^ (d + 1) := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ (d + 1) := pw hW (by omega)
  have h3 : W * (c * W ^ d + 1) = c * W ^ (d + 1) + W := by ring
  have h4 : (c + 1) * W ^ (d + 1) = c * W ^ (d + 1) + W ^ (d + 1) := by ring
  omega

/-- `L ≤ W` items of cost `≤ c·W^d`, one extra step each: `≤ (c+1)·W^{d'}` for `d' ≥ d+1`. -/
theorem bnd_mul {L x c d W : ℕ} (d' : ℕ) (hW : 1 ≤ W) (hL : L ≤ W) (hx : x ≤ c * W ^ d)
    (hd : d + 1 ≤ d') : L * (x + 1) ≤ (c + 1) * W ^ d' :=
  (bnd_mul' hW hL hx).trans (bnd_lift hW hd)

theorem bitLen_le_W {a n W : ℕ} (ha : a < 2 ^ n) (hnW : n ≤ W) (hW : 1 ≤ W) : bitLen a ≤ W :=
  bitLen_le_of_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hnW)) hW

theorem bitLen_small {a W : ℕ} (ha : a < W) (hW : 1 ≤ W) : bitLen a ≤ W :=
  bitLen_le_of_lt_two_pow (lt_of_lt_of_le ha (Nat.lt_two_pow_self).le) hW

/-! ### Generic combinators -/

/-- Filter with a charged test; one extra step per element. -/
def tfilterG (p : α → Timed Bool) : List α → Timed (List α)
  | [] => pure []
  | a :: l => ⟨if (p a).val then a :: (tfilterG p l).val else (tfilterG p l).val,
      1 + (p a).cost + (tfilterG p l).cost⟩

@[simp] theorem val_tfilterG (p : α → Timed Bool) (l : List α) :
    (tfilterG p l).val = l.filter (fun a => (p a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tfilterG, ih, List.filter_cons]

theorem cost_tfilterG_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tfilterG p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tfilterG]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    simp only [tfilterG, List.length_cons, Nat.succ_mul]
    omega

/-- Is the test true for all elements? -/
def tallT (p : α → Timed Bool) (l : List α) : Timed Bool := do
  let bs ← tmap p l
  charge (l.length + 1) (bs.all id)

@[simp] theorem val_tallT (p : α → Timed Bool) (l : List α) :
    (tallT p l).val = l.all (fun a => (p a).val) := by
  simp [tallT, List.all_map]

theorem cost_tallT_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tallT p l).cost ≤ l.length * (c + 2) + 1 := by
  have := cost_tmap_le p c l hc
  simp only [tallT, cost_bind, cost_charge]
  have : l.length * (c + 2) = l.length * (c + 1) + l.length := by ring
  omega

/-- Is the test true for some element? -/
def tanyT (p : α → Timed Bool) (l : List α) : Timed Bool := do
  let bs ← tmap p l
  charge (l.length + 1) (bs.any id)

@[simp] theorem val_tanyT (p : α → Timed Bool) (l : List α) :
    (tanyT p l).val = l.any (fun a => (p a).val) := by
  simp [tanyT, List.any_map]

theorem cost_tanyT_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tanyT p l).cost ≤ l.length * (c + 2) + 1 := by
  have := cost_tmap_le p c l hc
  simp only [tanyT, cost_bind, cost_charge]
  have : l.length * (c + 2) = l.length * (c + 1) + l.length := by ring
  omega

/-- The first element passing the test. -/
def tfindT (p : α → Timed Bool) (l : List α) : Timed (Option α) := do
  let ys ← tfilterG p l
  charge 1 ys.head?

@[simp] theorem val_tfindT (p : α → Timed Bool) (l : List α) :
    (tfindT p l).val = l.find? (fun a => (p a).val) := by
  simp [tfindT]

theorem cost_tfindT_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tfindT p l).cost ≤ l.length * (c + 1) + 1 := by
  have := cost_tfilterG_le p c l hc
  simp only [tfindT, cost_bind, cost_charge]
  omega

/-- Strict comparison of two numbers, charged their bit lengths. -/
def tlt (a b : ℕ) : Timed Bool := charge (bitLen a + bitLen b) (decide (a < b))

@[simp] theorem val_tlt (a b : ℕ) : (tlt a b).val = decide (a < b) := rfl
@[simp] theorem cost_tlt (a b : ℕ) : (tlt a b).cost = bitLen a + bitLen b := rfl

/-! ### Data invariants -/

/-- All ends are vertices. -/
def DsOK (n : ℕ) (ds : List (ℕ × ℕ)) : Prop := ∀ p ∈ ds, p.1 < n ∧ p.2 < n

/-- A label list of a partition of `n` vertices. -/
def LabOK (n : ℕ) (lab : List ℕ) : Prop := lab.length = n ∧ ∀ x ∈ lab, x < 2 ^ n

theorem ds_getD_ok {n : ℕ} {ds : List (ℕ × ℕ)} (h : DsOK n ds) (hn : 0 < n) (j : ℕ) :
    (ds.getD j (0, 0)).1 < n ∧ (ds.getD j (0, 0)).2 < n := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : ds[j]? with
  | none => simp [hn]
  | some p => exact h p (List.mem_of_getElem? hj)

theorem lab_getD_lt {n : ℕ} {lab : List ℕ} (h : LabOK n lab) (i : ℕ) : lab.getD i 0 < 2 ^ n :=
  getD_lt_of_forall lab _ i (Nat.two_pow_pos n) h.2

theorem dsOK_of_GEnc {n : ℕ} {E : Type*} [Fintype E] {G : FiniteGraph (Fin n) E} (C : GEnc G) :
    DsOK n C.ds := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have := C.ends (C.idx.symm ⟨j, hj⟩)
  rw [Equiv.apply_symm_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
  simp only [Option.getD_some] at this
  rw [this]
  exact ⟨(G.endAt _ 0).2, (G.endAt _ 1).2⟩

/-! ### Pairs, inside pairs, reach sets -/

/-- `pairsOf`, timed. -/
def pairsOfT (ds : List (ℕ × ℕ)) (S : ℕ) : Timed (List (ℕ × ℕ)) := do
  let r ← trange ds.length
  let js ← tfilterG (fun j => ttest S j) r
  tmap (fun j => tget ds j (0, 0)) js

@[simp] theorem val_pairsOfT (ds : List (ℕ × ℕ)) (S : ℕ) : (pairsOfT ds S).val = pairsOf ds S := by
  simp [pairsOfT, pairsOf]

theorem cost_pairsOfT_le (ds : List (ℕ × ℕ)) (S W : ℕ) (hW : 1 ≤ W) (hM : ds.length ≤ W)
    (hS : S < 2 ^ ds.length) : (pairsOfT ds S).cost ≤ 7 * W ^ 2 := by
  simp only [pairsOfT, cost_bind, cost_trange, val_trange, val_tfilterG, val_ttest]
  have h1 := cost_tfilterG_le (fun j => ttest S j) W (List.range ds.length)
    (fun j _ => by simp only [cost_ttest]; exact bitLen_le_W hS hM hW)
  have h2 := cost_tmap_le (fun j => tget ds j (0, 0)) (W + 1)
    ((List.range ds.length).filter fun j => S.testBit j) (fun j _ => by simp; omega)
  have h3 : ((List.range ds.length).filter fun j => S.testBit j).length ≤ W :=
    (List.length_filter_le _ _).trans (by simp; omega)
  rw [List.length_range] at h1
  have h4 := Nat.mul_le_mul_right (W + 1 + 1) h3
  have h5 := Nat.mul_le_mul_right (W + 1) hM
  have h6 : W * (W + 1 + 1) = W ^ 2 + 2 * W := by ring
  have h7 : W * (W + 1) = W ^ 2 + W := by ring
  have h8 := pw hW (show 1 ≤ 2 by omega)
  have h9 := pw hW (show 0 ≤ 2 by omega)
  simp only [pow_one, pow_zero] at h8 h9
  omega

theorem pairsOf_ok {n : ℕ} {ds : List (ℕ × ℕ)} (h : DsOK n ds) (hn : 0 < n) (S : ℕ) :
    DsOK n (pairsOf ds S) := by
  intro p hp
  unfold pairsOf at hp
  rw [List.mem_map] at hp
  obtain ⟨j, _, rfl⟩ := hp
  exact ds_getD_ok h hn j

theorem length_pairsOf_le (ds : List (ℕ × ℕ)) (S : ℕ) : (pairsOf ds S).length ≤ ds.length := by
  unfold pairsOf; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)

/-- `insidePairs`, timed. -/
def insidePairsT (ds : List (ℕ × ℕ)) (S : ℕ) (lab : List ℕ) (u : ℕ) :
    Timed (List (ℕ × ℕ)) := do
  let lu ← tget lab u 0
  let r ← trange ds.length
  let js ← tfilterG (fun j => do
      let b ← ttest S j
      let p ← tget ds j (0, 0)
      let a1 ← tget lab p.1 0
      let a2 ← tget lab p.2 0
      let c1 ← teqb a1 lu
      let c2 ← teqb a2 lu
      pure (b && c1 && c2)) r
  tmap (fun j => tget ds j (0, 0)) js

@[simp] theorem val_insidePairsT (ds : List (ℕ × ℕ)) (S : ℕ) (lab : List ℕ) (u : ℕ) :
    (insidePairsT ds S lab u).val = insidePairs ds S lab u := by
  simp [insidePairsT, insidePairs]

theorem insidePairs_ok {n : ℕ} {ds : List (ℕ × ℕ)} (h : DsOK n ds) (hn : 0 < n) (S : ℕ)
    (lab : List ℕ) (u : ℕ) : DsOK n (insidePairs ds S lab u) := by
  intro p hp
  unfold insidePairs at hp
  rw [List.mem_map] at hp
  obtain ⟨j, _, rfl⟩ := hp
  exact ds_getD_ok h hn j

theorem length_insidePairs_le (ds : List (ℕ × ℕ)) (S : ℕ) (lab : List ℕ) (u : ℕ) :
    (insidePairs ds S lab u).length ≤ ds.length := by
  unfold insidePairs; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)

theorem cost_insidePairsT_le (ds : List (ℕ × ℕ)) (n S W : ℕ) (lab : List ℕ) (u : ℕ)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hS : S < 2 ^ ds.length)
    (hlab : LabOK n lab) : (insidePairsT ds S lab u).cost ≤ 20 * W ^ 2 := by
  have hbl : ∀ i, bitLen (lab.getD i 0) ≤ W := fun i => bitLen_le_W (lab_getD_lt hlab i) hnW hW
  simp only [insidePairsT, cost_bind, cost_tget, cost_trange, val_trange, val_tget,
    val_tfilterG]
  have h1 := cost_tfilterG_le (fun j => do
      let b ← ttest S j
      let p ← tget ds j (0, 0)
      let a1 ← tget lab p.1 0
      let a2 ← tget lab p.2 0
      let c1 ← teqb a1 (lab.getD u 0)
      let c2 ← teqb a2 (lab.getD u 0)
      pure (b && c1 && c2)) (8 * W + 4) (List.range ds.length) (fun j _ => by
    simp only [cost_bind, cost_ttest, cost_tget, cost_teqb, val_tget, cost_pure]
    have := bitLen_le_W hS hM hW
    have := hbl (ds.getD j (0, 0)).1
    have := hbl (ds.getD j (0, 0)).2
    have := hbl u
    rw [hlab.1]
    omega)
  set js := (List.range ds.length).filter _
  have h2 := cost_tmap_le (fun j => tget ds j (0, 0)) (W + 1) js (fun j _ => by simp; omega)
  have h3 : js.length ≤ W := (List.length_filter_le _ _).trans (by simp; omega)
  rw [List.length_range] at h1
  have h4 := Nat.mul_le_mul_right (W + 1 + 1) h3
  have h5 := Nat.mul_le_mul_right (8 * W + 4 + 1) hM
  have h6 : W * (W + 1 + 1) = W ^ 2 + 2 * W := by ring
  have h7 : W * (8 * W + 4 + 1) = 8 * W ^ 2 + 5 * W := by ring
  have h8 := pw hW (show 1 ≤ 2 by omega)
  simp only [pow_one] at h8
  rw [hlab.1]
  omega

/-- `reachIn`, timed. -/
def reachInT (ds : List (ℕ × ℕ)) (n S : ℕ) (lab : List ℕ) (u : ℕ) : Timed ℕ := do
  let ps ← insidePairsT ds S lab u
  reachFromT ps n u

@[simp] theorem val_reachInT (ds : List (ℕ × ℕ)) (n S : ℕ) (lab : List ℕ) (u : ℕ) :
    (reachInT ds n S lab u).val = reachIn ds n S lab u := by
  simp [reachInT, reachIn, val_reachFromT]

theorem reachIn_lt {n : ℕ} {ds : List (ℕ × ℕ)} (h : DsOK n ds) (hn : 0 < n) (S : ℕ)
    (lab : List ℕ) {u : ℕ} (hu : u < n) : reachIn ds n S lab u < 2 ^ n :=
  closureV_lt_of _ n n (insidePairs_ok h hn S lab u) (Nat.pow_lt_pow_right (by omega) hu)

theorem cost_reachInT_le (ds : List (ℕ × ℕ)) (n S W : ℕ) (lab : List ℕ) {u : ℕ} (hu : u < n)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hS : S < 2 ^ ds.length)
    (hlab : LabOK n lab) (hds : DsOK n ds) : (reachInT ds n S lab u).cost ≤ 40 * W ^ 3 := by
  have hn : 0 < n := by omega
  simp only [reachInT, cost_bind, val_insidePairsT]
  have h1 := cost_insidePairsT_le ds n S W lab u hW hnW hM hS hlab
  have h2 := cost_reachFromT_le (insidePairs ds S lab u) n u hu (insidePairs_ok hds hn S lab u)
  have h3 := length_insidePairs_le ds S lab u
  set L := (insidePairs ds S lab u).length
  have h4 : n * (L * (8 * n + 1) + 1) + n ≤ W * (W * (8 * W + 1) + 1) + W :=
    Nat.add_le_add (Nat.mul_le_mul hnW (Nat.add_le_add_right
      (Nat.mul_le_mul (by omega) (by omega)) 1)) hnW
  have h5 : W * (W * (8 * W + 1) + 1) + W = 8 * W ^ 3 + W ^ 2 + 2 * W := by ring
  have h6 := pw hW (show 1 ≤ 2 by omega)
  have h7 := pw hW (show 2 ≤ 3 by omega)
  simp only [pow_one] at h6
  omega

/-! ### Refinement, internal connectivity, the first bad colour -/

/-- `refineLab`, timed. -/
def refineLabT (ds : List (ℕ × ℕ)) (n S : ℕ) (lab : List ℕ) : Timed (List ℕ) := do
  let r ← trange n
  tmap (reachInT ds n S lab) r

@[simp] theorem val_refineLabT (ds : List (ℕ × ℕ)) (n S : ℕ) (lab : List ℕ) :
    (refineLabT ds n S lab).val = refineLab ds n S lab := by
  simp [refineLabT, refineLab]

theorem refineLab_ok {n : ℕ} {ds : List (ℕ × ℕ)} (h : DsOK n ds) (hn : 0 < n) (S : ℕ)
    (lab : List ℕ) : LabOK n (refineLab ds n S lab) := by
  refine ⟨by simp [refineLab], fun x hx => ?_⟩
  unfold refineLab at hx
  rw [List.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  exact reachIn_lt h hn S lab (List.mem_range.mp hu)

theorem cost_refineLabT_le (ds : List (ℕ × ℕ)) (n S W : ℕ) (lab : List ℕ)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hS : S < 2 ^ ds.length)
    (hlab : LabOK n lab) (hds : DsOK n ds) : (refineLabT ds n S lab).cost ≤ 43 * W ^ 4 := by
  simp only [refineLabT, cost_bind, cost_trange, val_trange]
  have h1 := cost_tmap_le (reachInT ds n S lab) (40 * W ^ 3) (List.range n) (fun u hu =>
    cost_reachInT_le ds n S W lab (List.mem_range.mp hu) hW hnW hM hS hlab hds)
  rw [List.length_range] at h1
  have h2 := bnd_mul 4 hW hnW (le_refl (40 * W ^ 3)) (by norm_num)
  have h3 := pw hW (show 1 ≤ 4 by omega)
  have h4 := pw hW (show 0 ≤ 4 by omega)
  simp only [pow_one, pow_zero] at h3 h4
  omega

/-- `intConnV`, timed. -/
def intConnT (ds : List (ℕ × ℕ)) (n S : ℕ) (lab : List ℕ) : Timed Bool := do
  let r ← trange n
  tallT (fun u => do
    let R ← reachInT ds n S lab u
    let lu ← tget lab u 0
    tallT (fun v => do
      let lv ← tget lab v 0
      let e ← teqb lu lv
      let t ← ttest R v
      pure (!e || t)) r) r

@[simp] theorem val_intConnT (ds : List (ℕ × ℕ)) (n S : ℕ) (lab : List ℕ) :
    (intConnT ds n S lab).val = intConnV ds n S lab := by
  simp [intConnT, intConnV]

theorem cost_intConnT_le (ds : List (ℕ × ℕ)) (n S W : ℕ) (lab : List ℕ)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hS : S < 2 ^ ds.length)
    (hlab : LabOK n lab) (hds : DsOK n ds) : (intConnT ds n S lab).cost ≤ 60 * W ^ 4 := by
  have hbl : ∀ i, bitLen (lab.getD i 0) ≤ W := fun i => bitLen_le_W (lab_getD_lt hlab i) hnW hW
  simp only [intConnT, cost_bind, cost_trange, val_trange]
  have hin : ∀ u ∈ List.range n, (do
      let R ← reachInT ds n S lab u
      let lu ← tget lab u 0
      tallT (fun v => do
        let lv ← tget lab v 0
        let e ← teqb lu lv
        let t ← ttest R v
        pure (!e || t)) (List.range n) : Timed Bool).cost ≤ 50 * W ^ 3 := by
    intro u hu
    have hu' := List.mem_range.mp hu
    have hn : 0 < n := by omega
    simp only [cost_bind, cost_tget, val_tget]
    have h1 := cost_reachInT_le ds n S W lab hu' hW hnW hM hS hlab hds
    have hR := reachIn_lt hds hn S lab hu'
    have h2 := cost_tallT_le (fun v => do
        let lv ← tget lab v 0
        let e ← teqb (lab.getD u 0) lv
        let t ← ttest ((reachInT ds n S lab u).val) v
        pure (!e || t)) (4 * W + 1) (List.range n) (fun v _ => by
      simp only [cost_bind, cost_tget, cost_teqb, cost_ttest, val_tget, cost_pure,
        val_reachInT]
      have := hbl u
      have := hbl v
      have := bitLen_le_W hR hnW hW
      rw [hlab.1]
      omega)
    rw [List.length_range] at h2
    have h3 := Nat.mul_le_mul_right (4 * W + 1 + 2) hnW
    have h4 : W * (4 * W + 1 + 2) = 4 * W ^ 2 + 3 * W := by ring
    have h5 := pw hW (show 1 ≤ 2 by omega)
    have h6 := pw hW (show 2 ≤ 3 by omega)
    simp only [pow_one] at h5
    rw [hlab.1]
    omega
  have h1 := cost_tallT_le _ (50 * W ^ 3) (List.range n) hin
  rw [List.length_range] at h1
  have h2 := Nat.mul_le_mul_right (50 * W ^ 3 + 2) hnW
  have h3 : W * (50 * W ^ 3 + 2) = 50 * W ^ 4 + 2 * W := by ring
  have h4 := pw hW (show 1 ≤ 4 by omega)
  simp only [pow_one] at h4
  omega

/-- `classMask`, timed. -/
def classMaskT (cols : List ℕ) (M c : ℕ) : Timed ℕ := do
  let r ← trange M
  let js ← tfilterG (fun j => do let a ← tget cols j 0; teqb a c) r
  maskT js

@[simp] theorem val_classMaskT (cols : List ℕ) (M c : ℕ) :
    (classMaskT cols M c).val = classMask cols M c := by
  simp [classMaskT, classMask, val_maskT]

theorem classMask_lt (cols : List ℕ) (M c : ℕ) : classMask cols M c < 2 ^ M :=
  maskOf_lt _ _ (fun _ hj => List.mem_range.mp (List.mem_filter.mp hj).1)

theorem cost_classMaskT_le (cols : List ℕ) (M c K W : ℕ) (hW : 1 ≤ W) (hMW : M ≤ W)
    (hlen : cols.length = M) (hc : ColsOK cols K) (hK : 0 < K) (hKW : K ≤ W) (hcK : c < K) :
    (classMaskT cols M c).cost ≤ 12 * W ^ 2 := by
  simp only [classMaskT, cost_bind, cost_trange, val_trange, val_tfilterG]
  have h1 := cost_tfilterG_le (fun j => do let a ← tget cols j 0; teqb a c) (3 * W + 1)
    (List.range M) (fun j _ => by
      simp only [cost_bind, cost_tget, cost_teqb, val_tget]
      have := bitLen_small (lt_of_lt_of_le (getD_cols_lt hc hK j) hKW) hW
      have := bitLen_small (lt_of_lt_of_le hcK hKW) hW
      omega)
  rw [List.length_range] at h1
  set js := (List.range M).filter _
  have h2 := cost_maskT_le js W hW (fun j hj => by
    have := List.mem_range.mp (List.mem_filter.mp hj).1; omega)
  have h3 : js.length ≤ W := (List.length_filter_le _ _).trans (by simp; omega)
  have h4 := Nat.mul_le_mul_right (3 * W + 2) h3
  have h5 := Nat.mul_le_mul_right (3 * W + 1 + 1) hMW
  have h6 : W * (3 * W + 2) = 3 * W ^ 2 + 2 * W := by ring
  have h7 : W * (3 * W + 1 + 1) = 3 * W ^ 2 + 2 * W := by ring
  have h8 := pw hW (show 1 ≤ 2 by omega)
  simp only [pow_one] at h8
  omega

/-- `firstBadV`, timed. -/
def firstBadT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ) (lab : List ℕ) :
    Timed (Option ℕ) := do
  let r ← trange K
  tfindT (fun c => do
    let S ← classMaskT cols ds.length c
    let b ← intConnT ds n S lab
    pure !b) r

@[simp] theorem val_firstBadT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ)
    (lab : List ℕ) : (firstBadT ds n cols K lab).val = firstBadV ds n cols K lab := by
  simp [firstBadT, firstBadV]

theorem cost_firstBadT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K W : ℕ) (lab : List ℕ)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hKW : K ≤ W) (hK : 0 < K)
    (hlen : cols.length = ds.length) (hc : ColsOK cols K) (hlab : LabOK n lab)
    (hds : DsOK n ds) : (firstBadT ds n cols K lab).cost ≤ 80 * W ^ 5 := by
  simp only [firstBadT, cost_bind, cost_trange, val_trange]
  have h1 := cost_tfindT_le (fun c => do
    let S ← classMaskT cols ds.length c
    let b ← intConnT ds n S lab
    pure !b) (72 * W ^ 4) (List.range K) (fun c hc' => by
      simp only [cost_bind, cost_pure, val_classMaskT]
      have := cost_classMaskT_le cols ds.length c K W hW hM hlen hc hK hKW (List.mem_range.mp hc')
      have := cost_intConnT_le ds n (classMask cols ds.length c) W lab hW hnW hM
        (classMask_lt _ _ _) hlab hds
      have := pw hW (show 2 ≤ 4 by omega)
      omega)
  rw [List.length_range] at h1
  have h2 := bnd_mul 5 hW hKW (le_refl (72 * W ^ 4)) (by norm_num)
  have h3 := pw hW (show 1 ≤ 5 by omega)
  simp only [pow_one] at h3
  omega

/-- `refineOnceLab`, timed. -/
def refineOnceLabT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ) (lab : List ℕ) :
    Timed (List ℕ) := do
  let o ← firstBadT ds n cols K lab
  match o with
  | none => pure lab
  | some c => do
    let S ← classMaskT cols ds.length c
    refineLabT ds n S lab

@[simp] theorem val_refineOnceLabT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ)
    (lab : List ℕ) : (refineOnceLabT ds n cols K lab).val = refineOnceLab ds n cols K lab := by
  unfold refineOnceLabT refineOnceLab
  simp only [val_bind, val_firstBadT]
  cases firstBadV ds n cols K lab with
  | none => rfl
  | some c => simp

theorem refineOnceLab_ok {n : ℕ} {ds : List (ℕ × ℕ)} (h : DsOK n ds) (hn : 0 < n)
    (cols : List ℕ) (K : ℕ) {lab : List ℕ} (hlab : LabOK n lab) :
    LabOK n (refineOnceLab ds n cols K lab) := by
  unfold refineOnceLab
  cases firstBadV ds n cols K lab with
  | none => exact hlab
  | some c => exact refineLab_ok h hn _ _

theorem cost_refineOnceLabT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K W : ℕ)
    (lab : List ℕ) (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hKW : K ≤ W) (hK : 0 < K)
    (hlen : cols.length = ds.length) (hc : ColsOK cols K) (hlab : LabOK n lab)
    (hds : DsOK n ds) : (refineOnceLabT ds n cols K lab).cost ≤ 140 * W ^ 5 := by
  unfold refineOnceLabT
  simp only [cost_bind, val_firstBadT]
  have h1 := cost_firstBadT_le ds n cols K W lab hW hnW hM hKW hK hlen hc hlab hds
  cases hb : firstBadV ds n cols K lab with
  | none => simp only [cost_pure]; omega
  | some c =>
    have hcK : c < K := by
      unfold firstBadV at hb
      exact List.mem_range.mp (List.mem_of_find?_eq_some hb)
    simp only [cost_bind, val_classMaskT]
    have h2 := cost_classMaskT_le cols ds.length c K W hW hM hlen hc hK hKW hcK
    have h3 := cost_refineLabT_le ds n (classMask cols ds.length c) W lab hW hnW hM
      (classMask_lt _ _ _) hlab hds
    have h4 := pw hW (show 2 ≤ 5 by omega)
    have h5 := pw hW (show 4 ≤ 5 by omega)
    omega

/-- `kpLab`, timed. -/
def kpLabT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ) : ℕ → Timed (List ℕ)
  | 0 => treplicate n 0
  | t + 1 => do
    let lab ← kpLabT ds n cols K t
    refineOnceLabT ds n cols K lab

@[simp] theorem val_kpLabT (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K t : ℕ) :
    (kpLabT ds n cols K t).val = kpLab ds n cols K t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [kpLabT, kpLab, ih]

theorem kpLab_ok {n : ℕ} {ds : List (ℕ × ℕ)} (h : DsOK n ds) (hn : 0 < n) (cols : List ℕ)
    (K t : ℕ) : LabOK n (kpLab ds n cols K t) := by
  induction t with
  | zero =>
    refine ⟨by simp [kpLab], fun x hx => ?_⟩
    simp only [kpLab, List.mem_replicate] at hx
    rw [hx.2]; exact Nat.two_pow_pos n
  | succ t ih => exact refineOnceLab_ok h hn cols K ih

theorem cost_kpLabT_le (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K W : ℕ)
    (hW : 1 ≤ W) (hnW : n ≤ W) (hM : ds.length ≤ W) (hKW : K ≤ W) (hK : 0 < K)
    (hlen : cols.length = ds.length) (hc : ColsOK cols K) (hds : DsOK n ds) (hn : 0 < n)
    (t : ℕ) : (kpLabT ds n cols K t).cost ≤ (W + 1) + t * (140 * W ^ 5) := by
  induction t with
  | zero => simp [kpLabT]; omega
  | succ t ih =>
    simp only [kpLabT, cost_bind, val_kpLabT]
    have := cost_refineOnceLabT_le ds n cols K W _ hW hnW hM hKW hK hlen hc
      (kpLab_ok hds hn cols K t) hds
    rw [Nat.succ_mul]
    omega

end GraphPuzzles.EvenCycles.Algo
