module

public import GraphPuzzles.EvenCycles.AlgoCDC2
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Lemma 7.2, step (iii): the compatibility system (pure form and correctness)

From three even edge sets `F₀, F₁, F₂` covering the edges, `φ(e) = (e ∈ F₀, e ∈ F₁, e ∈ F₂)`
is a nowhere-zero `F₂³`-flow (`flowOf`). The labels of the cycle double cover come from a
solution `(t, ε)` of cdc_lean's compatibility system (`compatibilityMap`,
`compatibilityRhs`, solvable by `compatibility_solvable`):
`t(end₀ e) + t(end₁ e) + ε(e) φ(e) = localBase(end₀ e, e) + localBase(end₁ e, e)`.

Encoding: the unknown `t(v)ₖ` is bit `3v + k`, the unknown `ε(e)` is bit `3n + e`; the row
`(e, k)` is bit `3e + k`. `sysCols` and `sysRhs` are the columns and the right-hand side;
`xorSel_sysCols` identifies the bits of a selection with the compatibility map, so a solution
returned by `solveF2` is a solution of cdc_lean's system (`decode_solution`), and
`labelingOf` (the proof of cdc_lean's `cubic_labeling`, for a given solution) gives the
labels. `baseV` is the label `p(e)` as a 3-bit number.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean GraphPuzzles

open scoped BigOperators

/-! ### `F₂³` as 3-bit numbers -/

/-- The element of `F₂³` with coordinates the bits `0, 1, 2` of `x`. -/
def gam (x : ℕ) : Gamma := fun k => bitF (x.testBit k)

theorem gam_xor (a b : ℕ) : gam (a ^^^ b) = gam a + gam b := by
  funext k; simp [gam, Nat.testBit_xor, bitF_xor]

theorem gam_zero : gam 0 = 0 := by funext k; simp [gam]

theorem lt_eight_of_bits {x : ℕ} (h : ∀ i, 3 ≤ i → x.testBit i = false) : x < 8 :=
  Nat.lt_pow_two_of_testBit (n := 3) x h

theorem testBit_lt_eight {x i : ℕ} (hx : x < 8) (hi : 3 ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi))

theorem gam_inj {a b : ℕ} (ha : a < 8) (hb : b < 8) (h : gam a = gam b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 3
  · exact bitF_inj (congrFun h ⟨i, hi⟩)
  · rw [testBit_lt_eight ha (by omega), testBit_lt_eight hb (by omega)]

theorem xor_lt_eight {a b : ℕ} (ha : a < 8) (hb : b < 8) : a ^^^ b < 8 :=
  Nat.xor_lt_two_pow (n := 3) ha hb

/-- `φ(e)` as a 3-bit number. -/
def phiV (F₀ F₁ F₂ e : ℕ) : ℕ :=
  (if F₀.testBit e then 2 ^ 0 else 0) ||| (if F₁.testBit e then 2 ^ 1 else 0) |||
    (if F₂.testBit e then 2 ^ 2 else 0)

theorem phiV_lt (F₀ F₁ F₂ e : ℕ) : phiV F₀ F₁ F₂ e < 8 := by
  unfold phiV
  apply Nat.or_lt_two_pow (n := 3) (Nat.or_lt_two_pow (n := 3) ?_ ?_) ?_ <;> split <;> decide

theorem testBit_ite_pow (b : Bool) (i j : ℕ) :
    (if b then 2 ^ i else 0 : ℕ).testBit j = (b && decide (i = j)) := by
  cases b <;> simp [Nat.testBit_two_pow]

theorem gam_phiV (F₀ F₁ F₂ e : ℕ) (k : Fin 3) :
    gam (phiV F₀ F₁ F₂ e) k = bitF ((![F₀, F₁, F₂] k).testBit e) := by
  unfold gam phiV
  simp only [Nat.testBit_or, testBit_ite_pow]
  fin_cases k <;> simp

/-! ### The flow -/

variable {n m : ℕ}

/-- **The nowhere-zero `F₂³`-flow** of three even sets covering the edges. -/
def flowOf (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ)
    (hEven : ∀ i, (toFG K hloop).IsEvenEdgeSet (edgeSetOf m (F i)))
    (hCover : ∀ e : Fin m, ∃ i, (F i).testBit e) : GammaFlow (cubicOf K hloop hcub) where
  val e := gam (phiV (F 0) (F 1) (F 2) e)
  nowhereZero e := by
    obtain ⟨i, hi⟩ := hCover e
    intro h
    have := congrFun h i
    rw [gam_phiV] at this
    fin_cases i <;> simp_all
  conservation v := by
    funext k
    rw [Finset.sum_apply]
    simp only [gam_phiV, Pi.zero_apply]
    have hk : ![F 0, F 1, F 2] k = F k := by fin_cases k <;> rfl
    simp only [hk]
    have hs := (cubicOf K hloop hcub).sum_incident_ends
      (fun e : Fin m => bitF ((F k).testBit e)) v
    rw [← hs]
    have hterm : ∀ e : Fin m, (∑ j : Fin 2,
        if (cubicOf K hloop hcub).endAt e j = v then bitF ((F k).testBit e) else 0) =
          if e ∈ edgeSetOf m (F k) then (toFG K hloop).edgeIncidence v e else 0 := by
      intro e
      simp only [Fin.sum_univ_two, cubicOf_endAt, edgeSetOf, Finset.mem_filter,
        Finset.mem_univ, true_and, FiniteGraph.edgeIncidence, toFG]
      cases (F k).testBit e
      · simp
      · simp; congr
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hEven k v

theorem flowOf_val (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC (e : Fin m) :
    (flowOf K hloop hcub F hE hC).val e = gam (phiV (F 0) (F 1) (F 2) e) := rfl

/-! ### The system -/

/-- XOR-accumulation over `range k`. -/
theorem bitF_foldl_xor (f : ℕ → ℕ) (r k : ℕ) :
    bitF (((List.range k).foldl (fun acc e => acc ^^^ f e) 0).testBit r) =
      ∑ e ∈ Finset.range k, bitF ((f e).testBit r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.testBit_xor,
      bitF_xor, ih, Finset.sum_range_succ]

theorem foldl_xor_lt (f : ℕ → ℕ) (k w : ℕ) (h : ∀ e < k, f e < 2 ^ w) :
    (List.range k).foldl (fun acc e => acc ^^^ f e) 0 < 2 ^ w := by
  induction k with
  | zero => exact Nat.two_pow_pos w
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact Nat.xor_lt_two_pow (ih fun e he => h e (by omega)) (h k (by omega))

/-- The contribution of edge `e` to the column of `t(v)ₖ`. -/
def colTterm (es : List (ℕ × ℕ)) (v k e : ℕ) : ℕ :=
  (if (es.getD e (0, 0)).1 = v then 2 ^ (3 * e + k) else 0) ^^^
    (if (es.getD e (0, 0)).2 = v then 2 ^ (3 * e + k) else 0)

/-- The column of the unknown `t(v)ₖ`. -/
def colTV (es : List (ℕ × ℕ)) (v k : ℕ) : ℕ :=
  (List.range es.length).foldl (fun acc e => acc ^^^ colTterm es v k e) 0

/-- The column of the unknown `ε(e)`. -/
def colEV (ph : List ℕ) (e : ℕ) : ℕ := ph.getD e 0 <<< (3 * e)

/-- `localBase` of cdc_lean as a 3-bit number: `φ(edgeAt v 0)` if `e = edgeAt v 1`. -/
def lbV (s01 : List (ℕ × ℕ)) (ph : List ℕ) (v e : ℕ) : ℕ :=
  if e = (s01.getD v (0, 0)).2 then ph.getD (s01.getD v (0, 0)).1 0 else 0

/-- The right-hand side of the row block of `e`. -/
def rhsEV (es : List (ℕ × ℕ)) (s01 : List (ℕ × ℕ)) (ph : List ℕ) (e : ℕ) : ℕ :=
  lbV s01 ph (es.getD e (0, 0)).1 e ^^^ lbV s01 ph (es.getD e (0, 0)).2 e

/-- The columns of the system: `t(v)ₖ` at position `3v + k`, then `ε(e)` at `3n + e`. -/
def sysCols (es : List (ℕ × ℕ)) (n : ℕ) (ph : List ℕ) : List ℕ :=
  (List.range (3 * n)).map (fun j => colTV es (j / 3) (j % 3)) ++
    (List.range es.length).map (colEV ph)

/-- The right-hand side of the system. -/
def sysRhs (es : List (ℕ × ℕ)) (s01 : List (ℕ × ℕ)) (ph : List ℕ) : ℕ :=
  (List.range es.length).foldl (fun acc e => acc ^^^ (rhsEV es s01 ph e <<< (3 * e))) 0

/-- The unknowns `t` decoded from a solution. -/
def tOf (c : ℕ) (v : Fin n) : Gamma := fun k => bitF (c.testBit (3 * v + k))

/-- The unknowns `ε` decoded from a solution. -/
def εOf (n : ℕ) (c : ℕ) (e : Fin m) : CDCLean.F₂ := bitF (c.testBit (3 * n + e))

theorem getD_map_range' {α : Type*} (f : ℕ → α) (d : α) (k j : ℕ) (hj : j < k) :
    ((List.range k).map f).getD j d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem sum_range_three_mul (f : ℕ → CDCLean.F₂) (n : ℕ) :
    ∑ j ∈ Finset.range (3 * n), f j = ∑ v ∈ Finset.range n, (f (3 * v) + f (3 * v + 1) + f (3 * v + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem getD_sysCols_lt (es : List (ℕ × ℕ)) (n : ℕ) (ph : List ℕ) (j : ℕ) (hj : j < 3 * n) :
    (sysCols es n ph).getD j 0 = colTV es (j / 3) (j % 3) := by
  unfold sysCols
  rw [List.getD_append _ _ _ _ (by simpa using hj), getD_map_range _ _ _ hj]

theorem getD_sysCols_ge (es : List (ℕ × ℕ)) (n : ℕ) (ph : List ℕ) (e : ℕ) (he : e < es.length) :
    (sysCols es n ph).getD (3 * n + e) 0 = colEV ph e := by
  unfold sysCols
  rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range,
    Nat.add_sub_cancel_left, getD_map_range _ _ _ he]

theorem length_sysCols (es : List (ℕ × ℕ)) (n : ℕ) (ph : List ℕ) :
    (sysCols es n ph).length = 3 * n + es.length := by simp [sysCols]

theorem testBit_ite_prop (p : Prop) [Decidable p] (i j : ℕ) :
    (if p then 2 ^ i else 0 : ℕ).testBit j = (decide p && decide (i = j)) := by
  split <;> simp [Nat.testBit_two_pow, *]

theorem testBit_colTterm (es : List (ℕ × ℕ)) (v k e r : ℕ) :
    (colTterm es v k e).testBit r =
      ((incV (es.getD e (0, 0))).testBit v && decide (3 * e + k = r)) := by
  unfold colTterm
  generalize es.getD e (0, 0) = p
  obtain ⟨a, b⟩ := p
  rw [testBit_incV, Nat.testBit_xor, testBit_ite_prop, testBit_ite_prop]
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb]

/-- The bit `3e' + k'` of the column of `t(v)ₖ`. -/
theorem bitF_colTV (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (v : Fin n) (k k' : Fin 3) (e' : Fin m) :
    bitF ((colTV (encode K) v k).testBit (3 * e' + k')) =
      if k = k' then (toFG K hloop).edgeIncidence v e' else 0 := by
  unfold colTV
  rw [bitF_foldl_xor, length_encode,
    ← sum_fin_eq_range (f := fun e => bitF ((colTterm (encode K) v k e).testBit (3 * e' + k')))]
  rw [Finset.sum_eq_single e']
  · rw [testBit_colTterm, bitF_and, bitF_incV_encode K hloop e' v, bitF_decide]
    by_cases hkk : k = k'
    · subst hkk; simp
    · have hne : ¬ ((k : ℕ) = k') := fun h => hkk (Fin.ext h)
      simp [hne, hkk]
  · intro e _ hee
    have hne : ¬ (3 * (e : ℕ) + k = 3 * e' + k') := by
      intro h; apply hee; ext; have := k.2; have := k'.2; omega
    rw [testBit_colTterm, bitF_and, bitF_decide]
    simp [hne]
  · simp

/-- The bit `3e' + k'` of the column of `ε(e)`. -/
theorem bitF_colEV (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) (e e' : ℕ) (k' : Fin 3) :
    bitF ((colEV ph e).testBit (3 * e' + k')) = if e = e' then bitF ((ph.getD e 0).testBit k') else 0 := by
  unfold colEV
  rw [Nat.testBit_shiftLeft]
  have hlt : ph.getD e 0 < 8 := getD_lt_of_forall ph 8 e (by norm_num) hph
  by_cases hee : e = e'
  · subst hee
    simp
  · simp only [hee, ite_false]
    by_cases h : 3 * e' + k' ≥ 3 * e
    · have hge : 3 ≤ 3 * e' + k' - 3 * e := by
        have : e < e' := by
          rcases Nat.lt_or_ge e e' with h1 | h1
          · exact h1
          · exfalso
            rcases Nat.eq_or_lt_of_le h1 with h2 | h2
            · exact hee h2.symm
            · have := k'.2; omega
        omega
      rw [testBit_lt_eight hlt hge, Bool.and_false]; rfl
    · simp [h]

/-- **The bits of a selection of columns are the values of the compatibility map.** -/
theorem xorSel_sysCols (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC
    (c : ℕ) (e : Fin m) (k : Fin 3) :
    bitF ((xorSel (sysCols (encode K) n ((List.range m).map (phiV (F 0) (F 1) (F 2)))) c).testBit
        (3 * e + k)) =
      compatibilityMap (cubicOf K hloop hcub) (flowOf K hloop hcub F hE hC) (tOf c, εOf n c) e k := by
  set ph := (List.range m).map (phiV (F 0) (F 1) (F 2)) with hph
  have hph8 : ∀ x ∈ ph, x < 8 := by
    intro x hx; rw [hph, List.mem_map] at hx; obtain ⟨j, -, rfl⟩ := hx; exact phiV_lt _ _ _ _
  rw [xorSel_bitF, length_sysCols, length_encode, Finset.sum_range_add, sum_range_three_mul]
  simp only [compatibilityMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, cubicOf_endAt, flowOf_val]
  congr 1
  · -- the `t` part
    rw [← sum_fin_eq_range (f := fun v => _)]
    have hterm : ∀ v : Fin n,
        bitF (c.testBit (3 * v) && ((sysCols (encode K) n ph).getD (3 * v) 0).testBit (3 * e + k)) +
          bitF (c.testBit (3 * v + 1) &&
            ((sysCols (encode K) n ph).getD (3 * v + 1) 0).testBit (3 * e + k)) +
          bitF (c.testBit (3 * v + 2) &&
            ((sysCols (encode K) n ph).getD (3 * v + 2) 0).testBit (3 * e + k)) =
        tOf c v k * (toFG K hloop).edgeIncidence v e := by
      intro v
      have hv := v.2
      rw [getD_sysCols_lt _ _ _ _ (by omega), getD_sysCols_lt _ _ _ _ (by omega),
        getD_sysCols_lt _ _ _ _ (by omega)]
      have h0 : (3 * (v : ℕ)) / 3 = v ∧ (3 * (v : ℕ)) % 3 = 0 := by omega
      have h1 : (3 * (v : ℕ) + 1) / 3 = v ∧ (3 * (v : ℕ) + 1) % 3 = 1 := by omega
      have h2 : (3 * (v : ℕ) + 2) / 3 = v ∧ (3 * (v : ℕ) + 2) % 3 = 2 := by omega
      rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, bitF_and, bitF_and, bitF_and]
      have := bitF_colTV K hloop v 0 k e
      have := bitF_colTV K hloop v 1 k e
      have := bitF_colTV K hloop v 2 k e
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at *
      rw [‹bitF ((colTV (encode K) v 0).testBit _) = _›, ‹bitF ((colTV (encode K) v 1).testBit _) = _›,
        ‹bitF ((colTV (encode K) v 2).testBit _) = _›]
      unfold tOf
      fin_cases k <;> simp
    simp_rw [hterm]
    simp only [FiniteGraph.edgeIncidence, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero]
    simp
    rfl
  · -- the `ε` part
    rw [Finset.sum_eq_single (e : ℕ)]
    · rw [getD_sysCols_ge _ _ _ _ (by simp), bitF_and, bitF_colEV ph hph8]
      simp only [ite_true]
      unfold εOf gam
      rw [hph, getD_map_range _ _ _ e.2]
    · intro e' he' hne
      rw [getD_sysCols_ge _ _ _ _ (by simpa using he'), bitF_and, bitF_colEV ph hph8]
      simp [hne]
    · intro h; simp at h

theorem lbV_lt (s01 : List (ℕ × ℕ)) (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) (v e : ℕ) :
    lbV s01 ph v e < 8 := by
  unfold lbV; split
  · exact getD_lt_of_forall ph 8 _ (by norm_num) hph
  · norm_num

theorem rhsEV_lt (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) (e : ℕ) :
    rhsEV es s01 ph e < 8 :=
  xor_lt_eight (lbV_lt _ _ hph _ _) (lbV_lt _ _ hph _ _)

/-- The slot data of `cubicOf`, as computed by `slot01T`. -/
def s01Of (K : LoopMultigraph (Fin n) (Fin m)) : List (ℕ × ℕ) :=
  (List.range n).map fun v => (((halfN (encode K) v).getD 0 (0, 0)).1,
    ((halfN (encode K) v).getD 1 (0, 0)).1)

theorem gam_lbV (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC (v : Fin n) (e : Fin m) :
    gam (lbV (s01Of K) ((List.range m).map (phiV (F 0) (F 1) (F 2))) v e) =
      localBase (cubicOf K hloop hcub) (flowOf K hloop hcub F hE hC) v e := by
  obtain ⟨h0, h1⟩ := slot01_encode K hloop hcub v
  unfold lbV localBase s01Of
  rw [getD_map_range' _ _ _ _ v.2]
  simp only [h0, h1, Fin.val_inj]
  split_ifs with h
  · rw [getD_map_range _ _ _ ((cubicOf K hloop hcub).edgeAt v 0).2, flowOf_val]
  · exact gam_zero

/-- **The bits of the right-hand side are the values of `compatibilityRhs`.** -/
theorem bitF_sysRhs (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC (e : Fin m) (k : Fin 3) :
    bitF ((sysRhs (encode K) (s01Of K) ((List.range m).map (phiV (F 0) (F 1) (F 2)))).testBit
        (3 * e + k)) =
      compatibilityRhs (cubicOf K hloop hcub) (flowOf K hloop hcub F hE hC) e k := by
  set ph := (List.range m).map (phiV (F 0) (F 1) (F 2)) with hph
  have hph8 : ∀ x ∈ ph, x < 8 := by
    intro x hx; rw [hph, List.mem_map] at hx; obtain ⟨j, -, rfl⟩ := hx; exact phiV_lt _ _ _ _
  unfold sysRhs
  rw [bitF_foldl_xor, length_encode, Finset.sum_eq_single (e : ℕ)]
  · have := bitF_colEV ((List.range m).map (rhsEV (encode K) (s01Of K) ph))
      (by intro x hx; rw [List.mem_map] at hx; obtain ⟨j, -, rfl⟩ := hx; exact rhsEV_lt _ _ _ hph8 _)
      e e k
    unfold colEV at this
    rw [getD_map_range _ _ _ e.2] at this
    rw [this, ite_eq_left rfl]
    unfold rhsEV
    rw [getD_encode, Nat.testBit_xor, bitF_xor]
    have g0 := congrFun (gam_lbV K hloop hcub F hE hC (K.endAt e 0) e) k
    have g1 := congrFun (gam_lbV K hloop hcub F hE hC (K.endAt e 1) e) k
    unfold gam at g0 g1
    rw [g0, g1]
    simp [compatibilityRhs, cubicOf_endAt]
  · intro e' he' hne
    have := bitF_colEV ((List.range m).map (rhsEV (encode K) (s01Of K) ph))
      (by intro x hx; rw [List.mem_map] at hx; obtain ⟨j, -, rfl⟩ := hx; exact rhsEV_lt _ _ _ hph8 _)
      e' e k
    unfold colEV at this
    rw [getD_map_range _ _ _ (by simpa using he')] at this
    rw [this, ite_eq_right hne]
  · intro h; simp at h

end GraphPuzzles.EvenCycles.Algo
