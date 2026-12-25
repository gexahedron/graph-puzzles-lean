module

public import GraphPuzzles.EvenCycles.AlgoCDC3

@[expose] public section

/-!
# Lemma 7.2, step (iii): solving the compatibility system and the labels

`compatT` computes the flow values `φ(e)` (3-bit numbers), the columns and right-hand side
of cdc_lean's compatibility system (`sysCols`, `sysRhs` of `AlgoCDC3`), solves it with
`solveF2`, and returns the labels `p(e) = t(end₀ e) + localBase(end₀ e, e)` of the proof of
cdc_lean's `cubic_labeling`, as 3-bit numbers.

* `vertexParity_of_solution` is the proof of cdc_lean's `cubic_labeling` for a given solution.
* `compatT_spec`: the labels satisfy the parity condition at every vertex.
* `cost_compatT_le`: the cost is `O((n + m)³)`.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean GraphPuzzles

open scoped BigOperators

/-! ### cdc_lean's labeling, for a given solution -/

section Labeling

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
/-- The proof of cdc_lean's `cubic_labeling`, with the solution `x` of the compatibility
system given instead of chosen. -/
theorem vertexParity_of_solution (G : CubicGraph V E) (f : GammaFlow G)
    (x : (V → Gamma) × (E → F₂)) (hx : compatibilityMap G f x = compatibilityRhs G f) :
    ∀ v s, ∑ i : Fin 3, pairIndicator
      (x.1 (G.endAt (G.edgeAt v i) 0) + localBase G f (G.endAt (G.edgeAt v i) 0) (G.edgeAt v i))
      (f.val (G.edgeAt v i)) s = 0 := by
  let t : V → Gamma := x.1
  let ε : E → F₂ := x.2
  let p : E → Gamma := fun e ↦ t (G.endAt e 0) + localBase G f (G.endAt e 0) e
  have hedge (e : E) :
      (t (G.endAt e 0) + localBase G f (G.endAt e 0) e) +
      (t (G.endAt e 1) + localBase G f (G.endAt e 1) e) = ε e • f.val e := by
    apply compatibility_rearrange
    have := congrFun hx e
    simpa [compatibilityMap, compatibilityRhs, t, ε] using this
  have hp_endpoint (e : E) (j : Fin 2) :
      pairIndicator (p e) (f.val e) =
        pairIndicator (t (G.endAt e j) + localBase G f (G.endAt e j) e) (f.val e) := by
    fin_cases j
    · rfl
    · apply pairIndicator_eq_of_difference _ _ _ (ε e) (f.nowhereZero e)
      simpa [p, add_assoc, add_left_comm, add_comm] using hedge e
  intro v s
  show ∑ i : Fin 3, pairIndicator (p (G.edgeAt v i)) (f.val (G.edgeAt v i)) s = 0
  have hslot (i : Fin 3) :
      pairIndicator (p (G.edgeAt v i)) (f.val (G.edgeAt v i)) =
        pairIndicator
          (t v + localBase G f v (G.edgeAt v i))
          (f.val (G.edgeAt v i)) := by
    let j := (G.incidence (v, i)).2
    have hend : G.endAt (G.edgeAt v i) j = v := by
      dsimp [j]
      exact G.endAt_edgeAt_incidence v i
    simpa only [hend] using hp_endpoint (G.edgeAt v i) j
  simp_rw [hslot]
  let x₀ := f.val (G.edgeAt v 0)
  let y₀ := f.val (G.edgeAt v 1)
  let z₀ := f.val (G.edgeAt v 2)
  have hsum : x₀ + y₀ + z₀ = 0 := by
    simpa [x₀, y₀, z₀, Fin.sum_univ_three] using f.conservation v
  obtain ⟨hz, hxy⟩ := flow_triple_properties x₀ y₀ z₀
    (f.nowhereZero _) (f.nowhereZero _) (f.nowhereZero _) hsum
  have hinj := G.edgeAt_injective v
  rw [Fin.sum_univ_three]
  simpa [localBase, x₀, y₀, z₀, hz,
    hinj.ne (by decide : (0 : Fin 3) ≠ 1),
    hinj.ne (by decide : (2 : Fin 3) ≠ 1)] using
      local_pair_parity x₀ y₀ (t v) s
        (f.nowhereZero _) (f.nowhereZero _) hxy

end Labeling

/-! ### Solutions as bit vectors -/

variable {n m : ℕ}

/-- Bit `j` of the encoding of a solution `x`. -/
def solBit (x : (Fin n → Gamma) × (Fin m → CDCLean.F₂)) (j : ℕ) : Bool :=
  if h : j < 3 * n then decide (x.1 ⟨j / 3, by omega⟩ ⟨j % 3, by omega⟩ = 1)
  else if h' : j - 3 * n < m then decide (x.2 ⟨j - 3 * n, h'⟩ = 1) else false

/-- A solution as a bit vector: `t(v)ₖ` at bit `3v + k`, `ε(e)` at bit `3n + e`. -/
def encSol (x : (Fin n → Gamma) × (Fin m → CDCLean.F₂)) : ℕ :=
  maskOf ((List.range (3 * n + m)).filter (solBit x))

theorem testBit_encSol (x : (Fin n → Gamma) × (Fin m → CDCLean.F₂)) (j : ℕ) :
    (encSol x).testBit j = (decide (j < 3 * n + m) && solBit x j) := by
  unfold encSol
  rw [testBit_maskOf]
  simp [List.mem_filter]

theorem bitF_decide_eq_one (a : CDCLean.F₂) : bitF (decide (a = 1)) = a := by
  fin_cases a <;> rfl

theorem tOf_encSol (x : (Fin n → Gamma) × (Fin m → CDCLean.F₂)) : tOf (encSol x) = x.1 := by
  funext v k
  unfold tOf
  have hv := v.2
  have hk := k.2
  rw [testBit_encSol, show decide (3 * (v : ℕ) + k < 3 * n + m) = true by simp only [decide_eq_true_eq]; omega,
    Bool.true_and]
  unfold solBit
  rw [dite_eq_left (by omega)]
  have h1 : (⟨(3 * (v : ℕ) + k) / 3, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
  have h2 : (⟨(3 * (v : ℕ) + k) % 3, by omega⟩ : Fin 3) = k := Fin.ext (by simp)
  rw [h1, h2, bitF_decide_eq_one]

theorem εOf_encSol (x : (Fin n → Gamma) × (Fin m → CDCLean.F₂)) : εOf n (encSol x) = x.2 := by
  funext e
  unfold εOf
  have he := e.2
  rw [testBit_encSol, show decide (3 * n + (e : ℕ) < 3 * n + m) = true by simp only [decide_eq_true_eq]; omega,
    Bool.true_and]
  unfold solBit
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  have h1 : (⟨3 * n + (e : ℕ) - 3 * n, by omega⟩ : Fin m) = e := Fin.ext (by simp)
  rw [h1, bitF_decide_eq_one]

/-! ### Bounds -/

theorem colTterm_lt (es : List (ℕ × ℕ)) (v k e : ℕ) (hk : k < 3) (he : e < es.length) :
    colTterm es v k e < 2 ^ (3 * es.length) := by
  have h : 2 ^ (3 * e + k) < 2 ^ (3 * es.length) := Nat.pow_lt_pow_right (by omega) (by omega)
  unfold colTterm
  apply Nat.xor_lt_two_pow <;> split
  · exact h
  · exact Nat.two_pow_pos _
  · exact h
  · exact Nat.two_pow_pos _

theorem colTV_lt (es : List (ℕ × ℕ)) (v k : ℕ) (hk : k < 3) : colTV es v k < 2 ^ (3 * es.length) :=
  foldl_xor_lt _ _ _ fun e he => colTterm_lt es v k e hk he

theorem shiftLeft_lt_of_lt_eight {x e w : ℕ} (hx : x < 8) (he : 3 * e + 3 ≤ w) :
    x <<< (3 * e) < 2 ^ w := by
  rw [Nat.shiftLeft_eq]
  calc x * 2 ^ (3 * e) < 8 * 2 ^ (3 * e) := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ (3 * e + 3) := by rw [pow_add]; ring
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) he

theorem colEV_lt (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) (e w : ℕ) (he : 3 * e + 3 ≤ w) :
    colEV ph e < 2 ^ w :=
  shiftLeft_lt_of_lt_eight (getD_lt_of_forall ph 8 e (by norm_num) hph) he

theorem sysCols_lt (es : List (ℕ × ℕ)) (n : ℕ) (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) :
    ∀ a ∈ sysCols es n ph, a < 2 ^ (3 * es.length) := by
  intro a ha
  unfold sysCols at ha
  rw [List.mem_append, List.mem_map, List.mem_map] at ha
  rcases ha with ⟨j, -, rfl⟩ | ⟨e, he, rfl⟩
  · exact colTV_lt _ _ _ (Nat.mod_lt _ (by omega))
  · exact colEV_lt ph hph e _ (by simp at he; omega)

theorem sysRhs_lt (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) :
    sysRhs es s01 ph < 2 ^ (3 * es.length) :=
  foldl_xor_lt _ _ _ fun e he => shiftLeft_lt_of_lt_eight (rhsEV_lt _ _ _ hph e) (by omega)

/-! ### The system has the solution of cdc_lean -/

theorem phis_lt8 (F₀ F₁ F₂ : ℕ) : ∀ x ∈ (List.range m).map (phiV F₀ F₁ F₂), x < 8 := by
  intro x hx; rw [List.mem_map] at hx; obtain ⟨j, -, rfl⟩ := hx; exact phiV_lt _ _ _ _

/-- A bit position below `3m` is a row `(e, k)`. -/
theorem row_of_lt {r : ℕ} (hr : r < 3 * m) :
    ∃ (e : Fin m) (k : Fin 3), r = 3 * (e : ℕ) + k :=
  ⟨⟨r / 3, by omega⟩, ⟨r % 3, by omega⟩, by simp; omega⟩

theorem sys_solvable (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ)
    (hE : ∀ i, (toFG K hloop).IsEvenEdgeSet (edgeSetOf m (F i)))
    (hC : ∀ e : Fin m, ∃ i, (F i).testBit e) :
    ∃ c, xorSel (sysCols (encode K) n ((List.range m).map (phiV (F 0) (F 1) (F 2)))) c =
      sysRhs (encode K) (s01Of K) ((List.range m).map (phiV (F 0) (F 1) (F 2))) := by
  obtain ⟨x, hx⟩ := compatibility_solvable (cubicOf K hloop hcub) (flowOf K hloop hcub F hE hC)
  refine ⟨encSol x, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 3 * m
  · obtain ⟨e, k, rfl⟩ := row_of_lt hr
    apply bitF_inj
    rw [xorSel_sysCols K hloop hcub F hE hC, bitF_sysRhs K hloop hcub F hE hC, ← hx, tOf_encSol,
      εOf_encSol]
  · have h1 := xorSel_lt _ (encSol x) _ (sysCols_lt (encode K) n _ (phis_lt8 (m := m) (F 0) (F 1) (F 2)))
    have h2 := sysRhs_lt (encode K) (s01Of K) _ (phis_lt8 (m := m) (F 0) (F 1) (F 2))
    rw [length_encode] at h1 h2
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem solution_of_sys (K : LoopMultigraph (Fin n) (Fin m))
    (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1) (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC
    (c : ℕ) (hc : xorSel (sysCols (encode K) n ((List.range m).map (phiV (F 0) (F 1) (F 2)))) c =
      sysRhs (encode K) (s01Of K) ((List.range m).map (phiV (F 0) (F 1) (F 2)))) :
    compatibilityMap (cubicOf K hloop hcub) (flowOf K hloop hcub F hE hC) (tOf c, εOf n c) =
      compatibilityRhs (cubicOf K hloop hcub) (flowOf K hloop hcub F hE hC) := by
  funext e k
  rw [← xorSel_sysCols K hloop hcub F hE hC, hc, bitF_sysRhs K hloop hcub F hE hC]

/-! ### Labels as 3-bit numbers -/

/-- The label of edge `e`: `t(end₀ e) + localBase(end₀ e, e)`. -/
def labelV (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (c e : ℕ) : ℕ :=
  ((c >>> (3 * (es.getD e (0, 0)).1)) &&& 7) ^^^ lbV s01 ph (es.getD e (0, 0)).1 e

theorem gam_shift_and (c v : ℕ) :
    gam ((c >>> (3 * v)) &&& 7) = fun k : Fin 3 => bitF (c.testBit (3 * v + k)) := by
  funext k
  unfold gam
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (7 : ℕ) = 2 ^ 3 - 1 from rfl,
    Nat.testBit_two_pow_sub_one]
  simp [k.2]

theorem labelV_lt (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) (c e : ℕ) :
    labelV es s01 ph c e < 8 :=
  xor_lt_eight (lt_of_le_of_lt Nat.and_le_right (by norm_num)) (lbV_lt _ _ hph _ _)

theorem gam_labelV (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC (c : ℕ) (e : Fin m) :
    gam (labelV (encode K) (s01Of K) ((List.range m).map (phiV (F 0) (F 1) (F 2))) c e) =
      tOf c ((cubicOf K hloop hcub).endAt e 0) +
        localBase (cubicOf K hloop hcub) (flowOf K hloop hcub F hE hC)
          ((cubicOf K hloop hcub).endAt e 0) e := by
  unfold labelV
  rw [getD_encode, gam_xor, gam_shift_and, gam_lbV K hloop hcub F hE hC, cubicOf_endAt]
  rfl

/-- **Parity of the labels.** For a solution `c` of the system, the labels satisfy the
condition of cdc_lean's `CubicLabeling` at every vertex. -/
theorem labelV_parity (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC (c : ℕ)
    (hc : xorSel (sysCols (encode K) n ((List.range m).map (phiV (F 0) (F 1) (F 2)))) c =
      sysRhs (encode K) (s01Of K) ((List.range m).map (phiV (F 0) (F 1) (F 2)))) :
    ∀ v s, ∑ i : Fin 3, pairIndicator
      (gam (labelV (encode K) (s01Of K) ((List.range m).map (phiV (F 0) (F 1) (F 2))) c
        ((cubicOf K hloop hcub).edgeAt v i)))
      ((flowOf K hloop hcub F hE hC).val ((cubicOf K hloop hcub).edgeAt v i)) s = 0 := by
  intro v s
  simp_rw [gam_labelV K hloop hcub F hE hC]
  exact vertexParity_of_solution _ _ (tOf c, εOf n c) (solution_of_sys K hloop hcub F hE hC c hc) v s

/-! ### The program -/

/-- XOR of the values of `f` over a list. -/
def txorFold (f : ℕ → Timed ℕ) (l : List ℕ) : Timed ℕ :=
  tfold (fun acc j => do let t ← f j; txor acc t) 0 l

theorem val_txorFold (f : ℕ → Timed ℕ) (l : List ℕ) :
    (txorFold f l).val = l.foldl (fun acc j => acc ^^^ (f j).val) 0 := by
  unfold txorFold
  rw [val_tfold]
  rfl

theorem foldl_xor_lt' (g : ℕ → ℕ) (w : ℕ) (l : List ℕ) (hg : ∀ j ∈ l, g j < 2 ^ w) :
    ∀ acc, acc < 2 ^ w → l.foldl (fun acc j => acc ^^^ g j) acc < 2 ^ w := by
  induction l with
  | nil => intro acc h; exact h
  | cons a l ih =>
    intro acc h
    exact ih (fun j hj => hg j (by simp [hj])) _ (Nat.xor_lt_two_pow h (hg a (by simp)))

theorem cost_txorFold_le (f : ℕ → Timed ℕ) (l : List ℕ) (c w : ℕ) (hw : 1 ≤ w)
    (hf : ∀ j ∈ l, (f j).cost ≤ c ∧ (f j).val < 2 ^ w) :
    (txorFold f l).cost ≤ l.length * (c + 2 * w + 1) := by
  unfold txorFold
  have := cost_tfold_le (fun acc j => do let t ← f j; txor acc t) (fun acc => acc < 2 ^ w)
    (c + 2 * w) l
    (by
      intro acc hacc j hj
      simp only [val_bind, val_txor]
      exact Nat.xor_lt_two_pow hacc (hf j hj).2)
    (by
      intro acc hacc j hj
      simp only [cost_bind, cost_txor]
      have h1 := bitLen_le_of_lt_two_pow hacc hw
      have h2 := bitLen_le_of_lt_two_pow (hf j hj).2 hw
      have h3 := (hf j hj).1
      omega)
    0 (Nat.two_pow_pos w)
  exact this

/-- `φ(e)`, charged three bit tests. -/
def phiT (F₀ F₁ F₂ e : ℕ) : Timed ℕ := do
  let _ ← ttest F₀ e
  let _ ← ttest F₁ e
  let _ ← ttest F₂ e
  charge 3 (phiV F₀ F₁ F₂ e)

theorem val_phiT (F₀ F₁ F₂ e : ℕ) : (phiT F₀ F₁ F₂ e).val = phiV F₀ F₁ F₂ e := rfl

/-- One term of a `t`-column. -/
def colTtermT (es : List (ℕ × ℕ)) (v k e : ℕ) : Timed ℕ := do
  let p ← tget es e (0, 0)
  let x ← tsingle (3 * e + k)
  let _ ← tick 2
  txor (if p.1 = v then x else 0) (if p.2 = v then x else 0)

theorem val_colTtermT (es : List (ℕ × ℕ)) (v k e : ℕ) :
    (colTtermT es v k e).val = colTterm es v k e := rfl

/-- The column of `t(v)ₖ`. -/
def colTT (es : List (ℕ × ℕ)) (js : List ℕ) (v k : ℕ) : Timed ℕ := txorFold (colTtermT es v k) js

/-- The column of `ε(e)`. -/
def colET (ph : List ℕ) (e : ℕ) : Timed ℕ := do
  let x ← tget ph e 0
  tshl x (3 * e)

theorem val_colET (ph : List ℕ) (e : ℕ) : (colET ph e).val = colEV ph e := rfl

def sysColsT (es : List (ℕ × ℕ)) (n : ℕ) (ph : List ℕ) : Timed (List ℕ) := do
  let m ← tlength es
  let js ← trange m
  let is ← trange (3 * n)
  let a ← tmap (fun j => colTT es js (j / 3) (j % 3)) is
  let b ← tmap (colET ph) js
  tappend a b

theorem val_sysColsT (es : List (ℕ × ℕ)) (n : ℕ) (ph : List ℕ) :
    (sysColsT es n ph).val = sysCols es n ph := by
  simp [sysColsT, sysCols, colTT, val_txorFold, val_colTtermT, val_colET, colTV]

/-- `localBase`, charged two list reads. -/
def lbT (s01 : List (ℕ × ℕ)) (ph : List ℕ) (v e : ℕ) : Timed ℕ := do
  let q ← tget s01 v (0, 0)
  if e = q.2 then tget ph q.1 0 else pure 0

theorem val_lbT (s01 : List (ℕ × ℕ)) (ph : List ℕ) (v e : ℕ) :
    (lbT s01 ph v e).val = lbV s01 ph v e := by
  change (if e = (s01.getD v (0, 0)).2 then tget ph (s01.getD v (0, 0)).1 0
    else (pure 0 : Timed ℕ)).val = _
  unfold lbV
  split <;> rfl

theorem lbT_lt (s01 : List (ℕ × ℕ)) (ph : List ℕ) (hph : ∀ x ∈ ph, x < 8) (v e : ℕ) :
    (lbT s01 ph v e).val < 8 := by
  rw [val_lbT]; exact lbV_lt s01 ph hph v e

def rhsET (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (e : ℕ) : Timed ℕ := do
  let p ← tget es e (0, 0)
  let l₀ ← lbT s01 ph p.1 e
  let l₁ ← lbT s01 ph p.2 e
  let r ← txor l₀ l₁
  tshl r (3 * e)

theorem val_rhsET (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (e : ℕ) :
    (rhsET es s01 ph e).val = rhsEV es s01 ph e <<< (3 * e) := by
  simp [rhsET, rhsEV, val_lbT]

def sysRhsT (es s01 : List (ℕ × ℕ)) (ph : List ℕ) : Timed ℕ := do
  let m ← tlength es
  let js ← trange m
  txorFold (rhsET es s01 ph) js

theorem val_sysRhsT (es s01 : List (ℕ × ℕ)) (ph : List ℕ) :
    (sysRhsT es s01 ph).val = sysRhs es s01 ph := by
  simp [sysRhsT, sysRhs, val_txorFold, val_rhsET]

def labelT (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (c e : ℕ) : Timed ℕ := do
  let p ← tget es e (0, 0)
  let y ← tshr c (3 * p.1)
  let t ← tand y 7
  let l ← lbT s01 ph p.1 e
  txor t l

theorem val_labelT (es s01 : List (ℕ × ℕ)) (ph : List ℕ) (c e : ℕ) :
    (labelT es s01 ph c e).val = labelV es s01 ph c e := by
  simp [labelT, labelV, val_lbT]

/-- **Step (iii).** The labels, from three even sets `F₀, F₁, F₂` covering the edges. -/
def compatT (es : List (ℕ × ℕ)) (n : ℕ) (s01 : List (ℕ × ℕ)) (F₀ F₁ F₂ : ℕ) :
    Timed (List ℕ) := do
  let m ← tlength es
  let js ← trange m
  let ph ← tmap (phiT F₀ F₁ F₂) js
  let cols ← sysColsT es n ph
  let b ← sysRhsT es s01 ph
  let c ← solveF2 cols b
  tmap (labelT es s01 ph (c.getD 0)) js

/-- The flow values, as computed. -/
def phisOf (m F₀ F₁ F₂ : ℕ) : List ℕ := (List.range m).map (phiV F₀ F₁ F₂)

theorem val_compatT (es : List (ℕ × ℕ)) (n : ℕ) (s01 : List (ℕ × ℕ)) (F₀ F₁ F₂ : ℕ) :
    (compatT es n s01 F₀ F₁ F₂).val =
      (List.range es.length).map (labelV es s01 (phisOf es.length F₀ F₁ F₂)
        ((solveF2 (sysCols es n (phisOf es.length F₀ F₁ F₂))
          (sysRhs es s01 (phisOf es.length F₀ F₁ F₂))).val.getD 0)) := by
  simp only [compatT, val_bind, val_tlength, val_trange, val_tmap, val_phiT, val_sysColsT,
    val_sysRhsT, val_labelT, phisOf]

/-- **Specification of step (iii).** -/
theorem compatT_spec (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC :
    ∀ v s, ∑ i : Fin 3, pairIndicator
      (gam (((compatT (encode K) n (s01Of K) (F 0) (F 1) (F 2)).val).getD
        ((cubicOf K hloop hcub).edgeAt v i) 0))
      ((flowOf K hloop hcub F hE hC).val ((cubicOf K hloop hcub).edgeAt v i)) s = 0 := by
  set ph := phisOf m (F 0) (F 1) (F 2) with hph
  have hW := solveF2_spec (sysCols (encode K) n ph) (sysRhs (encode K) (s01Of K) ph)
    (3 * m + 3 * n) (fun a ha => lt_of_lt_of_le (by
      have := sysCols_lt (encode K) n ph (phis_lt8 (F 0) (F 1) (F 2)) a ha
      rwa [length_encode] at this) (Nat.pow_le_pow_right (by omega) (by omega)))
    (by rw [length_sysCols, length_encode]; omega)
  obtain ⟨c, hc⟩ := hW.2 (sys_solvable K hloop hcub F hE hC)
  have hsol := hW.1 c hc
  have hval : ∀ e : Fin m, ((compatT (encode K) n (s01Of K) (F 0) (F 1) (F 2)).val).getD e 0 =
      labelV (encode K) (s01Of K) ph c e := by
    intro e
    rw [val_compatT, length_encode, ← hph, hc, Option.getD_some, getD_map_range _ _ _ e.2]
  intro v s
  simp_rw [hval]
  exact labelV_parity K hloop hcub F hE hC c hsol v s

/-! ### Cost -/

theorem cost_compatT_le (K : LoopMultigraph (Fin n) (Fin m)) (s01 : List (ℕ × ℕ))
    (hs01 : s01.length = n) (F₀ F₁ F₂ : ℕ) (h₀ : F₀ < 2 ^ m) (h₁ : F₁ < 2 ^ m) (h₂ : F₂ < 2 ^ m) :
    (compatT (encode K) n s01 F₀ F₁ F₂).cost ≤ 100 * (3 * (n + m) + 3) ^ 3 + 100 := by
  set W := 3 * (n + m) + 3 with hWdef
  have hW1 : 1 ≤ W := by omega
  have hmW : m ≤ W := by omega
  have hnW : n ≤ W := by omega
  have hpm : ∀ {x : ℕ}, x < 2 ^ m → x < 2 ^ W := fun h =>
    lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hmW)
  have h8 : ∀ {x : ℕ}, x < 8 → x < 2 ^ W := fun h =>
    lt_of_lt_of_le h (le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))
  have h3m : ∀ {x : ℕ}, x < 2 ^ (3 * m) → x < 2 ^ W := fun h =>
    lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))
  set ph := phisOf m F₀ F₁ F₂ with hph
  have hph8 : ∀ x ∈ ph, x < 8 := phis_lt8 F₀ F₁ F₂
  have hphl : ph.length = m := by simp [hph, phisOf]
  -- the flow values
  have cph : (tmap (phiT F₀ F₁ F₂) (List.range m)).cost ≤ m * (3 * W + 3 + 1) := by
    have := cost_tmap_le (phiT F₀ F₁ F₂) (3 * W + 3) (List.range m) (by
      intro e _
      have := bitLen_le_of_lt_two_pow (hpm h₀) hW1
      have := bitLen_le_of_lt_two_pow (hpm h₁) hW1
      have := bitLen_le_of_lt_two_pow (hpm h₂) hW1
      simp only [phiT, cost_bind, cost_ttest, cost_charge]
      omega)
    rwa [List.length_range] at this
  have vph : (tmap (phiT F₀ F₁ F₂) (List.range m)).val = ph := by
    simp [hph, phisOf, val_phiT]
  -- one term of a `t`-column
  have cterm : ∀ v k e, k < 3 → e < m →
      (colTtermT (encode K) v k e).cost ≤ 6 * W ∧ (colTtermT (encode K) v k e).val < 2 ^ W := by
    intro v k e hk he
    have hx : 2 ^ (3 * e + k) < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
    have hb := bitLen_le_of_lt_two_pow hx hW1
    have hb0 : bitLen 0 ≤ W := bitLen_le_of_lt_two_pow (Nat.two_pow_pos W) hW1
    refine ⟨?_, ?_⟩
    · simp only [colTtermT, cost_bind, cost_tget, cost_tsingle, val_tsingle, cost_tick,
        cost_txor, length_encode]
      have ha : bitLen (if (tget (encode K) e (0, 0)).val.1 = v then 2 ^ (3 * e + k) else 0) ≤ W := by
        split <;> assumption
      have hb' : bitLen (if (tget (encode K) e (0, 0)).val.2 = v then 2 ^ (3 * e + k) else 0) ≤ W := by
        split <;> assumption
      omega
    · rw [val_colTtermT]
      exact h3m (by have := colTterm_lt (encode K) v k e hk (by rwa [length_encode]);
                    rwa [length_encode] at this)
  have ccol : ∀ j ∈ List.range (3 * n),
      (colTT (encode K) (List.range m) (j / 3) (j % 3)).cost ≤ W * (8 * W + 1) := by
    intro j _
    have := cost_txorFold_le (colTtermT (encode K) (j / 3) (j % 3)) (List.range m) (6 * W) W hW1
      (fun e he => cterm _ _ _ (Nat.mod_lt _ (by omega)) (by simpa using he))
    rw [List.length_range] at this
    unfold colTT
    calc _ ≤ m * (6 * W + 2 * W + 1) := this
      _ ≤ W * (8 * W + 1) := by
        rw [show 6 * W + 2 * W + 1 = 8 * W + 1 by ring]; exact Nat.mul_le_mul_right _ hmW
  have cA : (tmap (fun j => colTT (encode K) (List.range m) (j / 3) (j % 3))
      (List.range (3 * n))).cost ≤ W * (W * (8 * W + 1) + 1) := by
    have := cost_tmap_le _ _ _ ccol
    rw [List.length_range] at this
    exact le_trans this (Nat.mul_le_mul_right _ (by omega))
  have cB : (tmap (colET ph) (List.range m)).cost ≤ W * (5 * W + 1) := by
    have := cost_tmap_le (colET ph) (5 * W) (List.range m) (by
      intro e he
      have he' : e < m := by simpa using he
      have := bitLen_le_of_lt_two_pow (h8 (getD_lt_of_forall ph 8 e (by norm_num) hph8)) hW1
      simp only [colET, cost_bind, cost_tget, val_tget, cost_tshl, hphl]
      omega)
    rw [List.length_range] at this
    exact le_trans this (Nat.mul_le_mul_right _ hmW)
  have cCols : (sysColsT (encode K) n ph).cost ≤ 5 * W + W * (W * (8 * W + 1) + 1) + W * (5 * W + 1) := by
    simp only [sysColsT, cost_bind, cost_tlength, val_tlength, cost_trange, val_trange,
      cost_tappend, length_encode, val_tmap, List.length_map, List.length_range]
    omega
  -- the right-hand side
  have clb : ∀ v e, (lbT s01 ph v e).cost ≤ n + m + 2 := by
    intro v e
    simp only [lbT, cost_bind, cost_tget, hs01]
    split
    · simp only [cost_tget, hphl]; omega
    · simp only [cost_pure]; omega
  have crhs : (sysRhsT (encode K) s01 ph).cost ≤ 2 * W + 2 + W * (10 * W + 2 * W + 1) := by
    have := cost_txorFold_le (rhsET (encode K) s01 ph) (List.range m) (10 * W) W hW1 (by
      intro e he
      have he' : e < m := by simpa using he
      refine ⟨?_, ?_⟩
      · have l0 := clb ((encode K).getD e (0, 0)).1 e
        have l1 := clb ((encode K).getD e (0, 0)).2 e
        have b0 := bitLen_le_of_lt_two_pow
          (h8 (lbT_lt s01 ph hph8 ((encode K).getD e (0, 0)).1 e)) hW1
        have b1 := bitLen_le_of_lt_two_pow
          (h8 (lbT_lt s01 ph hph8 ((encode K).getD e (0, 0)).2 e)) hW1
        have b2 := bitLen_le_of_lt_two_pow (h8 (xor_lt_eight
          (lbV_lt s01 ph hph8 ((encode K).getD e (0, 0)).1 e)
          (lbV_lt s01 ph hph8 ((encode K).getD e (0, 0)).2 e))) hW1
        simp only [rhsET, cost_bind, cost_tget, val_tget, cost_txor, val_txor, cost_tshl,
          length_encode, val_lbT] at *
        omega
      · rw [val_rhsET]
        exact h3m (shiftLeft_lt_of_lt_eight (rhsEV_lt _ _ _ hph8 e) (by omega)))
    rw [List.length_range] at this
    simp only [sysRhsT, cost_bind, cost_tlength, val_tlength, cost_trange, val_trange, length_encode]
    have := le_trans this (Nat.mul_le_mul_right _ hmW)
    omega
  -- the solver
  have hcolsW : ∀ a ∈ sysCols (encode K) n ph, a < 2 ^ W := fun a ha =>
    h3m (by have := sysCols_lt (encode K) n ph hph8 a ha; rwa [length_encode] at this)
  have hlen : (sysCols (encode K) n ph).length ≤ W := by rw [length_sysCols, length_encode]; omega
  have hbW : sysRhs (encode K) s01 ph < 2 ^ W :=
    h3m (by have := sysRhs_lt (encode K) s01 ph hph8; rwa [length_encode] at this)
  have csolve := cost_solveF2_le _ _ W hW1 hcolsW hlen hbW
  have hc : ((solveF2 (sysCols (encode K) n ph) (sysRhs (encode K) s01 ph)).val.getD 0) < 2 ^ W := by
    cases hs : (solveF2 (sysCols (encode K) n ph) (sysRhs (encode K) s01 ph)).val with
    | none => exact Nat.two_pow_pos W
    | some c => exact solveF2_lt _ _ c W hcolsW hlen hbW hs
  -- the labels
  have clab : (tmap (labelT (encode K) s01 ph
      ((solveF2 (sysCols (encode K) n ph) (sysRhs (encode K) s01 ph)).val.getD 0))
      (List.range m)).cost ≤ W * (6 * W + n + m + 8 + 1) := by
    have := cost_tmap_le (labelT (encode K) s01 ph
      ((solveF2 (sysCols (encode K) n ph) (sysRhs (encode K) s01 ph)).val.getD 0))
      (6 * W + n + m + 8) (List.range m) (by
      intro e _
      have hy : (solveF2 (sysCols (encode K) n ph) (sysRhs (encode K) s01 ph)).val.getD 0 >>>
          (3 * ((encode K).getD e (0, 0)).1) < 2 ^ W := lt_of_le_of_lt (Nat.shiftRight_le _ _) hc
      have b1 := bitLen_le_of_lt_two_pow hc hW1
      have b2 := bitLen_le_of_lt_two_pow hy hW1
      have b7 : bitLen 7 ≤ W := bitLen_le_of_lt_two_pow (h8 (by norm_num)) hW1
      have b3 := bitLen_le_of_lt_two_pow (h8 (lt_of_le_of_lt (Nat.and_le_right
        (n := (solveF2 (sysCols (encode K) n ph) (sysRhs (encode K) s01 ph)).val.getD 0 >>>
          (3 * ((encode K).getD e (0, 0)).1))) (by norm_num : 7 < 8))) hW1
      have b4 := bitLen_le_of_lt_two_pow
          (h8 (lbT_lt s01 ph hph8 ((encode K).getD e (0, 0)).1 e)) hW1
      have l0 := clb ((encode K).getD e (0, 0)).1 e
      simp only [labelT, cost_bind, cost_tget, val_tget, cost_tshr, val_tshr, cost_tand, val_tand,
        cost_txor, length_encode]
      omega)
    rw [List.length_range] at this
    exact le_trans this (Nat.mul_le_mul_right _ hmW)
  -- assembly
  unfold compatT
  simp only [cost_bind, cost_tlength, val_tlength, cost_trange, val_trange, length_encode]
  rw [vph, val_sysColsT, val_sysRhsT]
  have hWW : W ≤ W * W := Nat.le_mul_of_pos_right W (by omega)
  have hWWW : W * W ≤ W * W * W := Nat.le_mul_of_pos_right (W * W) (by omega)
  have hcube : W ^ 3 = W * W * W := by ring
  rw [hcube]
  nlinarith

end GraphPuzzles.EvenCycles.Algo
