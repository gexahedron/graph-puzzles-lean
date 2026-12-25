module

public import GraphPuzzles.EvenCycles.AlgoCDC5
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Lemma 7.2, step (iv): the eight layers and their components

From the labels `p(e)` and the flow values `φ(e)` (3-bit numbers), the layer of `s < 8` is the
set of edges with `s ∈ {p(e), p(e) + φ(e)}` (cdc_lean's `pairIndicator`). Every layer is even
(`layerV_even`) and every edge lies in exactly two layers (`inLayer_count`). `emitV` lists the
components of a layer, each once (at its least edge), and `cyclesV` collects them over the eight
layers. The timed versions are `layerT`, `emitT`, `cyclesT`.

* `cyclesV_circuit`: every listed edge set is an ordinary circuit (`AlgoCDC5`);
* `cyclesV_count`: every edge lies in exactly two listed edge sets.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed CDCLean GraphPuzzles

open scoped BigOperators

/-! ### Charged filter and mask -/

/-- Filter with a charged predicate; one extra step per element. -/
def tfilter (p : ℕ → Timed Bool) : List ℕ → Timed (List ℕ)
  | [] => pure []
  | a :: l => ⟨if (p a).val then a :: (tfilter p l).val else (tfilter p l).val,
      1 + (p a).cost + (tfilter p l).cost⟩

@[simp] theorem val_tfilter (p : ℕ → Timed Bool) (l : List ℕ) :
    (tfilter p l).val = l.filter (fun a => (p a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tfilter, List.filter_cons, ih]

theorem cost_tfilter_le (p : ℕ → Timed Bool) (c : ℕ) (l : List ℕ) (hc : ∀ a ∈ l, (p a).cost ≤ c) :
    (tfilter p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tfilter]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    simp only [tfilter, List.length_cons]
    nlinarith

/-- The bit vector of a list of positions. -/
def maskT (l : List ℕ) : Timed ℕ := tfold (fun acc j => do let y ← tsingle j; tor acc y) 0 l

theorem val_maskT (l : List ℕ) : (maskT l).val = maskOf l := by
  unfold maskT maskOf; rw [val_tfold]; rfl

theorem cost_maskT_le (l : List ℕ) (w : ℕ) (hw : 1 ≤ w) (hl : ∀ j ∈ l, j < w) :
    (maskT l).cost ≤ l.length * (3 * w + 2) := by
  unfold maskT
  exact cost_tfold_le _ (fun acc => acc < 2 ^ w) (3 * w + 1) l
    (by
      intro acc hacc j hj
      simp only [val_bind, val_tsingle, val_tor]
      exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) (hl j hj)))
    (by
      intro acc hacc j hj
      have h1 := bitLen_le_of_lt_two_pow hacc hw
      have h2 := bitLen_le_of_lt_two_pow (Nat.pow_lt_pow_right (by omega) (hl j hj)) hw
      have h3 := hl j hj
      simp only [cost_bind, cost_tsingle, val_tsingle, cost_tor]
      omega)
    0 (Nat.two_pow_pos w)

/-! ### The program -/

/-- Is `s` in the pair `{p, p + h}`? -/
def inLayer (p h s : ℕ) : Bool := s == p || s == (p ^^^ h)

/-- The layer of `s`. -/
def layerV (ps ph : List ℕ) (m s : ℕ) : ℕ :=
  maskOf ((List.range m).filter fun e => inLayer (ps.getD e 0) (ph.getD e 0) s)

def layerT (ps ph : List ℕ) (m s : ℕ) : Timed ℕ := do
  let js ← trange m
  let l ← tfilter (fun e => do
    let p ← tget ps e 0
    let h ← tget ph e 0
    let x ← txor p h
    let a ← teqb s p
    let b ← teqb s x
    pure (a || b)) js
  maskT l

theorem val_layerT (ps ph : List ℕ) (m s : ℕ) : (layerT ps ph m s).val = layerV ps ph m s := by
  simp [layerT, layerV, val_maskT, inLayer]

/-- The pairs of ends of the edges of a layer. -/
def layerPairs (es : List (ℕ × ℕ)) (L : ℕ) : List (ℕ × ℕ) :=
  ((List.range es.length).filter fun f => L.testBit f).map fun f => es.getD f (0, 0)

def pairsT (es : List (ℕ × ℕ)) (L : ℕ) : Timed (List (ℕ × ℕ)) := do
  let m ← tlength es
  let js ← trange m
  let l ← tfilter (fun f => ttest L f) js
  tmap (fun f => tget es f (0, 0)) l

theorem val_pairsT (es : List (ℕ × ℕ)) (L : ℕ) : (pairsT es L).val = layerPairs es L := by
  simp [pairsT, layerPairs]

/-- The component of the layer `L` at the edge `e`, as a bit vector. -/
def compV (es : List (ℕ × ℕ)) (n L e : ℕ) : ℕ :=
  maskOf ((List.range es.length).filter fun f =>
    L.testBit f && (closureV (layerPairs es L) n (2 ^ (es.getD e (0, 0)).1)).testBit
      (es.getD f (0, 0)).1)

def compT (es : List (ℕ × ℕ)) (n L : ℕ) (qs : List (ℕ × ℕ)) (e : ℕ) : Timed ℕ := do
  let p ← tget es e (0, 0)
  let R ← reachFromT qs n p.1
  let m ← tlength es
  let js ← trange m
  let l ← tfilter (fun f => do
    let a ← ttest L f
    let q ← tget es f (0, 0)
    let b ← ttest R q.1
    pure (a && b)) js
  maskT l

theorem val_compT (es : List (ℕ × ℕ)) (n L e : ℕ) :
    (compT es n L (layerPairs es L) e).val = compV es n L e := by
  simp [compT, compV, val_maskT, val_reachFromT]

/-- Is `e` the least edge of the component `C`? -/
def isMinV (C e : ℕ) : Bool := (C &&& (2 ^ e - 1)) == 0

def isMinT (C e : ℕ) : Timed Bool := do
  let x ← tfull e
  let y ← tand C x
  tisZero y

theorem val_isMinT (C e : ℕ) : (isMinT C e).val = isMinV C e := rfl

/-- The components of a layer, each listed once. -/
def emitV (es : List (ℕ × ℕ)) (n L : ℕ) : List ℕ :=
  ((List.range es.length).filter fun e => L.testBit e && isMinV (compV es n L e) e).map
    (compV es n L)

def emitT (es : List (ℕ × ℕ)) (n L : ℕ) : Timed (List ℕ) := do
  let qs ← pairsT es L
  let m ← tlength es
  let js ← trange m
  let l ← tfilter (fun e => do
    let a ← ttest L e
    if a then (do let C ← compT es n L qs e; isMinT C e) else pure false) js
  tmap (compT es n L qs) l

theorem val_emitT (es : List (ℕ × ℕ)) (n L : ℕ) : (emitT es n L).val = emitV es n L := by
  simp only [emitT, emitV, val_bind, val_pairsT, val_tlength, val_trange, val_tfilter, val_tmap,
    val_compT, val_ttest]
  congr 1
  apply List.filter_congr
  intro f _
  by_cases h : L.testBit f = true <;> simp [h, val_compT, val_isMinT]

/-- **Step (iv)**: the circuits of the cycle double cover, as bit vectors. -/
def cyclesV (es : List (ℕ × ℕ)) (n : ℕ) (ps ph : List ℕ) : List ℕ :=
  (List.range 8).foldl (fun acc s => emitV es n (layerV ps ph es.length s) ++ acc) []

def cyclesT (es : List (ℕ × ℕ)) (n : ℕ) (ps ph : List ℕ) : Timed (List ℕ) := do
  let m ← tlength es
  let ss ← trange 8
  tfold (fun acc s => do
    let L ← layerT ps ph m s
    let c ← emitT es n L
    tappend c acc) [] ss

theorem val_cyclesT (es : List (ℕ × ℕ)) (n : ℕ) (ps ph : List ℕ) :
    (cyclesT es n ps ph).val = cyclesV es n ps ph := by
  simp only [cyclesT, cyclesV, val_bind, val_tlength, val_trange, val_tfold, val_tappend,
    val_emitT, val_layerT]

/-! ### Layers -/

variable {n m : ℕ}

theorem testBit_layerV (ps ph : List ℕ) (s : ℕ) (e : ℕ) :
    (layerV ps ph m s).testBit e = (decide (e < m) && inLayer (ps.getD e 0) (ph.getD e 0) s) := by
  unfold layerV; rw [testBit_maskOf]; simp [List.mem_filter]

theorem layerV_lt (ps ph : List ℕ) (s : ℕ) : layerV ps ph m s < 2 ^ m :=
  maskOf_lt _ _ fun j hj => by simp at hj; exact hj.1

theorem pairIndicator_gam {p h s : ℕ} (hp : p < 8) (hh : h < 8) (hs : s < 8) :
    pairIndicator (gam p) (gam h) (gam s) = bitF (inLayer p h s) := by
  unfold pairIndicator inLayer
  have e1 : gam s = gam p ↔ s = p := ⟨gam_inj hs hp, fun h => by rw [h]⟩
  have e2 : gam s = gam p + gam h ↔ s = p ^^^ h := by
    rw [← gam_xor]; exact ⟨gam_inj hs (xor_lt_eight hp hh), fun h => by rw [h]⟩
  rw [if_congr (or_congr e1 e2) rfl rfl]
  by_cases h1 : s = p <;> by_cases h2 : s = p ^^^ h <;> simp [h1, h2, bitF]

/-- Every edge lies in exactly two layers. -/
theorem inLayer_count : ∀ p < 8, ∀ h < 8, h ≠ 0 →
    ((List.range 8).filter fun s => inLayer p h s).length = 2 := by
  decide

theorem sum_map_ite_eq_length (l : List ℕ) (q : ℕ → Bool) :
    (l.map fun s => if q s then 1 else 0).sum = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a
    · simp [h, ih]; omega
    · simp [h, ih]

theorem phiV_ne_zero (F : Fin 3 → ℕ) (e : ℕ) (h : ∃ i, (F i).testBit e) : phiV (F 0) (F 1) (F 2) e ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro h0
  have := gam_phiV (F 0) (F 1) (F 2) e i
  rw [h0, gam_zero] at this
  have hk : ![F 0, F 1, F 2] i = F i := by fin_cases i <;> rfl
  rw [hk, hi, Pi.zero_apply, bitF_true] at this
  exact absurd this (by decide)

/-- The parity hypothesis on labels: the outcome of step (iii). -/
def LabelParity (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (f : GammaFlow (cubicOf K hloop hcub)) (ps : List ℕ) : Prop :=
  ∀ v s, ∑ i : Fin 3, pairIndicator (gam (ps.getD ((cubicOf K hloop hcub).edgeAt v i) 0))
    (f.val ((cubicOf K hloop hcub).edgeAt v i)) s = 0

/-- **Every layer is even.** -/
theorem layerV_even (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (hcub : ∀ v, K.degree v = 3) (F : Fin 3 → ℕ) hE hC (ps : List ℕ)
    (hps : ∀ x ∈ ps, x < 8) (hpar : LabelParity K hloop hcub (flowOf K hloop hcub F hE hC) ps)
    (s : ℕ) (hs : s < 8) :
    (toFG K hloop).IsEvenEdgeSet (edgeSetOf m (layerV ps (phisOf m (F 0) (F 1) (F 2)) m s)) := by
  intro v
  set L := layerV ps (phisOf m (F 0) (F 1) (F 2)) m s
  have hgL : ∀ e : Fin m, bitF (L.testBit e) =
      pairIndicator (gam (ps.getD e 0)) ((flowOf K hloop hcub F hE hC).val e) (gam s) := by
    intro e
    rw [flowOf_val, testBit_layerV, show decide ((e : ℕ) < m) = true by simp, Bool.true_and,
      pairIndicator_gam (getD_lt_of_forall ps 8 e (by norm_num) hps) (phiV_lt _ _ _ _) hs]
    unfold phisOf
    rw [getD_map_range _ _ _ e.2]
  have hs' := (cubicOf K hloop hcub).sum_incident_ends (fun e : Fin m => bitF (L.testBit e)) v
  have hterm : ∀ e : Fin m, (∑ j : Fin 2,
      if (cubicOf K hloop hcub).endAt e j = v then bitF (L.testBit e) else 0) =
        if e ∈ edgeSetOf m L then (toFG K hloop).edgeIncidence v e else 0 := by
    intro e
    simp only [Fin.sum_univ_two, cubicOf_endAt, edgeSetOf, Finset.mem_filter,
      Finset.mem_univ, true_and, FiniteGraph.edgeIncidence, toFG]
    cases L.testBit e
    · simp
    · simp; congr
  simp_rw [hterm] at hs'
  rw [Finset.sum_ite_mem, Finset.univ_inter] at hs'
  rw [hs']
  simp_rw [hgL]
  exact hpar v (gam s)

/-! ### Components -/

theorem lists_layerPairs (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (L : ℕ) : Lists (toFG K hloop) (edgeSetOf m L) (layerPairs (encode K) L) := by
  constructor
  · intro p hp
    unfold layerPairs at hp
    rw [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    rw [List.mem_filter, List.mem_range, length_encode] at hf
    refine ⟨⟨f, hf.1⟩, by simp [edgeSetOf, hf.2], ?_⟩
    rw [getD_encode K ⟨f, hf.1⟩]; rfl
  · intro e he
    unfold layerPairs
    rw [List.mem_map]
    refine ⟨e, ?_, ?_⟩
    · simp only [edgeSetOf, Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [he, length_encode]
    · rw [getD_encode]; rfl

theorem testBit_compV (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (L : ℕ) (e f : Fin m) :
    (compV (encode K) n L e).testBit f = true ↔ (L.testBit f = true ∧
      (toFG K hloop).ReachableIn (edgeSetOf m L) (K.endAt e 0) (K.endAt f 0)) := by
  have hsp := (closureV_spec (toFG K hloop) (edgeSetOf m L) (layerPairs (encode K) L)
    (lists_layerPairs K hloop L) (K.endAt e 0)).1 (K.endAt f 0)
  unfold compV
  rw [testBit_maskOf, decide_eq_true_iff]
  simp only [List.mem_filter, List.mem_range, length_encode, f.2, true_and, getD_encode,
    Bool.and_eq_true]
  exact and_congr_right fun _ => hsp

theorem compV_lt (K : LoopMultigraph (Fin n) (Fin m)) (L e : ℕ) : compV (encode K) n L e < 2 ^ m :=
  maskOf_lt _ _ fun j hj => by simp [length_encode] at hj; exact hj.1

theorem testBit_compV_ge (K : LoopMultigraph (Fin n) (Fin m)) (L e x : ℕ) (hx : m ≤ x) :
    (compV (encode K) n L e).testBit x = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (compV_lt K L e) (Nat.pow_le_pow_right (by omega) hx))

/-- Components at edges whose first ends are joined coincide. -/
theorem compV_eq (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (L : ℕ) (e f : Fin m)
    (h : (toFG K hloop).ReachableIn (edgeSetOf m L) (K.endAt e 0) (K.endAt f 0)) :
    compV (encode K) n L e = compV (encode K) n L f := by
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x < m
  · rw [Bool.eq_iff_iff]
    have h1 := testBit_compV K hloop L e ⟨x, hx⟩
    have h2 := testBit_compV K hloop L f ⟨x, hx⟩
    refine h1.trans (Iff.trans ?_ h2.symm)
    exact and_congr_right fun _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  · rw [testBit_compV_ge K L e x (by omega), testBit_compV_ge K L f x (by omega)]

theorem isMinV_iff (C e : ℕ) : isMinV C e = true ↔ ∀ g < e, C.testBit g = false := by
  unfold isMinV
  rw [beq_iff_eq]
  constructor
  · intro h g hg
    have := Nat.testBit_and C (2 ^ e - 1) g
    rw [h, Nat.zero_testBit, Nat.testBit_two_pow_sub_one] at this
    simpa [hg] using this.symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro g
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hg : g < e
    · simp [h g hg]
    · simp [hg]

/-- **Every component of a layer containing `e` is listed exactly once when `e` is in the
layer, and never otherwise.** -/
theorem emitV_count (K : LoopMultigraph (Fin n) (Fin m)) (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
    (L : ℕ) (e : Fin m) :
    ((emitV (encode K) n L).filter fun C => C.testBit e).length = if L.testBit e then 1 else 0 := by
  unfold emitV
  rw [List.filter_map, List.length_map, length_encode, List.filter_filter]
  by_cases heL : L.testBit e
  · rw [ite_eq_left heL]
    have hex : ∃ x, (compV (encode K) n L e).testBit x :=
      ⟨e, (testBit_compV K hloop L e e).2 ⟨heL, SimpleGraph.Reachable.refl _⟩⟩
    set x₀ := Nat.find hex with hx₀
    have hx₀spec : (compV (encode K) n L e).testBit x₀ := Nat.find_spec hex
    have hx₀m : x₀ < m := by
      by_contra h
      rw [testBit_compV_ge K L e x₀ (by omega)] at hx₀spec
      exact absurd hx₀spec (by simp)
    set f₀ : Fin m := ⟨x₀, hx₀m⟩
    have hf₀ := (testBit_compV K hloop L e f₀).1 hx₀spec
    have hcomp₀ : compV (encode K) n L f₀ = compV (encode K) n L e :=
      (compV_eq K hloop L e f₀ hf₀.2).symm
    have hiff : ∀ x ∈ List.range m, (((compV (encode K) n L x).testBit e &&
        (L.testBit x && isMinV (compV (encode K) n L x) x)) = true ↔ x = x₀) := by
      intro x hx
      have hxm : x < m := List.mem_range.mp hx
      have hcx : compV (encode K) n L x = compV (encode K) n L (⟨x, hxm⟩ : Fin m) := rfl
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨hxe, hxL, hmin⟩
        rw [hcx] at hxe hmin
        have hxe' := (testBit_compV K hloop L ⟨x, hxm⟩ e).1 hxe
        have hce : compV (encode K) n L (⟨x, hxm⟩ : Fin m) = compV (encode K) n L e :=
          compV_eq K hloop L _ e hxe'.2
        rw [isMinV_iff, hce] at hmin
        apply le_antisymm
        · by_contra hlt
          have := hmin x₀ (by omega)
          rw [hx₀spec] at this
          exact absurd this (by simp)
        · apply Nat.find_min' hex
          rw [← hce]
          exact (testBit_compV K hloop L ⟨x, hxm⟩ ⟨x, hxm⟩).2 ⟨hxL, SimpleGraph.Reachable.refl _⟩
      · intro hxx
        have hfx : (⟨x, hxm⟩ : Fin m) = f₀ := Fin.ext hxx
        rw [hcx, hfx, hcomp₀]
        refine ⟨(testBit_compV K hloop L e e).2 ⟨heL, SimpleGraph.Reachable.refl _⟩, ?_, ?_⟩
        · rw [hxx]; exact hf₀.1
        · rw [isMinV_iff]
          intro g hg
          cases hb : (compV (encode K) n L e).testBit g
          · rfl
          · exact absurd hb (Nat.find_min hex (by rw [← hx₀, ← hxx]; exact hg))
    rw [← List.countP_eq_length_filter,
      List.countP_congr (q := fun x => x == x₀) (fun x hx => by
        simpa only [Function.comp_apply, beq_iff_eq] using hiff x hx)]
    change List.count x₀ (List.range m) = 1
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hx₀m)
  · rw [ite_eq_right heL, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx hpx
    have hxm : x < m := List.mem_range.mp hx
    simp only [Function.comp_apply, Bool.and_eq_true] at hpx
    exact heL ((testBit_compV K hloop L ⟨x, hxm⟩ e).1 hpx.1).1

end GraphPuzzles.EvenCycles.Algo
