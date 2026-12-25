module

public import GraphPuzzles.EvenCycles.AlgoStepCut10

@[expose] public section

/-!
# Lemma 3.1 step, part 11: the timed computation of the parts

* `candT`: the bridge test `candOK` of a candidate (part, dart): look-up of the part, the edge
  pairs kept (bulk charge `4 (|I| + 1)(W + 1)`: one pass over the records, a mask test of
  width `W` per dart), reachability from `a` (`reachFromT`), the final test (`4 (W + 1)`);
* `findBrT`: the first candidate passing the test (`tfirst`);
* `refineAtT`: the refinement of a part (look-up, reachability as in `candT`, then the splice,
  two look-ups and two mask operations, bulk charge `10 (|L| + |I| + 2)(W + 1)`);
* `refineLoopT` (fuel), `cutPartsT`.

Values: `val_cutPartsT : (cutPartsT I).val = cutParts I`; cost:
`cost_cutPartsT_le : (cutPartsT I).cost ≤ 600 (nmI I + 1)^6` for valid cubic `I`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame Pres Timed

/-! ### The bridge test -/

/-- **The bridge test** of the candidate `c = (i, g)`. -/
def candT (I : Inst) (W : ℕ) (L : List Part) (c : ℕ × Dart ℕ) : Timed Bool := do
  let p ← tget L c.1 dfltP
  let ps ← charge (4 * (I.length + 1) * (W + 1)) (epairs I (keepP p.1 p.2.1 p.2.2 c.2))
  let Y ← reachFromT ps W p.2.1.1
  charge (4 * (W + 1))
    (p.1.testBit c.2.1 && !(decide (c.2 = p.2.1)) && !(decide (c.2 = p.2.2)) &&
      !(Y.testBit p.2.2.1))

theorem val_candT (I : Inst) (L : List Part) (c : ℕ × Dart ℕ) :
    (candT I (nmI I) L c).val = candOK I (L.getD c.1 dfltP) c.2 := by
  simp only [candT, val_bind, val_tget, val_charge, val_reachFromT, candOK, brY, cloV]
  rfl

/-- The closure bound used by the tests, with `|I| ≤ W`. -/
theorem cost_reach_le {I : Inst} (hnd : (I.map VR.v).Nodup) (keep : Dart ℕ → Dart ℕ → Bool)
    {u : ℕ} (hu : u < nmI I) :
    (reachFromT (epairs I keep) (nmI I) u).cost ≤ 30 * (nmI I + 1) ^ 3 := by
  have hL : I.length ≤ nmI I := length_le_nmI_of_nodup hnd
  have hlen := length_epairs_le I keep
  have := cost_reachFromT_le (epairs I keep) (nmI I) u hu (epairs_lt I keep)
  generalize nmI I = W at hL hu this
  have h1 : (epairs I keep).length * (8 * W + 1) ≤ 3 * W * (8 * W + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : W * ((epairs I keep).length * (8 * W + 1) + 1) ≤ W * (3 * W * (8 * W + 1) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem cost_candT_le {I : Inst} (hnd : (I.map VR.v).Nodup) {L : List Part} {c : ℕ × Dart ℕ}
    (hu : (L.getD c.1 dfltP).2.1.1 < nmI I) (hL : L.length ≤ nmI I) :
    (candT I (nmI I) L c).cost ≤ 40 * (nmI I + 1) ^ 3 := by
  have hI : I.length ≤ nmI I := length_le_nmI_of_nodup hnd
  have hr := cost_reach_le hnd (keepP (L.getD c.1 dfltP).1 (L.getD c.1 dfltP).2.1
    (L.getD c.1 dfltP).2.2 c.2) hu
  simp only [candT, cost_bind, cost_tget, cost_charge, val_tget, val_charge]
  generalize nmI I = W at hI hL hr ⊢
  have h1 : 4 * (I.length + 1) * (W + 1) ≤ 4 * (W + 1) * (W + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (W + 1) * (W + 1) ≤ (W + 1) ^ 3 := by
    have : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h3 : W + 1 ≤ (W + 1) ^ 3 := by
    have : (W + 1) ^ 1 ≤ (W + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  nlinarith

/-- **The first bridge**: the first candidate passing the test. -/
def findBrT (I : Inst) (W : ℕ) (L : List Part) : Timed (Option (ℕ × Dart ℕ)) := do
  let cs ← charge (3 * (L.length + 1) * (I.length + 1)) (bCands I L)
  tfirst (candT I W L) cs

theorem val_findBrT (I : Inst) (L : List Part) : (findBrT I (nmI I) L).val = findBr I L := by
  simp only [findBrT, val_bind, val_charge, val_tfirst, val_candT, findBr]

/-- The parts' sizes: at most `|V|` parts, each `a_k` a vertex. -/
theorem inv_bounds {I : Inst} (hI : ValidI I) {L : List Part} (hL : Inv I L) :
    L.length ≤ I.length ∧ ∀ k < L.length, (L.getD k dfltP).2.1.1 < nmI I := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := hL.m_le
    rwa [frameI_vs hI.1, card_vsI hI.1.nodup] at this
  · have := hL.sub k hk (hL.memA k hk)
    rw [frameI_vs hI.1] at this
    exact lt_nmI_of_mem this

theorem cost_findBrT_le {I : Inst} (hI : ValidI I) {L : List Part} (hL : Inv I L) :
    (findBrT I (nmI I) L).cost ≤ 130 * (nmI I + 1) ^ 5 := by
  have hnd := hI.1.nodup
  have hI' : I.length ≤ nmI I := length_le_nmI_of_nodup hnd
  obtain ⟨hLl, hu⟩ := inv_bounds hI hL
  have ht := cost_tfirst_le (candT I (nmI I) L) (40 * (nmI I + 1) ^ 3) (bCands I L)
    (fun c hc => cost_candT_le hnd (hu _ (mem_bCands.mp hc).1) (by omega))
  rw [length_bCands] at ht
  simp only [findBrT, cost_bind, cost_charge, val_charge]
  generalize nmI I = W at hI' ht ⊢
  have hb : L.length * (3 * I.length) ≤ 3 * W * W := by
    have := Nat.mul_le_mul (show L.length ≤ W by omega) hI'
    nlinarith
  have h2 : L.length * (3 * I.length) * (40 * (W + 1) ^ 3 + 1) ≤
      3 * W * W * (41 * (W + 1) ^ 3) := by
    have : 40 * (W + 1) ^ 3 + 1 ≤ 41 * (W + 1) ^ 3 := by
      have : 1 ≤ (W + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    exact Nat.mul_le_mul hb this
  have h3 : 3 * (L.length + 1) * (I.length + 1) ≤ 3 * (W + 1) * (W + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have h4 : 3 * W * W * (41 * (W + 1) ^ 3) ≤ 123 * (W + 1) ^ 5 := by
    have : W * W ≤ (W + 1) ^ 2 := by nlinarith
    calc 3 * W * W * (41 * (W + 1) ^ 3) = 123 * (W * W) * (W + 1) ^ 3 := by ring
      _ ≤ 123 * (W + 1) ^ 2 * (W + 1) ^ 3 := by gcongr
      _ = 123 * (W + 1) ^ 5 := by ring
  have h5 : 3 * (W + 1) * (W + 1) ≤ 7 * (W + 1) ^ 5 := by
    have : (W + 1) ^ 2 ≤ (W + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  omega

/-! ### The refinement -/

/-- **The refinement of the part `i` along the edge of `g`.** -/
def refineAtT (I : Inst) (W : ℕ) (L : List Part) (i : ℕ) (g : Dart ℕ) : Timed (List Part) := do
  let p ← tget L i dfltP
  let ps ← charge (4 * (I.length + 1) * (W + 1)) (epairs I (keepP p.1 p.2.1 p.2.2 g))
  let Y ← reachFromT ps W p.2.1.1
  charge (10 * (L.length + I.length + 2) * (W + 1))
    (splice L i (Y, p.2.1, if Y.testBit g.1 then g else mateI I g)
      (p.1 ^^^ (p.1 &&& Y), mateI I (if Y.testBit g.1 then g else mateI I g), p.2.2))

theorem val_refineAtT (I : Inst) (L : List Part) (i : ℕ) (g : Dart ℕ) :
    (refineAtT I (nmI I) L i g).val = refineAt I L i g := by
  simp only [refineAtT, val_bind, val_tget, val_charge, val_reachFromT, refineAt, brY, cloV]
  rfl

theorem cost_refineAtT_le {I : Inst} (hnd : (I.map VR.v).Nodup) {L : List Part} {i : ℕ}
    (g : Dart ℕ) (hu : (L.getD i dfltP).2.1.1 < nmI I) (hL : L.length ≤ nmI I) :
    (refineAtT I (nmI I) L i g).cost ≤ 60 * (nmI I + 1) ^ 3 := by
  have hI : I.length ≤ nmI I := length_le_nmI_of_nodup hnd
  have hr := cost_reach_le hnd (keepP (L.getD i dfltP).1 (L.getD i dfltP).2.1
    (L.getD i dfltP).2.2 g) hu
  simp only [refineAtT, cost_bind, cost_tget, cost_charge, val_tget, val_charge]
  generalize nmI I = W at hI hL hr ⊢
  have h1 : 4 * (I.length + 1) * (W + 1) ≤ 4 * (W + 1) * (W + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 10 * (L.length + I.length + 2) * (W + 1) ≤ 20 * (W + 1) * (W + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (W + 1) * (W + 1) ≤ (W + 1) ^ 3 := by
    have : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h4 : W + 1 ≤ (W + 1) ^ 3 := by
    have : (W + 1) ^ 1 ≤ (W + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  nlinarith

/-- **Refine while a part has a bridge** (fuel `f`), timed. -/
def refineLoopT (I : Inst) (W : ℕ) : ℕ → List Part → Timed (List Part)
  | 0, L => charge 1 L
  | f + 1, L => do
    let r ← findBrT I W L
    match r with
    | none => charge 1 L
    | some c => do
      let L' ← refineAtT I W L c.1 c.2
      refineLoopT I W f L'

theorem val_refineLoopT (I : Inst) : ∀ f L, (refineLoopT I (nmI I) f L).val = refineLoop I f L := by
  intro f
  induction f with
  | zero => intro L; rfl
  | succ f ih =>
    intro L
    simp only [refineLoopT, val_bind, val_findBrT, refineLoop]
    cases findBr I L with
    | none => rfl
    | some c => simp only [val_bind, val_refineAtT, ih]

theorem cost_refineLoopT_le {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) :
    ∀ f L, Inv I L → (refineLoopT I (nmI I) f L).cost ≤ f * (200 * (nmI I + 1) ^ 5) + 1 := by
  intro f
  induction f with
  | zero => intro L _; simp [refineLoopT]
  | succ f ih =>
    intro L hL
    have hb := cost_findBrT_le hI hL
    simp only [refineLoopT, cost_bind, val_findBrT]
    cases hf : findBr I L with
    | none =>
      simp only [cost_charge]
      nlinarith
    | some c =>
      obtain ⟨i, g⟩ := c
      obtain ⟨hi, hc⟩ := findBr_some hf
      obtain ⟨hLl, hu⟩ := inv_bounds hI hL
      have hI' : I.length ≤ nmI I := length_le_nmI_of_nodup hI.1.nodup
      have hr := cost_refineAtT_le hI.1.nodup g (hu i hi) (by omega)
      have hrec := ih _ (inv_refineAt hI hcub hL hi hc)
      simp only [cost_bind, val_refineAtT]
      have h3 : (nmI I + 1) ^ 3 ≤ (nmI I + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith

/-- **The parts of Lemma 3.1**, timed. -/
def cutPartsT (I : Inst) : Timed (List Part) := do
  let r ← findCutT I
  match r with
  | none => pure []
  | some (d, d') => do
    let W ← charge (I.length + 1) (nmI I)
    let L0 ← charge (20 * (I.length + 1) * (W + 1)) (initParts I d d')
    refineLoopT I W I.length L0

theorem val_cutPartsT (I : Inst) : (cutPartsT I).val = cutParts I := by
  simp only [cutPartsT, val_bind, val_findCutT, cutParts]
  cases findCut I with
  | none => rfl
  | some p =>
    obtain ⟨d, d'⟩ := p
    simp only [val_bind, val_charge, val_refineLoopT]

theorem cost_cutPartsT_le {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) :
    (cutPartsT I).cost ≤ 600 * (nmI I + 1) ^ 6 := by
  have hc := cost_findCutT_le hI.1.nodup
  have hI' : I.length ≤ nmI I := length_le_nmI_of_nodup hI.1.nodup
  have h56 : (nmI I + 1) ^ 5 ≤ (nmI I + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [cutPartsT, cost_bind, val_findCutT]
  cases hf : findCut I with
  | none =>
    simp only [cost_pure]
    omega
  | some p =>
    obtain ⟨d, d'⟩ := p
    simp only [cost_bind, cost_charge, val_charge]
    have hl := cost_refineLoopT_le hI hcub I.length _ (inv_initParts hI hf)
    generalize nmI I = W at hc hI' hl h56 ⊢
    have h1 : I.length * (200 * (W + 1) ^ 5) ≤ 200 * (W + 1) ^ 6 := by
      calc I.length * (200 * (W + 1) ^ 5) ≤ (W + 1) * (200 * (W + 1) ^ 5) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = 200 * (W + 1) ^ 6 := by ring
    have h2 : 20 * (I.length + 1) * (W + 1) ≤ 20 * (W + 1) ^ 2 := by
      have := Nat.mul_le_mul_right (W + 1) (Nat.mul_le_mul_left 20 (show I.length + 1 ≤ W + 1 by omega))
      nlinarith
    have h3 : (W + 1) ^ 2 ≤ (W + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : W + 1 ≤ (W + 1) ^ 6 := by
      have : (W + 1) ^ 1 ≤ (W + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega

end GraphPuzzles.EvenCycles.Algo.StepCut
