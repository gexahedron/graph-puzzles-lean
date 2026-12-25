module

public import GraphPuzzles.EvenCycles.AlgoCycleT2

@[expose] public section

/-!
# Lemma 7.1, timed layer 3: the first loop and the bridge-block tree

Timed versions of `step1V`, `loop1V` (`AlgoCycle4`, `AlgoCycle5`), of the family of sides
`famV`, the leaves, `tripleV`, `singleV` (`AlgoCycle7`), `cutV` (`AlgoCycle8`) and of the
pendant paths `noTwoV`, `pendV`, `chooseV` (`AlgoCycle9`). The cost of `loop1V` is bounded
along the invariant of its correctness proof (the current cycle is a cycle of `G - W`, so it
has at most `n` vertices).
-/

-- Use the simplified test when splitting on the result of a `Timed` computation.
set_option backward.split false

namespace GraphPuzzles.EvenCycles.Algo

open Timed

/-! ### The first loop -/

/-- The branch of `step1V` after the chord search. -/
def tstep1Tail (n : ℕ) (adj c : List ℕ) (Z R t : ℕ) : Option ℕ → Timed (Option (List ℕ))
  | some i => do
    let c' ← tchordStepT adj c Z t i
    pure (some c')
  | none => do
    let O ← toutT n c
    let e ← teqb R O
    if e then pure none else do
      let c' ← tcompStepT n adj c O R t
      pure (some c')

/-- `step1V`, timed. -/
def tstep1T (n : ℕ) (adj c : List ℕ) : Timed (Option (List ℕ)) := do
  let Z ← tcmaskT c
  let ch ← tfindChordT adj c Z
  let R ← tRvT n adj c
  let t ← tfirstPos adj c R
  tstep1Tail n adj c Z R t ch

/-- `loop1V`, timed. -/
def tloop1T (n : ℕ) (adj : List ℕ) : ℕ → List ℕ → Timed (List ℕ)
  | 0, c => pure c
  | f + 1, c => do
    let r ← tstep1T n adj c
    match r with
    | none => pure c
    | some c' => tloop1T n adj f c'

@[simp] theorem val_tstep1T (n : ℕ) (adj c : List ℕ) : (tstep1T n adj c).val = step1V n adj c := by
  unfold tstep1T step1V
  simp only [val_bind, val_tcmaskT, val_tfindChordT, val_tRvT, val_tfirstPos]
  cases findChordV adj c (cmask c) with
  | some i => simp [tstep1Tail]
  | none =>
    simp only [tstep1Tail, val_bind, val_toutT, val_teqb]
    by_cases h : Rv n adj c = outV n c
    · simp [h]
    · simp [h]

theorem val_tloop1T (n : ℕ) (adj : List ℕ) (f : ℕ) (c : List ℕ) :
    (tloop1T n adj f c).val = loop1V n adj f c := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    unfold tloop1T loop1V
    simp only [val_bind, val_tstep1T]
    cases step1V n adj c with
    | none => rfl
    | some c' => exact ih c'

section Loop1

variable {n : ℕ} {adj : List ℕ} (hb : AdjB n adj)
include hb

theorem cost_tstep1T {c : List ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1) :
    (tstep1T n adj c).cost ≤ 175 * (n + 1) ^ 4 := by
  have e1 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  have e2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  have e3 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have hZ := cmask_up hc
  have c1 := cost_tcmaskT hc hL
  have c2 := cost_tfindChordT hb hc hL hZ
  have c3 := cost_tRvT hb hc hL
  have c4 := cost_tfirstPos hb (c := c) hL (Rv_up hb c)
  unfold tstep1T
  simp only [cost_bind, val_tcmaskT, val_tfindChordT, val_tRvT, val_tfirstPos]
  have c5 : (tstep1Tail n adj c (cmask c) (Rv n adj c) (firstPos adj c (Rv n adj c))
      (findChordV adj c (cmask c))).cost ≤ 111 * (n + 1) ^ 4 := by
    cases findChordV adj c (cmask c) with
    | some i =>
      simp only [tstep1Tail, cost_bind, cost_pure]
      have := cost_tchordStepT hb (firstPos adj c (Rv n adj c)) i hc hL hZ
      omega
    | none =>
      simp only [tstep1Tail, cost_bind, val_toutT, cost_teqb, val_teqb]
      have h1 := cost_toutT hc hL
      have h2 := bitLen_le (Rv_up hb c)
      have h3 := bitLen_le (outV_up (n := n) c)
      split
      · simp only [cost_pure]; omega
      · simp only [cost_bind, cost_pure]
        have := cost_tcompStepT hb (c := c) (firstPos adj c (Rv n adj c)) hL (outV_up c)
          (Rv_up hb c)
        omega
  omega

end Loop1

section Loop1Spec

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

theorem cost_tloop1T (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) {W : ℕ}
    (hW0 : 0 ∈ dec n W) (hWt : F.TEC (dec n W)) :
    ∀ (f : ℕ) (c : List ℕ), CycL F c → (∀ y ∈ c, y < n ∧ y ∉ dec n W) →
      (tloop1T n adj f c).cost ≤ f * (175 * (n + 1) ^ 4 + 1)
  | 0, c, _, _ => by simp [tloop1T]
  | f + 1, c, hc, hcW => by
    have hL := length_le_of_cycL hc fun y hy => (hcW y hy).1
    have h1 := cost_tstep1T he.adjB (c := c) (fun y hy => (hcW y hy).1.le) (by omega)
    unfold tloop1T
    simp only [cost_bind, val_tstep1T]
    have h2 : (match step1V n adj c with
        | none => pure c
        | some c' => tloop1T n adj f c').cost ≤ f * (175 * (n + 1) ^ 4 + 1) := by
      cases h : step1V n adj c with
      | none => simp
      | some c' =>
        obtain ⟨k1, k2, -⟩ := step1V_some he hs h3 hW0 hWt hcW hc h
        exact cost_tloop1T he hs h3 hW0 hWt f c' k1 k2
    nlinarith

end Loop1Spec

/-! ### Sides, leaves, `Θ` -/

/-- `sideOf`, timed. -/
def tsideOfT (n : ℕ) (adj : List ℕ) (O a b : ℕ) : Timed (Option ℕ) := do
  let C ← tcompT n adj O a b a
  let t ← ttest C b
  if t then pure none else pure (some C)

/-- The sides found from the vertex `a`: one per bridge `ab` of `G[O]`. -/
def tfamRow (n : ℕ) (adj : List ℕ) (O a : ℕ) : Timed (List ℕ) := do
  let x ← tnb adj a
  let y ← tand x O
  let bs ← tbitsT n y
  tfilterMap (tsideOfT n adj O a) bs

/-- `famV`, timed. -/
def tfamT (n : ℕ) (adj : List ℕ) (O : ℕ) : Timed (List ℕ) := do
  let as ← tbitsT n O
  tflatMap (tfamRow n adj O) as

/-- `subB`, timed. -/
def tsubB (S T : ℕ) : Timed Bool := do
  let x ← tand S T
  teqb x S

/-- One test of `cyIsMinV`. -/
def tisMinRow (X Y : ℕ) : Timed Bool := do
  let s ← tsubB Y X
  let e ← teqb Y X
  pure (!(s && !e))

/-- `cyIsMinV`, timed. -/
def tisMinT (fam : List ℕ) (X : ℕ) : Timed Bool := tall (tisMinRow X) fam

/-- `leavesV`, timed. -/
def tleavesT (fam : List ℕ) : Timed (List ℕ) := cyTfilter (tisMinT fam) fam

/-- `tripleV`, timed. -/
def ttripleT : List ℕ → Timed (Option (ℕ × ℕ × ℕ))
  | [] => pure none
  | a :: L => do
    let ob ← tfind (fun x => do
      let e ← teqb x a
      pure (!e)) (a :: L)
    match ob with
    | none => pure none
    | some b => do
      let oc ← tfind (fun x => do
        let e ← teqb x a
        let e' ← teqb x b
        pure (!e && !e')) (a :: L)
      match oc with
      | none => pure none
      | some c => pure (some (a, b, c))

/-- One test of `singleV`. -/
def tsingleRow (W l : ℕ) : Timed Bool := do
  let g ← tlog2 l
  let s ← tsingle g
  let e ← teqb l s
  let x ← tand l W
  let z ← tisZero x
  pure (e && z)

/-- `singleV`, timed. -/
def tsingleT (W : ℕ) (L : List ℕ) : Timed (Option ℕ) := tfind (tsingleRow W) L

@[simp] theorem val_tsideOfT (n : ℕ) (adj : List ℕ) (O a b : ℕ) :
    (tsideOfT n adj O a b).val = sideOf n adj O a b := by
  unfold tsideOfT sideOf
  simp only [val_bind, val_tcompT, val_ttest]
  split <;> rfl

@[simp] theorem val_tfamT (n : ℕ) (adj : List ℕ) (O : ℕ) : (tfamT n adj O).val = famV n adj O := by
  simp only [tfamT, tfamRow, val_bind, val_tbitsT, val_tflatMap, val_tnb, val_tand,
    val_tfilterMap, val_tsideOfT, famV]

@[simp] theorem val_tsubB (S T : ℕ) : (tsubB S T).val = subB S T := rfl

@[simp] theorem val_tisMinT (fam : List ℕ) (X : ℕ) : (tisMinT fam X).val = cyIsMinV fam X := by
  simp only [tisMinT, tisMinRow, val_tall, val_bind, val_tsubB, val_teqb, val_pure, cyIsMinV]
  rfl

@[simp] theorem val_tleavesT (fam : List ℕ) : (tleavesT fam).val = leavesV fam := by
  simp only [tleavesT, val_cyTfilter, val_tisMinT, leavesV]

@[simp] theorem val_ttripleT (L : List ℕ) : (ttripleT L).val = tripleV L := by
  cases L with
  | nil => rfl
  | cons a L =>
    unfold ttripleT tripleV
    simp only [val_bind, val_tfind, val_teqb, val_pure]
    have e1 : (fun x => !(x == a)) = (fun x => x != a) := rfl
    rw [e1]
    cases (a :: L).find? (fun x => x != a) with
    | none => rfl
    | some b =>
      simp only [val_bind, val_tfind, val_teqb, val_pure]
      have e2 : (fun x => !(x == a) && !(x == b)) = (fun x => x != a && x != b) := rfl
      rw [e2]
      cases (a :: L).find? (fun x => x != a && x != b) <;> rfl

@[simp] theorem val_tsingleT (W : ℕ) (L : List ℕ) : (tsingleT W L).val = singleV W L := by
  simp only [tsingleT, tsingleRow, val_tfind, val_bind, val_tlog2, val_tsingle, val_teqb,
    val_tand, val_tisZero, val_pure, singleV]

section Fam

variable {n : ℕ} {adj : List ℕ} (hb : AdjB n adj)
include hb

theorem cost_tsideOfT {O a b : ℕ} (ha : a ≤ n) (hbn : b ≤ n) (hO : O < 2 ^ (n + 1)) :
    (tsideOfT n adj O a b).cost ≤ 16 * (n + 1) ^ 3 := by
  unfold tsideOfT
  simp only [cost_bind, val_tcompT, cost_ttest, val_ttest]
  have h1 := cost_tcompT hb ha hbn ha hO
  have h2 := bitLen_le (compV_up hb (A := O) (a := a) (b := b) ha)
  have h3 : n + 1 ≤ (n + 1) ^ 3 := by
    calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
      _ ≤ (n + 1) ^ 3 := pw_le (by omega) (by omega)
  split <;> simp only [cost_pure] <;> omega

theorem famV_up {O : ℕ} : ∀ x ∈ famV n adj O, x < 2 ^ (n + 1) := by
  intro x hx
  obtain ⟨a, ha, b, -, h⟩ := mem_famV.mp hx
  unfold sideOf at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    rw [← h]
    exact compV_up hb (Finset.mem_range.mp (Finset.mem_filter.mp ha).1).le

theorem length_famV (O : ℕ) : (famV n adj O).length ≤ 3 * (n + 1) := by
  unfold famV
  have key : ∀ (l : List ℕ), ((l.flatMap fun a =>
      (bitsV n (nb adj a &&& O)).filterMap (sideOf n adj O a)).length ≤ 3 * l.length) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := (List.length_filterMap_le (sideOf n adj O a) (bitsV n (nb adj a &&& O))).trans
        (hb.deg a O)
      omega
  have := key (bitsV n O)
  have := length_bitsV_le n O
  omega

theorem cost_tfamRow {O a : ℕ} (ha : a ≤ n) (hO : O < 2 ^ (n + 1)) :
    (tfamRow n adj O a).cost + (tfamRow n adj O a).val.length ≤ 60 * (n + 1) ^ 3 := by
  have e1 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := pw_le (by omega) (by omega)
  have e2 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have e3 : 1 ≤ n + 1 := by omega
  have hy := and_up (T := O) (hb.nb_up a)
  have hd := hb.deg a O
  have c1 := cost_tbitsT hy
  have c2 := cost_tfilterMap_le (tsideOfT n adj O a) (16 * (n + 1) ^ 3) (bitsV n (nb adj a &&& O))
    (fun b hb' => cost_tsideOfT hb ha (mem_bitsV_lt hb').le hO)
  have c3 : (List.filterMap (fun x => sideOf n adj O a x) (bitsV n (nb adj a &&& O))).length ≤
      (bitsV n (nb adj a &&& O)).length := List.length_filterMap_le _ _
  have c4 := bitLen_le (hb.nb_up a)
  have c5 := bitLen_le hO
  simp only [tfamRow, cost_bind, hb.cost_tnb, val_tnb, cost_tand, val_tand, val_tbitsT, val_bind,
    val_tfilterMap, val_tsideOfT]
  have c6 : (bitsV n (nb adj a &&& O)).length * (16 * (n + 1) ^ 3 + 1) ≤ 3 * (16 * (n + 1) ^ 3 + 1) :=
    Nat.mul_le_mul_right _ hd
  omega

theorem cost_tfamT {O : ℕ} (hO : O < 2 ^ (n + 1)) : (tfamT n adj O).cost ≤ 64 * (n + 1) ^ 4 := by
  unfold tfamT
  simp only [cost_bind, val_tbitsT]
  have c1 := cost_tbitsT hO
  have c2 := cost_tflatMap_le (tfamRow n adj O) (60 * (n + 1) ^ 3) (bitsV n O)
    (fun a ha => cost_tfamRow hb (mem_bitsV_lt ha).le hO)
  have c3 : (bitsV n O).length * (60 * (n + 1) ^ 3 + 1) ≤ 61 * (n + 1) ^ 4 :=
    loop_le (by omega) ((length_bitsV_le n O).trans (by omega)) le_rfl
  have e1 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := pw_le (by omega) (by omega)
  omega

end Fam

section Small

variable {n : ℕ}

/-- Lists of at most `3 (n + 1)` vectors `< 2 ^ (n + 1)`. -/
def VL (n : ℕ) (L : List ℕ) : Prop := L.length ≤ 3 * (n + 1) ∧ ∀ x ∈ L, x < 2 ^ (n + 1)

theorem cost_tsubB {S T : ℕ} (hS : S < 2 ^ (n + 1)) (hT : T < 2 ^ (n + 1)) :
    (tsubB S T).cost ≤ 4 * (n + 1) := by
  simp only [tsubB, cost_bind, cost_tand, val_tand, cost_teqb]
  have := bitLen_le hS; have := bitLen_le hT; have := bitLen_le (and_up (T := T) hS); omega

theorem cost_tisMinT {fam : List ℕ} {X : ℕ} (hf : VL n fam) (hX : X < 2 ^ (n + 1)) :
    (tisMinT fam X).cost ≤ 21 * (n + 1) ^ 2 := by
  unfold tisMinT
  have c1 := cost_tall_le (tisMinRow X) (6 * (n + 1)) fam (fun Y hY => by
    simp only [tisMinRow, cost_bind, val_tsubB, cost_teqb, cost_pure]
    have := cost_tsubB (hf.2 Y hY) hX; have := bitLen_le (hf.2 Y hY); have := bitLen_le hX
    omega)
  have c2 : fam.length * (6 * (n + 1) + 1) ≤ (3 * (6 + 1)) * (n + 1) ^ 2 :=
    loop_le' (d := 1) (by omega) hf.1 (by rw [pow_one])
  omega

theorem cost_tleavesT {fam : List ℕ} (hf : VL n fam) : (tleavesT fam).cost ≤ 66 * (n + 1) ^ 3 := by
  unfold tleavesT
  have c1 := cost_cyTfilter_le (tisMinT fam) (21 * (n + 1) ^ 2) fam
    (fun X hX => cost_tisMinT hf (hf.2 X hX))
  have c2 : fam.length * (21 * (n + 1) ^ 2 + 1) ≤ (3 * (21 + 1)) * (n + 1) ^ 3 :=
    loop_le' (by omega) hf.1 le_rfl
  omega

theorem VL.leaves {fam : List ℕ} (hf : VL n fam) : VL n (leavesV fam) :=
  ⟨(List.length_filter_le _ _).trans hf.1, fun x hx => hf.2 x (List.mem_of_mem_filter hx)⟩

theorem VL.filter {fam : List ℕ} (hf : VL n fam) (p : ℕ → Bool) : VL n (fam.filter p) :=
  ⟨(List.length_filter_le _ _).trans hf.1, fun x hx => hf.2 x (List.mem_of_mem_filter hx)⟩

theorem cost_ttripleT {L : List ℕ} (hL : VL n L) : (ttripleT L).cost ≤ 24 * (n + 1) ^ 2 := by
  cases L with
  | nil => simp [ttripleT]
  | cons a L =>
    have ha := hL.2 a (by simp)
    have hl : (a :: L).length ≤ 3 * (n + 1) := hL.1
    unfold ttripleT
    simp only [cost_bind]
    have c1 := cost_tfind_le (fun x => do
        let e ← teqb x a
        pure (!e)) (2 * (n + 1)) (a :: L) (fun x hx => by
      simp only [cost_bind, cost_teqb, cost_pure]
      have := bitLen_le (hL.2 x hx); have := bitLen_le ha; omega)
    have c2 : (a :: L).length * (2 * (n + 1) + 1) ≤ (3 * (2 + 1)) * (n + 1) ^ 2 :=
      loop_le' (d := 1) (by omega) hl (by rw [pow_one])
    split
    · simp only [cost_pure]; omega
    · next b hb =>
      have hbm : b ∈ a :: L := List.mem_of_find?_eq_some (by rw [← hb, val_tfind])
      have hbl := hL.2 b hbm
      simp only [cost_bind]
      have c3 := cost_tfind_le (fun x => do
          let e ← teqb x a
          let e' ← teqb x b
          pure (!e && !e')) (4 * (n + 1)) (a :: L) (fun x hx => by
        simp only [cost_bind, cost_teqb, cost_pure]
        have := bitLen_le (hL.2 x hx); have := bitLen_le ha; have := bitLen_le hbl; omega)
      have c4 : (a :: L).length * (4 * (n + 1) + 1) ≤ (3 * (4 + 1)) * (n + 1) ^ 2 :=
        loop_le' (d := 1) (by omega) hl (by rw [pow_one])
      split <;> simp only [cost_pure] <;> omega

theorem cost_tsingleT {W : ℕ} {L : List ℕ} (hL : VL n L) (hW : W < 2 ^ (n + 1)) :
    (tsingleT W L).cost ≤ 24 * (n + 1) ^ 2 := by
  unfold tsingleT
  have c1 := cost_tfind_le (tsingleRow W) (7 * (n + 1)) L (fun l hl => by
    have h1 := hL.2 l hl
    have h2 := log2_le h1
    simp only [tsingleRow, cost_bind, cost_tlog2, val_tlog2, cost_tsingle, val_tsingle, cost_teqb,
      val_teqb, cost_tand, val_tand, cost_tisZero, cost_pure]
    have := bitLen_le h1; have := bitLen_le (single_up h2); have := bitLen_le hW
    have := bitLen_le (and_up (T := W) h1)
    omega)
  have c2 : L.length * (7 * (n + 1) + 1) ≤ (3 * (7 + 1)) * (n + 1) ^ 2 :=
    loop_le' (d := 1) (by omega) hL.1 (by rw [pow_one])
  omega

end Small

/-! ### Pendant paths -/

/-- The inner test of `noTwoV`. -/
def tnoTwoIn (Y A B : ℕ) : Timed Bool := do
  let s' ← tsubB B Y
  let x ← tand A B
  let z ← tisZero x
  pure (!s' || !z)

/-- The outer test of `noTwoV`. -/
def tnoTwoOut (fam : List ℕ) (Y A : ℕ) : Timed Bool := do
  let s ← tsubB A Y
  let r ← tall (tnoTwoIn Y A) fam
  pure (!s || r)

/-- `noTwoV`, timed. -/
def tnoTwoT (fam : List ℕ) (Y : ℕ) : Timed Bool := tall (tnoTwoOut fam Y) fam

/-- `popc`, timed. -/
def tpopcT (n S : ℕ) : Timed ℕ := do
  let b ← tbitsT n S
  tlength b

/-- `pendStep`, timed. -/
def tpendStep (n l best Y : ℕ) : Timed ℕ := do
  let s ← tsubB l Y
  let a ← tpopcT n best
  let b ← tpopcT n Y
  pure (if s && decide (a < b) then Y else best)

/-- `pendV`, timed. -/
def tpendT (n : ℕ) (nt : List ℕ) (l : ℕ) : Timed ℕ := tfold (tpendStep n l) l nt

/-- `chooseTest`, timed. -/
def tchooseTest (n W : ℕ) (nt : List ℕ) (l : ℕ) : Timed (Option (ℕ × ℕ)) := do
  let P ← tpendT n nt l
  let x ← tand P W
  let z ← tisZero x
  pure (if z then some (l, P) else none)

/-- `chooseV`, timed. -/
def tchooseT (n W : ℕ) (nt L : List ℕ) : Timed (Option (ℕ × ℕ)) := tfindSome (tchooseTest n W nt) L

/-- `cutV`, timed. -/
def tcutT (adj c : List ℕ) (x : ℕ) : Timed (List ℕ) := do
  let Z ← tcmaskT c
  let N0 ← tnb adj x
  let N ← tand N0 Z
  let u ← tlog2 N
  let s ← tsingle u
  let N2 ← tsd N s
  let v ← tlog2 N2
  let iu ← tidxOf c u
  let iv ← tidxOf c v
  let A ← tshortArc c (min iu iv) (max iu iv)
  pure (x :: A)

@[simp] theorem val_tnoTwoT (fam : List ℕ) (Y : ℕ) : (tnoTwoT fam Y).val = noTwoV fam Y := by
  simp only [tnoTwoT, tnoTwoOut, tnoTwoIn, val_tall, val_bind, val_tsubB, val_tand, val_tisZero,
    val_pure, noTwoV]
  rfl

@[simp] theorem val_tpopcT (n S : ℕ) : (tpopcT n S).val = popc n S := by
  simp only [tpopcT, val_bind, val_tbitsT, val_tlength, popc]

@[simp] theorem val_tpendStep (n l best Y : ℕ) : (tpendStep n l best Y).val = pendStep n l best Y := by
  simp only [tpendStep, val_bind, val_tsubB, val_tpopcT, val_pure, pendStep]

@[simp] theorem val_tpendT (n : ℕ) (nt : List ℕ) (l : ℕ) : (tpendT n nt l).val = pendV n nt l := by
  simp only [tpendT, val_tfold, val_tpendStep, pendV]

@[simp] theorem val_tchooseTest (n W : ℕ) (nt : List ℕ) (l : ℕ) :
    (tchooseTest n W nt l).val = chooseTest n W nt l := by
  simp only [tchooseTest, val_bind, val_tpendT, val_tand, val_tisZero, val_pure, chooseTest]
  by_cases h : (pendV n nt l &&& W == 0) = true <;> simp [h]

@[simp] theorem val_tchooseT (n W : ℕ) (nt L : List ℕ) :
    (tchooseT n W nt L).val = chooseV n W nt L := by
  simp only [tchooseT, val_tfindSome, val_tchooseTest, chooseV]

@[simp] theorem val_tcutT (adj c : List ℕ) (x : ℕ) : (tcutT adj c x).val = cutV adj c x := by
  simp only [tcutT, val_bind, val_tcmaskT, val_tnb, val_tand, val_tlog2, val_tsingle, val_tsd,
    val_tidxOf, val_tshortArc, val_pure, cutV]

theorem pendStep_cases (n l best Y : ℕ) : pendStep n l best Y = Y ∨ pendStep n l best Y = best := by
  unfold pendStep; split <;> simp

theorem pendV_cases (n : ℕ) (nt : List ℕ) (l : ℕ) : pendV n nt l = l ∨ pendV n nt l ∈ nt := by
  unfold pendV
  suffices ∀ b, (b = l ∨ b ∈ nt) → (nt.foldl (pendStep n l) b = l ∨ nt.foldl (pendStep n l) b ∈ nt)
    from this l (Or.inl rfl)
  intro b hb
  exact foldl_inv (pendStep n l) (fun b => b = l ∨ b ∈ nt) nt b hb (fun b hb' Y hY => by
    rcases pendStep_cases n l b Y with h | h
    · rw [h]; exact Or.inr hY
    · rw [h]; exact hb')

theorem chooseV_mem {n W : ℕ} {nt L : List ℕ} {l P : ℕ} (h : chooseV n W nt L = some (l, P)) :
    l ∈ L ∧ (P = l ∨ P ∈ nt) := by
  unfold chooseV at h
  obtain ⟨l', hl', h'⟩ := List.exists_of_findSome?_eq_some h
  unfold chooseTest at h'
  split at h'
  · simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨hl', pendV_cases n nt l'⟩
  · exact absurd h' (by simp)

section Pend

variable {n : ℕ}

theorem cost_tnoTwoT {fam : List ℕ} {Y : ℕ} (hf : VL n fam) (hY : Y < 2 ^ (n + 1)) :
    (tnoTwoT fam Y).cost ≤ 87 * (n + 1) ^ 3 := by
  have e1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  unfold tnoTwoT
  have c1 := cost_tall_le (tnoTwoOut fam Y) (28 * (n + 1) ^ 2) fam (fun A hA => by
    have hA' := hf.2 A hA
    simp only [tnoTwoOut, cost_bind, val_tsubB, cost_pure]
    have i1 := cost_tsubB hA' hY
    have i2 := cost_tall_le (tnoTwoIn Y A) (7 * (n + 1)) fam (fun B hB => by
      have hB' := hf.2 B hB
      simp only [tnoTwoIn, cost_bind, val_tsubB, cost_tand, val_tand, cost_tisZero, cost_pure]
      have := cost_tsubB hB' hY; have := bitLen_le hA'; have := bitLen_le hB'
      have := bitLen_le (and_up (T := B) hA')
      omega)
    have i3 : fam.length * (7 * (n + 1) + 1) ≤ (3 * (7 + 1)) * (n + 1) ^ 2 :=
      loop_le' (d := 1) (by omega) hf.1 (by rw [pow_one])
    omega)
  have c2 : fam.length * (28 * (n + 1) ^ 2 + 1) ≤ (3 * (28 + 1)) * (n + 1) ^ 3 :=
    loop_le' (by omega) hf.1 le_rfl
  omega

theorem cost_tntT {fam : List ℕ} (hf : VL n fam) :
    (cyTfilter (tnoTwoT fam) fam).cost ≤ 264 * (n + 1) ^ 4 := by
  have c1 := cost_cyTfilter_le (tnoTwoT fam) (87 * (n + 1) ^ 3) fam
    (fun Y hY => cost_tnoTwoT hf (hf.2 Y hY))
  have c2 : fam.length * (87 * (n + 1) ^ 3 + 1) ≤ (3 * (87 + 1)) * (n + 1) ^ 4 :=
    loop_le' (by omega) hf.1 le_rfl
  omega

theorem cost_tpopcT {S : ℕ} (hS : S < 2 ^ (n + 1)) : (tpopcT n S).cost ≤ 5 * (n + 1) ^ 2 := by
  simp only [tpopcT, cost_bind, cost_tlength, val_tbitsT]
  have := cost_tbitsT hS; have := length_bitsV_le n S
  have e1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  omega

theorem cost_tpendT {nt : List ℕ} {l : ℕ} (hnt : VL n nt) (hl : l < 2 ^ (n + 1)) :
    (tpendT n nt l).cost ≤ 45 * (n + 1) ^ 3 := by
  unfold tpendT
  have c1 := cost_tfold_le (tpendStep n l) (fun b => b < 2 ^ (n + 1)) (14 * (n + 1) ^ 2) nt
    (fun b hb Y hY => by
      rw [val_tpendStep]
      rcases pendStep_cases n l b Y with h | h <;> rw [h]
      · exact hnt.2 Y hY
      · exact hb)
    (fun b hb Y hY => by
      simp only [tpendStep, cost_bind, val_tsubB, val_tpopcT, cost_pure]
      have := cost_tsubB hl (hnt.2 Y hY); have := cost_tpopcT hb; have := cost_tpopcT (hnt.2 Y hY)
      have e1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
      omega) l hl
  have c2 : nt.length * (14 * (n + 1) ^ 2 + 1) ≤ (3 * (14 + 1)) * (n + 1) ^ 3 :=
    loop_le' (by omega) hnt.1 le_rfl
  omega

theorem pendV_up {nt : List ℕ} {l : ℕ} (hnt : VL n nt) (hl : l < 2 ^ (n + 1)) :
    pendV n nt l < 2 ^ (n + 1) := by
  rcases pendV_cases n nt l with h | h
  · rw [h]; exact hl
  · exact hnt.2 _ h

theorem cost_tchooseT {W : ℕ} {nt L : List ℕ} (hnt : VL n nt) (hL : VL n L)
    (hW : W < 2 ^ (n + 1)) : (tchooseT n W nt L).cost ≤ 147 * (n + 1) ^ 4 := by
  unfold tchooseT
  have c1 := cost_tfindSome_le (tchooseTest n W nt) (48 * (n + 1) ^ 3) L (fun l hl => by
    have hl' := hL.2 l hl
    simp only [tchooseTest, cost_bind, val_tpendT, cost_tand, val_tand, cost_tisZero, cost_pure]
    have := cost_tpendT hnt hl'
    have := bitLen_le (pendV_up hnt hl'); have := bitLen_le hW
    have := bitLen_le (and_up (T := W) (pendV_up hnt hl'))
    have e1 : n + 1 ≤ (n + 1) ^ 3 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ 3 := pw_le (by omega) (by omega)
    omega)
  have c2 : L.length * (48 * (n + 1) ^ 3 + 1) ≤ (3 * (48 + 1)) * (n + 1) ^ 4 :=
    loop_le' (by omega) hL.1 le_rfl
  omega

theorem cost_tcutT {adj c : List ℕ} {x : ℕ} (hb : AdjB n adj) (hc : ∀ y ∈ c, y ≤ n)
    (hL : c.length ≤ n + 1) : (tcutT adj c x).cost ≤ 30 * (n + 1) ^ 2 := by
  have hZ := cmask_up hc
  have hN := and_up (T := cmask c) (hb.nb_up x)
  have hu := log2_le hN
  have c1 := cost_tcmaskT hc hL
  have c2 := cost_tsd hN (single_up hu)
  have c3 := bitLen_le hN
  have c4 := bitLen_le (sd_up (T := 2 ^ (nb adj x &&& cmask c).log2) hN)
  have c5 := bitLen_le (hb.nb_up x)
  have c6 := bitLen_le hZ
  have c7 := cost_tshortArc c
    (min (c.idxOf (nb adj x &&& cmask c).log2)
      (c.idxOf (sd (nb adj x &&& cmask c) (2 ^ (nb adj x &&& cmask c).log2)).log2))
    (max (c.idxOf (nb adj x &&& cmask c).log2)
      (c.idxOf (sd (nb adj x &&& cmask c) (2 ^ (nb adj x &&& cmask c).log2)).log2))
  simp only [tcutT, cost_bind, val_tcmaskT, hb.cost_tnb, val_tnb, cost_tand, val_tand, cost_tlog2,
    val_tlog2, cost_tsingle, val_tsingle, val_tsd, cost_tidxOf, val_tidxOf, cost_pure]
  have e1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  omega

end Pend


end GraphPuzzles.EvenCycles.Algo
