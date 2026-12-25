module

public import GraphPuzzles.EvenCycles.AlgoStepCut3

@[expose] public section

/-!
# Lemma 3.1 step, part 4: computing the parts `B₁, …, B_m`

A part is a record `(M, a, b)`: the vertex set `X = {v ∈ V : bit v of M}` and the darts `a`, `b`
by which it is left (to the previous and to the next part). A list of parts `L` decodes to
`pX I L`, `pA L`, `pB L`; `Inv I L` says that it is a cyclic decomposition (`CycDec`).

* `initParts`: the two parts `X, V ∖ X` of the cut found by `findCut`;
* `candOK I p g`: the inner dart `g` of the part `p` is a bridge separating `a` from `b`:
  `b` is not reached from `a` inside the part without the edge of `g`;
* `refineAt`: splits the part at the bridge (`refine_bridge`);
* `refineLoop`: refines while a bridge is found (fuel `|I|`);
* `parts_spec`: the result is a cyclic decomposition whose parts have no bridges, which is
  what the proof of Lemma 3.1 uses (`hbr'` in `lemma_3_1`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepCut

open GraphPuzzles.EvenCycles Frame Pres

open scoped BigOperators

/-- A part: mask of its vertices, and the two darts leaving it. -/
abbrev Part := ℕ × Dart ℕ × Dart ℕ

/-- The default part. -/
def dfltP : Part := (0, (0, 0), (0, 0))

def pX (I : Inst) (L : List Part) (k : ℕ) : Finset ℕ :=
  (vsI I).filter fun v => (L.getD k dfltP).1.testBit v

def pA (L : List Part) (k : ℕ) : Dart ℕ := (L.getD k dfltP).2.1

def pB (L : List Part) (k : ℕ) : Dart ℕ := (L.getD k dfltP).2.2

/-- The parts form a cyclic decomposition. -/
def Inv (I : Inst) (L : List Part) : Prop :=
  (frameI I).CycDec L.length (pX I L) (pA L) (pB L)

/-! ### The initial decomposition -/

/-- The two parts of the cut found for the pair `d, d'`. -/
def initParts (I : Inst) (d d' : Dart ℕ) : List Part :=
  [(cutY I d d', cutA I (cutY I d d') d, cutA I (cutY I d d') d'),
    (cutY I d d' ^^^ (2 ^ nmI I - 1), mateI I (cutA I (cutY I d d') d'),
      mateI I (cutA I (cutY I d d') d))]

theorem testBit_compl {Y W v : ℕ} (hv : v < W) :
    (Y ^^^ (2 ^ W - 1)).testBit v = !Y.testBit v := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [hv]

theorem inv_initParts {I : Inst} (hI : ValidI I) {d d' : Dart ℕ} (hf : findCut I = some (d, d')) :
    Inv I (initParts I d d') := by
  have h := hI.1
  obtain ⟨hX, hv0, hXv, hc⟩ := findCut_cut h hf
  set Y := cutY I d d'
  set X := cutX I d d'
  set a := cutA I Y d
  set b := cutA I Y d'
  have hcard : 2 ≤ ((frameI I).cut X).card := by
    have h1 := (hI.2.1.2 X hX ⟨_, hv0⟩ hXv).card_pos
    have h2 := hI.2.2.1 X hX
    omega
  have hab : a ≠ b := by
    intro he
    rw [he, Finset.pair_eq_singleton] at hc
    have := Finset.card_le_card hc
    simp at this; omega
  have he : (frameI I).cut X = {a, b} :=
    Finset.eq_of_subset_of_card_le hc (by rw [Finset.card_pair hab]; exact hcard)
  have hD := cycDec_two hX hab he
  have hvs : (frameI I).vs = vsI I := frameI_vs h
  have hmate : (frameI I).mate = mateI I := frameI_mate h
  refine cycDec_congr hD (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
  · have hk' : k < 2 := hk
    interval_cases k
    · simp [pX, initParts, X, cutX]
    · ext v
      simp only [pX, initParts, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, Finset.mem_filter, one_ne_zero, ite_false,
        Finset.mem_sdiff, ← hvs]
      constructor
      · rintro ⟨hv, hb⟩
        rw [testBit_compl (lt_nmI_of_mem (by rw [← hvs]; exact hv))] at hb
        refine ⟨hv, fun hx => ?_⟩
        rw [(mem_cutX.mp hx).2] at hb
        exact Bool.noConfusion hb
      · rintro ⟨hv, hx⟩
        refine ⟨hv, ?_⟩
        rw [testBit_compl (lt_nmI_of_mem (by rw [← hvs]; exact hv))]
        cases hb : Y.testBit v
        · rfl
        · exact absurd (mem_cutX.mpr ⟨by rw [← hvs]; exact hv, hb⟩) hx
  · have hk' : k < 2 := hk
    interval_cases k
    · rfl
    · show _ = (if (1:ℕ) = 0 then a else (frameI I).mate b)
      rw [ite_eq_right one_ne_zero, hmate]; rfl
  · have hk' : k < 2 := hk
    interval_cases k
    · rfl
    · show _ = (if (1:ℕ) = 0 then b else (frameI I).mate a)
      rw [ite_eq_right one_ne_zero, hmate]; rfl

theorem length_initParts (I : Inst) (d d' : Dart ℕ) : (initParts I d d').length = 2 := rfl

/-! ### The bridge test -/

/-- Keep the inner darts of the part `M` (with ends `a`, `b`) outside the edge of `g`. -/
def keepP (M : ℕ) (a b g : Dart ℕ) (e me : Dart ℕ) : Bool :=
  M.testBit e.1 && !(decide (e = a) || decide (e = b) || decide (e = g) || decide (me = g))

theorem keepP_iff {M : ℕ} {a b g e me : Dart ℕ} :
    keepP M a b g e me = true ↔ M.testBit e.1 = true ∧ e ≠ a ∧ e ≠ b ∧ e ≠ g ∧ me ≠ g := by
  simp [keepP, and_assoc]

/-- The vertices reached from `a` inside the part without the edge of `g`. -/
def brY (I : Inst) (p : Part) (g : Dart ℕ) : ℕ :=
  cloV (epairs I (keepP p.1 p.2.1 p.2.2 g)) (nmI I) p.2.1.1

/-- `g` is an inner dart of the part `p` whose edge separates `a` from `b`. -/
def candOK (I : Inst) (p : Part) (g : Dart ℕ) : Bool :=
  p.1.testBit g.1 && !(decide (g = p.2.1)) && !(decide (g = p.2.2)) &&
    !((brY I p g).testBit p.2.2.1)

/-- The candidates: a part index and a dart. -/
def bCands (I : Inst) (L : List Part) : List (ℕ × Dart ℕ) :=
  (List.range L.length).flatMap fun i => (dartsI I).map fun g => (i, g)

theorem mem_bCands {I : Inst} {L : List Part} {i : ℕ} {g : Dart ℕ} :
    (i, g) ∈ bCands I L ↔ i < L.length ∧ g.1 ∈ vsI I := by
  simp only [bCands, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
    ← mem_dartsI]
  constructor
  · rintro ⟨j, hj, g', hg', rfl, rfl⟩; exact ⟨hj, hg'⟩
  · rintro ⟨hi, hg⟩; exact ⟨i, hi, g, hg, rfl, rfl⟩

theorem length_bCands (I : Inst) (L : List Part) :
    (bCands I L).length = L.length * (3 * I.length) := by
  unfold bCands
  rw [List.length_flatMap]
  simp [length_dartsI, List.map_const', List.sum_replicate]

/-- The first bridge. -/
def findBr (I : Inst) (L : List Part) : Option (ℕ × Dart ℕ) :=
  (bCands I L).find? fun c => candOK I (L.getD c.1 dfltP) c.2

/-- Replace the entry `i` by the two entries `y, z`. -/
def splice (L : List Part) (i : ℕ) (y z : Part) : List Part := L.take i ++ y :: z :: L.drop (i + 1)

theorem length_splice {L : List Part} {i : ℕ} (hi : i < L.length) (y z : Part) :
    (splice L i y z).length = L.length + 1 := by
  simp [splice]; omega

theorem getD_splice {L : List Part} {i : ℕ} (hi : i < L.length) (y z : Part) (k : ℕ) :
    (splice L i y z).getD k dfltP = ins i (fun k => L.getD k dfltP) y z k := by
  simp only [splice, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy k i with hk | rfl | hk
  · rw [ins_lt hk, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hk]
  · rw [ins_self, List.getElem?_append_right (by simp)]
    have hl : (L.take k).length = k := by simp; omega
    rw [hl]; simp
  · rcases Nat.lt_or_ge (i + 1) k with hk' | hk'
    · rw [ins_gt hk', List.getElem?_append_right (by simp; omega)]
      have hl : (L.take i).length = i := by simp; omega
      rw [hl]
      obtain ⟨j, rfl⟩ : ∃ j, k = i + 2 + j := ⟨k - (i + 2), by omega⟩
      rw [show i + 2 + j - i = j + 2 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_drop, show i + 1 + j = i + 2 + j - 1 by omega]
    · have : k = i + 1 := by omega
      subst this
      rw [ins_succ, List.getElem?_append_right (by simp)]
      have hl : (L.take i).length = i := by simp; omega
      rw [hl, show i + 1 - i = 1 by omega]; rfl

theorem ins_map {β γ : Type*} (g : β → γ) (i : ℕ) (f : ℕ → β) (y z : β) (k : ℕ) :
    g (ins i f y z k) = ins i (fun k => g (f k)) (g y) (g z) k := by
  unfold ins; split_ifs <;> rfl

/-- The refinement at the bridge `g` of the part `i`. -/
def refineAt (I : Inst) (L : List Part) (i : ℕ) (g : Dart ℕ) : List Part :=
  splice L i ((brY I (L.getD i dfltP) g), (L.getD i dfltP).2.1,
      if (brY I (L.getD i dfltP) g).testBit g.1 then g else mateI I g)
    ((L.getD i dfltP).1 ^^^ ((L.getD i dfltP).1 &&& brY I (L.getD i dfltP) g),
      mateI I (if (brY I (L.getD i dfltP) g).testBit g.1 then g else mateI I g),
      (L.getD i dfltP).2.2)

theorem testBit_sd (M Y v : ℕ) : (M ^^^ (M &&& Y)).testBit v = (M.testBit v && !Y.testBit v) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases M.testBit v <;> cases Y.testBit v <;> rfl

section Part

variable {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) {L : List Part} (hL : Inv I L)
  {i : ℕ} (hi : i < L.length)

include hI hcub hL hi in
/-- The reached set of the bridge test, inside the part. -/
theorem brY_sub (g : Dart ℕ) {x : ℕ} (hx : (brY I (L.getD i dfltP) g).testBit x = true) :
    x ∈ pX I L i := by
  have h := hI.1
  have hP := hL.partHyp hcub hI.2.2.1 hi
  have hvs : (frameI I).vs = vsI I := frameI_vs h
  refine cloV_sub (fun x => x ∈ pX I L i) (hL.memA i hi) ?_ x hx
  have key : ∀ x y, (x, y) ∈ epairs I (keepP (L.getD i dfltP).1 (pA L i) (pB L i) g) →
      x ∈ pX I L i ∧ y ∈ pX I L i := by
    intro x y hxy
    obtain ⟨e, he, hk, hnd, rfl, rfl⟩ := (mem_epairs_iff h).mp hxy
    obtain ⟨hM, hea, heb, -, -⟩ := keepP_iff.mp hk
    have heX : e.1 ∈ pX I L i := Finset.mem_filter.mpr ⟨by rw [← hvs]; exact he, hM⟩
    exact ⟨heX, (hP.inner heX hea heb).1⟩
  rintro x y (hxy | hxy) _
  · exact (key x y hxy).2
  · exact (key y x hxy).1


/-- The reached set as a set of vertices. -/
def brSet (I : Inst) (p : Part) (g : Dart ℕ) : Finset ℕ := (vsI I).filter fun v => (brY I p g).testBit v

include hI hcub hL hi in
theorem brSet_sub (g : Dart ℕ) : brSet I (L.getD i dfltP) g ⊆ pX I L i :=
  fun _ hx => brY_sub hI hcub hL hi g (Finset.mem_filter.mp hx).2

include hL hi in
theorem pA_mem_vs : (pA L i).1 ∈ vsI I := by
  have := hL.memA i hi
  exact (Finset.mem_filter.mp this).1

include hL hi in
theorem brSet_a (g : Dart ℕ) : (pA L i).1 ∈ brSet I (L.getD i dfltP) g :=
  Finset.mem_filter.mpr ⟨pA_mem_vs hL hi, cloV_self⟩

include hI in
theorem brY_closed (p : Part) (g : Dart ℕ) {e : Dart ℕ} (he : e.1 ∈ (frameI I).vs)
    (hk : keepP p.1 p.2.1 p.2.2 g e ((frameI I).mate e) = true) (hnd : (frameI I).mate e ≠ e)
    (hx : (brY I p g).testBit e.1 = true) : (brY I p g).testBit ((frameI I).mate e).1 = true := by
  have hv : p.2.1.1 < nmI I ∨ True := Or.inr trivial
  clear hv
  have hlt : ∀ q ∈ epairs I (keepP p.1 p.2.1 p.2.2 g), q.1 < nmI I ∧ q.2 < nmI I := epairs_lt I _
  -- the start may be any number: `cloV_closed` needs it below the width only for the fixpoint
  by_cases hs : p.2.1.1 < nmI I
  · exact cloV_closed hlt hs (Or.inl ((mem_epairs_iff hI.1).mpr ⟨e, he, hk, hnd, rfl, rfl⟩)) hx
  · -- the start is not below the width: the closure only contains the start
    exfalso
    have hsub := cloV_sub (ps := epairs I (keepP p.1 p.2.1 p.2.2 g)) (W := nmI I) (u := p.2.1.1)
      (fun x => x = p.2.1.1) rfl (fun x y hxy hx => by
        subst hx
        rcases hxy with hxy | hxy
        · exact absurd (hlt _ hxy).1 hs
        · exact absurd (hlt _ hxy).2 hs) e.1 hx
    exact hs (hsub ▸ lt_nmI_of_mem (by rw [← frameI_vs hI.1]; exact he))

include hI in
theorem brY_min (p : Part) (g : Dart ℕ) {S : Finset ℕ} (hS : p.2.1.1 ∈ S)
    (hcl : ∀ e : Dart ℕ, e.1 ∈ (frameI I).vs → keepP p.1 p.2.1 p.2.2 g e ((frameI I).mate e) = true →
      (frameI I).mate e ≠ e → (e.1 ∈ S ↔ ((frameI I).mate e).1 ∈ S)) :
    ∀ x, (brY I p g).testBit x = true → x ∈ S := by
  apply cloV_sub (fun x => x ∈ S) hS
  rintro x y (hxy | hxy)
  · obtain ⟨e, he, hk, hnd, rfl, rfl⟩ := (mem_epairs_iff hI.1).mp hxy
    exact (hcl e he hk hnd).mp
  · obtain ⟨e, he, hk, hnd, rfl, rfl⟩ := (mem_epairs_iff hI.1).mp hxy
    exact (hcl e he hk hnd).mpr

/-- The other end of the bridge dart, chosen in the reached set. -/
def brG (I : Inst) (p : Part) (g : Dart ℕ) : Dart ℕ :=
  if (brY I p g).testBit g.1 then g else mateI I g

theorem candOK_iff {p : Part} {g : Dart ℕ} :
    candOK I p g = true ↔ p.1.testBit g.1 = true ∧ g ≠ p.2.1 ∧ g ≠ p.2.2 ∧
      (brY I p g).testBit p.2.2.1 = false := by
  simp [candOK, and_assoc]

include hI hcub hL hi in
/-- **The open cut of the reached set is the bridge.** -/
theorem openCut_brSet {g : Dart ℕ} (hc : candOK I (L.getD i dfltP) g = true) :
    (frameI I).openCut (brSet I (L.getD i dfltP) g) (pA L i) (pB L i) =
      {brG I (L.getD i dfltP) g} := by
  have h := hI.1
  have hvs : (frameI I).vs = vsI I := frameI_vs h
  have hmate : (frameI I).mate = mateI I := frameI_mate h
  obtain ⟨hgM, hga, hgb, hbY⟩ := candOK_iff.mp hc
  set p := L.getD i dfltP
  set S := brSet I p g
  have hSX : S ⊆ pX I L i := brSet_sub hI hcub hL hi g
  have hsub : (frameI I).openCut S (pA L i) (pB L i) ⊆ {brG I p g} := by
    intro e he
    simp only [openCut, Finset.mem_filter] at he
    obtain ⟨hec, hea, heb⟩ := he
    obtain ⟨heS, hnd, hout⟩ := (mem_cut _).mp hec
    have heX := hSX heS
    have hev : e.1 ∈ (frameI I).vs := by rw [hvs]; exact (Finset.mem_filter.mp heX).1
    have hmv : ((frameI I).mate e).1 ∈ vsI I := by rw [← hvs]; exact (frameI I).mate_vs e hev
    have hg : e = g ∨ (frameI I).mate e = g := by
      by_contra hc'
      push Not at hc'
      have hk : keepP p.1 p.2.1 p.2.2 g e ((frameI I).mate e) = true :=
        keepP_iff.mpr ⟨(Finset.mem_filter.mp heX).2, hea, heb, hc'.1, hc'.2⟩
      exact hout (Finset.mem_filter.mpr ⟨hmv,
        brY_closed hI p g hev hk hnd (Finset.mem_filter.mp heS).2⟩)
    rw [Finset.mem_singleton]
    unfold brG
    rcases hg with rfl | hmg
    · rw [ite_eq_left (Finset.mem_filter.mp heS).2]
    · have hge : e = (frameI I).mate g := by rw [← hmg, (frameI I).mate_mate]
      have hgv : g.1 ∈ vsI I := by rw [← hmg]; exact hmv
      have hgY : (brY I p g).testBit g.1 = false := by
        cases hb : (brY I p g).testBit g.1
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨hgv, hb⟩) (by rw [← hmg]; exact hout)
      rw [ite_eq_right (by simp [hgY]), ← hmate, hge]
  have hne : ((frameI I).openCut S (pA L i) (pB L i)).Nonempty := by
    refine hL.open_conn hI.2.1 hI.2.2.1 hi hSX ⟨_, brSet_a hL hi g⟩ (fun he => ?_)
    have hb := hL.memB i hi
    rw [← he] at hb
    have h2 : (brY I p g).testBit p.2.2.1 = true := (Finset.mem_filter.mp hb).2
    rw [h2] at hbY
    exact Bool.noConfusion hbY
  rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
  · rw [h0] at hne; exact absurd hne Finset.not_nonempty_empty
  · exact h1

include hI hcub hL hi in
/-- **Refinement keeps a cyclic decomposition.** -/
theorem inv_refineAt {g : Dart ℕ} (hc : candOK I (L.getD i dfltP) g = true) :
    Inv I (refineAt I L i g) := by
  have h := hI.1
  have hmate : (frameI I).mate = mateI I := frameI_mate h
  obtain ⟨-, -, -, hbY⟩ := candOK_iff.mp hc
  set p := L.getD i dfltP
  have hS := brSet_sub hI hcub hL hi g
  have hb : (pB L i).1 ∉ brSet I p g := fun hb => by
    have h2 : (brY I p g).testBit p.2.2.1 = true := (Finset.mem_filter.mp hb).2
    rw [h2] at hbY; exact Bool.noConfusion hbY
  have hD := refine_bridge hL hi hS (openCut_brSet hI hcub hL hi hc) (brSet_a hL hi g) hb
  unfold Inv
  rw [refineAt, length_splice hi]
  refine cycDec_congr hD (fun k _ => ?_) (fun k _ => ?_) (fun k _ => ?_)
  · simp only [pX]
    rw [getD_splice hi, ins_map (fun q : Part => (vsI I).filter fun v => q.1.testBit v)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, brSet, testBit_sd, Bool.and_eq_true,
      Bool.not_eq_true']
    constructor
    · rintro ⟨hv, h1, h2⟩; exact ⟨⟨hv, h1⟩, fun h' => by rw [h'.2] at h2; exact Bool.noConfusion h2⟩
    · rintro ⟨⟨hv, h1⟩, h2⟩
      refine ⟨hv, h1, ?_⟩
      cases hb' : (brY I p g).testBit v
      · rfl
      · exact absurd ⟨hv, hb'⟩ h2
  · simp only [pA]
    rw [getD_splice hi, ins_map (fun q : Part => q.2.1)]
    simp only [brG, hmate]; rfl
  · simp only [pB]
    rw [getD_splice hi, ins_map (fun q : Part => q.2.2)]
    simp only [brG]; rfl

include hI hcub hL hi in
/-- A bridge separating `a` from `b` passes the test. -/
theorem cand_of_bridge {Y : Finset ℕ} (hY : Y ⊆ pX I L i) {g : Dart ℕ}
    (hg : (frameI I).openCut Y (pA L i) (pB L i) = {g}) (ha : (pA L i).1 ∈ Y)
    (hb : (pB L i).1 ∉ Y) : candOK I (L.getD i dfltP) g = true := by
  have h := hI.1
  have hvs : (frameI I).vs = vsI I := frameI_vs h
  have hP := hL.partHyp hcub hI.2.2.1 hi
  obtain ⟨hgY, -, -, -, hga, hgb, -, -⟩ := bridge_facts hL hi hY hg
  have hmemo : ∀ e, e ∈ (frameI I).openCut Y (pA L i) (pB L i) → e = g := by
    intro e he; rw [hg] at he; exact Finset.mem_singleton.mp he
  refine candOK_iff.mpr ⟨(Finset.mem_filter.mp (hY hgY)).2, hga, hgb, ?_⟩
  have hmin := brY_min hI (L.getD i dfltP) g (S := Y) ha (by
    intro e he hk hnd
    obtain ⟨hM, hea, heb, heg, hmg⟩ := keepP_iff.mp hk
    have heX : e.1 ∈ pX I L i := Finset.mem_filter.mpr ⟨by rw [← hvs]; exact he, hM⟩
    have hin := hP.inner heX hea heb
    constructor
    · intro heY
      by_contra hc
      exact heg (hmemo e (Finset.mem_filter.mpr ⟨(mem_cut _).mpr ⟨heY, hnd, hc⟩, hea, heb⟩))
    · intro hmY
      by_contra hc
      have : (frameI I).mate e ∈ (frameI I).cut Y :=
        (mem_cut _).mpr ⟨hmY, (frameI I).mate_ne_self_of_mate hnd,
          by rw [(frameI I).mate_mate]; exact hc⟩
      exact hmg (hmemo _ (Finset.mem_filter.mpr ⟨this, hin.2.1, hin.2.2.1⟩)))
  cases hbb : (brY I (L.getD i dfltP) g).testBit (L.getD i dfltP).2.2.1
  · rfl
  · exact absurd (hmin _ hbb) hb

end Part

theorem findBr_some {I : Inst} {L : List Part} {i : ℕ} {g : Dart ℕ}
    (hf : findBr I L = some (i, g)) : i < L.length ∧ candOK I (L.getD i dfltP) g = true := by
  unfold findBr at hf
  exact ⟨(mem_bCands.mp (List.mem_of_find?_eq_some hf)).1, by simpa using List.find?_some hf⟩

/-- **No bridge is found: the parts are bridgeless.** -/
theorem noBridge {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) {L : List Part}
    (hL : Inv I L) (hn : findBr I L = none) :
    ∀ k < L.length, ∀ Y ⊆ pX I L k, ((frameI I).openCut Y (pA L k) (pB L k)).card ≠ 1 := by
  intro k hk Y hY h1
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h1
  have hvs : (frameI I).vs = vsI I := frameI_vs hI.1
  have key : ∀ (Z : Finset ℕ) (g' : Dart ℕ), Z ⊆ pX I L k →
      (frameI I).openCut Z (pA L k) (pB L k) = {g'} → (pA L k).1 ∈ Z → (pB L k).1 ∉ Z → False := by
    intro Z g' hZ hg' ha hb
    have hc := cand_of_bridge hI hcub hL hk hZ hg' ha hb
    obtain ⟨hgZ, -⟩ := bridge_facts hL hk hZ hg'
    have hmem : (k, g') ∈ bCands I L :=
      mem_bCands.mpr ⟨hk, (Finset.mem_filter.mp (hZ hgZ)).1⟩
    unfold findBr at hn
    rw [List.find?_eq_none] at hn
    exact hn _ hmem (by simpa using hc)
  rcases bridge_cases hL hI.2.2.1 hk hY hg with ⟨ha, hb⟩ | ⟨hg', ha, hb⟩
  · exact key Y g hY hg ha hb
  · exact key _ _ Finset.sdiff_subset hg' ha hb

/-! ### The loop -/

/-- **Refine while a part has a bridge** (fuel `f`). -/
def refineLoop (I : Inst) : ℕ → List Part → List Part
  | 0, L => L
  | f + 1, L =>
    match findBr I L with
    | none => L
    | some c => refineLoop I f (refineAt I L c.1 c.2)

theorem length_refineAt {I : Inst} {L : List Part} {i : ℕ} (hi : i < L.length) (g : Dart ℕ) :
    (refineAt I L i g).length = L.length + 1 := length_splice hi _ _

theorem refineLoop_spec {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic) :
    ∀ f L, Inv I L → Inv I (refineLoop I f L) ∧
      (findBr I (refineLoop I f L) = none ∨ L.length + f ≤ (refineLoop I f L).length) := by
  intro f
  induction f with
  | zero => intro L hL; exact ⟨hL, Or.inr (by simp [refineLoop])⟩
  | succ f ih =>
    intro L hL
    cases hf : findBr I L with
    | none => simp only [refineLoop, hf]; exact ⟨hL, Or.inl trivial⟩
    | some c =>
      obtain ⟨i, g⟩ := c
      simp only [refineLoop, hf]
      obtain ⟨hi, hc⟩ := findBr_some hf
      have hL' := inv_refineAt hI hcub hL hi hc
      obtain ⟨h1, h2⟩ := ih _ hL'
      refine ⟨h1, h2.imp_right fun h' => ?_⟩
      rw [length_refineAt hi] at h'
      omega

/-- **The parts of Lemma 3.1.** -/
def cutParts (I : Inst) : List Part :=
  match findCut I with
  | none => []
  | some (d, d') => refineLoop I I.length (initParts I d d')

/-- **Specification of the parts**: a cyclic decomposition along `2`-edge cuts whose parts
have no bridges. -/
theorem cutParts_spec {I : Inst} (hI : ValidI I) (hcub : (frameI I).Cubic)
    (h3 : ¬ (frameI I).ThreeEC) :
    Inv I (cutParts I) ∧ ∀ k < (cutParts I).length, ∀ Y ⊆ pX I (cutParts I) k,
      ((frameI I).openCut Y (pA (cutParts I) k) (pB (cutParts I) k)).card ≠ 1 := by
  obtain ⟨⟨d, d'⟩, hf⟩ := Option.isSome_iff_exists.mp ((findCut_isSome_iff hI.1).mpr h3)
  unfold cutParts
  rw [hf]
  obtain ⟨hinv, hor⟩ := refineLoop_spec hI hcub I.length _ (inv_initParts hI hf)
  refine ⟨hinv, ?_⟩
  rcases hor with hn | hlen
  · exact noBridge hI hcub hinv hn
  · exfalso
    have hm := hinv.m_le
    rw [frameI_vs hI.1, card_vsI hI.1.nodup] at hm
    rw [length_initParts] at hlen
    omega

end GraphPuzzles.EvenCycles.Algo.StepCut
