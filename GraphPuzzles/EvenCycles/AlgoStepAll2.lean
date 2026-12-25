module

public import GraphPuzzles.EvenCycles.AlgoStepAll1
public import GraphPuzzles.EvenCycles.AlgoRec3
public import GraphPuzzles.EvenCycles.AlgoCDC9

@[expose] public section

/-!
# Theorem 1.3, step `allMk`, part 2: the program (pure layer)

The values computed by the step program of the case "cubic, `3`-edge-connected, every edge
marked" (`CaseAll`), as pure functions on the records of an instance:

* `cdsV I` — the *canonical darts* `d` (those with `d.1 < (mate d).1`), one for each edge of
  the cubic graph `K`, in the order of the records; edge `e` of `K` is `(cdsV I)[e]`;
* `esV I cds` — the encoding of `K`: the pair of the record positions of the ends of each
  canonical dart (input of Lemma 7.2, `cdcT`);
* `eidV` — the edge of `K` of a dart; `nextV` — the walk along a circuit given by its mask
  (`gNext` of `AlgoStepAll1`); `tourV` — the walk from the canonical dart of the least edge;
* `segV` — the steps of the lifted cycle along one edge (the mark path, signs fixed relative
  to the canonical dart: the digon at `ν` of the canonical dart carries the exchange bit `β`,
  the role `ρ` of the circuit at the edge selects the path), then the triangle edge;
* `cycV` — the lifted cycle; `rhsV` — the odd lifted cycles for `β = 0`; `colsV` — the
  incidence columns of the cycles-graph `Γ`; `solV` — a set `J` with boundary `rhsV` (Gaussian
  elimination over `F₂`); `outV` — the output.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Pres

open scoped BigOperators

/-! ### Definitions -/

/-- The darts of the records, in order. -/
def dartsV (I : Inst) : List (Dart ℕ) := I.flatMap fun r => [(r.v, 0), (r.v, 1), (r.v, 2)]

/-- A dart is *canonical* if its vertex name is smaller than the name at the other end. -/
def canonV (I : Inst) (d : Dart ℕ) : Bool := decide (d.1 < (mateI I d).1)

/-- The canonical dart of the edge of `d`. -/
def repV (I : Inst) (d : Dart ℕ) : Dart ℕ := if canonV I d then d else mateI I d

/-- The canonical darts: the edges of `K`. -/
def cdsV (I : Inst) : List (Dart ℕ) := (dartsV I).filter (canonV I)

/-- The position of the record of a vertex. -/
def posV (I : Inst) (v : ℕ) : ℕ := (I.map VR.v).idxOf v

/-- **The encoding of `K`**: the record positions of the two ends of each edge. -/
def esV (I : Inst) (cds : List (Dart ℕ)) : List (ℕ × ℕ) :=
  cds.map fun d => (posV I d.1, posV I (mateI I d).1)

/-- The edge of `K` of a dart. -/
def eidV (I : Inst) (cds : List (Dart ℕ)) (d : Dart ℕ) : ℕ := cds.idxOf (repV I d)

/-- The next entering dart of the walk along the circuit with mask `M`. -/
def nextV (I : Inst) (cds : List (Dart ℕ)) (M : ℕ) (d : Dart ℕ) : Dart ℕ :=
  if M.testBit (eidV I cds ((mateI I d).1, (mateI I d).2 + 1)) then
    ((mateI I d).1, (mateI I d).2 + 1)
  else ((mateI I d).1, (mateI I d).2 + 2)

/-- The walk of length `k` from `d`. -/
def walkV (I : Inst) (cds : List (Dart ℕ)) (M : ℕ) : ℕ → Dart ℕ → List (Dart ℕ)
  | 0, _ => []
  | k + 1, d => d :: walkV I cds M k (nextV I cds M d)

/-- The edges of a circuit mask. -/
def edgeListV (m M : ℕ) : List ℕ := (List.range m).filter fun e => M.testBit e

/-- The first dart of the walk: the canonical dart of the least edge. -/
def startV (cds : List (Dart ℕ)) (M : ℕ) : Dart ℕ :=
  cds.getD ((edgeListV cds.length M).headD 0) (0, 0)

/-- **The walk around the circuit with mask `M`**, one entering dart per edge. -/
def tourV (I : Inst) (cds : List (Dart ℕ)) (M : ℕ) : List (Dart ℕ) :=
  walkV I cds M (edgeListV cds.length M).length (startV cds M)

/-- The role of the circuit `j` at the edge `e`: `0` for the first circuit through `e`. -/
def roleV (ms : List ℕ) (j e : ℕ) : F₂ := if ms.findIdx (fun M => M.testBit e) = j then 0 else 1

/-- The steps of the lifted cycle `j` along the edge entered by `d`, with the exchange bits
`c` and the sign `t` of the triangle edge at the far end: the path through the mark (the
digon at `ν` of the canonical dart carries the bit `β`, the role `ρ` of the circuit selects
the path), then the triangle edge. -/
def segW (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) (d : Dart ℕ) (t : F₂) :
    List (ℕ × F₂) :=
  if kpI I d = 0 then
    (if canonV I d then
      [(nuI I d, bitF (c.testBit (eidV I cds d)) + roleV ms j (eidV I cds d)),
        (midI I d, roleV ms j (eidV I cds d)), (nuI I (mateI I d), t)]
     else
      [(nuI I d, roleV ms j (eidV I cds d)),
        (midI I d, bitF (c.testBit (eidV I cds d)) + roleV ms j (eidV I cds d)),
        (nuI I (mateI I d), t)])
  else
    [(nuI I d, epI I (repV I d) + bitF (c.testBit (eidV I cds d)) + roleV ms j (eidV I cds d)),
      (nuI I (mateI I d), t)]

/-- The sign of the triangle edge at the far end of the edge entered by `d`. -/
def triV (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (j : ℕ) (d : Dart ℕ) : F₂ :=
  tauI I (mateI I d).1 (-((mateI I d).2 + (nextV I cds (ms.getD j 0) d).2))

/-- **The steps of the lifted cycle `j` along the edge entered by `d`.** -/
def segV (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) (d : Dart ℕ) :
    List (ℕ × F₂) :=
  segW I cds ms c j d (triV I cds ms j d)

/-- **The lifted cycle `j`**, with the exchange bits `c`. -/
def cycV (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) (c j : ℕ) : List (ℕ × F₂) :=
  (tourV I cds (ms.getD j 0)).flatMap (segV I cds ms c j)

/-- The parity of a step list. -/
def parV (l : List (ℕ × F₂)) : F₂ := (l.map Prod.snd).sum

/-- The odd lifted cycles before the exchanges. -/
def rhsV (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) : ℕ :=
  maskOf ((List.range ms.length).filter fun j => parV (cycV I cds ms 0 j) == 1)

/-- The columns of the cycles-graph `Γ`: for each edge of `K`, the circuits through it. -/
def colsV (ms : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).map fun e => maskOf ((List.range ms.length).filter fun j => (ms.getD j 0).testBit e)

/-- The exchange bits: a set of edges of `Γ` whose boundary is the set of odd lifted cycles. -/
def solV (I : Inst) (cds : List (Dart ℕ)) (ms : List ℕ) : ℕ :=
  ((solveF2 (colsV ms cds.length) (rhsV I cds ms)).val).getD 0

/-- The circuit masks of the cycle double cover of `K` (Lemma 7.2). -/
def msV (I : Inst) : List ℕ := (cdcT (esV I (cdsV I)) I.length).val

/-- **The output of the step**: the lifted cycles after the exchanges. -/
def outV (I : Inst) : Out :=
  (List.range (msV I).length).map (cycV I (cdsV I) (msV I) (solV I (cdsV I) (msV I)))

/-! ### Darts, canonical darts and positions -/

section Basic

variable {I : Inst}

theorem mem_dartsV {d : Dart ℕ} : d ∈ dartsV I ↔ d.1 ∈ vsI I := by
  obtain ⟨v, i⟩ := d
  simp only [dartsV, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    mem_vsI]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.symm
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    fin_cases i <;> simp

theorem dartsV_nodup (hnd : (I.map VR.v).Nodup) : (dartsV I).Nodup := by
  unfold dartsV
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => by simp, ?_⟩
  have : (I.map VR.v).Pairwise (· ≠ ·) := hnd
  rw [List.pairwise_map] at this
  refine this.imp fun {a b} hab => ?_
  rw [Function.onFun, List.disjoint_left]
  intro x hx hx'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
  apply hab
  have h1 : x.1 = a.v := by rcases hx with rfl | rfl | rfl <;> rfl
  have h2 : x.1 = b.v := by rcases hx' with rfl | rfl | rfl <;> rfl
  rw [← h1, ← h2]

theorem posV_lt {v : ℕ} (hv : v ∈ vsI I) : posV I v < I.length := by
  have : v ∈ I.map VR.v := by simpa [vsI] using hv
  have := List.idxOf_lt_length_of_mem this
  simpa [posV] using this

theorem getElem_posV {v : ℕ} (hv : v ∈ vsI I) : (I[posV I v]'(posV_lt hv)).v = v := by
  have hm : v ∈ I.map VR.v := by simpa [vsI] using hv
  have h := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
  rw [List.getElem_map] at h
  exact h

theorem posV_getElem (hnd : (I.map VR.v).Nodup) (p : ℕ) (hp : p < I.length) :
    posV I (I[p]'hp).v = p := by
  have := List.Nodup.idxOf_getElem hnd p (by simpa using hp)
  simpa [posV] using this

theorem getElem_mem_vsI (p : ℕ) (hp : p < I.length) : (I[p]'hp).v ∈ vsI I :=
  mem_vsI.mpr ⟨_, List.getElem_mem hp, rfl⟩

theorem posV_inj {v w : ℕ} (hv : v ∈ vsI I) (hw : w ∈ vsI I) (h : posV I v = posV I w) :
    v = w := by
  rw [← getElem_posV hv, ← getElem_posV hw]
  simp only [h]

variable (hF : FrameOK I) (hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d)
include hF hc

theorem mate_ne_fst {d : Dart ℕ} (hd : d.1 ∈ vsI I) : (mateI I d).1 ≠ d.1 :=
  hF.loopless d hd (hc d hd)

omit hc in
theorem mate_active {d : Dart ℕ} (hd : d.1 ∈ vsI I) : (mateI I d).1 ∈ vsI I := hF.mate_vs d hd

theorem canonV_mate {d : Dart ℕ} (hd : d.1 ∈ vsI I) :
    canonV I (mateI I d) = !canonV I d := by
  have h1 := mate_ne_fst hF hc hd
  simp only [canonV, hF.mate_mate]
  by_cases h : d.1 < (mateI I d).1
  · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not, not_lt]; omega
  · simp only [h, decide_false, Bool.not_false, decide_eq_true_eq]; omega

omit hF hc in
theorem repV_cases {d : Dart ℕ} : repV I d = d ∨ repV I d = mateI I d := by
  unfold repV; split <;> simp

theorem repV_mate {d : Dart ℕ} (hd : d.1 ∈ vsI I) : repV I (mateI I d) = repV I d := by
  unfold repV
  rw [canonV_mate hF hc hd, hF.mate_mate]
  cases canonV I d <;> rfl

theorem canonV_repV {d : Dart ℕ} (hd : d.1 ∈ vsI I) : canonV I (repV I d) = true := by
  unfold repV
  by_cases h : canonV I d = true
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h, canonV_mate hF hc hd]; simpa using h

omit hc in
theorem repV_active {d : Dart ℕ} (hd : d.1 ∈ vsI I) : (repV I d).1 ∈ vsI I := by
  unfold repV; split
  · exact hd
  · exact mate_active hF hd

omit hF hc in
theorem mem_cdsV {d : Dart ℕ} : d ∈ cdsV I ↔ d.1 ∈ vsI I ∧ canonV I d = true := by
  simp [cdsV, mem_dartsV]

theorem repV_mem {d : Dart ℕ} (hd : d.1 ∈ vsI I) : repV I d ∈ cdsV I :=
  mem_cdsV.mpr ⟨repV_active hF hd, canonV_repV hF hc hd⟩

omit hF hc in
theorem repV_of_canon {d : Dart ℕ} (h : canonV I d = true) : repV I d = d := by
  simp [repV, h]

theorem repV_eq_iff {d d' : Dart ℕ} (hd : d.1 ∈ vsI I) (hd' : d'.1 ∈ vsI I) :
    repV I d = repV I d' ↔ d' = d ∨ d' = mateI I d := by
  constructor
  · intro h
    rcases repV_cases (I := I) (d := d) with h1 | h1 <;>
      rcases repV_cases (I := I) (d := d') with h2 | h2
    · left; rw [← h2, ← h, h1]
    · right; rw [h1] at h; rw [h, h2, hF.mate_mate]
    · right; rw [← h2, ← h, h1]
    · left; rw [h1, h2] at h; exact hF.mate_mate d' ▸ hF.mate_mate d ▸ congrArg (mateI I) h.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (repV_mate hF hc hd).symm

omit hc in
theorem cdsV_nodup : (cdsV I).Nodup := (dartsV_nodup hF.nodup).filter _

theorem eidV_lt {d : Dart ℕ} (hd : d.1 ∈ vsI I) : eidV I (cdsV I) d < (cdsV I).length :=
  List.idxOf_lt_length_of_mem (repV_mem hF hc hd)

theorem getElem_eidV {d : Dart ℕ} (hd : d.1 ∈ vsI I) :
    (cdsV I)[eidV I (cdsV I) d]'(eidV_lt hF hc hd) = repV I d :=
  List.getElem_idxOf (eidV_lt hF hc hd)

omit hc in
theorem eidV_getElem (e : ℕ) (he : e < (cdsV I).length) :
    eidV I (cdsV I) ((cdsV I)[e]) = e := by
  have hmem := mem_cdsV.mp (List.getElem_mem he)
  unfold eidV
  rw [repV_of_canon hmem.2]
  exact List.Nodup.idxOf_getElem (cdsV_nodup hF) e he

theorem eidV_mate {d : Dart ℕ} (hd : d.1 ∈ vsI I) :
    eidV I (cdsV I) (mateI I d) = eidV I (cdsV I) d := by
  unfold eidV; rw [repV_mate hF hc hd]

theorem eidV_eq_iff {d d' : Dart ℕ} (hd : d.1 ∈ vsI I) (hd' : d'.1 ∈ vsI I) :
    eidV I (cdsV I) d = eidV I (cdsV I) d' ↔ d' = d ∨ d' = mateI I d := by
  rw [← repV_eq_iff hF hc hd hd']
  constructor
  · intro h
    rw [← getElem_eidV hF hc hd, ← getElem_eidV hF hc hd']
    simp only [h]
  · intro h; unfold eidV; rw [h]

end Basic

end GraphPuzzles.EvenCycles.Algo.StepAll
