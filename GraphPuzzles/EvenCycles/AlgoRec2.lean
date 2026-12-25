module

public import GraphPuzzles.EvenCycles.AlgoRec1
public import GraphPuzzles.EvenCycles.Thm22

@[expose] public section

/-!
# Theorem 1.3: the encoding of the instances of the recursion

The recursion of §7 works on signed marked line graphs over connected bridgeless frames
(Definition 2.1, the model `Frame`/`Pres` of the existential proof) whose marks have one or
two digons (`Pres.HH`), and whose vertices have degree `2` or `3`. An instance is encoded as
first-order data, a list of *vertex records* `VR`:

* `v` — the vertex (a natural number);
* `d0, d1, d2` — the records `DR` of its three darts: the mate dart `(mv, mi)` (equal to the
  dart itself for the dangling dart of a vertex of degree `2`), the mark bit `mk`, and the
  presentation data `nu` (`ν`, the name of the incidence vertex), `mu` (`μ`, the middle vertex
  of a mark of parity `0`), `kp` (parity of the mark), `ep` (`ε`, sign of the half digon of a
  mark of parity `1`);
* `t0, t1, t2` — `τ v i`, the sign of the edge of the triangle `T_v` opposite to dart `i`.

`frameI I`, `presI I` decode an instance into the existing types (`frameI` is the empty frame
if the data are not a frame), `HHI I` is its signed graph, `ValidI I` collects the hypotheses
of Theorem 2.2 / Lemma 2.4 (connected, bridgeless, well-formed presentation, parity `0`).
An output is a list of cycles, each the step list (`(vertex name, sign of the next edge)`) of
an `SCycle ℕ`; `GoodI I o` says that it is an even-cycle decomposition of `HHI I`.
The measure is `μI I = |V| + |V₃|` (vertices plus vertices of degree `3`), and `nmI I` is a
bound on all numbers occurring in the records.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles Pres

open scoped BigOperators

/-- The record of a dart. -/
structure DR where
  mv : ℕ
  mi : Fin 3
  mark : Bool
  nu : ℕ
  mu : ℕ
  kp : F₂
  ep : F₂
deriving DecidableEq

/-- The record of a vertex: its number, the records of its three darts and the signs of its
triangle. -/
structure VR where
  v : ℕ
  d0 : DR
  d1 : DR
  d2 : DR
  t0 : F₂
  t1 : F₂
  t2 : F₂
deriving DecidableEq

/-- An instance of the recursion. -/
abbrev Inst := List VR

/-- An output: a list of cycles, each given by its steps. -/
abbrev Out := List (List (ℕ × F₂))

namespace VR

/-- The record of dart `i`. -/
def dr (r : VR) (i : Fin 3) : DR :=
  match i with
  | ⟨0, _⟩ => r.d0
  | ⟨1, _⟩ => r.d1
  | _ => r.d2

/-- The sign `τ v i`. -/
def tau (r : VR) (i : Fin 3) : F₂ :=
  match i with
  | ⟨0, _⟩ => r.t0
  | ⟨1, _⟩ => r.t1
  | _ => r.t2

@[simp] theorem dr_zero (r : VR) : r.dr 0 = r.d0 := rfl
@[simp] theorem dr_one (r : VR) : r.dr 1 = r.d1 := rfl
@[simp] theorem dr_two (r : VR) : r.dr 2 = r.d2 := rfl
@[simp] theorem tau_zero (r : VR) : r.tau 0 = r.t0 := rfl
@[simp] theorem tau_one (r : VR) : r.tau 1 = r.t1 := rfl
@[simp] theorem tau_two (r : VR) : r.tau 2 = r.t2 := rfl

/-- The largest number occurring in a dart record, plus one. -/
def drMax (d : DR) : ℕ := max (d.mv + 1) (max (d.nu + 1) (d.mu + 1))

/-- The largest number occurring in a vertex record, plus one. -/
def recMax (r : VR) : ℕ := max (r.v + 1) (max (drMax r.d0) (max (drMax r.d1) (drMax r.d2)))

end VR

/-! ### Decoding -/

/-- The record of vertex `v`. -/
def look (I : Inst) (v : ℕ) : Option VR := I.find? fun r => r.v == v

/-- The active vertices. -/
def vsI (I : Inst) : Finset ℕ := (I.map VR.v).toFinset

/-- The mate of a dart (a dart of an inactive vertex is its own mate). -/
def mateI (I : Inst) (d : Dart ℕ) : Dart ℕ :=
  match look I d.1 with
  | some r => ((r.dr d.2).mv, (r.dr d.2).mi)
  | none => d

/-- The mark bit of a dart. -/
def mkI (I : Inst) (d : Dart ℕ) : Bool :=
  match look I d.1 with
  | some r => (r.dr d.2).mark
  | none => false

/-- The presentation data. -/
def nuI (I : Inst) (d : Dart ℕ) : ℕ :=
  match look I d.1 with
  | some r => (r.dr d.2).nu
  | none => 0

def midI (I : Inst) (d : Dart ℕ) : ℕ :=
  match look I d.1 with
  | some r => (r.dr d.2).mu
  | none => 0

def kpI (I : Inst) (d : Dart ℕ) : F₂ :=
  match look I d.1 with
  | some r => (r.dr d.2).kp
  | none => 0

def epI (I : Inst) (d : Dart ℕ) : F₂ :=
  match look I d.1 with
  | some r => (r.dr d.2).ep
  | none => 0

def tauI (I : Inst) (v : ℕ) (i : Fin 3) : F₂ :=
  match look I v with
  | some r => r.tau i
  | none => 0

/-- The decoded data form a frame (the axioms of `Frame`), and vertices are listed once. -/
structure FrameOK (I : Inst) : Prop where
  nodup : (I.map VR.v).Nodup
  mate_mate : ∀ d, mateI I (mateI I d) = d
  mate_vs : ∀ d : Dart ℕ, d.1 ∈ vsI I → (mateI I d).1 ∈ vsI I
  loopless : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d → (mateI I d).1 ≠ d.1
  one_dangling : ∀ v ∈ vsI I, ∀ i j : Fin 3, mateI I (v, i) = (v, i) →
    mateI I (v, j) = (v, j) → i = j
  mkd_mate : ∀ d, mkI I (mateI I d) = mkI I d
  mkd_dangling : ∀ d, mkI I d = true → mateI I d ≠ d

/-- The frame of a well-formed instance. -/
def mkFrame (I : Inst) (h : FrameOK I) : Frame ℕ where
  vs := vsI I
  mate := mateI I
  mate_mate := h.mate_mate
  mate_vs := h.mate_vs
  loopless := h.loopless
  one_dangling := h.one_dangling
  mkd := mkI I
  mkd_mate := h.mkd_mate
  mkd_dangling := h.mkd_dangling

/-- The empty frame. -/
def emptyFrame : Frame ℕ where
  vs := ∅
  mate := id
  mate_mate _ := rfl
  mate_vs _ h := absurd h (Finset.notMem_empty _)
  loopless _ h := absurd h (Finset.notMem_empty _)
  one_dangling _ h := absurd h (Finset.notMem_empty _)
  mkd _ := false
  mkd_mate _ := rfl
  mkd_dangling _ h := absurd h (by simp)

open Classical in
/-- **The frame of an instance** (the empty frame if the data are not a frame). -/
noncomputable def frameI (I : Inst) : Frame ℕ := if h : FrameOK I then mkFrame I h else emptyFrame

/-- **The presentation of an instance.** -/
def presI (I : Inst) : Pres ℕ ℕ := ⟨nuI I, midI I, tauI I, kpI I, epI I⟩

/-- **The signed marked line graph of an instance.** -/
noncomputable def HHI (I : Inst) : SGraph ℕ := HH (frameI I) (presI I)

theorem frameI_eq {I : Inst} (h : FrameOK I) : frameI I = mkFrame I h := by
  unfold frameI; rw [dite_eq_left h]

theorem frameI_vs {I : Inst} (h : FrameOK I) : (frameI I).vs = vsI I := by
  rw [frameI_eq h]; rfl

theorem frameI_mate {I : Inst} (h : FrameOK I) : (frameI I).mate = mateI I := by
  rw [frameI_eq h]; rfl

theorem frameI_mkd {I : Inst} (h : FrameOK I) : (frameI I).mkd = mkI I := by
  rw [frameI_eq h]; rfl

/-- **The hypotheses of Theorem 2.2 / Lemma 2.4** for an instance. -/
def ValidI (I : Inst) : Prop :=
  FrameOK I ∧ (frameI I).Connected ∧ (frameI I).Bridgeless ∧ WF (frameI I) (presI I) ∧
    sgn (HHI I) = 0

/-- **Correct output**: the step lists of an even-cycle decomposition of `HHI I`. -/
def GoodI (I : Inst) (o : Out) : Prop :=
  ∃ cs : List (SCycle ℕ), cs.map SCycle.steps = o ∧ IsECD (HHI I) cs

/-- **The measure** `|V| + |V₃|`. -/
noncomputable def μI (I : Inst) : ℕ := (frameI I).vs.card + (frameI I).deg3.card

/-- **The name bound**: one more than every number occurring in the records. -/
def nmI (I : Inst) : ℕ := I.foldr (fun r acc => max r.recMax acc) 0

/-! ### Basic facts -/

theorem mem_vsI {I : Inst} {v : ℕ} : v ∈ vsI I ↔ ∃ r ∈ I, r.v = v := by
  simp [vsI]

theorem look_eq_some {I : Inst} (hnd : (I.map VR.v).Nodup) {v : ℕ} {r : VR} :
    look I v = some r ↔ r ∈ I ∧ r.v = v := by
  induction I with
  | nil => simp [look]
  | cons a I ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [look, List.find?_cons, List.mem_cons] at ih ⊢
    by_cases ha : a.v = v
    · simp only [ha, beq_self_eq_true, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl, ha⟩
      · rintro ⟨h | h, hv⟩
        · exact h.symm
        · exact absurd ⟨r, h, hv.trans ha.symm⟩ hnd.1
    · have hb : (a.v == v) = false := by simpa using ha
      simp only [hb]
      rw [ih hnd.2]
      constructor
      · rintro ⟨h, hv⟩; exact ⟨Or.inr h, hv⟩
      · rintro ⟨h | h, hv⟩
        · subst h; exact absurd hv ha
        · exact ⟨h, hv⟩

theorem look_eq_none {I : Inst} {v : ℕ} : look I v = none ↔ v ∉ vsI I := by
  simp only [look, List.find?_eq_none, beq_iff_eq, mem_vsI, not_exists, not_and]

theorem exists_look {I : Inst} {v : ℕ} (hv : v ∈ vsI I) : ∃ r, look I v = some r ∧ r ∈ I ∧ r.v = v := by
  cases h : look I v with
  | none => exact absurd (look_eq_none.mp h) (not_not.mpr hv)
  | some r =>
    refine ⟨r, rfl, ?_⟩
    have := List.find?_some h
    refine ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

theorem card_vsI {I : Inst} (hnd : (I.map VR.v).Nodup) : (vsI I).card = I.length := by
  rw [vsI, List.toFinset_card_of_nodup hnd, List.length_map]

theorem μI_le {I : Inst} : μI I ≤ 2 * (frameI I).vs.card := by
  have : (frameI I).deg3.card ≤ (frameI I).vs.card := Finset.card_filter_le _ _
  unfold μI; omega

theorem vs_card_le_μI (I : Inst) : (frameI I).vs.card ≤ μI I := by
  unfold μI; omega

theorem recMax_le_nmI {I : Inst} {r : VR} (hr : r ∈ I) : r.recMax ≤ nmI I := by
  induction I with
  | nil => simp at hr
  | cons a I ih =>
    simp only [nmI, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

theorem length_le_nmI_of_nodup {I : Inst} (hnd : (I.map VR.v).Nodup) : I.length ≤ nmI I := by
  -- the vertices are distinct numbers, all `< nmI I`
  have hsub : (I.map VR.v).toFinset ⊆ Finset.range (nmI I) := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := mem_vsI.mp hv
    have := recMax_le_nmI hr
    simp only [Finset.mem_range]
    have : r.v + 1 ≤ r.recMax := le_max_left _ _
    omega
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this

/-- The size of the signed graph: at most `9` edges per vertex. -/
theorem card_block_le {V N : Type*} [DecidableEq V] [DecidableEq N] (F : Frame V)
    (P : Pres V N) (v : V) : Multiset.card (block F P v) ≤ 9 := by
  have hhm : ∀ d, Multiset.card (hm F P d) ≤ 2 := by
    intro d
    unfold hm
    split_ifs <;> simp [digon]
  have ht : Multiset.card (tri P v) = 3 := by simp [tri]
  simp only [block, Multiset.card_add, ht]
  have := hhm (v, 0); have := hhm (v, 1); have := hhm (v, 2)
  omega

theorem card_HH_le {V N : Type*} [DecidableEq V] [DecidableEq N] (F : Frame V)
    (P : Pres V N) : Multiset.card (HH F P) ≤ 9 * F.vs.card := by
  unfold HH
  rw [Multiset.card_sum]
  calc ∑ v ∈ F.vs, Multiset.card (block F P v) ≤ ∑ _v ∈ F.vs, 9 :=
        Finset.sum_le_sum fun v _ => card_block_le F P v
    _ = 9 * F.vs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem length_cycEdges {α : Type*} (l : List (α × F₂)) : (cycEdges l).length = l.length := by
  cases l with
  | nil => rfl
  | cons p l => exact length_pathEdges _ _

theorem card_sum_edges {α : Type*} (cs : List (SCycle α)) :
    Multiset.card (cs.map SCycle.edges).sum = ((cs.map SCycle.steps).map List.length).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih, SCycle.edges,
      Multiset.coe_card, length_cycEdges]

/-- The total length of a correct output is the number of edges of `H`. -/
theorem GoodI.total {I : Inst} {o : Out} (h : GoodI I o) :
    (o.map List.length).sum = Multiset.card (HHI I) := by
  obtain ⟨cs, rfl, hcs, -⟩ := h
  rw [← hcs, card_sum_edges]

theorem GoodI.total_le {I : Inst} {o : Out} (h : GoodI I o) :
    (o.map List.length).sum ≤ 9 * μI I := by
  rw [h.total]
  exact (card_HH_le _ _).trans (Nat.mul_le_mul_left _ (vs_card_le_μI I))

end GraphPuzzles.EvenCycles.Algo
