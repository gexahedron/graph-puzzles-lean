module

public import GraphPuzzles.EvenCycles.AlgoKaiser1

@[expose] public section

/-!
# Lemma 7.2, step (i): Kaiser's partitions, computed

A finite graph `G` on `Fin n` is given by an edge list `ds` (pairs of ends) and an indexing
`idx : E ≃ Fin ds.length` of its edge objects. Edge sets are bit vectors over the indices,
colourings are lists of colours, partitions of the vertices are lists of class labels.

* `refineLab` computes cdc_lean's `refineSetoid` (`rep_refineLab`): the new label of `u` is
  the set of vertices reachable from `u` inside its class.
* `intConnV` decides `InternallyConnected` (`intConnV_iff`).
* `firstBadV` computes `firstDisconnectedColor`, and `kpLab t` the Kaiser partition
  `kaiserPartition χ t` (`rep_kpLab`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open CDCLean CDCLean.FiniteGraph

variable {n : ℕ} {E : Type*} [Fintype E]

/-! ### Encoded graphs, edge sets, colourings -/

/-- An encoding of the edge objects of `G` by the positions of the list `ds`. -/
structure GEnc (G : FiniteGraph (Fin n) E) where
  ds : List (ℕ × ℕ)
  idx : E ≃ Fin ds.length
  ends : ∀ x, ds.getD (idx x) (0, 0) = endPair G x

variable {G : FiniteGraph (Fin n) E}

/-- The edge set of a bit vector. -/
def eset (C : GEnc G) (S : ℕ) : Finset E := Finset.univ.filter fun x => S.testBit (C.idx x)

theorem mem_eset (C : GEnc G) (S : ℕ) (x : E) : x ∈ eset C S ↔ S.testBit (C.idx x) = true := by
  simp [eset]

theorem ds_fst (C : GEnc G) (x : E) : (C.ds.getD (C.idx x) (0, 0)).1 = (G.endAt x 0 : ℕ) := by
  rw [C.ends]; rfl

theorem ds_snd (C : GEnc G) (x : E) : (C.ds.getD (C.idx x) (0, 0)).2 = (G.endAt x 1 : ℕ) := by
  rw [C.ends]; rfl

/-- The pairs of ends of the edges of a bit vector. -/
def pairsOf (ds : List (ℕ × ℕ)) (S : ℕ) : List (ℕ × ℕ) :=
  ((List.range ds.length).filter fun j => S.testBit j).map fun j => ds.getD j (0, 0)

theorem lists_pairsOf (C : GEnc G) (S : ℕ) : Lists G (eset C S) (pairsOf C.ds S) := by
  constructor
  · intro p hp
    unfold pairsOf at hp
    rw [List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [List.mem_filter, List.mem_range] at hj
    refine ⟨C.idx.symm ⟨j, hj.1⟩, ?_, ?_⟩
    · rw [mem_eset, Equiv.apply_symm_apply]; exact hj.2
    · have := C.ends (C.idx.symm ⟨j, hj.1⟩)
      rw [Equiv.apply_symm_apply] at this
      exact this
  · intro x hx
    rw [mem_eset] at hx
    unfold pairsOf
    rw [List.mem_map]
    exact ⟨C.idx x, by simp [hx], C.ends x⟩

/-- The colouring of a list of colours (`K` colours). -/
def chi (C : GEnc G) (cols : List ℕ) (K : ℕ) (hK : 0 < K) : E → Fin K :=
  fun x => ⟨cols.getD (C.idx x) 0 % K, Nat.mod_lt _ hK⟩

/-- The colour class of `c`, as a bit vector. -/
def classMask (cols : List ℕ) (M c : ℕ) : ℕ :=
  maskOf ((List.range M).filter fun j => cols.getD j 0 == c)

theorem testBit_classMask (cols : List ℕ) (M c j : ℕ) :
    (classMask cols M c).testBit j = (decide (j < M) && decide (cols.getD j 0 = c)) := by
  unfold classMask; rw [testBit_maskOf]; simp [List.mem_filter]

/-- Colour lists with entries below `K`. -/
def ColsOK (cols : List ℕ) (K : ℕ) : Prop := ∀ y ∈ cols, y < K

theorem getD_cols_lt {cols : List ℕ} {K : ℕ} (h : ColsOK cols K) (hK : 0 < K) (j : ℕ) :
    cols.getD j 0 < K := getD_lt_of_forall cols K j hK h

theorem eset_classMask (C : GEnc G) (cols : List ℕ) (K : ℕ) (hK : 0 < K) (hc : ColsOK cols K)
    (i : Fin K) : eset C (classMask cols C.ds.length i) = colorClass (chi C cols K hK) i := by
  ext x
  rw [mem_eset, mem_colorClass, testBit_classMask]
  have hx := (C.idx x).2
  have hlt := getD_cols_lt hc hK (C.idx x)
  simp only [hx, decide_true, Bool.true_and, decide_eq_true_eq, chi, Fin.ext_iff,
    Nat.mod_eq_of_lt hlt]

/-! ### Partitions as label lists -/

/-- `lab` represents the partition `P`. -/
def Rep (P : Setoid (Fin n)) (lab : List ℕ) : Prop :=
  ∀ u v : Fin n, P.r u v ↔ lab.getD u 0 = lab.getD v 0

/-- The pairs of ends of the edges of `S` inside the class of `u`. -/
def insidePairs (ds : List (ℕ × ℕ)) (S : ℕ) (lab : List ℕ) (u : ℕ) : List (ℕ × ℕ) :=
  ((List.range ds.length).filter fun j => S.testBit j &&
    (lab.getD (ds.getD j (0, 0)).1 0 == lab.getD u 0) &&
      (lab.getD (ds.getD j (0, 0)).2 0 == lab.getD u 0)).map fun j => ds.getD j (0, 0)

theorem lists_insidePairs (C : GEnc G) (S : ℕ) (P : Setoid (Fin n)) (lab : List ℕ)
    (hP : Rep P lab) (u : Fin n) :
    Lists G (G.insideEdges (eset C S) P u) (insidePairs C.ds S lab u) := by
  constructor
  · intro p hp
    unfold insidePairs at hp
    rw [List.mem_map] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
      beq_iff_eq] at hj
    set x := C.idx.symm ⟨j, hj.1⟩
    have hxj : (C.idx x : ℕ) = j := by simp [x]
    refine ⟨x, ?_, ?_⟩
    · rw [mem_insideEdges, mem_eset, hxj, hP, hP]
      refine ⟨hj.2.1.1, ?_, ?_⟩
      · rw [← ds_fst C x, hxj]; exact hj.2.1.2
      · rw [← ds_snd C x, hxj]; exact hj.2.2
    · rw [← hxj]; exact C.ends x
  · intro x hx
    rw [mem_insideEdges, mem_eset, hP, hP] at hx
    unfold insidePairs
    rw [List.mem_map]
    refine ⟨C.idx x, ?_, C.ends x⟩
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
      beq_iff_eq, ds_fst, ds_snd]
    exact ⟨(C.idx x).2, ⟨hx.1, hx.2.1⟩, hx.2.2⟩

/-- The vertices reachable from `u` inside its class, as a bit vector. -/
def reachIn (ds : List (ℕ × ℕ)) (n : ℕ) (S : ℕ) (lab : List ℕ) (u : ℕ) : ℕ :=
  closureV (insidePairs ds S lab u) n (2 ^ u)

theorem reachIn_spec (C : GEnc G) (S : ℕ) (P : Setoid (Fin n)) (lab : List ℕ) (hP : Rep P lab)
    (u : Fin n) :
    (∀ v : Fin n, (reachIn C.ds n S lab u).testBit v ↔
      G.ReachableIn (G.insideEdges (eset C S) P u) u v) ∧
      ∀ x, (reachIn C.ds n S lab u).testBit x → x < n :=
  closureV_spec G _ _ (lists_insidePairs C S P lab hP u) u

/-- **Kaiser's refinement step**, computed: the label of `u` is its reach set. -/
def refineLab (ds : List (ℕ × ℕ)) (n : ℕ) (S : ℕ) (lab : List ℕ) : List ℕ :=
  (List.range n).map (reachIn ds n S lab)

theorem rep_refineLab (C : GEnc G) (S : ℕ) (P : Setoid (Fin n)) (lab : List ℕ) (hP : Rep P lab) :
    Rep (G.refineSetoid P (eset C S)) (refineLab C.ds n S lab) := by
  intro u v
  unfold refineLab
  rw [getD_map_range' _ _ _ _ u.2, getD_map_range' _ _ _ _ v.2]
  change P.r u v ∧ G.ReachableIn (G.insideEdges (eset C S) P u) u v ↔ _
  have hu := reachIn_spec C S P lab hP u
  have hv := reachIn_spec C S P lab hP v
  constructor
  · rintro ⟨huv, hr⟩
    have hins := G.insideEdges_eq_of_rel (S := eset C S) huv
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < n
    · rw [Bool.eq_iff_iff, show x = ((⟨x, hx⟩ : Fin n) : ℕ) from rfl, hu.1, hv.1, ← hins]
      exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
    · rw [Bool.eq_false_iff.mpr (fun h => hx (hu.2 x h)),
        Bool.eq_false_iff.mpr (fun h => hx (hv.2 x h))]
  · intro heq
    have h1 : (reachIn C.ds n S lab v).testBit u := by
      rw [← heq, hu.1]; exact SimpleGraph.Reachable.refl _
    rw [hv.1] at h1
    have hvu : P.r u v := G.rel_of_reachableIn_inside (P.refl v) h1
    refine ⟨hvu, ?_⟩
    rw [G.insideEdges_eq_of_rel (S := eset C S) hvu]
    exact h1.symm

/-- Is `S` connected inside every class? -/
def intConnV (ds : List (ℕ × ℕ)) (n : ℕ) (S : ℕ) (lab : List ℕ) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    !(lab.getD u 0 == lab.getD v 0) || (reachIn ds n S lab u).testBit v

theorem intConnV_iff (C : GEnc G) (S : ℕ) (P : Setoid (Fin n)) (lab : List ℕ) (hP : Rep P lab) :
    intConnV C.ds n S lab = true ↔ G.InternallyConnected (eset C S) P := by
  unfold intConnV InternallyConnected
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne]
  constructor
  · intro h u v huv
    rcases h u u.2 v v.2 with h1 | h1
    · exact absurd ((hP u v).1 huv) h1
    · exact ((reachIn_spec C S P lab hP u).1 v).1 h1
  · intro h u hu v hv
    by_cases he : lab.getD u 0 = lab.getD v 0
    · right
      have := h ⟨u, hu⟩ ⟨v, hv⟩ ((hP ⟨u, hu⟩ ⟨v, hv⟩).2 he)
      exact ((reachIn_spec C S P lab hP ⟨u, hu⟩).1 ⟨v, hv⟩).2 this
    · left; exact he

/-- The least colour that is disconnected inside some class. -/
def firstBadV (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ) (lab : List ℕ) : Option ℕ :=
  (List.range K).find? fun c => !(intConnV ds n (classMask cols ds.length c) lab)

theorem firstBadV_none (C : GEnc G) (cols : List ℕ) (K : ℕ) (hK : 0 < K) (hc : ColsOK cols K)
    (P : Setoid (Fin n)) (lab : List ℕ) (hP : Rep P lab)
    (h : firstBadV C.ds n cols K lab = none) :
    G.firstDisconnectedColor (chi C cols K hK) P = none := by
  rw [firstDisconnectedColor_eq_none_iff]
  rintro ⟨i, hi⟩
  unfold firstBadV at h
  rw [List.find?_range_eq_none] at h
  have := h i i.2
  rw [Bool.not_not, intConnV_iff C _ P lab hP, eset_classMask C cols K hK hc i] at this
  exact hi this

theorem firstBadV_some (C : GEnc G) (cols : List ℕ) (K : ℕ) (hK : 0 < K) (hc : ColsOK cols K)
    (P : Setoid (Fin n)) (lab : List ℕ) (hP : Rep P lab) (c : ℕ)
    (h : firstBadV C.ds n cols K lab = some c) :
    ∃ hcK : c < K, G.firstDisconnectedColor (chi C cols K hK) P = some ⟨c, hcK⟩ := by
  unfold firstBadV at h
  rw [List.find?_range_eq_some] at h
  obtain ⟨hbad, hmem, hbefore⟩ := h
  have hcK : c < K := List.mem_range.mp hmem
  refine ⟨hcK, firstDisconnectedColor_eq_some_of_spec G ?_ ?_⟩
  · rw [← eset_classMask C cols K hK hc ⟨c, hcK⟩, ← intConnV_iff C _ P lab hP]
    simpa using hbad
  · intro d hd
    rw [← eset_classMask C cols K hK hc d, ← intConnV_iff C _ P lab hP]
    have := hbefore d hd
    simpa using this

/-- One step of Kaiser's process, computed. -/
def refineOnceLab (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ) (lab : List ℕ) : List ℕ :=
  match firstBadV ds n cols K lab with
  | none => lab
  | some c => refineLab ds n (classMask cols ds.length c) lab

/-- Kaiser's partitions, computed. -/
def kpLab (ds : List (ℕ × ℕ)) (n : ℕ) (cols : List ℕ) (K : ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | t + 1 => refineOnceLab ds n cols K (kpLab ds n cols K t)

theorem rep_kpLab (C : GEnc G) (cols : List ℕ) (K : ℕ) (hK : 0 < K) (hc : ColsOK cols K) :
    ∀ t, Rep (G.kaiserPartition (chi C cols K hK) t) (kpLab C.ds n cols K t) := by
  intro t
  induction t with
  | zero =>
    intro u v
    have h1 : (List.replicate n 0).getD u 0 = 0 := by simp
    have h2 : (List.replicate n 0).getD v 0 = 0 := by simp
    simp only [kpLab, h1, h2, iff_true]
    show (⊤ : Setoid (Fin n)) u v
    rw [Setoid.top_def]; trivial
  | succ t ih =>
    change Rep (G.refineOnce (chi C cols K hK) (G.kaiserPartition (chi C cols K hK) t)) _
    unfold refineOnce
    simp only [kpLab, refineOnceLab]
    cases hb : firstBadV C.ds n cols K (kpLab C.ds n cols K t) with
    | none =>
      rw [firstBadV_none C cols K hK hc _ _ ih hb]
      exact ih
    | some c =>
      obtain ⟨hcK, hf⟩ := firstBadV_some C cols K hK hc _ _ ih c hb
      rw [hf]
      simp only
      rw [← eset_classMask C cols K hK hc ⟨c, hcK⟩]
      exact rep_refineLab C _ _ _ ih

end GraphPuzzles.EvenCycles.Algo
