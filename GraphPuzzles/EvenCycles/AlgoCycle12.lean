module

public import GraphPuzzles.EvenCycles.AlgoCycle11
public import GraphPuzzles.EvenCycles.AlgoCDC1
public import GraphPuzzles.EvenCycles.Bridge3

@[expose] public section

/-!
# Lemma 7.1, part 12: the two input encodings

* **Frames with named vertices** (for the recursion of Theorem 1.3): a frame
  `F : Frame ℕ` is given by the list `vl` of its vertex records `(v, u₀, u₁, u₂)`, where
  `uᵢ = (F.mate (v, i)).1` (`NamesEnc F vl`). `namesAdj vl` renumbers the vertices by their
  positions in the list; `indCycNamesV vl` runs the algorithm and returns the names of the
  vertices of the cycle (`indCycNamesV_spec`).
* **Multigraphs** `K : LoopMultigraph (Fin n) (Fin m)`, encoded by their edge list `encode K`
  (as in Lemma 7.2): `edgesAdj n (encode K)` is the adjacency of `frameOf K`, and the output
  decodes to a vertex set of `frameOf K` (`indCycEdgesV_spec`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles Frame GraphPuzzles.LoopMultigraph

open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Named vertices -/

/-- The vertex names. -/
def namesOf (vl : List (ℕ × ℕ × ℕ × ℕ)) : List ℕ := vl.map Prod.fst

/-- The neighbour bit vector of a vertex record, in the positions of the names. -/
def recAdj (nm : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  2 ^ nm.idxOf r.2.1 ||| 2 ^ nm.idxOf r.2.2.1 ||| 2 ^ nm.idxOf r.2.2.2

/-- The adjacency bit vectors, in the positions of the names. -/
def namesAdj (vl : List (ℕ × ℕ × ℕ × ℕ)) : List ℕ := vl.map (recAdj (namesOf vl))

/-- **The algorithm of Lemma 7.1 on a frame with named vertices.** -/
def indCycNamesV (vl : List (ℕ × ℕ × ℕ × ℕ)) : List ℕ :=
  (indCycV vl.length (namesAdj vl)).map fun k => (namesOf vl).getD k 0

/-- `vl` lists the vertices of `F` with the names of their three neighbours. -/
structure NamesEnc (F : Frame ℕ) (vl : List (ℕ × ℕ × ℕ × ℕ)) : Prop where
  nodup : (namesOf vl).Nodup
  vs : ∀ v, v ∈ F.vs ↔ v ∈ namesOf vl
  m0 : ∀ r ∈ vl, (F.mate (r.1, 0)).1 = r.2.1
  m1 : ∀ r ∈ vl, (F.mate (r.1, 1)).1 = r.2.2.1
  m2 : ∀ r ∈ vl, (F.mate (r.1, 2)).1 = r.2.2.2

theorem testBit_recAdj (nm : List ℕ) (r : ℕ × ℕ × ℕ × ℕ) (l : ℕ) :
    (recAdj nm r).testBit l = true ↔
      l = nm.idxOf r.2.1 ∨ l = nm.idxOf r.2.2.1 ∨ l = nm.idxOf r.2.2.2 := by
  simp only [recAdj, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | h) | h) <;> simp_all
  · rintro (h | h | h) <;> simp_all

/-- A pushforward along positions, for an encoded frame. -/
theorem names_push {F : Frame ℕ} {vl : List (ℕ × ℕ × ℕ × ℕ)} (he : NamesEnc F vl) (hcub : F.Cubic) :
    ∃ F' : Frame ℕ, F.Iso F' (fun v => (namesOf vl).idxOf v) ∧
      AdjEnc F' vl.length (namesAdj vl) := by
  classical
  set nm := namesOf vl with hnm
  have hlen : nm.length = vl.length := List.length_map _
  have hinj : Set.InjOn (fun v => nm.idxOf v) F.vs := by
    intro v hv w hw hvw
    exact (List.idxOf_inj ((he.vs v).mp hv)).mp hvw
  obtain ⟨F', hI⟩ := exists_push F _ hinj
  have hgk : ∀ k (hk : k < vl.length), nm.idxOf nm[k] = k := fun k hk =>
    he.nodup.idxOf_getElem k (by rw [hlen]; exact hk)
  have hvs : F'.vs = Finset.range vl.length := by
    rw [hI.vs]
    ext k
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [← hlen]; exact List.idxOf_lt_length_of_mem ((he.vs v).mp hv)
    · intro hk
      exact ⟨nm[k]'(by rw [hlen]; exact hk), (he.vs _).mpr (List.getElem_mem _), hgk k hk⟩
  refine ⟨F', hI, ⟨hI.cubic hcub, hvs, List.length_map _, fun k hk l => ?_⟩⟩
  have hk' : k < (namesAdj vl).length := by rw [namesAdj, List.length_map]; exact hk
  rw [getD_of_lt hk' 0]
  simp only [namesAdj, List.getElem_map]
  rw [testBit_recAdj]
  set r := vl[k] with hr
  have hrm : r ∈ vl := List.getElem_mem hk
  have hr1 : nm[k]'(by rw [hlen]; exact hk) = r.1 := by simp [hnm, namesOf, hr]
  have hrv : r.1 ∈ F.vs := (he.vs _).mpr (by rw [← hr1]; exact List.getElem_mem _)
  have hkr : k = nm.idxOf r.1 := by rw [← hr1, hgk k hk]
  unfold fadj
  rw [hkr]
  simp only [hI.mate r.1 hrv]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, by rw [he.m0 r hrm]; exact h.symm⟩
    · exact ⟨1, by rw [he.m1 r hrm]; exact h.symm⟩
    · exact ⟨2, by rw [he.m2 r hrm]; exact h.symm⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · left; rw [← hi]; exact congrArg (fun x => List.idxOf x nm) (he.m0 r hrm)
    · right; left; rw [← hi]; exact congrArg (fun x => List.idxOf x nm) (he.m1 r hrm)
    · right; right; rw [← hi]; exact congrArg (fun x => List.idxOf x nm) (he.m2 r hrm)

/-- **Lemma 7.1 for a frame with named vertices** (correctness). -/
theorem indCycNamesV_spec {F : Frame ℕ} {vl : List (ℕ × ℕ × ℕ × ℕ)} (he : NamesEnc F vl)
    (hcub : F.Cubic) (hs : F.Simple) (h3 : F.ThreeEC) (hn : 2 ≤ F.vs.card) :
    F.Concl51 (indCycNamesV vl).toFinset := by
  classical
  obtain ⟨F', hI, hA⟩ := names_push he hcub
  set nm := namesOf vl with hnm
  have hlen : nm.length = vl.length := List.length_map _
  have hcard : F.vs.card = vl.length := by
    rw [← hlen, ← List.toFinset_card_of_nodup he.nodup]
    congr 1; ext v; rw [List.mem_toFinset, he.vs]
  have hc := indCycV_spec hA (hI.simple hs) (hI.threeEC hcub h3) (by omega)
  set c := indCycV vl.length (namesAdj vl)
  have hcr : ∀ k ∈ c, k < vl.length := fun k hk => by
    have := hc.1 (List.mem_toFinset.mpr hk); rwa [hA.vs, Finset.mem_range] at this
  have hgk : ∀ k, k < vl.length → nm.idxOf (nm.getD k 0) = k := fun k hk => by
    rw [getD_of_lt (by rw [hlen]; exact hk)]
    exact he.nodup.idxOf_getElem k (by rw [hlen]; exact hk)
  have hZ : (indCycNamesV vl).toFinset ⊆ F.vs := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [he.vs, getD_of_lt (by rw [hlen]; exact hcr k hk)]
    exact List.getElem_mem _
  refine hI.concl51 hZ ?_
  have : (indCycNamesV vl).toFinset.image (fun v => nm.idxOf v) = c.toFinset := by
    ext k
    simp only [Finset.mem_image, List.mem_toFinset, indCycNamesV, List.mem_map]
    constructor
    · rintro ⟨v, ⟨j, hj, rfl⟩, rfl⟩
      rw [hgk j (hcr j hj)]; exact hj
    · intro hk
      exact ⟨_, ⟨k, hk, rfl⟩, hgk k (hcr k hk)⟩
  rw [this]; exact hc

/-! ### Multigraphs -/

/-- One edge of the adjacency of vertex `k`. -/
def edgeStep (k acc : ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.1 = k then acc ||| 2 ^ e.2 else if e.2 = k then acc ||| 2 ^ e.1 else acc

/-- The adjacency bit vectors of an edge list. -/
def edgesAdj (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).map fun k => es.foldl (edgeStep k) 0

/-- **The algorithm of Lemma 7.1 on an encoded multigraph.** -/
def indCycEdgesV (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ := indCycV n (edgesAdj n es)

/-- The vertex set of `Fin n` listed (as numbers) by `c`. -/
def decodeCyc (n : ℕ) (c : List ℕ) : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ c

theorem testBit_foldl_edgeStep (k l : ℕ) (es : List (ℕ × ℕ)) (acc : ℕ) :
    (es.foldl (edgeStep k) acc).testBit l = true ↔
      acc.testBit l = true ∨ ∃ e ∈ es, (e.1 = k ∧ e.2 = l) ∨ (e.1 ≠ k ∧ e.2 = k ∧ e.1 = l) := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    unfold edgeStep
    by_cases h1 : e.1 = k
    · simp only [h1, ite_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨e', he', h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, Or.inl rfl, Or.inl ⟨h1, h⟩⟩
        · exact Or.inr ⟨e', Or.inr he', h'⟩
      · rintro (h | ⟨e', rfl | he', h'⟩)
        · exact Or.inl (Or.inl h)
        · rcases h' with h' | h'
          · exact Or.inl (Or.inr h'.2)
          · exact absurd h1 h'.1
        · exact Or.inr ⟨e', he', h'⟩
    · by_cases h2 : e.2 = k
      · simp only [h1, h2, ite_false, ite_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ((h | h) | ⟨e', he', h'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e, Or.inl rfl, Or.inr ⟨h1, h2, h⟩⟩
          · exact Or.inr ⟨e', Or.inr he', h'⟩
        · rintro (h | ⟨e', rfl | he', h'⟩)
          · exact Or.inl (Or.inl h)
          · rcases h' with h' | h'
            · exact absurd h'.1 h1
            · exact Or.inl (Or.inr h'.2.2)
          · exact Or.inr ⟨e', he', h'⟩
      · simp only [h1, h2, ite_false, List.mem_cons]
        constructor
        · rintro (h | ⟨e', he', h'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨e', Or.inr he', h'⟩
        · rintro (h | ⟨e', rfl | he', h'⟩)
          · exact Or.inl h
          · rcases h' with h' | h'
            · exact absurd h'.1 h1
            · exact absurd h'.2.1 h2
          · exact Or.inr ⟨e', he', h'⟩

section Multi

variable {n m : ℕ} (K : LoopMultigraph (Fin n) (Fin m)) (hcub : ∀ v, K.degree v = 3)
  (hloop : ∀ e, K.endAt e 0 ≠ K.endAt e 1)
include hcub hloop

/-- The neighbours in `frameOf K` are the other ends of the edges. -/
theorem frameOf_adj (v : Fin n) (l : ℕ) :
    (∃ i, (((frameOf K hcub hloop).mate (v, i)).1 : ℕ) = l) ↔
      ∃ e, (K.endAt e 0 = v ∧ (K.endAt e 1 : ℕ) = l) ∨ (K.endAt e 1 = v ∧ (K.endAt e 0 : ℕ) = l) := by
  simp only [frameOf_mate, dartOf_fst]
  constructor
  · rintro ⟨i, hi⟩
    have hv := vertex_halfOf K hcub (v, i)
    generalize halfOf K hcub (v, i) = h at hv hi
    obtain ⟨e, j⟩ := h
    refine ⟨e, ?_⟩
    fin_cases j
    · left; exact ⟨hv, hi⟩
    · right; exact ⟨hv, hi⟩
  · rintro ⟨e, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · refine ⟨(dartOf K hcub (e, 0)).2, ?_⟩
      have hd : (v, (dartOf K hcub (e, 0)).2) = dartOf K hcub (e, 0) :=
        Prod.ext (show v = K.endAt e 0 from h0.symm) rfl
      rw [hd, halfOf_dartOf]; exact h1
    · refine ⟨(dartOf K hcub (e, 1)).2, ?_⟩
      have hd : (v, (dartOf K hcub (e, 1)).2) = dartOf K hcub (e, 1) :=
        Prod.ext (show v = K.endAt e 1 from h0.symm) rfl
      rw [hd, halfOf_dartOf]; exact h1

theorem edges_push :
    ∃ F' : Frame ℕ, (frameOf K hcub hloop).Iso F' (fun v => (v : ℕ)) ∧
      AdjEnc F' n (edgesAdj n (encode K)) := by
  classical
  set F := frameOf K hcub hloop
  obtain ⟨F', hI⟩ := exists_push F (fun v => (v : ℕ)) (fun a _ b _ h => Fin.ext h)
  have hvs : F'.vs = Finset.range n := by
    rw [hI.vs]
    ext k
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨v, -, rfl⟩; exact v.2
    · intro hk; exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
  refine ⟨F', hI, ⟨hI.cubic (frameOf_cubic K hcub hloop), hvs, by simp [edgesAdj], fun k hk l => ?_⟩⟩
  have hk' : k < (edgesAdj n (encode K)).length := by simp [edgesAdj, hk]
  rw [getD_of_lt hk' 0]
  simp only [edgesAdj, List.getElem_map, List.getElem_range]
  rw [testBit_foldl_edgeStep, Nat.zero_testBit]
  have hfa : fadj F' k l ↔ ∃ i, (((frameOf K hcub hloop).mate (⟨k, hk⟩, i)).1 : ℕ) = l := by
    unfold fadj
    have := hI.mate ⟨k, hk⟩ (Finset.mem_univ _)
    simp only [this]
    exact Iff.rfl
  rw [hfa, frameOf_adj K hcub hloop]
  simp only [Bool.false_eq_true, false_or, encode, List.mem_ofFn]
  constructor
  · rintro ⟨p, ⟨e, rfl⟩, h | h⟩
    · exact ⟨e, Or.inl ⟨Fin.ext h.1, h.2⟩⟩
    · exact ⟨e, Or.inr ⟨Fin.ext h.2.1, h.2.2⟩⟩
  · rintro ⟨e, h | h⟩
    · exact ⟨_, ⟨e, rfl⟩, Or.inl ⟨congrArg Fin.val h.1, h.2⟩⟩
    · refine ⟨_, ⟨e, rfl⟩, Or.inr ⟨fun h' => hloop e ?_, congrArg Fin.val h.1, h.2⟩⟩
      exact Fin.ext (h'.trans (congrArg Fin.val h.1).symm)

/-- **Lemma 7.1 for an encoded multigraph** (correctness). -/
theorem indCycEdgesV_spec (hs : (frameOf K hcub hloop).Simple)
    (h3 : (frameOf K hcub hloop).ThreeEC) (hn : 2 ≤ n) :
    (frameOf K hcub hloop).Concl51 (decodeCyc n (indCycEdgesV n (encode K))) := by
  classical
  obtain ⟨F', hI, hA⟩ := edges_push K hcub hloop
  have hc := indCycV_spec hA (hI.simple hs) (hI.threeEC (frameOf_cubic K hcub hloop) h3) hn
  set c := indCycV n (edgesAdj n (encode K))
  have hcr : ∀ k ∈ c, k < n := fun k hk => by
    have := hc.1 (List.mem_toFinset.mpr hk); rwa [hA.vs, Finset.mem_range] at this
  refine hI.concl51 (fun _ _ => Finset.mem_univ _) ?_
  have : (decodeCyc n (indCycEdgesV n (encode K))).image (fun v : Fin n => (v : ℕ)) =
      c.toFinset := by
    have hd (v : Fin n) : v ∈ decodeCyc n (indCycEdgesV n (encode K)) ↔ (v : ℕ) ∈ c :=
      Finset.mem_filter_univ (p := fun w : Fin n => (w : ℕ) ∈ c) v
    ext k
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hd v).mp hv
    · intro hk; exact ⟨⟨k, hcr k hk⟩, (hd _).mpr hk, rfl⟩
  rw [this]; exact hc

end Multi

end GraphPuzzles.EvenCycles.Algo
