module

public import GraphPuzzles.EvenCycles.AlgoStepAll3

@[expose] public section

/-!
# Theorem 1.3, step `allMk`, part 4: the transported cover and the walks

A cycle double cover `D` of `K = Kof I hF` whose circuits have the masks `msV I` (Lemma 7.2)
is transported to `F.toLMG` (`Lof`, `F = mkFrame I hF`) through `isoK`; an edge `x` lies in
entry `j` iff bit `eidV x` of mask `j` is set (`mem_Lof`), each edge lies in exactly two
entries (`idx_Lof`). The walk `tourV` around entry `j` is the dart sequence of an Euler tour of
the entry (`exists_tour_j`).
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Pres GraphPuzzles.EvenCycles.Frame

open scoped BigOperators

variable {I : Inst} (hF : FrameOK I) (hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d)

include hc in
theorem eid_edgeOf (d : Dart ℕ) (hd : d.1 ∈ vsI I) :
    eidV I (cdsV I) (edgeOf (F := mkFrame I hF) d hd).1.1 = eidV I (cdsV I) d := by
  have h := ed_edgeOf (F := mkFrame I hF) d hd
  rcases fin2_cases (edgeOf (F := mkFrame I hF) d hd).2 with hs | hs
  · rw [hs, Frame.ed_zero] at h; rw [h]
  · rw [hs, Frame.ed_one] at h
    have : (edgeOf (F := mkFrame I hF) d hd).1.1 = mateI I d := by
      change mateI I _ = d at h
      have h' := congrArg (mateI I) h
      rwa [hF.mate_mate] at h'
    rw [this, eidV_mate hF hc hd]

theorem mem_edgeSetOf {m M : ℕ} (e : Fin m) : e ∈ edgeSetOf m M ↔ M.testBit e = true := by
  simp [edgeSetOf]

section Cover

variable (D : (Kof I hF).OrdinaryCycleDoubleCover)

/-- The cover transported to `F.toLMG`. -/
noncomputable def Lof : List (mkFrame I hF).toLMG.OrdinaryCircuit :=
  D.circuits.map (isoK hF hc).ordinaryCircuit

theorem length_Lof : (Lof hF hc D).length = D.circuits.length := List.length_map _

theorem mem_mapEdges_iff (S : Finset (Fin (cdsV I).length)) (x : (mkFrame I hF).EK) :
    x ∈ (isoK hF hc).mapEdges S ↔ (eEquiv hF hc).symm x ∈ S := by
  have := (isoK hF hc).mem_mapEdges S ((eEquiv hF hc).symm x)
  rw [isoK, Equiv.apply_symm_apply] at this
  exact this

variable (hD : D.circuits.map (·.edges) = (msV I).map (edgeSetOf (cdsV I).length))
include hD

theorem length_msV : (msV I).length = (Lof hF hc D).length := by
  have := congrArg List.length hD
  simp only [List.length_map] at this
  rw [length_Lof]; exact this.symm

theorem edges_Lof (j : Fin (Lof hF hc D).length) :
    ((Lof hF hc D).get j).edges =
      (isoK hF hc).mapEdges (edgeSetOf (cdsV I).length ((msV I).getD j 0)) := by
  have hj : j.1 < D.circuits.length := by rw [← length_Lof hF hc D]; exact j.2
  have hj' : j.1 < (msV I).length := by rw [length_msV hF hc D hD]; exact j.2
  have h1 : ((Lof hF hc D).get j) = (isoK hF hc).ordinaryCircuit (D.circuits[j.1]'hj) :=
    List.getElem_map (isoK hF hc).ordinaryCircuit (l := D.circuits) (i := j.1) (h := j.2)
  have h2 : (D.circuits[j.1]'hj).edges = edgeSetOf (cdsV I).length ((msV I)[j.1]'hj') := by
    have := congrArg (fun l => l[j.1]?) hD
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
      Option.map_some, Option.some.injEq] at this
    exact this
  rw [h1, List.getD_eq_getElem _ _ hj']
  show (isoK hF hc).mapEdges (D.circuits[j.1]'hj).edges = _
  rw [h2]

/-- **Membership in the transported entries** is read off the masks. -/
theorem mem_Lof (j : Fin (Lof hF hc D).length) (x : (mkFrame I hF).EK) :
    x ∈ ((Lof hF hc D).get j).edges ↔
      ((msV I).getD j 0).testBit (eidV I (cdsV I) x.1) = true := by
  rw [edges_Lof hF hc D hD, mem_mapEdges_iff, eEquiv_symm hF hc x x.2.1, mem_edgeSetOf]

theorem mem_Lof_dart (j : Fin (Lof hF hc D).length) (d : Dart ℕ) (hd : d.1 ∈ vsI I) :
    (edgeOf (F := mkFrame I hF) d hd).1 ∈ ((Lof hF hc D).get j).edges ↔
      ((msV I).getD j 0).testBit (eidV I (cdsV I) d) = true := by
  rw [mem_Lof hF hc D hD, eid_edgeOf hF hc]

omit hD in
/-- **Every edge lies in exactly two entries.** -/
theorem idx_Lof (x : (mkFrame I hF).EK) : (idx (Lof hF hc D) x).card = 2 := by
  classical
  have h := D.coveredTwice ((eEquiv hF hc).symm x)
  have hf : ((Lof hF hc D).filter fun C => decide (x ∈ C.edges)).length = 2 := by
    rw [Lof, List.filter_map, List.length_map, ← h]
    congr 1
    apply List.filter_congr
    intro C _
    simp only [Function.comp_apply, decide_eq_decide]
    exact mem_mapEdges_iff hF hc C.edges x
  rw [← card_filter_get] at hf
  convert hf using 2
  ext j
  rw [mem_idx]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### The walks -/

/-- The membership test of entry `j`. -/
def inSj (I : Inst) (j : ℕ) (d : Dart ℕ) : Bool := ((msV I).getD j 0).testBit (eidV I (cdsV I) d)

theorem inSpec_j (j : Fin (Lof hF hc D).length) :
    InSpec ((Lof hF hc D).get j) (inSj I j) := fun d hd =>
  (mem_Lof_dart hF hc D hD j d hd).symm

omit hD in
theorem nextV_eq (j : ℕ) (d : Dart ℕ) :
    nextV I (cdsV I) ((msV I).getD j 0) d = gNext (mkFrame I hF) (inSj I j) d := rfl

omit hF hc D hD in
theorem walkV_eq (F : Frame ℕ) (inS : Dart ℕ → Bool) (M : ℕ)
    (h : ∀ d, nextV I (cdsV I) M d = gNext F inS d) :
    ∀ k d, walkV I (cdsV I) M k d = List.ofFn fun i : Fin k => (gNext F inS)^[i.1] d := by
  intro k
  induction k with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    rw [walkV, List.ofFn_succ, ih, h]
    simp only [Fin.val_zero, Function.iterate_zero, id, Fin.val_succ,
      Function.iterate_succ_apply]

omit hF hc D hD in
theorem edgeListV_spec (m M : ℕ) :
    (edgeListV m M).Nodup ∧ ∀ e, e ∈ edgeListV m M ↔ e < m ∧ M.testBit e = true := by
  refine ⟨List.nodup_range.filter _, fun e => ?_⟩
  simp [edgeListV]

omit hF hc D hD in
theorem card_edgeSetOf (m M : ℕ) : (edgeSetOf m M).card = (edgeListV m M).length := by
  obtain ⟨hnd, hmem⟩ := edgeListV_spec m M
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext e
  simp only [Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset, hmem, mem_edgeSetOf]
  constructor
  · rintro ⟨e', h, rfl⟩; exact ⟨e'.2, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨e, h1⟩, h2, rfl⟩

/-- **The walk around entry `j` is the dart sequence of an Euler tour of the entry.** -/
theorem exists_tour_j (hcub : (mkFrame I hF).Cubic) (j : Fin (Lof hF hc D).length) :
    ∃ T : ((Lof hF hc D).get j).restricted.EulerTour,
      tourV I (cdsV I) ((msV I).getD j 0) = (List.finRange (T.n + 1)).map (δP T) := by
  set M := (msV I).getD j 0 with hM
  set C := (Lof hF hc D).get j with hC
  obtain ⟨hnd, hmem⟩ := edgeListV_spec (cdsV I).length M
  -- the walk starts at the canonical dart of the least edge
  have hcard : C.edges.card = (edgeListV (cdsV I).length M).length := by
    rw [hC, edges_Lof hF hc D hD, LoopMultigraph.EndpointIso.mapEdges, Finset.card_map,
      card_edgeSetOf]
  have hne : edgeListV (cdsV I).length M ≠ [] := by
    intro h
    have := C.nonempty.card_pos
    rw [hcard, h] at this
    simp at this
  obtain ⟨e₀, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have he₀ := (hmem e₀).mp (by rw [hl]; exact List.mem_cons_self)
  have hstart : startV (cdsV I) M = (cdsV I)[e₀]'he₀.1 := by
    unfold startV; rw [hl]; simp [List.getElem?_eq_getElem he₀.1]
  have hact : ((cdsV I)[e₀]'he₀.1).1 ∈ vsI I := (mem_cdsV.mp (List.getElem_mem he₀.1)).1
  have hin : (edgeOf (F := mkFrame I hF) ((cdsV I)[e₀]'he₀.1) hact).1 ∈ C.edges := by
    rw [hC, mem_Lof_dart hF hc D hD j _ hact, eidV_getElem hF e₀ he₀.1]
    exact he₀.2
  obtain ⟨T, hT⟩ := exists_tour hcub (inSpec_j hF hc D hD j) hact hin
  refine ⟨T, ?_⟩
  have hn : T.n + 1 = (edgeListV (cdsV I).length M).length := by
    rw [← hcard]
    have := Fintype.card_congr T.edge
    simp only [Fintype.card_fin, Fintype.card_coe] at this
    exact this
  unfold tourV
  rw [← hn, hstart, walkV_eq (mkFrame I hF) (inSj I j) M (nextV_eq hF j), List.ofFn_eq_map]
  congr 1
  funext i
  exact (hT i).symm

end Cover

end GraphPuzzles.EvenCycles.Algo.StepAll
