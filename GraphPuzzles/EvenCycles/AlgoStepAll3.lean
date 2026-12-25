module

public import GraphPuzzles.EvenCycles.AlgoStepAll2

@[expose] public section

/-!
# Theorem 1.3, step `allMk`, part 3: the cubic graph `K` of an instance

For a well-formed cubic instance `I`, `Kof I hF : LoopMultigraph (Fin |I|) (Fin m)` is the
cubic graph whose vertices are the record positions and whose edges are the canonical darts
`(cdsV I)[e]`; its encoding is the list `esV I (cdsV I)` computed by the program
(`encode_Kof`). It is loopless, cubic, has a vertex, and is `3`-edge-connected in cdc_lean's
sense when the frame is `3`-edge-connected (`threeEC_Kof`), so Lemma 7.2 applies. `isoK` is
an `EndpointIso` from `K` to the graph `F.toLMG` of the existing proof of Lemma 4.1
(`F = mkFrame I hF`), mapping edge `e` to the edge of the dart `(cdsV I)[e]`.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Pres GraphPuzzles.EvenCycles.Frame
  CDCLean

open scoped BigOperators

variable {I : Inst} (hF : FrameOK I)

/-- The dart at the end `s` of edge `e` of `K`. -/
def endD (I : Inst) (e : Fin (cdsV I).length) (s : Fin 2) : Dart ℕ :=
  if s = 0 then (cdsV I)[e.1] else mateI I (cdsV I)[e.1]

include hF in
theorem endD_active (e : Fin (cdsV I).length) (s : Fin 2) : (endD I e s).1 ∈ vsI I := by
  have h := (mem_cdsV.mp (List.getElem_mem e.2)).1
  unfold endD; split
  · exact h
  · exact mate_active hF h

/-- **The cubic graph `K`** of an instance. -/
def Kof (I : Inst) (hF : FrameOK I) : LoopMultigraph (Fin I.length) (Fin (cdsV I).length) where
  endAt e s := ⟨posV I (endD I e s).1, posV_lt (endD_active hF e s)⟩

theorem Kof_endAt (e : Fin (cdsV I).length) (s : Fin 2) :
    ((Kof I hF).endAt e s : ℕ) = posV I (endD I e s).1 := rfl

/-- **The encoding of `K` is the list computed by the program.** -/
theorem encode_Kof : encode (Kof I hF) = esV I (cdsV I) := by
  unfold encode esV
  rw [← List.ofFn_getElem_eq_map]
  rfl

theorem length_cdsV_le : (cdsV I).length ≤ 3 * I.length := by
  have h1 : (cdsV I).length ≤ (dartsV I).length := List.length_filter_le _ _
  have h2 : (dartsV I).length = 3 * I.length := by
    unfold dartsV
    rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil]
    induction I with
    | nil => rfl
    | cons a I ih => simp; ring
  omega

/-! ### The frame of the instance and the isomorphism -/

variable (hc : ∀ d : Dart ℕ, d.1 ∈ vsI I → mateI I d ≠ d)

include hc in
theorem cubic_mk : (mkFrame I hF).Cubic := hc

/-- The vertex bijection: positions and names. -/
def vEquiv : Fin I.length ≃ (mkFrame I hF).VK where
  toFun p := ⟨(I[p.1]'p.2).v, getElem_mem_vsI p.1 p.2⟩
  invFun w := ⟨posV I w.1, posV_lt w.2⟩
  left_inv p := Fin.ext (posV_getElem hF.nodup p.1 p.2)
  right_inv w := Subtype.ext (getElem_posV w.2)

theorem cds_active (e : Fin (cdsV I).length) : ((cdsV I)[e.1]).1 ∈ (mkFrame I hF).vs :=
  (mem_cdsV.mp (List.getElem_mem e.2)).1

/-- The edge of `F.toLMG` of edge `e` of `K`. -/
noncomputable def eMap (e : Fin (cdsV I).length) : (mkFrame I hF).EK :=
  (edgeOf (F := mkFrame I hF) ((cdsV I)[e.1]) (cds_active hF e)).1

include hc in
theorem edgeOf_self (x : (mkFrame I hF).EK) : (edgeOf (F := mkFrame I hF) x.1 x.2.1).1 = x := by
  have h := edgeOf_ed (cubic_mk hF hc) x 0
  rw [edgeOf_congr ((mkFrame I hF).ed_zero x) ((mkFrame I hF).ed_vs x 0) x.2.1] at h
  exact congrArg Prod.fst h

include hc in
theorem eMap_eid (d : Dart ℕ) (hd : d.1 ∈ vsI I) :
    eMap hF ⟨eidV I (cdsV I) d, eidV_lt hF hc hd⟩ = (edgeOf (F := mkFrame I hF) d hd).1 := by
  unfold eMap
  have hg := getElem_eidV hF hc hd
  rw [edgeOf_congr hg _ (repV_active hF hd)]
  exact ((edgeOf_eq_iff (cubic_mk hF hc) (d := d) (d' := repV I d) hd
    (repV_active hF hd)).mpr (repV_cases (I := I) (d := d))).symm

include hc in
theorem eMap_bijective : Function.Bijective (eMap hF) := by
  constructor
  · intro e e' h
    unfold eMap at h
    rcases (edgeOf_eq_iff (cubic_mk hF hc) _ _).mp h.symm with h' | h'
    · have := eidV_getElem hF e.1 e.2
      rw [h', eidV_getElem hF e'.1 e'.2] at this
      exact Fin.ext this.symm
    · exfalso
      have h1 : canonV I ((cdsV I)[e.1]) = true := (mem_cdsV.mp (List.getElem_mem e.2)).2
      have h2 : canonV I ((cdsV I)[e'.1]) = true := (mem_cdsV.mp (List.getElem_mem e'.2)).2
      have h3 := canonV_mate hF hc (cds_active hF e')
      change (cdsV I)[e.1] = mateI I (cdsV I)[e'.1] at h'
      rw [← h', h1, h2] at h3
      exact absurd h3 (by decide)
  · intro x
    have hx : x.1.1 ∈ vsI I := x.2.1
    refine ⟨⟨eidV I (cdsV I) x.1, eidV_lt hF hc hx⟩, ?_⟩
    rw [eMap_eid hF hc x.1 hx]
    exact edgeOf_self hF hc x

/-- The edge bijection. -/
noncomputable def eEquiv : Fin (cdsV I).length ≃ (mkFrame I hF).EK :=
  Equiv.ofBijective _ (eMap_bijective hF hc)

theorem eEquiv_apply (e : Fin (cdsV I).length) : eEquiv hF hc e = eMap hF e := rfl

theorem eEquiv_eid (d : Dart ℕ) (hd : d.1 ∈ vsI I) :
    eEquiv hF hc ⟨eidV I (cdsV I) d, eidV_lt hF hc hd⟩ = (edgeOf (F := mkFrame I hF) d hd).1 :=
  eMap_eid hF hc d hd

theorem eEquiv_symm (x : (mkFrame I hF).EK) (hx : x.1.1 ∈ vsI I) :
    (eEquiv hF hc).symm x = ⟨eidV I (cdsV I) x.1, eidV_lt hF hc hx⟩ := by
  rw [Equiv.symm_apply_eq, eEquiv_eid hF hc x.1 hx]
  exact (edgeOf_self hF hc x).symm

/-- The side of the edge `eMap e` at which `(cdsV I)[e]` lies. -/
noncomputable def sideK (e : Fin (cdsV I).length) : Fin 2 :=
  (edgeOf (F := mkFrame I hF) ((cdsV I)[e.1]) (cds_active hF e)).2

/-- The renumbering of the ends of edge `e`. -/
noncomputable def endE (e : Fin (cdsV I).length) : Fin 2 ≃ Fin 2 :=
  if sideK hF e = 0 then Equiv.refl _ else Equiv.swap 0 1

theorem endE_apply (e : Fin (cdsV I).length) (s : Fin 2) :
    endE hF e s = if s = 0 then sideK hF e else Fin.rev (sideK hF e) := by
  unfold endE
  rcases fin2_cases (sideK hF e) with h | h <;> rcases fin2_cases s with rfl | rfl <;>
    simp [h, Fin.rev]

/-- **The isomorphism `K ≅ F.toLMG`.** -/
noncomputable def isoK : (Kof I hF).EndpointIso (mkFrame I hF).toLMG where
  vertexEquiv := vEquiv hF
  edgeEquiv := eEquiv hF hc
  endEquiv := endE hF
  map_endAt e s := by
    apply Subtype.ext
    show (I[posV I (endD I e s).1]'(posV_lt (endD_active hF e s))).v = _
    rw [getElem_posV (endD_active hF e s), toLMG_endAt, eEquiv_apply, endE_apply]
    have h := ed_edgeOf (F := mkFrame I hF) ((cdsV I)[e.1]) (cds_active hF e)
    unfold endD
    split
    · unfold eMap sideK; rw [h]
    · unfold eMap sideK; rw [Frame.ed_rev, h]; rfl

theorem isoK_edge (e : Fin (cdsV I).length) : (isoK hF hc).edgeEquiv e = eMap hF e := rfl

/-! ### Properties of `K` -/

include hc in
theorem Kof_loopless (e : Fin (cdsV I).length) : (Kof I hF).endAt e 0 ≠ (Kof I hF).endAt e 1 := by
  intro h
  have h' := congrArg Fin.val h
  rw [Kof_endAt, Kof_endAt] at h'
  have hd := cds_active hF e
  simp only [endD, one_ne_zero, ite_false] at h'
  exact mate_ne_fst hF hc hd (posV_inj hd (mate_active hF hd) h').symm

include hc in
theorem Kof_cubic (v : Fin I.length) : (Kof I hF).degree v = 3 := by
  classical
  rw [← degreeIn_univ, ← (isoK hF hc).degreeIn_mapEdges]
  have hu : (isoK hF hc).mapEdges Finset.univ = Finset.univ := by
    unfold LoopMultigraph.EndpointIso.mapEdges
    exact Finset.map_univ_equiv _
  rw [hu, ← card_dartsIn (cubic_mk hF hc)]
  have : dartsIn (F := mkFrame I hF) Finset.univ ((vEquiv hF) v).1 ((vEquiv hF) v).2 =
      Finset.univ := by
    ext k; simp [mem_dartsIn]
  rw [show (isoK hF hc).vertexEquiv v = vEquiv hF v from rfl, this, Finset.card_univ,
    Fintype.card_fin]

theorem length_pos (hne : (vsI I).Nonempty) : 0 < I.length := by
  obtain ⟨v, hv⟩ := hne
  exact lt_of_le_of_lt (Nat.zero_le _) (posV_lt hv)

include hc in
/-- **`K` is `3`-edge-connected** (cdc_lean's notion) if the frame is. -/
theorem threeEC_Kof (h3 : (mkFrame I hF).ThreeEC) :
    (toFG (Kof I hF) (Kof_loopless hF hc)).IsThreeEdgeConnected := by
  classical
  intro S hne hnu
  set X : Finset ℕ := S.image fun p => (I[p.1]'p.2).v with hXdef
  have memX : ∀ v (hv : v ∈ vsI I), v ∈ X ↔ (⟨posV I v, posV_lt hv⟩ : Fin I.length) ∈ S := by
    intro v hv
    simp only [hXdef, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have : (⟨posV I (I[p.1]'p.2).v, posV_lt hv⟩ : Fin I.length) = p :=
        Fin.ext (posV_getElem hF.nodup p.1 p.2)
      rwa [this]
    · intro h
      exact ⟨_, h, getElem_posV hv⟩
  have hXs : X ⊆ (mkFrame I hF).vs := by
    intro v hv
    simp only [hXdef, Finset.mem_image] at hv
    obtain ⟨p, -, rfl⟩ := hv
    exact getElem_mem_vsI p.1 p.2
  have hXne : X.Nonempty := hne.image _
  have hXv : X ≠ (mkFrame I hF).vs := by
    intro h
    obtain ⟨p, hp⟩ : ∃ p, p ∉ S := by
      by_contra hh
      push Not at hh
      exact hnu (Finset.eq_univ_iff_forall.mpr hh)
    have hv := getElem_mem_vsI p.1 p.2
    have : (I[p.1]'p.2).v ∈ X := h ▸ hv
    rw [memX _ hv] at this
    have hpp : (⟨posV I (I[p.1]'p.2).v, posV_lt hv⟩ : Fin I.length) = p :=
      Fin.ext (posV_getElem hF.nodup p.1 p.2)
    rw [hpp] at this
    exact hp this
  have hcut := h3 X hXs hXne hXv
  refine hcut.trans ?_
  rw [← Finset.card_map Fin.valEmbedding]
  refine Finset.card_le_card_of_injOn (fun d => eidV I (cdsV I) d) ?_ ?_
  · intro d hd
    rw [Finset.mem_coe, Frame.mem_cut] at hd
    obtain ⟨hdX, -, hout⟩ := hd
    have hda := hXs hdX
    have hma := mate_active hF hda
    simp only [Finset.coe_map, Fin.valEmbedding_apply, Set.mem_image, Finset.mem_coe]
    refine ⟨⟨eidV I (cdsV I) d, eidV_lt hF hc hda⟩, ?_, rfl⟩
    rw [FiniteGraph.cut, Finset.mem_filter_univ]
    simp only [FiniteGraph.Crosses, toFG]
    have hin : (⟨posV I d.1, posV_lt hda⟩ : Fin I.length) ∈ S := (memX _ hda).mp hdX
    have hout' : (⟨posV I (mateI I d).1, posV_lt hma⟩ : Fin I.length) ∉ S :=
      fun h => hout ((memX _ hma).mpr h)
    have hg := getElem_eidV hF hc hda
    have e0 : (Kof I hF).endAt ⟨eidV I (cdsV I) d, eidV_lt hF hc hda⟩ 0 =
        ⟨posV I (repV I d).1, posV_lt (repV_active hF hda)⟩ := by
      apply Fin.ext; rw [Kof_endAt]; simp only [endD]; rw [ite_eq_left trivial, hg]
    have e1 : (Kof I hF).endAt ⟨eidV I (cdsV I) d, eidV_lt hF hc hda⟩ 1 =
        ⟨posV I (mateI I (repV I d)).1, posV_lt (mate_active hF (repV_active hF hda))⟩ := by
      apply Fin.ext; rw [Kof_endAt]; simp only [endD, one_ne_zero, ite_false]; rw [hg]
    rw [e0, e1]
    rcases repV_cases (I := I) (d := d) with h | h
    · simp only [h]
      intro hh; exact hout' (hh ▸ hin)
    · simp only [h, hF.mate_mate]
      intro hh; exact hout' (hh.symm ▸ hin)
  · intro d hd d' hd' h
    rw [Finset.mem_coe, Frame.mem_cut] at hd hd'
    have hda := hXs hd.1
    have hda' := hXs hd'.1
    rcases (eidV_eq_iff hF hc hda hda').mp h with h' | h'
    · exact h'.symm
    · exfalso; rw [h'] at hd'; exact hd.2.2 hd'.1

end GraphPuzzles.EvenCycles.Algo.StepAll
