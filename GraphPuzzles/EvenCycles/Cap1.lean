module

public import GraphPuzzles.EvenCycles.BridgePath5
public import GraphPuzzles.EvenCycles.AllMarked3

@[expose] public section

/-!
# §6 (`sec:cap`), part 1: the induced cycle `C` as a circuit and its Euler tour

The induced cycle `C = G[Z]` of Lemma 5.1 is a circuit of the multigraph `F.toLMG`
(`circOf`); an Euler tour of it lists the edges `c_0, …, c_{k-1}` of `C` in cyclic order. For a
position `p` of the tour, `αP p` is the dart by which the edge `c_p` is left and `wp p` the
vertex of `C` reached; the third dart at `wp p` is the attachment dart, of index `κP p`.
The map `p ↦ wp p` is a bijection from the positions onto `Z` (`sum_pos`).
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

namespace Frame

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- The edges of `G[Z]`. -/
noncomputable def cycE (Z : Finset V) : Finset F.EK := by
  classical
  exact Finset.univ.filter fun e ↦ e.1.1 ∈ Z ∧ (F.mate e.1).1 ∈ Z

theorem mem_cycE {Z : Finset V} {e : F.EK} : e ∈ cycE Z ↔ e.1.1 ∈ Z ∧ (F.mate e.1).1 ∈ Z := by
  classical
  unfold cycE
  simp

theorem ed_mem_of_cycE {Z : Finset V} {e : F.EK} (he : e ∈ cycE Z) (s : Fin 2) :
    (F.ed e s).1 ∈ Z := by
  rcases fin2_cases s with rfl | rfl
  · rw [ed_zero]; exact (mem_cycE.mp he).1
  · rw [ed_one]; exact (mem_cycE.mp he).2

theorem edgeOf_mem_cycE {Z : Finset V} {d : Dart V} (hd : d.1 ∈ F.vs) :
    (edgeOf d hd).1 ∈ cycE Z ↔ d.1 ∈ Z ∧ (F.mate d).1 ∈ Z := by
  have e1 := ed_edgeOf d hd
  rw [mem_cycE]
  generalize edgeOf d hd = q at e1 ⊢
  obtain ⟨e, s⟩ := q
  rcases fin2_cases s with rfl | rfl
  · rw [ed_zero] at e1
    rw [e1]
  · rw [ed_one] at e1
    rw [← e1, F.mate_mate]
    exact and_comm

theorem dartsIn_cycE {Z : Finset V} {w : V} (hw : w ∈ F.vs) (hwZ : w ∈ Z) :
    dartsIn (cycE Z) w hw = (Finset.univ : Finset (Fin 3)).filter
      fun k ↦ (F.mate (w, k)).1 ∈ Z := by
  ext k
  rw [mem_dartsIn, edgeOf_mem_cycE]
  simp [hwZ]

theorem degreeIn_cycE (hcub : F.Cubic) {Z : Finset V} (w : F.VK) (hwZ : w.1 ∈ Z) :
    F.toLMG.degreeIn (cycE Z) w = F.dg Z w.1 := by
  rw [← card_dartsIn hcub, dartsIn_cycE w.2 hwZ]
  rfl

theorem mem_support_cycE {Z : Finset V} (hZc : F.ICyc Z) {w : F.VK} :
    w ∈ F.toLMG.edgeSupport (cycE Z) ↔ w.1 ∈ Z := by
  rw [LoopMultigraph.mem_edgeSupport_iff]
  constructor
  · rintro ⟨e, he, s, hs⟩
    rw [← hs]
    exact ed_mem_of_cycE he s
  · intro hw
    obtain ⟨i, hi⟩ := dg_pos.mp (show 0 < F.dg Z w.1 by rw [hZc.2.2 _ hw]; norm_num)
    exact ⟨(edgeOf (w.1, i) w.2).1, (edgeOf_mem_cycE w.2).mpr ⟨hw, hi⟩,
      (edgeOf (w.1, i) w.2).2, endAt_edgeOf _ _⟩

theorem cycE_connected {Z : Finset V} (hZv : Z ⊆ F.vs) (hZc : F.ICyc Z) :
    F.toLMG.EdgeConnected (cycE Z) := by
  classical
  obtain ⟨z, hz⟩ := hZc.1
  obtain ⟨i, hi⟩ := dg_pos.mp (show 0 < F.dg Z z by rw [hZc.2.2 _ hz]; norm_num)
  have hzv := hZv hz
  have hroot : (edgeOf (z, i) hzv).1 ∈ cycE Z := (edgeOf_mem_cycE hzv).mpr ⟨hz, hi⟩
  refine ⟨_, hroot, ?_⟩
  set root := (edgeOf (z, i) hzv).1 with hroot_def
  set Rel := fun x y : F.EK ↦ x ∈ cycE Z ∧ y ∈ cycE Z ∧ F.toLMG.EdgeAdjacent x y with hRel
  have hstep : ∀ e e' : F.EK, e ∈ cycE Z → e' ∈ cycE Z → Relation.ReflTransGen Rel root e →
      ∀ s s', (F.ed e s).1 = (F.ed e' s').1 → Relation.ReflTransGen Rel root e' :=
    fun e e' he he' hre s s' hss ↦ hre.tail ⟨he, he', s, s', Subtype.ext hss⟩
  set X : Finset V := Z.filter fun v ↦ ∃ e ∈ cycE Z, Relation.ReflTransGen Rel root e ∧
    ∃ s, (F.ed e s).1 = v with hX
  have hXZ : X = Z := by
    by_contra hne
    have hXsub : X ⊆ Z := Finset.filter_subset _ _
    have hXne : X.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, root, hroot,
      Relation.ReflTransGen.refl, (edgeOf (z, i) hzv).2, by rw [ed_edgeOf]⟩⟩
    obtain ⟨d, hd⟩ := hZc.2.1 X hXsub hXne hne
    obtain ⟨hd1, hd2⟩ := mem_drt.mp hd
    obtain ⟨hdZ, e, he, hre, s, hs⟩ := Finset.mem_filter.mp hd1
    have hdv : d.1 ∈ F.vs := hZv hdZ
    have hmZ := (Finset.mem_sdiff.mp hd2).1
    have he' : (edgeOf d hdv).1 ∈ cycE Z := (edgeOf_mem_cycE hdv).mpr ⟨hdZ, hmZ⟩
    have hre' := hstep e _ he he' hre s (edgeOf d hdv).2 (by rw [hs, ed_edgeOf])
    refine (Finset.mem_sdiff.mp hd2).2 (Finset.mem_filter.mpr ⟨hmZ, _, he', hre',
      Fin.rev (edgeOf d hdv).2, ?_⟩)
    rw [ed_rev, ed_edgeOf]
  intro e he
  have : e.1.1 ∈ X := hXZ ▸ (mem_cycE.mp he).1
  obtain ⟨-, e₀, he₀, hre₀, s, hs⟩ := Finset.mem_filter.mp this
  exact hstep e₀ e he₀ he hre₀ s 0 (by rw [hs, ed_zero])

/-- The induced cycle `C = G[Z]` as a circuit of `F.toLMG`. -/
noncomputable def circOf (hcub : F.Cubic) {Z : Finset V} (hZv : Z ⊆ F.vs) (hZc : F.ICyc Z) :
    F.toLMG.OrdinaryCircuit where
  edges := cycE Z
  nonempty := by
    obtain ⟨z, hz⟩ := hZc.1
    obtain ⟨i, hi⟩ := dg_pos.mp (show 0 < F.dg Z z by rw [hZc.2.2 _ hz]; norm_num)
    exact ⟨_, (edgeOf_mem_cycE (hZv hz)).mpr ⟨hz, hi⟩⟩
  connected := cycE_connected hZv hZc
  twoRegular := fun w hw ↦ by
    rw [degreeIn_cycE hcub w ((mem_support_cycE hZc).mp hw)]
    exact hZc.2.2 _ ((mem_support_cycE hZc).mp hw)

end Frame

namespace Pres

open Frame

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V}

section General

variable {C : F.toLMG.OrdinaryCircuit} (T : C.restricted.EulerTour)

/-- The vertex of the circuit at the end of position `p`. -/
noncomputable def wp (p : T.Pos) : V := (αP T p).1

/-- The index of the third dart at `wp p`. -/
noncomputable def κP (p : T.Pos) : Fin 3 := -((αP T p).2 + (δP T (T.next p)).2)

theorem δP_next (p : T.Pos) : δP T (T.next p) = (wp T p, (δP T (T.next p)).2) :=
  Prod.ext (αP_fst T p).symm rfl

theorem αP_eta (p : T.Pos) : αP T p = (wp T p, (αP T p).2) := rfl

end General

variable {hcub : F.Cubic} {Z : Finset V} {hZv : Z ⊆ F.vs} {hZc : F.ICyc Z}
  (T : (circOf hcub hZv hZc).restricted.EulerTour)

theorem δP_mem (p : T.Pos) : (δP T p).1 ∈ Z := ed_mem_of_cycE (eP_mem T p) _

theorem αP_mem (p : T.Pos) : (αP T p).1 ∈ Z := ed_mem_of_cycE (eP_mem T p) _

theorem mate_δP_mem (p : T.Pos) : (F.mate (δP T p)).1 ∈ Z := by
  rw [← αP_eq]; exact αP_mem T p

theorem mate_αP_mem (p : T.Pos) : (F.mate (αP T p)).1 ∈ Z := by
  rw [αP_eq, F.mate_mate]; exact δP_mem T p

theorem wp_mem (p : T.Pos) : wp T p ∈ Z := αP_mem T p

theorem ne_αδ (p : T.Pos) : (αP T p).2 ≠ (δP T (T.next p)).2 := fun h ↦
  αP_ne_δP_next hcub T p (Prod.ext (αP_fst T p) h)

theorem mem_Z_iff (p : T.Pos) (k : Fin 3) :
    (F.mate (wp T p, k)).1 ∈ Z ↔ k ≠ κP T p := by
  classical
  set D := (Finset.univ : Finset (Fin 3)).filter fun k ↦ (F.mate (wp T p, k)).1 ∈ Z with hD
  have hDc : D.card = 2 := hZc.2.2 _ (wp_mem T p)
  have hmem : ∀ k, k ∈ D ↔ (F.mate (wp T p, k)).1 ∈ Z := fun k ↦ by simp [hD]
  have ha : (αP T p).2 ∈ D := (hmem _).mpr (mate_αP_mem T p)
  have hc : (δP T (T.next p)).2 ∈ D := by
    rw [hmem, ← δP_next]; exact mate_δP_mem T _
  have hsum := fin3_pair_eq (ne_αδ T p) hDc ha hc
  rw [← hmem, fin3_pair_compl D hDc k, hsum]
  rfl

theorem κP_out (p : T.Pos) : (F.mate (wp T p, κP T p)).1 ∉ Z := fun h ↦
  (mem_Z_iff T p _).mp h rfl

theorem κP_ne_α (p : T.Pos) : (αP T p).2 ≠ κP T p :=
  (mem_Z_iff T p _).mp (mate_αP_mem T p)

theorem κP_ne_δ (p : T.Pos) : (δP T (T.next p)).2 ≠ κP T p :=
  (mem_Z_iff T p _).mp (by rw [← δP_next]; exact mate_δP_mem T _)

theorem wp_injective : Function.Injective (wp T) := by
  intro p q h
  have : T.vertexAt (T.next p) = T.vertexAt (T.next q) := Subtype.ext (by
    rw [vertexAt_fst, vertexAt_fst, ← αP_fst, ← αP_fst]; exact h)
  exact (finRotate _).injective (vertexAt_injective hcub T this)

theorem wp_surj {z : V} (hz : z ∈ Z) : ∃ p, wp T p = z := by
  have hw : (⟨z, hZv hz⟩ : F.VK) ∈ F.toLMG.edgeSupport (circOf hcub hZv hZc).edges :=
    (mem_support_cycE hZc).mpr hz
  have hc := card_occurrence hcub T hw
  obtain ⟨⟨q, hq⟩⟩ : Nonempty (T.Occurrence ⟨z, hZv hz⟩) := Fintype.card_pos_iff.mp (by omega)
  refine ⟨T.prev q, ?_⟩
  show (αP T (T.prev q)).1 = z
  rw [αP_fst, T.next_prev, ← vertexAt_fst, hq]

theorem sum_pos {M : Type*} [AddCommMonoid M] (g : V → M) :
    ∑ p, g (wp T p) = ∑ z ∈ Z, g z := by
  refine Finset.sum_nbij (wp T) (fun p _ ↦ wp_mem T p)
    (fun p _ q _ h ↦ wp_injective T h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨p, hp⟩ := wp_surj T hz
  exact ⟨p, Finset.mem_coe.mpr (Finset.mem_univ _), hp⟩

theorem card_pos_eq : T.n + 1 = Z.card := by
  have := sum_pos T (fun _ ↦ (1 : ℕ))
  simpa using this

end Pres

end GraphPuzzles.EvenCycles
