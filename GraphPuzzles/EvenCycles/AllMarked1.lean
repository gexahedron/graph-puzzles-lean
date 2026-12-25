module

public import GraphPuzzles.EvenCycles.SimpleOdd
public import GraphPuzzles.CycleCovers.General.Theorem
public import GraphPuzzles.Circuits.CircuitEulerTour
public import GraphPuzzles.CycleCovers.TJoin

@[expose] public section

/-!
# Lemma 4.1 (`lem:all-marked`), part 1: the cubic graph `K` as a `LoopMultigraph`

A cubic frame `F` determines the multigraph `F.toLMG` with vertex set `F.vs` and one edge for
each pair `{d, mate d}` of active darts; the edge is represented by the dart of the pair that is
the representative of its class (`IsPos`). The frame's bridgelessness gives
`LoopMultigraph.IsBridgeless`, so the cycle double cover theorem applies; connectivity gives
that a function constant along the edges is constant. For a circuit `C` and an active vertex
`w`, the degree of `w` in `C` is the number of darts at `w` whose edge lies in `C`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace Frame

variable {V : Type*} [DecidableEq V] (F : Frame V)

/-- Darts paired by `mate`. -/
def dartSetoid : Setoid (Dart V) where
  r d d' := d' = d ∨ d' = F.mate d
  iseqv := by
    refine ⟨fun d ↦ Or.inl rfl, fun {d d'} h ↦ ?_, fun {a b c} h1 h2 ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (F.mate_mate d).symm
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (F.mate_mate a)

/-- The representative dart of each edge. -/
def IsPos (d : Dart V) : Prop := (Quotient.mk F.dartSetoid d).out = d

theorem out_cases (d : Dart V) :
    d = (Quotient.mk F.dartSetoid d).out ∨ d = F.mate (Quotient.mk F.dartSetoid d).out :=
  Quotient.mk_out (s := F.dartSetoid) d

theorem mk_mate (d : Dart V) :
    Quotient.mk F.dartSetoid (F.mate d) = Quotient.mk F.dartSetoid d :=
  (Quotient.sound (s := F.dartSetoid) (a := d) (b := F.mate d) (Or.inr rfl)).symm

theorem isPos_mate_iff {d : Dart V} (hd : F.mate d ≠ d) : F.IsPos (F.mate d) ↔ ¬ F.IsPos d := by
  unfold IsPos
  rw [F.mk_mate d]
  have h := F.out_cases d
  generalize (Quotient.mk F.dartSetoid d).out = r at h ⊢
  rcases h with rfl | rfl
  · exact ⟨fun h' ↦ absurd h'.symm hd, fun h' ↦ absurd rfl h'⟩
  · rw [F.mate_mate]
    exact ⟨fun _ h' ↦ hd (by rw [F.mate_mate]; exact h'), fun _ ↦ rfl⟩

theorem isPos_or (d : Dart V) : F.IsPos d ∨ F.IsPos (F.mate d) := by
  by_cases hd : F.mate d = d
  · left
    unfold IsPos
    have h := F.out_cases d
    generalize (Quotient.mk F.dartSetoid d).out = r at h ⊢
    rcases h with rfl | rfl
    · rfl
    · rw [F.mate_mate] at hd; exact hd
  · by_cases h : F.IsPos d
    · exact Or.inl h
    · exact Or.inr ((F.isPos_mate_iff hd).mpr h)

theorem fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> simp

theorem fin2_ends {β : Type*} (s : Fin 2) (f : Fin 2 → β) (h : f 0 = f 1) :
    f s = f (Fin.rev s) := by
  rcases fin2_cases s with rfl | rfl
  · exact h
  · exact h.symm

/-- The active vertices. -/
abbrev VK := {v : V // v ∈ F.vs}

/-- The edges: representative active darts. -/
def EK := {d : Dart V // d.1 ∈ F.vs ∧ F.IsPos d}

noncomputable instance : Fintype F.EK := by
  classical
  exact Fintype.subtype ((F.vs ×ˢ (Finset.univ : Finset (Fin 3))).filter F.IsPos)
    (fun d ↦ by simp [Finset.mem_product])

noncomputable instance : DecidableEq F.EK := Classical.decEq _

/-- The dart of an edge at its side `s`. -/
def ed (e : F.EK) (s : Fin 2) : Dart V := if s = 0 then e.1 else F.mate e.1

theorem ed_vs (e : F.EK) (s : Fin 2) : (F.ed e s).1 ∈ F.vs := by
  unfold ed; split_ifs
  · exact e.2.1
  · exact F.mate_vs _ e.2.1

/-- The cubic graph `K` of a frame. -/
def toLMG : LoopMultigraph F.VK F.EK where
  endAt e s := ⟨(F.ed e s).1, F.ed_vs e s⟩

@[simp] theorem toLMG_endAt (e : F.EK) (s : Fin 2) :
    (F.toLMG.endAt e s).1 = (F.ed e s).1 := rfl

theorem ed_rev (e : F.EK) (s : Fin 2) : F.ed e (Fin.rev s) = F.mate (F.ed e s) := by
  fin_cases s
  · simp [ed, Fin.rev]
  · simp [ed, Fin.rev, F.mate_mate]

theorem ed_zero (e : F.EK) : F.ed e 0 = e.1 := by simp [ed]
theorem ed_one (e : F.EK) : F.ed e 1 = F.mate e.1 := by simp [ed]

variable {F}

/-- The edge of an active dart, with the side of the dart. -/
noncomputable def edgeOf (d : Dart V) (hd : d.1 ∈ F.vs) : F.EK × Fin 2 := by
  classical
  exact if h : F.IsPos d then (⟨d, hd, h⟩, 0) else
    (⟨F.mate d, F.mate_vs d hd, (F.isPos_or d).resolve_left h⟩, 1)

theorem ed_edgeOf (d : Dart V) (hd : d.1 ∈ F.vs) :
    F.ed (edgeOf d hd).1 (edgeOf d hd).2 = d := by
  classical
  unfold edgeOf
  split_ifs with h
  · simp [ed]
  · simp [ed, F.mate_mate]

theorem ed_injective (hcub : F.Cubic) {e e' : F.EK} {s s' : Fin 2}
    (h : F.ed e s = F.ed e' s') : e = e' ∧ s = s' := by
  have hnd : ∀ x : F.EK, F.mate x.1 ≠ x.1 := fun x ↦ hcub _ x.2.1
  have hpos : ∀ x : F.EK, ¬ F.IsPos (F.mate x.1) := fun x ↦
    fun h' ↦ ((F.isPos_mate_iff (hnd x)).mp h') x.2.2
  rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
    simp only [ed_zero, ed_one] at h
  · exact ⟨Subtype.ext h, rfl⟩
  · exfalso; exact hpos e' (by rw [← h]; exact e.2.2)
  · exfalso; exact hpos e (by rw [h]; exact e'.2.2)
  · exact ⟨Subtype.ext (F.mate_injective h), rfl⟩

theorem edgeOf_ed (hcub : F.Cubic) (e : F.EK) (s : Fin 2) :
    edgeOf (F.ed e s) (F.ed_vs e s) = (e, s) := by
  have := ed_edgeOf (F.ed e s) (F.ed_vs e s)
  obtain ⟨h1, h2⟩ := ed_injective hcub this
  exact Prod.ext h1 h2

theorem edgeOf_mate (hcub : F.Cubic) (d : Dart V) (hd : d.1 ∈ F.vs) :
    (edgeOf (F.mate d) (F.mate_vs d hd)).1 = (edgeOf d hd).1 := by
  have h1 := ed_edgeOf d hd
  set p := edgeOf d hd
  have : F.mate d = F.ed p.1 (Fin.rev p.2) := by rw [F.ed_rev, h1]
  have h2 := edgeOf_ed hcub p.1 (Fin.rev p.2)
  simp only [← this] at h2
  rw [h2]

theorem edgeOf_eq_iff (hcub : F.Cubic) {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs) :
    (edgeOf d hd).1 = (edgeOf d' hd').1 ↔ d' = d ∨ d' = F.mate d := by
  constructor
  · intro h
    have e1 := ed_edgeOf d hd
    have e2 := ed_edgeOf d' hd'
    rw [h] at e1
    generalize (edgeOf d' hd').1 = E at e1 e2
    generalize (edgeOf d hd).2 = s at e1
    generalize (edgeOf d' hd').2 = s' at e2
    subst e1 e2
    rcases fin2_cases s with rfl | rfl <;> rcases fin2_cases s' with rfl | rfl <;>
      simp [ed_zero, ed_one, F.mate_mate]
  · rintro (rfl | rfl)
    · rfl
    · exact (edgeOf_mate hcub d hd).symm

theorem edgeOf_congr {d d' : Dart V} (h : d = d') (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs) :
    edgeOf d hd = edgeOf d' hd' := by subst h; rfl

theorem endAt_edgeOf (d : Dart V) (hd : d.1 ∈ F.vs) :
    F.toLMG.endAt (edgeOf d hd).1 (edgeOf d hd).2 = ⟨d.1, hd⟩ :=
  Subtype.ext (by simp only [toLMG_endAt, ed_edgeOf])

theorem endAt_edgeOf_rev (d : Dart V) (hd : d.1 ∈ F.vs) :
    F.toLMG.endAt (edgeOf d hd).1 (Fin.rev (edgeOf d hd).2) = ⟨(F.mate d).1, F.mate_vs d hd⟩ :=
  Subtype.ext (by simp only [toLMG_endAt, ed_rev, ed_edgeOf])

/-! ### Bridgelessness and connectivity -/

theorem toLMG_bridgeless (hcub : F.Cubic) (hbr : F.Bridgeless) : F.toLMG.IsBridgeless := by
  classical
  intro e c hc
  by_contra hne
  set c₀ := c (F.toLMG.endAt e 0)
  set X : Finset V := (F.vs.attach.filter fun x ↦ c x = c₀).map (Function.Embedding.subtype _)
  have hX : ∀ v, v ∈ X ↔ ∃ hv : v ∈ F.vs, c ⟨v, hv⟩ = c₀ := by
    intro v
    simp only [X, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨hv, h⟩; exact ⟨⟨v, hv⟩, h, rfl⟩
  have hXs : X ⊆ F.vs := fun v hv ↦ ((hX v).mp hv).1
  have hcut : F.cut X = {e.1} := by
    ext d
    simp only [Finset.mem_singleton, mem_cut]
    constructor
    · rintro ⟨hdX, hnd, hout⟩
      obtain ⟨hdv, hdc⟩ := (hX d.1).mp hdX
      have hpe : (edgeOf d hdv).1 = e := by
        by_contra hpe
        apply hout
        refine (hX _).mpr ⟨F.mate_vs d hdv, ?_⟩
        have := fin2_ends (edgeOf d hdv).2 (fun s ↦ c (F.toLMG.endAt (edgeOf d hdv).1 s))
          (hc _ hpe)
        simp only [endAt_edgeOf, endAt_edgeOf_rev] at this
        rw [← this, hdc]
      have hp := ed_edgeOf d hdv
      rw [hpe] at hp
      rcases fin2_cases (edgeOf d hdv).2 with hs | hs
      · rw [hs, ed_zero] at hp; exact hp.symm
      · exfalso
        rw [hs, ed_one] at hp
        apply hout
        rw [← hp, F.mate_mate]
        exact (hX _).mpr ⟨e.2.1, rfl⟩
    · rintro rfl
      refine ⟨(hX _).mpr ⟨e.2.1, rfl⟩, hcub _ e.2.1, fun h ↦ hne ?_⟩
      obtain ⟨hv, h⟩ := (hX _).mp h
      rw [← h]
      rfl
  exact hbr X hXs (by rw [hcut]; rfl)

theorem const_of_edges (_hcub : F.Cubic) (hcon : F.Connected) {β : Type*} (g : F.VK → β)
    (hg : ∀ e : F.EK, g (F.toLMG.endAt e 0) = g (F.toLMG.endAt e 1)) (x y : F.VK) :
    g x = g y := by
  classical
  by_contra hne
  set X : Finset V := (F.vs.attach.filter fun z ↦ g z = g x).map (Function.Embedding.subtype _)
  have hX : ∀ v, v ∈ X ↔ ∃ hv : v ∈ F.vs, g ⟨v, hv⟩ = g x := by
    intro v
    simp only [X, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨hv, h⟩; exact ⟨⟨v, hv⟩, h, rfl⟩
  have hXs : X ⊆ F.vs := fun v hv ↦ ((hX v).mp hv).1
  have hXne : X.Nonempty := ⟨x.1, (hX _).mpr ⟨x.2, rfl⟩⟩
  have hXv : X ≠ F.vs := by
    intro h
    have : y.1 ∈ X := by rw [h]; exact y.2
    obtain ⟨hv, h'⟩ := (hX _).mp this
    exact hne h'.symm
  obtain ⟨d, hd⟩ := hcon.2 X hXs hXne hXv
  obtain ⟨hdX, hnd, hout⟩ := (mem_cut F).mp hd
  obtain ⟨hdv, hdg⟩ := (hX _).mp hdX
  apply hout
  refine (hX _).mpr ⟨F.mate_vs d hdv, ?_⟩
  have := fin2_ends (edgeOf d hdv).2 (fun s ↦ g (F.toLMG.endAt (edgeOf d hdv).1 s)) (hg _)
  simp only [endAt_edgeOf, endAt_edgeOf_rev] at this
  rw [← this, hdg]

/-! ### Degrees in circuits -/

/-- The darts at `w` whose edges lie in `S`. -/
noncomputable def dartsIn (S : Finset F.EK) (w : V) (hw : w ∈ F.vs) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun k ↦ (edgeOf (w, k) hw).1 ∈ S

theorem card_dartsIn (hcub : F.Cubic) (S : Finset F.EK) (w : F.VK) :
    (dartsIn S w.1 w.2).card = F.toLMG.degreeIn S w := by
  classical
  unfold LoopMultigraph.degreeIn dartsIn
  symm
  refine Finset.card_bij (fun h _ ↦ (F.ed h.1 h.2).2) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hw : F.ed h.1 h.2 = (w.1, (F.ed h.1 h.2).2) := by
      refine Prod.ext ?_ rfl
      have := congrArg Subtype.val hh.2
      simpa using this
    rw [edgeOf_congr hw.symm w.2 (F.ed_vs _ _), edgeOf_ed hcub]
    exact hh.1
  · intro h₁ hh₁ h₂ hh₂ he
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hh₁ hh₂
    have hw1 : (F.ed h₁.1 h₁.2).1 = w.1 := by simpa using congrArg Subtype.val hh₁.2
    have hw2 : (F.ed h₂.1 h₂.2).1 = w.1 := by simpa using congrArg Subtype.val hh₂.2
    have : F.ed h₁.1 h₁.2 = F.ed h₂.1 h₂.2 := Prod.ext (hw1.trans hw2.symm) he
    obtain ⟨a, b⟩ := ed_injective hcub this
    exact Prod.ext a b
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨edgeOf (w.1, k) w.2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨hk, Subtype.ext ?_⟩
      simp only [toLMG_endAt, ed_edgeOf]
    · simp only [ed_edgeOf]

theorem mem_dartsIn {S : Finset F.EK} {w : V} {hw : w ∈ F.vs} {k : Fin 3} :
    k ∈ dartsIn S w hw ↔ (edgeOf (w, k) hw).1 ∈ S := by
  classical
  simp [dartsIn]

end Frame

end GraphPuzzles.EvenCycles
