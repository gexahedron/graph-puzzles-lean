module

public import GraphPuzzles.FlowPolynomial.Recurrence

@[expose] public section

/-!
# Removing a vertex from a multipole

Let `v` be a vertex of a multipole `P = (G, att)` without loops at `v`, whose half-edges are
`(f k, ι k)` for `k : I` and whose dangling edges are `g j` for `j : J` (`VData`).  Removing `v`
gives the multipole `P - v` (`VData.G0`, `VData.att0`) on `{u // u ≠ v}`: the edges `f k` become
dangling edges `inr k` at their other ends.  Reattaching `v` (the local piece `rR I`) recovers `P`
(`VData.miso`).

For `I = Fin 2`, `J = Unit` the reattached multipole is `Y(P - v)` of Lemma recurrence (ii); for
`I = Unit`, `J = Fin 2` it is `(P - v)'` of Lemma recurrence (i).  For `J = Empty` and `I` the
half-edges at `v` it is `G` itself, which turns a cubic multigraph into a `3`-pole `P` with
`A(P) = G`.

Also: the multipole degrees and connectivity of `P - v`.
-/

namespace GraphPuzzles.FlowPolynomial

open GraphPuzzles LoopMultigraph

universe uV uE uD

set_option linter.unusedSectionVars false

variable {V : Type uV} {E : Type uE} {D : Type uD}
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] [DecidableEq D]

/-- The local piece reattaching a removed vertex `inr ()` along the dangling edges `I`. -/
def rR (I : Type) : I → Fin 2 → I ⊕ Unit := fun k ↦ ![Sum.inl k, Sum.inr ()]

@[simp] theorem rR_zero {I : Type} (k : I) : rR I k 0 = Sum.inl k := rfl
@[simp] theorem rR_one {I : Type} (k : I) : rR I k 1 = Sum.inr () := rfl

/-- `G - v` is connected: every colouring constant along the edges avoiding `v` is constant off
`v`. -/
def ConnOff (G : LoopMultigraph V E) (v : V) : Prop :=
  ∀ c : V → Bool, (∀ e, G.endAt e 0 ≠ v → G.endAt e 1 ≠ v → c (G.endAt e 0) = c (G.endAt e 1)) →
    ∀ x y, x ≠ v → y ≠ v → c x = c y

/-- The vertices of `P - v` together with `v`. -/
def vEquiv (v : V) : {u : V // u ≠ v} ⊕ Unit ≃ V where
  toFun := Sum.elim Subtype.val (fun _ ↦ v)
  invFun u := if h : u = v then Sum.inr () else Sum.inl ⟨u, h⟩
  left_inv x := by
    rcases x with ⟨u, hu⟩ | _
    · simp [hu]
    · simp
  right_inv u := by by_cases h : u = v <;> simp [h]

@[simp] theorem vEquiv_inl (v : V) (u : {u : V // u ≠ v}) : vEquiv v (Sum.inl u) = u.1 := rfl
@[simp] theorem vEquiv_inr (v : V) (x : Unit) : vEquiv v (Sum.inr x) = v := rfl

section Removal

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Local data at a vertex `v` of a multipole. -/
structure VData (G : LoopMultigraph V E) (att : D → V) (v : V) (f : I → E) (ι : I → Fin 2)
    (g : J → D) : Prop where
  f_inj : Function.Injective f
  g_inj : Function.Injective g
  f_end : ∀ k, G.endAt (f k) (ι k) = v
  f_other : ∀ k, G.endAt (f k) (Fin.rev (ι k)) ≠ v
  f_all : ∀ e i, G.endAt e i = v → ∃ k, e = f k
  g_end : ∀ j, att (g j) = v
  g_all : ∀ d, att d = v → ∃ j, d = g j

variable {G : LoopMultigraph V E} {att : D → V} {v : V} {f : I → E} {ι : I → Fin 2} {g : J → D}

namespace VData

variable (H : VData G att v f ι g)

/-- The internal graph of `P - v`. -/
def G0 : LoopMultigraph {u : V // u ≠ v} {e : E // e ∉ Finset.univ.image f} where
  endAt e i := ⟨G.endAt e.1 i, fun h ↦ by
    obtain ⟨k, hk⟩ := H.f_all _ _ h; exact e.2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩)⟩

/-- The dangling edges of `P - v`. -/
def att0 : {d : D // d ∉ Finset.univ.image g} ⊕ I → {u : V // u ≠ v} :=
  Sum.elim (fun d ↦ ⟨att d.1, fun h ↦ by
      obtain ⟨j, hj⟩ := H.g_all _ h; exact d.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩)⟩)
    (fun k ↦ ⟨G.endAt (f k) (Fin.rev (ι k)), H.f_other k⟩)

@[simp] theorem G0_endAt (e : {e : E // e ∉ Finset.univ.image f}) (i : Fin 2) :
    (H.G0.endAt e i).1 = G.endAt e.1 i := rfl
@[simp] theorem att0_inl (d : {d : D // d ∉ Finset.univ.image g}) : (H.att0 (Sum.inl d)).1 = att d.1 := rfl
@[simp] theorem att0_inr (k : I) : (H.att0 (Sum.inr k)).1 = G.endAt (f k) (Fin.rev (ι k)) := rfl

/-- The internal graph of the reattached multipole. -/
abbrev GR := glue H.G0 (fun k ↦ H.att0 (Sum.inr k)) (rR I)

/-- The dangling edges of the reattached multipole. -/
def attR : {d : D // d ∉ Finset.univ.image g} ⊕ J → {u : V // u ≠ v} ⊕ Unit :=
  Sum.elim (fun d ↦ Sum.inl (H.att0 (Sum.inl d))) (fun _ ↦ Sum.inr ())

/-- The edges of `P`. -/
noncomputable def edgeEquiv : {e : E // e ∉ Finset.univ.image f} ⊕ I ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val f) (by
    constructor
    · rintro (e | k) (e' | k') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, h.symm⟩) e.2
      · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h⟩) e'.2
      · exact congrArg Sum.inr (H.f_inj h)
    · intro e
      by_cases h : ∃ k, e = f k
      · obtain ⟨k, rfl⟩ := h; exact ⟨Sum.inr k, rfl⟩
      · refine ⟨Sum.inl ⟨e, fun hm ↦ h ?_⟩, rfl⟩
        obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
        exact ⟨k, hk.symm⟩)

/-- The dangling edges of `P`. -/
noncomputable def danglingEquiv : {d : D // d ∉ Finset.univ.image g} ⊕ J ≃ D :=
  Equiv.ofBijective (Sum.elim Subtype.val g) (by
    constructor
    · rintro (d | j) (d' | j') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, h.symm⟩) d.2
      · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩) d'.2
      · exact congrArg Sum.inr (H.g_inj h)
    · intro d
      by_cases h : ∃ j, d = g j
      · obtain ⟨j, rfl⟩ := h; exact ⟨Sum.inr j, rfl⟩
      · refine ⟨Sum.inl ⟨d, fun hm ↦ h ?_⟩, rfl⟩
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hm
        exact ⟨j, hj.symm⟩)

/-- Reattaching `v` to `P - v` gives `P`. -/
noncomputable def miso : MIso H.GR H.attR G att where
  σ := vEquiv v
  τ := H.edgeEquiv
  δ := H.danglingEquiv
  fl := Sum.elim (fun _ ↦ false) (fun k ↦ decide (ι k = 0))
  hend x i := by
    rcases x with e | k
    · simp [edgeEquiv]
    · have h := H.f_end k
      simp only [edgeEquiv, Equiv.ofBijective_apply, Sum.elim_inr, glue_inr]
      rcases fin2_cases (ι k) with hk | hk <;> rw [hk] at h <;> fin_cases i <;>
        simp [hk, h, place]
  hatt x := by
    rcases x with d | j
    · rfl
    · exact H.g_end j

theorem mdeg_GR_inl (u : {u : V // u ≠ v}) : mdeg H.GR H.attR (Sum.inl u) = mdeg H.G0 H.att0 u := by
  unfold mdeg
  rw [degree_glue_inl]
  simp only [Fin.sum_univ_two, rR_zero, rR_one, place_inl, place_inr, Sum.inl.injEq,
    reduceCtorEq, ite_false, add_zero, Fintype.sum_sum_type, attR, Sum.elim_inl, Sum.elim_inr]
  simp only [Finset.sum_const_zero, add_zero]
  ring

theorem isCubic_G0 (hc : IsCubicMP G att) : IsCubicMP H.G0 H.att0 := fun u ↦ by
  rw [← H.mdeg_GR_inl]; exact (H.miso.isCubic_iff.mpr hc) _

theorem connected_G0 (hc : ConnOff G v) : H.G0.IsConnected := by
  intro c0 hc0 x y
  let c : V → Bool := fun u ↦ if h : u = v then false else c0 ⟨u, h⟩
  have := hc c (fun e h0 h1 ↦ ?_) x.1 y.1 x.2 y.2
  · simpa [c, x.2, y.2] using this
  have he : e ∉ Finset.univ.image f := by
    intro hm
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hm
    rcases fin2_cases (ι k) with hk | hk
    · exact h0 (hk ▸ H.f_end k)
    · exact h1 (hk ▸ H.f_end k)
  have := hc0 ⟨e, he⟩
  simpa [c, h0, h1, G0] using this

theorem card_V0 : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end VData

end Removal

end GraphPuzzles.FlowPolynomial
