module

public import GraphPuzzles.GroupColourings.Frame
public import GraphPuzzles.GroupColourings.StartingData

@[expose] public section

/-!
# The first coordinate and Lemma 3.1 at the level of the graph (GP V.3, Section 3)

Let `G` be a bridgeless cubic graph, `M` a `1`-factor, `F = G − E(M)`, `U ⊆ M` as in Lemma 2.1
and `R = M \ U`, and fix a cyclic orientation of the circuits of `F` (a `Frame`): `e⁺(v)` is
`Fr.outE v`, `e⁻(v)` is `Fr.outE (Fr.nx.symm v)` and `e_v` is `Fr.mE v`.  A vertex is *special*
if `e_v ∈ U` and *ordinary* otherwise.

* `exists_first_coordinate_graph` (Section 3.1): there is `f : E → ℤ₃`, zero on `R` and `±1`
  elsewhere, that changes sign along each circuit exactly at the ordinary vertices (`(3.1)`,
  `eq:f-rule`) and whose value on an edge of `U` is the common value on the four edges of `F` at
  its ends.
* `q_exists_graph` (**Lemma 3.1**, `lem:q-exists`): for every `f` satisfying `(3.1)` there is
  `q : R → {1, -1}` such that `b_C(q) = ∑_{v ∈ V_ord(C)} f(e⁻(v)) q(e_v)` is `0` when
  `deg_U(C) = 0` and non-zero when `deg_U(C) = 1` (`(3.5)`, `eq:target`).

Both are reductions to the abstract statements `exists_first_coordinate` and `q_exists`, along
the same dictionary as `exists_properColouring_of_startingData`.
-/

namespace GraphPuzzles.GroupColourings

open Equiv Equiv.Perm Finset LoopMultigraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Dictionary

variable {G : LoopMultigraph V E} {M : Finset E} (Fr : Frame G M)

/-- The ends `endAt e 0` of the edges of `U`, as a set of representatives. -/
def Frame.reps (U : Finset E) : Finset V := Finset.univ.filter fun v ↦ Fr.mE v ∈ U ∧ Fr.mi v = 0

theorem Frame.mem_reps_or (U : Finset E) (v : V) :
    (v ∈ Fr.reps U ∨ Fr.m v ∈ Fr.reps U) ↔ Fr.mE v ∈ U := by
  have hc2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  simp only [Frame.reps, Finset.mem_filter, Finset.mem_univ, true_and, Fr.mE_m]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro h
    rcases hc2 (Fr.mi v) with hi | hi
    · exact Or.inl ⟨h, hi⟩
    · exact Or.inr ⟨h, by rw [Fr.mi_m, hi]; rfl⟩

theorem Frame.acyclic_reps {U : Finset E} (hac : IsAcyclicFor (qEnds G M) U) :
    IsAcyclicFor (fun u ↦ ![circ G M u, circ G M (Fr.m u)]) (Fr.reps U) := by
  have hend0 : ∀ u ∈ Fr.reps U, G.endAt (Fr.mE u) 0 = u := by
    intro u hu
    have := (Finset.mem_filter.mp hu).2.2
    rw [← this]; exact Fr.mE_end u
  have hend1 : ∀ u ∈ Fr.reps U, G.endAt (Fr.mE u) 1 = Fr.m u := by
    intro u hu
    have := (Finset.mem_filter.mp hu).2.2
    simp only [Frame.m, this]; rfl
  intro Z hZ hne hev
  have hinj : Set.InjOn Fr.mE Z := by
    intro u hu w hw h
    rw [← hend0 u (hZ hu), ← hend0 w (hZ hw)]
    exact congrArg (fun e ↦ G.endAt e 0) h
  refine hac (Z.image Fr.mE) ?_ (hne.image _) ?_
  · intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp (hZ hu)).2.1
  · intro w
    refine Eq.trans ?_ (hev w)
    rw [pdeg, Finset.sum_image hinj, pdeg]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [qEnds, hend0 u (hZ hu), hend1 u (hZ hu), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1

theorem Frame.qdeg_eq (S : Finset E) (hS : S ⊆ M) (C : Circ G M) :
    qdeg G M S C = (Finset.univ.filter fun v ↦ circ G M v = C ∧ Fr.mE v ∈ S).card :=
  Fr.card_halfEdges_eq S hS (fun v ↦ circ G M v = C)

/-- Condition (ii) of Lemma 2.1 in terms of the vertices. -/
theorem Frame.closed_of_vertices {U : Finset E} {Z : Finset (Circ G M)}
    (hZ : ∀ v, Fr.mE v ∉ U → circ G M v ∈ Z → circ G M (Fr.m v) ∈ Z) :
    ∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z) := by
  intro e he
  obtain ⟨heM, heU⟩ := Finset.mem_sdiff.mp he
  have hv : ∀ i, Fr.mE (G.endAt e i) ∉ U := fun i ↦ by rw [(Fr.mE_unique e heM i).1]; exact heU
  have hm : ∀ i, Fr.m (G.endAt e i) = G.endAt e (Fin.rev i) := by
    intro i
    simp only [Frame.m, (Fr.mE_unique e heM i).1, (Fr.mE_unique e heM i).2]
  constructor
  · intro h
    have := hZ _ (hv 0) h
    rw [hm] at this
    exact this
  · intro h
    have := hZ _ (hv 1) h
    rw [hm] at this
    exact this

end Dictionary

/-- **Section 3.1: the first coordinate.** There is `f : E(G) → ℤ₃` with `f = 0` on `E(R)`,
`f = ±1` on `E(F) ∪ E(U)`, `f(e⁺(v)) = -f(e⁻(v))` at the ordinary vertices,
`f(e⁺(v)) = f(e⁻(v))` at the special ones, and `f(e_v) = f(e⁺(v))` when `e_v ∈ U`. -/
theorem exists_first_coordinate_graph (G : LoopMultigraph V E) {M : Finset E} (Fr : Frame G M)
    (U : Finset E) (hac : IsAcyclicFor (qEnds G M) U)
    (hi : ∀ C, Even (qdeg G M (M \ U) C)) :
    ∃ f : E → ZMod 3, (∀ e ∈ M \ U, f e = 0) ∧ (∀ e, e ∉ M \ U → f e = 1 ∨ f e = -1) ∧
      (∀ v, Fr.mE v ∉ U → f (Fr.outE v) = -f (Fr.outE (Fr.nx.symm v))) ∧
      (∀ v, Fr.mE v ∈ U → f (Fr.outE v) = f (Fr.outE (Fr.nx.symm v))) ∧
      ∀ v, Fr.mE v ∈ U → f (Fr.mE v) = f (Fr.outE v) := by
  classical
  have hi' : ∀ C, Even (Finset.univ.filter
      fun v ↦ circ G M v = C ∧ ¬ (v ∈ Fr.reps U ∨ Fr.m v ∈ Fr.reps U)).card := by
    intro C
    have := hi C
    rw [Fr.qdeg_eq _ Finset.sdiff_subset] at this
    convert this using 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fr.mem_reps_or, Finset.mem_sdiff,
      Fr.mE_mem v]
  obtain ⟨σ, hσo, hσs, hσm⟩ := exists_first_coordinate Fr.nx Fr.m Fr.m_m (circ G M) Fr.circ_nx
    (fun v w h ↦ Fr.sameCycle_of_circ h) (Fr.reps U) (Fr.acyclic_reps hac) hi'
  let f : E → ZMod 3 := fun e ↦
    if e ∈ M then (if e ∈ U then sgn (σ (G.endAt e 0)) else 0)
    else sgn (σ (G.endAt e (Fr.tail e)))
  have hfout : ∀ v, f (Fr.outE v) = sgn (σ v) := by
    intro v
    simp only [f, ite_eq_right (Fr.outE_notMem v), Fr.outE_tail]
  have hfm : ∀ v, Fr.mE v ∈ U → f (Fr.mE v) = sgn (σ v) := by
    intro v hv
    have hsp : v ∈ Fr.reps U ∨ Fr.m v ∈ Fr.reps U := (Fr.mem_reps_or U v).mpr hv
    simp only [f, ite_eq_left (Fr.mE_mem v), ite_eq_left hv]
    have hc2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hc2 (Fr.mi v) with h | h
    · rw [← h, Fr.mE_end]
    · have : G.endAt (Fr.mE v) 0 = Fr.m v := by
        simp only [Frame.m, h]; rfl
      rw [this, hσm v hsp]
  refine ⟨f, fun e he ↦ ?_, fun e he ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨heM, heU⟩ := Finset.mem_sdiff.mp he
    simp only [f, ite_eq_left heM, ite_eq_right heU]
  · by_cases heM : e ∈ M
    · have heU : e ∈ U := by
        by_contra h; exact he (Finset.mem_sdiff.mpr ⟨heM, h⟩)
      simp only [f, ite_eq_left heM, ite_eq_left heU]
      exact sgn_cases _
    · simp only [f, ite_eq_right heM]
      exact sgn_cases _
  · have hsp : ¬ (v ∈ Fr.reps U ∨ Fr.m v ∈ Fr.reps U) := fun h ↦ hv ((Fr.mem_reps_or U v).mp h)
    rw [hfout, hfout, hσo v hsp, sgn_add, sgn_one]
    ring
  · have hsp : v ∈ Fr.reps U ∨ Fr.m v ∈ Fr.reps U := (Fr.mem_reps_or U v).mpr hv
    rw [hfout, hfout, hσs v hsp]
  · rw [hfm v hv, hfout]

/-- **Lemma 3.1** (`lem:q-exists`).  Let `G` be a bridgeless cubic graph, `M` a `1`-factor and
`U ⊆ M` satisfying condition (ii) of Lemma 2.1, fix a cyclic orientation of the circuits of
`F = G − E(M)`, and let `f` be `±1` on `E(F)` and change sign along each circuit exactly at the
ordinary vertices (`(3.1)`).  Then there is `q : E(R) → {1, -1}`, `R = M \ U`, such that for
every circuit `C` of `F` the sum `b_C(q) = ∑_{v ∈ V_ord(C)} f(e⁻(v)) q(e_v)` vanishes if
`deg_U(C) = 0` and does not vanish if `deg_U(C) = 1` (`(3.5)`). -/
theorem q_exists_graph (G : LoopMultigraph V E) (hcubic : ∀ v, G.degree v = 3)
    (hb : G.IsBridgeless) {M : Finset E} (U : Finset E)
    (hii : ∀ Z : Finset (Circ G M), (∀ e ∈ M \ U, (qEnds G M e 0 ∈ Z ↔ qEnds G M e 1 ∈ Z)) →
      Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card)
    (Fr : Frame G M) (f : E → ZMod 3) (hf : ∀ v, f (Fr.outE v) = 1 ∨ f (Fr.outE v) = -1)
    (hford : ∀ v, Fr.mE v ∉ U → f (Fr.outE v) = -f (Fr.outE (Fr.nx.symm v)))
    (hfspec : ∀ v, Fr.mE v ∈ U → f (Fr.outE v) = f (Fr.outE (Fr.nx.symm v))) :
    ∃ q : E → ZMod 3, (∀ e ∈ M \ U, q e = 1 ∨ q e = -1) ∧ ∀ C : Circ G M,
      (qdeg G M U C = 0 → ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C ∧ Fr.mE v ∉ U),
          f (Fr.outE (Fr.nx.symm v)) * q (Fr.mE v) = 0) ∧
      (qdeg G M U C = 1 → ∑ v ∈ Finset.univ.filter (fun v ↦ circ G M v = C ∧ Fr.mE v ∉ U),
          f (Fr.outE (Fr.nx.symm v)) * q (Fr.mE v) ≠ 0) := by
  classical
  have hloop := loopless_of_bridgeless G hcubic hb
  -- the ordinary vertices and the edges of `R`
  let ord : V → Prop := fun v ↦ Fr.mE v ∉ U
  let X := {v : V // ord v}
  have hXm : ∀ v, ord v → ord (Fr.m v) := fun v hv ↦ by
    simp only [ord, Fr.mE_m]; exact hv
  let rf : X → X := fun x ↦ ⟨Fr.m x.1, hXm x.1 x.2⟩
  have hrf : Function.Involutive rf := fun x ↦ Subtype.ext (Fr.m_m x.1)
  let r : Perm X := hrf.toPerm
  have hr : ∀ x, r (r x) = x := hrf
  have hr0 : ∀ x, r x ≠ x := fun x h ↦ Fr.m_ne hloop x.1 (congrArg Subtype.val h)
  let cX : X → Circ G M := fun x ↦ circ G M x.1
  let εX : X → ZMod 3 := fun x ↦ f (Fr.outE (Fr.nx.symm x.1))
  have hεX : ∀ x, εX x = 1 ∨ εX x = -1 := fun x ↦ hf _
  -- the parity `σ` of `f` and the balance of the signs on every circuit
  let σ : V → ZMod 2 := fun v ↦ if f (Fr.outE v) = 1 then 0 else 1
  have hm1 : (-1 : ZMod 3) ≠ 1 := by decide
  have hσf : ∀ v, sgn (σ v) = f (Fr.outE v) := by
    intro v
    simp only [σ]
    rcases hf v with h | h
    · rw [ite_eq_left h, h]; rfl
    · rw [ite_eq_right (by rw [h]; exact hm1), h, sgn_one]
  have hflip : ∀ a b : ZMod 3, (a = 1 ∨ a = -1) → b = -a →
      (if b = 1 then (0 : ZMod 2) else 1) = (if a = 1 then 0 else 1) + 1 := by decide
  have hσ1 : ∀ v, ord v → σ v = σ (Fr.nx.symm v) + 1 := fun v hv ↦
    hflip _ _ (hf (Fr.nx.symm v)) (hford v hv)
  have hσ2 : ∀ v, ¬ ord v → σ v = σ (Fr.nx.symm v) := by
    intro v hv
    have h := hfspec v (not_not.mp hv)
    simp only [σ, h]
  have hbal : ∀ C, (univ.filter fun x ↦ cX x = C ∧ εX x = 1).card =
      (univ.filter fun x ↦ cX x = C ∧ εX x = -1).card := by
    intro C
    have hb := balance_of_first_coordinate Fr.nx (circ G M) Fr.circ_nx ord σ hσ1 hσ2 C
    have e : ∀ (P : V → Prop) [DecidablePred P],
        (univ.filter fun x : X ↦ P x.1).card = (univ.filter fun v ↦ P v ∧ ord v).card := by
      intro P _
      have := sum_subtype_filter ord P (fun _ ↦ (1 : ℕ))
      simpa using this
    have e1 := e (fun v ↦ circ G M v = C ∧ f (Fr.outE (Fr.nx.symm v)) = 1)
    have e2 := e (fun v ↦ circ G M v = C ∧ f (Fr.outE (Fr.nx.symm v)) = -1)
    simp only [cX, εX]
    rw [e1, e2]
    have hs1 : ∀ a : ZMod 2, sgn a = 1 ↔ a = 0 := by decide
    have hs2 : ∀ a : ZMod 2, sgn a = -1 ↔ a = 1 := by decide
    convert hb using 2
    · apply Finset.filter_congr; intro v _
      rw [← hσf, hs1]; tauto
    · apply Finset.filter_congr; intro v _
      rw [← hσf, hs2]; tauto
  have hpar : ∀ Z : Finset (Circ G M), (∀ x, cX x ∈ Z → cX (r x) ∈ Z) →
      Even (Z.filter fun C ↦ Odd (qdeg G M U C)).card := by
    intro Z hZ
    exact hii Z (Fr.closed_of_vertices fun v hv hvZ ↦ hZ ⟨v, hv⟩ hvZ)
  obtain ⟨q, hq1, hqr, hqb⟩ := q_exists cX εX hεX hr hr0 (qdeg G M U) hbal hpar
  -- `q` as a function on the edges
  have hord0 : ∀ e ∈ M \ U, ord (G.endAt e 0) := by
    intro e he
    obtain ⟨heM, heU⟩ := Finset.mem_sdiff.mp he
    simp only [ord, (Fr.mE_unique e heM 0).1]
    exact heU
  let qE : E → ZMod 3 := fun e ↦ if h : e ∈ M \ U then q ⟨G.endAt e 0, hord0 e h⟩ else 0
  have hqE : ∀ v (hv : ord v), qE (Fr.mE v) = q ⟨v, hv⟩ := by
    intro v hv
    have hmem : Fr.mE v ∈ M \ U := Finset.mem_sdiff.mpr ⟨Fr.mE_mem v, hv⟩
    simp only [qE, dite_eq_left hmem]
    have hc2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hc2 (Fr.mi v) with h | h
    · congr 1
      apply Subtype.ext
      simp only
      rw [← h, Fr.mE_end]
    · have hend : G.endAt (Fr.mE v) 0 = Fr.m v := by
        simp only [Frame.m, h]; rfl
      have : (⟨G.endAt (Fr.mE v) 0, hord0 _ hmem⟩ : X) = r ⟨v, hv⟩ := Subtype.ext hend
      rw [this, hqr]
  refine ⟨qE, fun e he ↦ ?_, fun C ↦ ?_⟩
  · simp only [qE, dite_eq_left he]
    exact hq1 _
  · have hbX : ∑ x ∈ univ.filter (fun x ↦ cX x = C), εX x * q x =
        ∑ v ∈ univ.filter (fun v ↦ circ G M v = C ∧ ord v),
          f (Fr.outE (Fr.nx.symm v)) * qE (Fr.mE v) := by
      have : ∀ x ∈ univ.filter (fun x ↦ cX x = C),
          εX x * q x = f (Fr.outE (Fr.nx.symm x.1)) * qE (Fr.mE x.1) := by
        intro x _
        rw [hqE x.1 x.2]
      rw [Finset.sum_congr rfl this]
      exact sum_subtype_filter ord (fun v ↦ circ G M v = C)
        (fun v ↦ f (Fr.outE (Fr.nx.symm v)) * qE (Fr.mE v))
    obtain ⟨h0, h1⟩ := hqb C
    rw [hbX] at h0 h1
    exact ⟨h0, h1⟩

end GraphPuzzles.GroupColourings
