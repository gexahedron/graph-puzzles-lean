module

public import GraphPuzzles.SixPoles.ConcretePole

@[expose] public section

/-!
# Explicit ordered `k`-poles and all their colour vectors

A `KSpec k` is an explicit ordered cubic `k`-pole: vertices `0, …, nI - 1` are ordinary, the
terminal of the free end `t` is the vertex `nI + t`, and every edge is a pole edge (as `PoleSpec`
of `ConcretePole.lean`, which is the case `k = 6`).

A certificate `KCert` chooses `K` free edges and expresses the colour of every edge as a sum of
free colours (`mask`), justified by vertex steps (`a = b + c` for the three half-edges of an
ordinary vertex) processed in a valid order.  If moreover every ordinary vertex is the vertex of a
step (`covB`), then the colourings are *exactly* the nowhere-zero assignments `val cs` of the free
colours `cs` (`mem_vec_iff`): an assignment is proper at an ordinary vertex as soon as the three
colours there are nonzero and sum to zero.  Thus the set of colour vectors of the pole is computed
by an enumeration of the `3 ^ K` choices of free colours.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph PoleSpec

/-- An explicit ordered `k`-pole: ordinary vertices `0, …, nI - 1`, terminal `t` at `nI + t`. -/
structure KSpec (k : ℕ) where
  nI : ℕ
  m : ℕ
  ends : Fin m → Fin 2 → Fin (nI + k)

namespace KSpec

variable {k : ℕ} (S : KSpec k)

/-- The ambient multigraph. -/
def graph : LoopMultigraph (Fin (S.nI + k)) (Fin S.m) := ⟨S.ends⟩

/-- The terminal of the free end `t`. -/
def termV (t : Fin k) : Fin (S.nI + k) := ⟨S.nI + t.val, by omega⟩

/-- The ordinary vertices. -/
def innerSet : Finset (Fin (S.nI + k)) := Finset.univ.filter fun v ↦ v.val < S.nI

/-- The half-edges at a vertex. -/
def halfAt (v : Fin (S.nI + k)) : Finset (Fin S.m × Fin 2) :=
  Finset.univ.filter fun h ↦ S.ends h.1 h.2 = v

/-- Degree `3` at ordinary vertices and degree `1` at terminals. -/
def degB : Bool := (List.finRange (S.nI + k)).all fun v ↦
  (S.halfAt v).card == if v.val < S.nI then 3 else 1

variable {S}

theorem card_halfAt (h : S.degB = true) (v : Fin (S.nI + k)) :
    (S.halfAt v).card = if v.val < S.nI then 3 else 1 := by
  have := List.all_eq_true.mp h v (List.mem_finRange v)
  simpa using this

theorem degree_eq (v : Fin (S.nI + k)) : S.graph.degree v = (S.halfAt v).card := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt halfAt
  rw [Fintype.card_subtype]
  rfl

theorem mem_halfAt {v : Fin (S.nI + k)} {d : Fin S.m × Fin 2} :
    d ∈ S.halfAt v ↔ S.graph.vertex d = v := by
  simp [halfAt, graph, LoopMultigraph.vertex]

theorem termV_not_lt (t : Fin k) : ¬ (S.termV t).val < S.nI := by
  simp [termV]

/-- The pole. -/
def toPole (h : S.degB = true) : Pole S.graph k where
  Es := Finset.univ
  inner := S.innerSet
  term := S.termV
  term_injective a b hab := by
    have := congrArg Fin.val hab
    simp only [termV] at this
    exact Fin.ext (by omega)
  term_not_inner t := by simp [innerSet, termV]
  ends_mem e _ i := by
    by_cases hv : (S.graph.endAt e i).val < S.nI
    · left; simp [innerSet, hv]
    · right
      refine ⟨⟨(S.graph.endAt e i).val - S.nI, by omega⟩, ?_⟩
      ext
      simp only [termV]
      omega
  inner_cubic v hv := by
    rw [degree_eq, card_halfAt h]
    simp only [innerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [hv]
  inner_closed _ _ := Finset.mem_univ _
  term_unique t d d' hd _ hd' _ := by
    have hc := card_halfAt h (S.termV t)
    rw [ite_eq_right (termV_not_lt t)] at hc
    exact Finset.card_le_one.mp hc.le d (mem_halfAt.mpr hd) d' (mem_halfAt.mpr hd')

theorem allLive (h : S.degB = true) : ∀ t, (S.toPole h).Live t := by
  intro t
  have hc := card_halfAt h (S.termV t)
  rw [ite_eq_right (termV_not_lt t)] at hc
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (S.halfAt (S.termV t)).card)
  exact ⟨d, mem_halfAt.mp hd, Finset.mem_univ _⟩

theorem mem_inner {h : S.degB = true} {v : Fin (S.nI + k)} :
    v ∈ (S.toPole h).inner ↔ v.val < S.nI := by
  simp [toPole, innerSet]

end KSpec

/-! ## Certificates -/

/-- A vertex step: three half-edges at one ordinary vertex; the colour of the first edge is the
sum of the colours of the other two. -/
abbrev KStep (m : ℕ) := (Fin m × Fin 2) × (Fin m × Fin 2) × (Fin m × Fin 2)

/-- The steps can be processed in order: the last two edges of each step are known, and in the
end every edge is known. -/
def kOrderOK {m : ℕ} : Finset (Fin m) → List (KStep m) → Bool
  | known, [] => decide (known = Finset.univ)
  | known, st :: rest =>
    decide (st.2.1.1 ∈ known) && decide (st.2.2.1 ∈ known) && kOrderOK (insert st.1.1 known) rest

theorem eq_of_kOrderOK {m : ℕ} {g L : Fin m → Color} :
    ∀ (steps : List (KStep m)) (known : Finset (Fin m)), kOrderOK known steps = true →
      (∀ x ∈ known, g x = L x) →
      (∀ st ∈ steps, g st.1.1 = g st.2.1.1 + g st.2.2.1 ∧ L st.1.1 = L st.2.1.1 + L st.2.2.1) →
      ∀ x, g x = L x
  | [], known, h, hk, _ => by
    intro x
    have : known = Finset.univ := of_decide_eq_true h
    exact hk x (this ▸ Finset.mem_univ x)
  | st :: rest, known, h, hk, hs => by
    simp only [kOrderOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hr⟩ := h
    refine eq_of_kOrderOK rest _ hr (fun x hx ↦ ?_)
      (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
    rcases Finset.mem_insert.mp hx with rfl | hx
    · obtain ⟨h1, h2⟩ := hs st List.mem_cons_self
      rw [h1, h2, hk _ ha, hk _ hb]
    · exact hk x hx

/-- A certificate describing all colourings of an explicit `k`-pole. -/
structure KCert {k : ℕ} (S : KSpec k) where
  K : ℕ
  free : List (Fin S.m)
  mask : Fin S.m → List Bool
  steps : List (KStep S.m)
  tE : Fin k → Fin S.m × Fin 2

namespace KCert

variable {k : ℕ} {S : KSpec k} (C : KCert S)

/-- The colour of the edge `e` for the free colours `cs`. -/
def val (cs : List Color) (e : Fin S.m) : Color := linSum cs (C.mask e)

/-- The colour vector for the free colours `cs`. -/
def word (cs : List Color) : Word k := fun t ↦ C.val cs (C.tE t).1

/-- The free colours `cs` give a nowhere-zero assignment. -/
def validB (cs : List Color) : Bool := (List.finRange S.m).all fun e ↦ decide (C.val cs e ≠ 0)

/-- The structural checks of a certificate. -/
def wfB : Bool :=
  decide (C.free.length = C.K) &&
  ((List.finRange C.free.length).all fun i ↦ C.mask (C.free.get i) == unitL C.K i) &&
  ((List.finRange S.m).all fun e ↦ (C.mask e).length == C.K) &&
  (C.steps.all fun st ↦
    decide (S.ends st.2.1.1 st.2.1.2 = S.ends st.1.1 st.1.2) &&
    decide (S.ends st.2.2.1 st.2.2.2 = S.ends st.1.1 st.1.2) &&
    decide ((S.ends st.1.1 st.1.2).val < S.nI) &&
    decide (st.1 ≠ st.2.1) && decide (st.1 ≠ st.2.2) && decide (st.2.1 ≠ st.2.2) &&
    (C.mask st.1.1 == List.zipWith xor (C.mask st.2.1.1) (C.mask st.2.2.1))) &&
  kOrderOK C.free.toFinset C.steps &&
  ((List.finRange k).all fun t ↦ decide (S.ends (C.tE t).1 (C.tE t).2 = S.termV t))

/-- Every ordinary vertex is the vertex of a step. -/
def covB : Bool :=
  (List.finRange (S.nI + k)).all fun v ↦ !decide (v.val < S.nI) ||
    C.steps.any fun st ↦ decide (S.ends st.1.1 st.1.2 = v)

variable {C}

private theorem color_step : ∀ x y z : Color, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
    x = y + z := by decide

private theorem color_distinct : ∀ x y z : Color, x ≠ 0 → y ≠ 0 → z ≠ 0 → x = y + z →
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by decide

theorem bd_eq_word (h : S.degB = true) (hC : C.wfB = true) (g : Fin S.m → Color) :
    (S.toPole h).bd g = fun t ↦ g (C.tE t).1 := by
  funext t
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hC
  exact (S.toPole h).bd_eq (t := t) (d := C.tE t) (hC.2 t) (Finset.mem_univ _)

/-- Every colouring is `val cs` for its free colours `cs`. -/
theorem eq_val (h : S.degB = true) (hC : C.wfB = true) {g : Fin S.m → Color}
    (hg : (S.toPole h).IsColouring g) :
    (C.free.map g).length = C.K ∧ ∀ x, g x = C.val (C.free.map g) x := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq] at hC
  obtain ⟨⟨⟨⟨⟨hlen, hfree⟩, hml⟩, hst⟩, hord⟩, -⟩ := hC
  have hnz : ∀ e, g e ≠ 0 := fun e ↦ hg.1 e (Finset.mem_univ e)
  let cs := C.free.map g
  have hcs : cs.length = C.K := by simp [cs, hlen]
  refine ⟨hcs, ?_⟩
  refine eq_of_kOrderOK C.steps _ hord (fun x hx ↦ ?_) (fun st hs ↦ ?_)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    have := hfree ⟨i, hi⟩
    simp only [List.get_eq_getElem] at this
    rw [val, this, ← hcs, linSum_unitL cs i (by simp [cs]; exact hi)]
    simp [cs]
  · obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hst st hs
    refine ⟨?_, ?_⟩
    · have hp : ∀ d d' : Fin S.m × Fin 2, S.ends d'.1 d'.2 = S.ends d.1 d.2 → d ≠ d' →
          (S.ends d.1 d.2).val < S.nI → g d.1 ≠ g d'.1 := by
        intro d d' hv hne hlt heq'
        exact hne (hg.2.2 d d' (KSpec.mem_inner.mpr hlt) hv heq')
      refine color_step _ _ _ (hnz _) (hnz _) (hnz _) (hp _ _ h1 h4 h3) (hp _ _ h2 h5 h3) ?_
      exact hp _ _ (h2.trans h1.symm) h6 (h1 ▸ h3)
    · simp only [val]
      rw [h7, linSum_xor _ _ _ (by rw [hml, hml])]

/-- **The colour vectors of an explicit pole.** If the steps cover every ordinary vertex, the
colour vectors of the pole are exactly the words `word cs` of the nowhere-zero assignments
`val cs` of free colours `cs`. -/
theorem mem_vec_iff (h : S.degB = true) (hC : C.wfB = true) (hcov : C.covB = true)
    (x : Word k) :
    (∃ g, (S.toPole h).IsColouring g ∧ (S.toPole h).bd g = x) ↔
      ∃ cs : List Color, cs.length = C.K ∧ C.validB cs = true ∧ C.word cs = x := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hlen, heq⟩ := eq_val h hC hg
    refine ⟨C.free.map g, hlen, ?_, ?_⟩
    · simp only [validB, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
      intro e
      rw [← heq e]
      exact hg.1 e (Finset.mem_univ e)
    · rw [bd_eq_word h hC]
      funext t
      exact (heq _).symm
  · rintro ⟨cs, hlen, hval, rfl⟩
    simp only [validB, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hval
    have hC' := hC
    simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq, beq_iff_eq] at hC'
    obtain ⟨⟨⟨⟨⟨-, -⟩, hml⟩, hst⟩, -⟩, -⟩ := hC'
    refine ⟨C.val cs, ⟨fun e _ ↦ hval e, fun e he ↦ absurd (Finset.mem_univ e) he, ?_⟩, ?_⟩
    · intro d d' hd hv heq
      have hlt : (S.graph.vertex d).val < S.nI := KSpec.mem_inner.mp hd
      have hc := hcov
      simp only [covB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.any_eq_true,
        decide_eq_true_eq] at hc
      rcases hc (S.graph.vertex d) with hc | ⟨st, hs, hsv⟩
      · omega
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hst st hs
      have hrel : C.val cs st.1.1 = C.val cs st.2.1.1 + C.val cs st.2.2.1 := by
        simp only [val]
        rw [h7, linSum_xor _ _ _ (by rw [hml, hml])]
      obtain ⟨d1, d2, d3⟩ := color_distinct _ _ _ (hval _) (hval _) (hval _) hrel
      -- the three half-edges of the step are all the half-edges at the vertex
      have hsub : ({st.1, st.2.1, st.2.2} : Finset (Fin S.m × Fin 2)) ⊆
          S.halfAt (S.graph.vertex d) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [KSpec.mem_halfAt]
        rcases hx with rfl | rfl | rfl
        · exact hsv
        · exact h1.trans hsv
        · exact h2.trans hsv
      have hcard : (S.halfAt (S.graph.vertex d)).card ≤
          ({st.1, st.2.1, st.2.2} : Finset (Fin S.m × Fin 2)).card := by
        rw [KSpec.card_halfAt h, ite_eq_left hlt, Finset.card_insert_of_notMem (by simp [h4, h5]),
          Finset.card_pair h6]
      have heqs := Finset.eq_of_subset_of_card_le hsub hcard
      have hdm : d ∈ ({st.1, st.2.1, st.2.2} : Finset (Fin S.m × Fin 2)) := by
        rw [heqs, KSpec.mem_halfAt]
      have hdm' : d' ∈ ({st.1, st.2.1, st.2.2} : Finset (Fin S.m × Fin 2)) := by
        rw [heqs, KSpec.mem_halfAt]; exact hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdm hdm'
      rcases hdm with rfl | rfl | rfl <;> rcases hdm' with rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd heq d1 | exact absurd heq.symm d1
        | exact absurd heq d2 | exact absurd heq.symm d2
        | exact absurd heq d3 | exact absurd heq.symm d3
    · rw [bd_eq_word h hC]
      rfl

/-! ## Enumerations -/

/-- Some choice of `K` nonzero colours satisfies `Q`. -/
def gridAny : ℕ → (List Color → Bool) → Bool
  | 0, Q => Q []
  | K + 1, Q => cols.any fun c ↦ gridAny K fun cs ↦ Q (c :: cs)

theorem gridAll_iff : ∀ (K : ℕ) (Q : List Color → Bool),
    ColCert.gridAll K Q = true ↔ ∀ cs : List Color, cs.length = K → (∀ c ∈ cs, c ≠ 0) →
      Q cs = true
  | 0, Q => by
    refine ⟨fun h cs hl _ ↦ by rw [List.length_eq_zero_iff.mp hl]; exact h, fun h ↦ ?_⟩
    exact h [] rfl (by simp)
  | K + 1, Q => by
    refine ⟨fun h ↦ ColCert.gridAll_sound (K + 1) Q h, fun h ↦ ?_⟩
    simp only [ColCert.gridAll, List.all_eq_true]
    intro c hc
    refine (gridAll_iff K _).mpr fun cs hl hcs ↦ h (c :: cs) (by simp [hl]) ?_
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ne_zero_of_mem_cols _ hc
    · exact hcs x hx

/-- In a nowhere-zero assignment the free colours are nonzero. -/
theorem free_ne_zero (hC : C.wfB = true) {cs : List Color} (hlen : cs.length = C.K)
    (hv : C.validB cs = true) : ∀ c ∈ cs, c ≠ 0 := by
  simp only [validB, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hv
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq] at hC
  obtain ⟨⟨⟨⟨⟨hfl, hfree⟩, -⟩, -⟩, -⟩, -⟩ := hC
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have := hv (C.free.get ⟨i, by rw [hfl, ← hlen]; exact hi⟩)
  rw [val, hfree ⟨i, by rw [hfl, ← hlen]; exact hi⟩] at this
  simp only at this
  rw [← hlen, linSum_unitL cs i hi] at this
  exact this

/-- A property of all colour vectors, by enumeration of the free colours. -/
theorem forall_vec (h : S.degB = true) (hC : C.wfB = true) (hcov : C.covB = true)
    {Q : Word k → Prop} [DecidablePred Q]
    (hQ : ColCert.gridAll C.K (fun cs ↦ !C.validB cs || decide (Q (C.word cs))) = true)
    {g : Fin S.m → Color} (hg : (S.toPole h).IsColouring g) : Q ((S.toPole h).bd g) := by
  obtain ⟨cs, hlen, hval, hw⟩ := (mem_vec_iff h hC hcov _).mp ⟨g, hg, rfl⟩
  have := (gridAll_iff C.K _).mp hQ cs hlen (free_ne_zero hC hlen hval)
  rw [hval, Bool.not_true, Bool.false_or, decide_eq_true_eq, hw] at this
  exact this

end KCert
end SixPoles
end GraphPuzzles
