module

public import GraphPuzzles.SixPoles.KempeSets

@[expose] public section

/-!
# Colour sets of explicit `6`-poles

A `PoleSpec` is an explicit ordered cubic `6`-pole: vertices `0, …, nI - 1` are ordinary, the
terminal of the free end `t` is the vertex `nI + t`, and every edge is a pole edge.

Its colour set is computed by a kernel-checked enumeration.  A colouring is a nowhere-zero
`F₂²`-flow: the colours of the three edges at an ordinary vertex are distinct and nonzero, so each
of them is the sum of the other two.  A certificate (`ColCert`) chooses `k` free edges and, for
every edge, the list of free edges whose colours sum to its colour (`mask`), justified by a list
of vertex steps processed in a valid order.  Then every colouring is determined by the colours of
the free edges, and `Col(P) ⊆ X` follows from a check over the `3 ^ k` choices
(`col_subset`).  Conversely every type of `X` is witnessed by an explicit colouring
(`subset_col`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace SixPoles

open LoopMultigraph

/-- An explicit ordered `6`-pole: ordinary vertices `0, …, nI - 1`, terminal `t` at `nI + t`. -/
structure PoleSpec where
  nI : ℕ
  m : ℕ
  ends : Fin m → Fin 2 → Fin (nI + 6)

namespace PoleSpec

variable (S : PoleSpec)

/-- The ambient multigraph. -/
def graph : LoopMultigraph (Fin (S.nI + 6)) (Fin S.m) := ⟨S.ends⟩

/-- The terminal of the free end `t`. -/
def termV (t : Fin 6) : Fin (S.nI + 6) := ⟨S.nI + t.val, by omega⟩

/-- The ordinary vertices. -/
def innerSet : Finset (Fin (S.nI + 6)) := Finset.univ.filter fun v ↦ v.val < S.nI

/-- The half-edges at a vertex. -/
def halfAt (v : Fin (S.nI + 6)) : Finset (Fin S.m × Fin 2) :=
  Finset.univ.filter fun h ↦ S.ends h.1 h.2 = v

/-- Degree `3` at ordinary vertices and degree `1` at terminals. -/
def degB : Bool := (List.finRange (S.nI + 6)).all fun v ↦
  (S.halfAt v).card == if v.val < S.nI then 3 else 1

variable {S}

theorem card_halfAt (h : S.degB = true) (v : Fin (S.nI + 6)) :
    (S.halfAt v).card = if v.val < S.nI then 3 else 1 := by
  have := List.all_eq_true.mp h v (List.mem_finRange v)
  simpa using this

theorem degree_eq (v : Fin (S.nI + 6)) : S.graph.degree v = (S.halfAt v).card := by
  unfold LoopMultigraph.degree LoopMultigraph.halfEdgesAt halfAt
  rw [Fintype.card_subtype]
  rfl

theorem mem_halfAt {v : Fin (S.nI + 6)} {d : Fin S.m × Fin 2} :
    d ∈ S.halfAt v ↔ S.graph.vertex d = v := by
  simp [halfAt, graph, LoopMultigraph.vertex]

theorem termV_not_lt (t : Fin 6) : ¬ (S.termV t).val < S.nI := by
  simp [termV]

/-- The pole. -/
def toPole (h : S.degB = true) : Pole S.graph 6 where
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

theorem allLive (h : S.degB = true) : (S.toPole h).AllLive := by
  intro t
  have hc := card_halfAt h (S.termV t)
  rw [ite_eq_right (termV_not_lt t)] at hc
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (S.halfAt (S.termV t)).card)
  exact ⟨d, mem_halfAt.mp hd, Finset.mem_univ _⟩

theorem mem_inner {h : S.degB = true} {v : Fin (S.nI + 6)} :
    v ∈ (S.toPole h).inner ↔ v.val < S.nI := by
  simp [toPole, innerSet]

/-! ## Linear combinations of the free colours -/

/-- The sum of the colours `cs i` over the positions `i` where the mask is `true`. -/
def linSum : List Color → List Bool → Color
  | c :: cs, b :: bs => (if b then c else 0) + linSum cs bs
  | _, _ => 0

theorem linSum_xor : ∀ (u v : List Bool) (cs : List Color), u.length = v.length →
    linSum cs (List.zipWith xor u v) = linSum cs u + linSum cs v
  | [], [], cs, _ => by cases cs <;> simp [linSum]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: u, b :: v, [], _ => by simp [linSum]
  | a :: u, b :: v, c :: cs, h => by
    simp only [List.zipWith_cons_cons, linSum]
    rw [linSum_xor u v cs (by simpa using h)]
    cases a <;> cases b <;>
      simp only [show xor true true = false from rfl, show xor true false = true from rfl,
        show xor false true = true from rfl, show xor false false = false from rfl,
        Bool.false_eq_true, ↓reduceIte, zero_add]
    all_goals first
      | rw [add_add_add_comm, color_add_self, zero_add]
      | abel

/-- The mask of the `i`-th of `k` free edges. -/
def unitL : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, 0 => true :: List.replicate k false
  | k + 1, i + 1 => false :: unitL k i

theorem linSum_replicate_false : ∀ (cs : List Color) (n : ℕ),
    linSum cs (List.replicate n false) = 0
  | [], _ => by simp [linSum]
  | _ :: _, 0 => by simp [linSum]
  | c :: cs, n + 1 => by simp [List.replicate_succ, linSum, linSum_replicate_false cs n]

theorem linSum_unitL : ∀ (cs : List Color) (i : ℕ) (hi : i < cs.length),
    linSum cs (unitL cs.length i) = cs[i]
  | c :: cs, 0, _ => by simp [unitL, linSum, linSum_replicate_false]
  | c :: cs, i + 1, hi => by
    simp only [List.length_cons, unitL, linSum, Bool.false_eq_true, ↓reduceIte, zero_add,
      List.getElem_cons_succ]
    exact linSum_unitL cs i (by simpa using hi)

/-! ## Certificates -/

/-- A vertex step: three half-edges at one ordinary vertex; the colour of the first edge is the
sum of the colours of the other two. -/
abbrev Step (S : PoleSpec) := (Fin S.m × Fin 2) × (Fin S.m × Fin 2) × (Fin S.m × Fin 2)

/-- The steps can be processed in order: the last two edges of each step are known (free or
determined by an earlier step), and in the end every edge is known. -/
def orderOK (S : PoleSpec) : Finset (Fin S.m) → List (Step S) → Bool
  | known, [] => decide (known = Finset.univ)
  | known, st :: rest =>
    decide (st.2.1.1 ∈ known) && decide (st.2.2.1 ∈ known) && orderOK S (insert st.1.1 known) rest

theorem eq_of_orderOK {g L : Fin S.m → Color} :
    ∀ (steps : List (Step S)) (known : Finset (Fin S.m)), orderOK S known steps = true →
      (∀ x ∈ known, g x = L x) →
      (∀ st ∈ steps, g st.1.1 = g st.2.1.1 + g st.2.2.1 ∧ L st.1.1 = L st.2.1.1 + L st.2.2.1) →
      ∀ x, g x = L x
  | [], known, h, hk, _ => by
    intro x
    have : known = Finset.univ := of_decide_eq_true h
    exact hk x (this ▸ Finset.mem_univ x)
  | st :: rest, known, h, hk, hs => by
    simp only [orderOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hr⟩ := h
    refine eq_of_orderOK rest _ hr (fun x hx ↦ ?_) (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
    rcases Finset.mem_insert.mp hx with rfl | hx
    · obtain ⟨h1, h2⟩ := hs st List.mem_cons_self
      rw [h1, h2, hk _ ha, hk _ hb]
    · exact hk x hx

/-- A certificate for `Col(P) ⊆ X`. -/
structure ColCert (S : PoleSpec) where
  k : ℕ
  free : List (Fin S.m)
  mask : Fin S.m → List Bool
  steps : List (Step S)
  tE : Fin 6 → Fin S.m × Fin 2

namespace ColCert

variable (C : ColCert S)

/-- The colour of the edge `e` for the free colours `cs`. -/
def val (cs : List Color) (e : Fin S.m) : Color := linSum cs (C.mask e)

/-- The colour vector for the free colours `cs`. -/
def word (cs : List Color) : Word 6 := fun t ↦ C.val cs (C.tE t).1

/-- The structural checks of a certificate. -/
def wfB : Bool :=
  decide (C.free.length = C.k) &&
  ((List.finRange C.free.length).all fun i ↦ C.mask (C.free.get i) == unitL C.k i) &&
  ((List.finRange S.m).all fun e ↦ (C.mask e).length == C.k) &&
  (C.steps.all fun st ↦
    decide (S.ends st.2.1.1 st.2.1.2 = S.ends st.1.1 st.1.2) &&
    decide (S.ends st.2.2.1 st.2.2.2 = S.ends st.1.1 st.1.2) &&
    decide ((S.ends st.1.1 st.1.2).val < S.nI) &&
    decide (st.1 ≠ st.2.1) && decide (st.1 ≠ st.2.2) && decide (st.2.1 ≠ st.2.2) &&
    (C.mask st.1.1 == List.zipWith xor (C.mask st.2.1.1) (C.mask st.2.2.1))) &&
  orderOK S C.free.toFinset C.steps &&
  ((List.finRange 6).all fun t ↦ decide (S.ends (C.tE t).1 (C.tE t).2 = S.termV t))

/-- All choices of `k` nonzero colours satisfy `Q`. -/
def gridAll : ℕ → (List Color → Bool) → Bool
  | 0, Q => Q []
  | k + 1, Q => cols.all fun c ↦ gridAll k fun cs ↦ Q (c :: cs)

theorem gridAll_sound : ∀ (k : ℕ) (Q : List Color → Bool), gridAll k Q = true →
    ∀ cs : List Color, cs.length = k → (∀ c ∈ cs, c ≠ 0) → Q cs = true
  | 0, Q, h, cs, hl, _ => by
    rw [List.length_eq_zero_iff.mp hl]; exact h
  | k + 1, Q, h, c :: cs, hl, hc => by
    simp only [gridAll, List.all_eq_true] at h
    have := h c (mem_cols c (hc c List.mem_cons_self))
    exact gridAll_sound k _ this cs (by simpa using hl) fun x hx ↦ hc x (List.mem_cons_of_mem _ hx)

/-- The check for one choice of free colours: if all edge colours are nonzero, the type of the
colour vector lies in `X`. -/
def subQ (X : ColourSet) (cs : List Color) : Bool :=
  !((List.finRange S.m).all fun e ↦ decide (C.val cs e ≠ 0)) || decide (typ (C.word cs) ∈ X)

/-- The enumeration check for `Col(P) ⊆ X`. -/
def subB (X : ColourSet) : Bool := gridAll C.k (C.subQ X)

/-- Splitting the enumeration by the first two free colours. -/
theorem gridAll_two (k : ℕ) (Q : List Color → Bool)
    (h : ∀ c ∈ cols, ∀ d ∈ cols, gridAll k (fun cs ↦ Q (c :: d :: cs)) = true) :
    gridAll (k + 2) Q = true := by
  show (cols.all fun c ↦ cols.all fun d ↦ gridAll k fun cs ↦ Q (c :: d :: cs)) = true
  simp only [List.all_eq_true]
  exact h

variable {C}

private theorem color_step : ∀ x y z : Color, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
    x = y + z := by decide

theorem bd_eq_word (h : S.degB = true) (hC : C.wfB = true) (g : Fin S.m → Color) :
    (S.toPole h).bd g = fun t ↦ g (C.tE t).1 := by
  funext t
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hC
  exact (S.toPole h).bd_eq (t := t) (d := C.tE t) (hC.2 t) (Finset.mem_univ _)

/-- **Every colouring is determined by the free colours**, and `Col(P) ⊆ X` follows from the
enumeration check. -/
theorem col_subset (h : S.degB = true) (hC : C.wfB = true) {X : ColourSet}
    (hX : C.subB X = true) : (S.toPole h).Col ⊆ X := by
  intro y hy
  obtain ⟨g, hg, rfl⟩ := (S.toPole h).mem_Col.mp hy
  have hbd := bd_eq_word h hC g
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, beq_iff_eq] at hC
  obtain ⟨⟨⟨⟨⟨hlen, hfree⟩, hml⟩, hst⟩, hord⟩, -⟩ := hC
  have hnz : ∀ e, g e ≠ 0 := fun e ↦ hg.1 e (Finset.mem_univ e)
  let cs := C.free.map g
  have hcs : cs.length = C.k := by simp [cs, hlen]
  have heq : ∀ x, g x = C.val cs x := by
    refine eq_of_orderOK C.steps _ hord (fun x hx ↦ ?_) (fun st hs ↦ ?_)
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
          exact hne (hg.2.2 d d' (mem_inner.mpr hlt) hv heq')
        refine color_step _ _ _ (hnz _) (hnz _) (hnz _) (hp _ _ h1 h4 h3) (hp _ _ h2 h5 h3) ?_
        exact hp _ _ (h2.trans h1.symm) h6 (h1 ▸ h3)
      · simp only [val]
        rw [h7, linSum_xor _ _ _ (by rw [hml, hml])]
  have hQ := gridAll_sound C.k _ hX cs hcs (by
    intro c hc
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
    exact hnz e)
  simp only [subQ, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, List.mem_finRange,
    true_and, not_not, decide_eq_true_eq] at hQ
  rcases hQ with ⟨e, he⟩ | hQ
  · exact absurd ((heq e).trans he) (hnz e)
  · have : (S.toPole h).bd g = C.word cs := by
      rw [hbd]; funext t; exact heq _
    rw [this]; exact hQ

end ColCert

/-! ## Witness colourings -/

/-- The colouring given by a table of colours. -/
def ofTable (w : List Color) (e : Fin S.m) : Color := w.getD e.val 0

/-- The table is a colouring: nonzero, and proper at the ordinary vertices. -/
def isColB (w : List Color) : Bool :=
  ((List.finRange S.m).all fun e ↦ decide (S.ofTable w e ≠ 0)) &&
  decide (∀ d d' : Fin S.m × Fin 2, (S.ends d.1 d.2).val < S.nI →
    S.ends d'.1 d'.2 = S.ends d.1 d.2 → S.ofTable w d.1 = S.ofTable w d'.1 → d = d')

theorem isColouring_of_isColB (h : S.degB = true) {w : List Color} (hw : S.isColB w = true) :
    (S.toPole h).IsColouring (S.ofTable w) := by
  simp only [isColB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at hw
  refine ⟨fun e _ ↦ hw.1 e, fun e he ↦ absurd (Finset.mem_univ e) he, ?_⟩
  intro d d' hd hv heq
  exact hw.2 d d' (mem_inner.mp hd) hv heq

/-- The witness check for `X ⊆ Col(P)`. -/
def supB (tE : Fin 6 → Fin S.m × Fin 2) (wits : List (List Color)) (X : ColourSet) : Bool :=
  (List.finRange 31).all fun y ↦ !decide (y ∈ X) ||
    wits.any fun w ↦ S.isColB w && decide (typ (fun t ↦ S.ofTable w (tE t).1) = y)

theorem subset_col (h : S.degB = true) {C : ColCert S} (hC : C.wfB = true)
    {wits : List (List Color)} {X : ColourSet} (hX : S.supB C.tE wits X = true) :
    X ⊆ (S.toPole h).Col := by
  intro y hy
  simp only [supB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hX
  rcases hX y with hn | ⟨w, -, hw, hty⟩
  · exact absurd hy hn
  · refine (S.toPole h).mem_Col.mpr ⟨S.ofTable w, isColouring_of_isColB h hw, ?_⟩
    rw [ColCert.bd_eq_word h hC]
    exact hty

/-- An explicit pole with certificates realises `X`. -/
theorem realisable (h : S.degB = true) {C : ColCert S} (hC : C.wfB = true)
    {wits : List (List Color)} {X : ColourSet} (h1 : C.subB X = true)
    (h2 : S.supB C.tE wits X = true) : Realisable X :=
  ⟨Fin (S.nI + 6), Fin S.m, inferInstance, inferInstance, inferInstance, inferInstance,
    S.graph, S.toPole h, allLive h,
    Finset.Subset.antisymm (ColCert.col_subset h hC h1) (subset_col h hC h2)⟩

end PoleSpec
end SixPoles
end GraphPuzzles
