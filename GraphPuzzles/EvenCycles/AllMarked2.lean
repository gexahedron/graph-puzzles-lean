module

public import GraphPuzzles.EvenCycles.AllMarked1
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Lemma 4.1 (`lem:all-marked`), part 2: lifting a circuit of `K` to a cycle of `H`

For a circuit `C` of `K` with an Euler tour `T`, the lifted cycle `C̃` takes, for every edge of
`C`, one path through the mark on that edge (`markPart`, with the signs `b e` and `r e` on the
edges taken from the two digons of a mark with two digons, and `ε + b e` for a mark with one
digon), and for every vertex of `C` the edge of its triangle that joins the two edges of `C`
at the vertex (`triE`). Its edge multiset is `∑ (mark paths) + ∑ (triangle edges)`.
-/

namespace GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

/-! ### Concatenated walks -/

section Walks

variable {α ι : Type*}

theorem pathEdges_flatMap_finRange (m : ℕ) (seg : Fin (m + 1) → List (α × F₂))
    (hd : Fin (m + 1) → α) (hseg : ∀ p (z : α), firstOr (seg p) z = hd p) (z : α) :
    (pathEdges ((List.finRange (m + 1)).flatMap seg) z : Multiset (SEdge α)) =
      (∑ p : Fin m, (pathEdges (seg p.castSucc) (hd p.succ) : Multiset (SEdge α))) +
        (pathEdges (seg (Fin.last m)) z : Multiset (SEdge α)) := by
  induction m generalizing z with
  | zero =>
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rfl
  | succ m ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, pathEdges_append]
    have hfirst : firstOr ((List.finRange (m + 1)).flatMap (seg ∘ Fin.succ)) z = hd 1 := by
      rw [List.finRange_succ, List.flatMap_cons, firstOr_append, Function.comp_apply, hseg]
      rfl
    rw [show (fun a ↦ seg a.succ) = seg ∘ Fin.succ from rfl, hfirst, ← Multiset.coe_add,
      ih (seg ∘ Fin.succ) (hd ∘ Fin.succ) (fun p z ↦ hseg _ z) z, Fin.sum_univ_succ]
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_last,
      ← Fin.succ_castSucc]
    abel

theorem cycEdges_flatMap_finRange (m : ℕ) (seg : Fin (m + 1) → List (α × F₂))
    (hd : Fin (m + 1) → α) (hseg : ∀ p (z : α), firstOr (seg p) z = hd p) :
    (cycEdges ((List.finRange (m + 1)).flatMap seg) : Multiset (SEdge α)) =
      ∑ p, (pathEdges (seg p) (hd (finRotate (m + 1) p)) : Multiset (SEdge α)) := by
  rw [cycEdges_eq _ (hd 0)]
  have h0 : firstOr ((List.finRange (m + 1)).flatMap seg) (hd 0) = hd 0 := by
    rw [List.finRange_succ, List.flatMap_cons, firstOr_append, hseg]
  rw [h0, pathEdges_flatMap_finRange m seg hd hseg, Fin.sum_univ_castSucc, finRotate_last]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

end Walks

namespace Pres

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} (P : Pres V N)

open Frame

/-- One path through the mark of the edge `e`. -/
def markPart (e : F.EK) (b r : F₂) : SGraph N :=
  if P.kp e.1 = 0 then (s(P.ν e.1, P.μ e.1), b) ::ₘ (s(P.μ e.1, P.ν (F.mate e.1)), r) ::ₘ 0
  else (s(P.ν e.1, P.ν (F.mate e.1)), P.ε e.1 + b) ::ₘ 0

/-- The edge of `T_w` opposite the dart `(w, k)`. -/
def triE (w : V) (k : Fin 3) : SEdge N := (s(P.ν (w, k + 1), P.ν (w, k + 2)), P.τ w k)

theorem tri_eq_triE (w : V) : tri P w = P.triE w 0 ::ₘ P.triE w 1 ::ₘ P.triE w 2 ::ₘ 0 := by
  simp only [tri, triE]
  congr 2
  · rw [Sym2.eq_swap]; rfl

theorem fin3_third_sym : ∀ a c : Fin 3, a ≠ c → s(-(a + c) + 1, -(a + c) + 2) = s(a, c) := by
  decide

theorem triE_third {w : V} {a c : Fin 3} (hac : a ≠ c) :
    P.triE w (-(a + c)) = (s(P.ν (w, a), P.ν (w, c)), P.τ w (-(a + c))) := by
  have := congrArg (Sym2.map fun k : Fin 3 ↦ P.ν (w, k)) (fin3_third_sym a c hac)
  simp only [Sym2.map_mk] at this
  simp only [triE, this]

/-- The steps of the lifted cycle along the edge `e`, traversed from its side `s`, followed by
the triangle edge of sign `t` at the vertex where the edge is left. -/
def seg (e : F.EK) (s : Fin 2) (b r t : F₂) : List (N × F₂) :=
  if s = 0 then
    (if P.kp e.1 = 0 then [(P.ν e.1, b), (P.μ e.1, r), (P.ν (F.mate e.1), t)]
     else [(P.ν e.1, P.ε e.1 + b), (P.ν (F.mate e.1), t)])
  else
    (if P.kp e.1 = 0 then [(P.ν (F.mate e.1), r), (P.μ e.1, b), (P.ν e.1, t)]
     else [(P.ν (F.mate e.1), P.ε e.1 + b), (P.ν e.1, t)])

theorem firstOr_seg (e : F.EK) (s : Fin 2) (b r t : F₂) (z : N) :
    firstOr (P.seg e s b r t) z = P.ν (F.ed e s) := by
  rcases fin2_cases s with rfl | rfl <;> by_cases hk : P.kp e.1 = 0 <;>
    simp [seg, hk, ed_zero, ed_one]

theorem two_le_seg (e : F.EK) (s : Fin 2) (b r t : F₂) : 2 ≤ (P.seg e s b r t).length := by
  rcases fin2_cases s with rfl | rfl <;> by_cases hk : P.kp e.1 = 0 <;> simp [seg, hk]

theorem pathEdges_seg (e : F.EK) (s : Fin 2) (b r t : F₂) (z : N) :
    (pathEdges (P.seg e s b r t) z : SGraph N) =
      P.markPart e b r + (s(P.ν (F.ed e (Fin.rev s)), z), t) ::ₘ 0 := by
  rcases fin2_cases s with rfl | rfl <;> by_cases hk : P.kp e.1 = 0 <;>
    simp only [seg, hk, markPart, ite_true, ite_false, one_ne_zero, ed_rev, ed_zero, ed_one,
      F.mate_mate, pathEdges_cons, firstOr_cons, pathEdges_nil, firstOr_nil, Fin.isValue]
  · mabel
  · mabel
  · rw [Sym2.eq_swap (a := P.ν (F.mate e.1)) (b := P.μ e.1),
      Sym2.eq_swap (a := P.μ e.1) (b := P.ν e.1)]
    mabel
  · rw [Sym2.eq_swap (a := P.ν (F.mate e.1)) (b := P.ν e.1)]
    mabel

theorem verts_seg (e : F.EK) (s : Fin 2) (b r t : F₂) {x : N}
    (hx : x ∈ (P.seg e s b r t).map Prod.fst) :
    x = P.ν e.1 ∨ x = P.ν (F.mate e.1) ∨ (P.kp e.1 = 0 ∧ x = P.μ e.1) := by
  rcases fin2_cases s with rfl | rfl <;> by_cases hk : P.kp e.1 = 0 <;>
    simp [seg, hk] at hx <;> tauto

/-! ### The lifted cycle -/

noncomputable section

variable {P}
variable (hcub : F.Cubic) (hP : WF F P) (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true)
  {C : F.toLMG.OrdinaryCircuit} (T : C.restricted.EulerTour) (b r : F.EK → F₂)

include hcub hP hM in
theorem ν_inj {d d' : Dart V} (hd : d.1 ∈ F.vs) (hd' : d'.1 ∈ F.vs) (h : P.ν d = P.ν d') :
    d = d' := by
  rcases (hP.ν_eq d d' hd hd').mp h with h | ⟨-, -, h⟩
  · exact h
  · rw [hM d hd] at h; exact absurd h (by decide)

/-- The edge at a position of the tour. -/
def eP (p : T.Pos) : F.EK := (T.edge p).1

/-- The dart by which the edge at position `p` is entered. -/
def δP (p : T.Pos) : Dart V := F.ed (eP T p) (T.depart p)

/-- The dart by which the edge at position `p` is left. -/
def αP (p : T.Pos) : Dart V := F.ed (eP T p) (Fin.rev (T.depart p))

theorem αP_eq (p : T.Pos) : αP T p = F.mate (δP T p) := F.ed_rev _ _

theorem αP_fst (p : T.Pos) : (αP T p).1 = (δP T (T.next p)).1 := by
  have := congrArg Subtype.val (T.continuous p)
  exact this

/-- The sign of the triangle edge at the vertex where position `p` is left. -/
def tP (p : T.Pos) : F₂ := P.τ (αP T p).1 (-((αP T p).2 + (δP T (T.next p)).2))

/-- The steps of the lifted cycle along position `p`. -/
def segP (p : T.Pos) : List (N × F₂) :=
  P.seg (eP T p) (T.depart p) (b (eP T p)) (r (eP T p)) (tP (P := P) T p)

theorem eP_injective {p q : T.Pos} (h : eP T p = eP T q) : p = q :=
  T.edge.injective (Subtype.ext h)

theorem EK_ne_darts {e e' : F.EK} (hee : e ≠ e') :
    e.1 ≠ e'.1 ∧ e.1 ≠ F.mate e'.1 ∧ F.mate e.1 ≠ e'.1 ∧ F.mate e.1 ≠ F.mate e'.1 := by
  refine ⟨fun h ↦ hee (Subtype.ext h), fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ hee (Subtype.ext (F.mate_injective h))⟩
  · by_cases hn : F.mate e'.1 = e'.1
    · exact hee (Subtype.ext (h.trans hn))
    · exact ((F.isPos_mate_iff hn).mp (h ▸ e.2.2)) e'.2.2
  · by_cases hn : F.mate e.1 = e.1
    · exact hee (Subtype.ext (hn.symm.trans h))
    · exact ((F.isPos_mate_iff hn).mp (h.symm ▸ e'.2.2)) e.2.2

include hcub hP hM in
theorem verts_disjoint {e e' : F.EK} (hee : e ≠ e') {x : N}
    (hx : x = P.ν e.1 ∨ x = P.ν (F.mate e.1) ∨ (P.kp e.1 = 0 ∧ x = P.μ e.1))
    (hx' : x = P.ν e'.1 ∨ x = P.ν (F.mate e'.1) ∨ (P.kp e'.1 = 0 ∧ x = P.μ e'.1)) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := EK_ne_darts hee
  have he := e.2.1
  have he' := e'.2.1
  have hme := F.mate_vs _ he
  have hme' := F.mate_vs _ he'
  have hνμ : ∀ d d' : Dart V, d.1 ∈ F.vs → d'.1 ∈ F.vs → P.kp d = 0 → P.ν d' ≠ P.μ d :=
    fun d d' hd hd' hk h ↦ hP.μ_ne_ν d d' hd hd' (hM d hd) hk h.symm
  rcases hx with rfl | rfl | ⟨hk, rfl⟩ <;> rcases hx' with h | h | ⟨hk', h⟩
  · exact h1 (ν_inj hcub hP hM he he' h)
  · exact h2 (ν_inj hcub hP hM he hme' h)
  · exact hνμ _ _ he' he hk' h
  · exact h3 (ν_inj hcub hP hM hme he' h)
  · exact h4 (ν_inj hcub hP hM hme hme' h)
  · exact hνμ _ _ he' hme hk' h
  · exact hνμ _ _ he he' hk h.symm
  · exact hνμ _ _ he hme' hk h.symm
  · rcases hP.μ_eq e.1 e'.1 he he' (hM _ he) (hM _ he') hk hk' h with h | h
    · exact h1 h.symm
    · exact h3 h.symm

include hcub hP hM in
theorem seg_nodup (e : F.EK) (s : Fin 2) (b r t : F₂) :
    ((P.seg e s b r t).map Prod.fst).Nodup := by
  have he := e.2.1
  have hme := F.mate_vs _ he
  have hn : P.ν e.1 ≠ P.ν (F.mate e.1) := fun h ↦ hcub _ he (ν_inj hcub hP hM he hme h).symm
  have hμ1 : P.kp e.1 = 0 → P.μ e.1 ≠ P.ν e.1 := fun hk ↦ hP.μ_ne_ν _ _ he he (hM _ he) hk
  have hμ2 : P.kp e.1 = 0 → P.μ e.1 ≠ P.ν (F.mate e.1) := fun hk ↦
    hP.μ_ne_ν _ _ he hme (hM _ he) hk
  rcases fin2_cases s with rfl | rfl <;> by_cases hk : P.kp e.1 = 0 <;>
    simp only [seg, hk, ite_true, ite_false, one_ne_zero, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_or, not_false_eq_true]
  · exact ⟨⟨(hμ1 hk).symm, hn⟩, hμ2 hk⟩
  · exact hn
  · exact ⟨⟨(hμ2 hk).symm, Ne.symm hn⟩, hμ1 hk⟩
  · exact Ne.symm hn

/-- **The lifted cycle** `C̃` of a circuit of `K`. -/
def lift : SCycle N where
  steps := (List.finRange (T.n + 1)).flatMap (segP (P := P) T b r)
  two_le := by
    rw [List.finRange_succ, List.flatMap_cons, List.length_append]
    have := P.two_le_seg (eP T 0) (T.depart 0) (b (eP T 0)) (r (eP T 0)) (tP (P := P) T 0)
    simp only [segP] at *
    omega
  nodup := by
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p _ ↦ ?_, (List.nodup_finRange _).pairwise_of_forall_ne fun p _ q _ hpq ↦ ?_⟩
    · exact seg_nodup hcub hP hM _ _ _ _ _
    · intro x hx hx'
      exact verts_disjoint hcub hP hM (fun h ↦ hpq (eP_injective T h))
        (P.verts_seg _ _ _ _ _ hx) (P.verts_seg _ _ _ _ _ hx')

include hcub hP hM in
theorem lift_edges : (lift hcub hP hM T b r).edges =
    ∑ p, (P.markPart (eP T p) (b (eP T p)) (r (eP T p)) +
      (s(P.ν (αP T p), P.ν (δP T (T.next p))), tP (P := P) T p) ::ₘ 0) := by
  simp only [SCycle.edges, lift]
  rw [cycEdges_flatMap_finRange T.n (segP (P := P) T b r) (fun p ↦ P.ν (δP T p))
    (fun p z ↦ P.firstOr_seg _ _ _ _ _ z)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [segP, pathEdges_seg]
  rfl

end

end Pres

end GraphPuzzles.EvenCycles
