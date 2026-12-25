module

public import GraphPuzzles.EvenCycles.AllMarked5

@[expose] public section

/-!
# Theorem 1.3, step `allMk` (Lemma 4.1 made effective), part 1: tours and lifted cycles

The proof of Lemma 4.1 (`Pres.lemma_4_1`, files `AllMarked1`–`AllMarked5`) lifts every
circuit `C` of a cycle double cover of `K` along an Euler tour of `C`. The algorithm walks
around `C` from a fixed dart: at the far end of the current edge it continues with the other
edge of `C` there (`gNext`). This file shows that the walk is the sequence of entering darts
of an Euler tour of `C` (`exists_tour`; the tour of `C.eulerTour`, rotated and possibly
reversed), and generalizes the summation lemmas of `AllMarked5` to lifted cycles built from
arbitrary tours and arbitrary choices `b`, `r` of the signs in the marks (`sum_edges_gen`,
`sgn_lift_gen`), because the program fixes the orientation of each edge by its own rule.
-/

namespace GraphPuzzles.EvenCycles.Algo.StepAll

open GraphPuzzles.EvenCycles GraphPuzzles.EvenCycles.Pres GraphPuzzles.EvenCycles.Frame

open scoped BigOperators

/-! ### Rotating and reversing Euler tours -/

section Tours

variable {V E : Type*} [Fintype V] [Fintype E] {G : LoopMultigraph V E}

/-- The tour started at position `p`. -/
def rotateT (T : G.EulerTour) (p : Fin (T.n + 1)) : G.EulerTour where
  n := T.n
  edge := (Equiv.addRight p).trans T.edge
  depart i := T.depart (i + p)
  continuous i := by
    have h := T.continuous (i + p)
    simp only [Equiv.trans_apply, Equiv.coe_addRight, finRotate_apply] at h ⊢
    rw [show i + 1 + p = i + p + 1 by abel]
    exact h

/-- The tour traversed backwards. -/
def reverseT (T : G.EulerTour) : G.EulerTour where
  n := T.n
  edge := (Equiv.neg _).trans T.edge
  depart i := Fin.rev (T.depart (-i))
  continuous i := by
    have h := T.continuous (-(i + 1))
    simp only [Equiv.trans_apply, Equiv.neg_apply, finRotate_apply, Fin.rev_rev] at h ⊢
    rw [show -(i + 1) + 1 = -i by abel] at h
    exact h.symm

end Tours

/-! ### The walk along a circuit -/

section Walk

variable {V : Type*} [DecidableEq V] {F : Frame V}

/-- The successor of an entering dart along a circuit whose darts are recognized by `inS`:
the other dart of the circuit at the far end of the edge. -/
def gNext (F : Frame V) (inS : Dart V → Bool) (d : Dart V) : Dart V :=
  if inS ((F.mate d).1, (F.mate d).2 + 1) then ((F.mate d).1, (F.mate d).2 + 1)
  else ((F.mate d).1, (F.mate d).2 + 2)

/-- `inS` recognizes the active darts whose edges lie in `C`. -/
def InSpec (C : F.toLMG.OrdinaryCircuit) (inS : Dart V → Bool) : Prop :=
  ∀ d : Dart V, ∀ hd : d.1 ∈ F.vs, inS d = true ↔ (edgeOf d hd).1 ∈ C.edges

theorem three_le_card_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {x y z : α}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ s.card := by
  have hsub : ({x, y, z} : Finset α) ⊆ s := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rwa [Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at this

theorem mem_dartsIn_of_eq {S : Finset F.EK} {w : V} (hw : w ∈ F.vs) {d : Dart V}
    (hd : d.1 ∈ F.vs) (hdw : d.1 = w) (hS : (edgeOf d hd).1 ∈ S) : d.2 ∈ dartsIn S w hw := by
  rw [mem_dartsIn]
  have h : d = (w, d.2) := Prod.ext hdw rfl
  rwa [edgeOf_congr h hd hw] at hS

theorem δP_rotateT {C : F.toLMG.OrdinaryCircuit} (T : C.restricted.EulerTour) (q : T.Pos)
    (i : Fin (T.n + 1)) : δP (rotateT T q) (show Fin ((rotateT T q).n + 1) from i) = δP T (i + q) :=
  rfl

theorem δP_reverseT {C : F.toLMG.OrdinaryCircuit} (T : C.restricted.EulerTour)
    (i : Fin (T.n + 1)) :
    δP (reverseT T) (show Fin ((reverseT T).n + 1) from i) = F.mate (δP T (-i)) := by
  show F.ed (T.edge (-i)).1 (Fin.rev (T.depart (-i))) = F.mate (F.ed (T.edge (-i)).1 (T.depart (-i)))
  exact F.ed_rev _ _

omit [DecidableEq V] in
theorem fin_succ_eq (n k : ℕ) (h : k + 1 < n + 1) :
    (⟨k + 1, h⟩ : Fin (n + 1)) = ⟨k, by omega⟩ + 1 := by
  ext; rw [Fin.val_add_one_of_lt]; simp [Fin.lt_def]; omega

variable (hcub : F.Cubic)
include hcub

/-- **The walk follows every Euler tour**: the entering dart at the next position is `gNext`
of the entering dart at the current position. -/
theorem δP_next {C : F.toLMG.OrdinaryCircuit} {inS : Dart V → Bool} (hS : InSpec C inS)
    (T : C.restricted.EulerTour) (p : T.Pos) : δP T (T.next p) = gNext F inS (δP T p) := by
  have ham : F.mate (δP T p) = αP T p := (αP_eq T p).symm
  have h1 : (δP T (T.next p)).1 = (αP T p).1 := (αP_fst T p).symm
  have h2 : (δP T (T.next p)).2 ≠ (αP T p).2 := fun h ↦
    αP_ne_δP_next hcub T p (Prod.ext h1.symm h.symm)
  have hw : (αP T p).1 ∈ F.vs := F.ed_vs _ _
  have hsupp : (⟨(αP T p).1, hw⟩ : F.VK) ∈ F.toLMG.edgeSupport C.edges := by
    rw [LoopMultigraph.mem_edgeSupport_iff]
    exact ⟨eP T p, eP_mem T p, Fin.rev (T.depart p), Subtype.ext rfl⟩
  have hcard : (dartsIn C.edges (αP T p).1 hw).card = 2 := by
    have := card_dartsIn_supp hcub C hsupp
    exact this
  have ha2 : (αP T p).2 ∈ dartsIn C.edges (αP T p).1 hw := by
    refine mem_dartsIn_of_eq hw (F.ed_vs _ _) rfl ?_
    rw [edgeOf_αP hcub T p]
    exact eP_mem T p
  have hd2 : (δP T (T.next p)).2 ∈ dartsIn C.edges (αP T p).1 hw := by
    refine mem_dartsIn_of_eq hw (F.ed_vs _ _) h1 ?_
    rw [edgeOf_δP hcub T (T.next p)]
    exact eP_mem T _
  unfold gNext
  rw [ham]
  have hne := fin3_ne (αP T p).2
  by_cases hin : inS ((αP T p).1, (αP T p).2 + 1) = true
  · rw [ite_eq_left hin]
    have h3 : (αP T p).2 + 1 ∈ dartsIn C.edges (αP T p).1 hw := by
      rw [mem_dartsIn]; exact (hS ((αP T p).1, (αP T p).2 + 1) hw).mp hin
    have : (δP T (T.next p)).2 = (αP T p).2 + 1 := by
      by_contra hc
      have := three_le_card_of_mem ha2 hd2 h3 (Ne.symm h2) (Ne.symm hne.1) hc
      omega
    exact Prod.ext h1 this
  · rw [ite_eq_right hin]
    have h3 : (δP T (T.next p)).2 ≠ (αP T p).2 + 1 := by
      intro h
      apply hin
      rw [hS ((αP T p).1, (αP T p).2 + 1) hw, ← mem_dartsIn, ← h]
      exact hd2
    rcases fin3_cases (αP T p).2 (δP T (T.next p)).2 with h | h | h
    · exact absurd h h2
    · exact absurd h h3
    · exact Prod.ext h1 h

/-- A tour whose entering dart at position `q` is `d₀`, rotated to start at `q`, has the
iterates of `gNext` as its entering darts. -/
theorem δP_iterate {C : F.toLMG.OrdinaryCircuit} {inS : Dart V → Bool} (hS : InSpec C inS)
    (T : C.restricted.EulerTour) (q : T.Pos) :
    ∀ k (hk : k < T.n + 1), δP T (⟨k, hk⟩ + q) = (gNext F inS)^[k] (δP T q) := by
  intro k
  induction k with
  | zero => intro hk; simp only [Function.iterate_zero, id]; congr 1; ext; simp
  | succ k ih =>
    intro hk
    rw [fin_succ_eq _ _ hk, Function.iterate_succ_apply', ← ih (by omega),
      show (⟨k, by omega⟩ : Fin (T.n + 1)) + 1 + q = T.next (⟨k, by omega⟩ + q) by
        rw [LoopMultigraph.EulerTour.next, finRotate_apply]; abel]
    exact δP_next hcub hS T _

/-- **The walk is a tour**: for a dart `d₀` of the circuit `C`, there is an Euler tour of `C`
whose entering darts are `d₀, gNext d₀, gNext² d₀, …`. -/
theorem exists_tour {C : F.toLMG.OrdinaryCircuit} {inS : Dart V → Bool} (hS : InSpec C inS)
    {d₀ : Dart V} (hd₀ : d₀.1 ∈ F.vs) (hC : (edgeOf d₀ hd₀).1 ∈ C.edges) :
    ∃ T : C.restricted.EulerTour, ∀ i : T.Pos, δP T i = (gNext F inS)^[i.1] d₀ := by
  -- a tour with `d₀` as an entering dart
  have key : ∃ T : C.restricted.EulerTour, ∃ q : T.Pos, δP T q = d₀ := by
    let T₀ := C.eulerTour
    set x₀ := (edgeOf d₀ hd₀).1
    set q₀ := T₀.edge.symm ⟨x₀, hC⟩
    have he : eP T₀ q₀ = x₀ := by simp [eP, q₀]
    have hd : F.ed x₀ (edgeOf d₀ hd₀).2 = d₀ := ed_edgeOf d₀ hd₀
    rcases fin2_cases (T₀.depart q₀) with h0 | h0 <;>
      rcases fin2_cases (edgeOf d₀ hd₀).2 with h1 | h1
    · exact ⟨T₀, q₀, by rw [← hd, h1]; show F.ed (eP T₀ q₀) _ = _; rw [he, h0]⟩
    · refine ⟨reverseT T₀, show Fin (T₀.n + 1) from -q₀, ?_⟩
      rw [δP_reverseT, neg_neg]
      show F.mate (F.ed (eP T₀ q₀) (T₀.depart q₀)) = d₀
      rw [he, h0, ← hd, h1, ← F.ed_rev]; rfl
    · refine ⟨reverseT T₀, show Fin (T₀.n + 1) from -q₀, ?_⟩
      rw [δP_reverseT, neg_neg]
      show F.mate (F.ed (eP T₀ q₀) (T₀.depart q₀)) = d₀
      rw [he, h0, ← hd, h1, ← F.ed_rev]; rfl
    · exact ⟨T₀, q₀, by rw [← hd, h1]; show F.ed (eP T₀ q₀) _ = _; rw [he, h0]⟩
  obtain ⟨T, q, hq⟩ := key
  refine ⟨rotateT T q, fun i ↦ ?_⟩
  have h := δP_rotateT T q (show Fin (T.n + 1) from i)
  rw [h, ← hq]
  exact δP_iterate hcub hS T q i.1 i.2

end Walk

/-! ### Lifted cycles with arbitrary signs -/

section Lift

variable {V N : Type*} [DecidableEq V] [DecidableEq N] {F : Frame V} {P : Pres V N}
  (hcub : F.Cubic) (hP : WF F P) (hM : ∀ d : Dart V, d.1 ∈ F.vs → F.mkd d = true)

include hP hM in
/-- The two complementary paths through a mark of parity `0`, with the exchanged digon on the
side of `ν (mate e)`. -/
theorem markPart_pair_swap (e : F.EK) (β : F₂) (hk : P.kp e.1 = 0) :
    P.markPart e 0 β + P.markPart e 1 (β + 1) = hm F P e.1 + hm F P (F.mate e.1) := by
  rw [← markPart_pair hP hM e β]
  simp only [markPart, hk, ite_true]
  rcases F₂_cases β with rfl | rfl
  · simp only [zero_add]
  · rw [show (1 : F₂) + 1 = 0 from rfl]; mabel

omit [DecidableEq V] [DecidableEq N] in
theorem markPart_kp1 (e : F.EK) (b r r' : F₂) (hk : P.kp e.1 ≠ 0) :
    P.markPart e b r = P.markPart e b r' := by
  simp [markPart, hk]

variable {L : List F.toLMG.OrdinaryCircuit} (hL : ∀ e : F.EK, (idx L e).card = 2)

include hcub hP hM hL in
/-- **The lifted cycles partition `E(H)`** (generalization of `Pres.sum_edges`): for any tours
of the entries and any choice of the signs in the marks such that the two entries through
every edge take complementary paths through its mark. -/
theorem sum_edges_gen (T : ∀ j : Fin L.length, (L.get j).restricted.EulerTour)
    (b r : Fin L.length → F.EK → F₂)
    (hpair : ∀ x : F.EK, P.markPart x (b (jA hL x) x) (r (jA hL x) x) +
      P.markPart x (b (jB hL x) x) (r (jB hL x) x) = hm F P x.1 + hm F P (F.mate x.1)) :
    ∑ j, (lift hcub hP hM (T j) (b j) (r j)).edges = HH F P := by
  classical
  simp only [lift_edges' hcub _ hP hM, Finset.sum_add_distrib]
  have hmark : ∑ j : Fin L.length, ∑ e ∈ (L.get j).edges, P.markPart e (b j e) (r j e) =
      ∑ e : F.EK, (hm F P e.1 + hm F P (F.mate e.1)) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun e ↦ idx L e)]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [idx_eq hL e, Finset.sum_pair (jA_ne_jB hL e)]
      exact hpair e
    · intro j e
      simp [mem_idx]
  have htri : ∑ j : Fin L.length, ∑ w ∈ F.toLMG.edgeSupport (L.get j).edges,
      (P.triE w.1 (kC (L.get j).edges w) ::ₘ 0 : SGraph N) = ∑ w : F.VK, tri P w.1 := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun w ↦ idxV L w)]
    · exact Finset.sum_congr rfl fun w _ ↦ tri_cover hL hcub w
    · intro j w
      simp [mem_idxV]
  rw [hmark, htri, HH_split hcub, add_comm]

omit hL in
include hcub hP hM in
/-- **Changing the signs in the marks** changes the parity of a lifted cycle by the sum of the
changes over its edges. -/
theorem sgn_lift_gen {C : F.toLMG.OrdinaryCircuit} (T : C.restricted.EulerTour)
    (b r b' r' δ : F.EK → F₂)
    (h : ∀ x, sgn (P.markPart x (b x) (r x)) = δ x + sgn (P.markPart x (b' x) (r' x))) :
    sgn (lift hcub hP hM T b r).edges =
      ∑ x ∈ C.edges, δ x + sgn (lift hcub hP hM T b' r').edges := by
  rw [lift_edges' hcub T hP hM, lift_edges' hcub T hP hM]
  simp only [sgn_add, sgn_finset_sum, h, Finset.sum_add_distrib]
  abel

end Lift

end GraphPuzzles.EvenCycles.Algo.StepAll
