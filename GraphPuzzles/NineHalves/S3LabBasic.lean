module

public import GraphPuzzles.NineHalves.S3Statements
public import GraphPuzzles.NineHalves.S2DistBasic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Count

@[expose] public section

/-!
# Label paths: single facts

Facts on `F.pathRim`, `F.pathMatching`, `Frame.liftedPath` for all later lanes. The rim of the edge
`e_{k+1}` of a label path that starts on the rim `c` is `altRim c k`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Lab

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ}

/-! ### Alternating rims -/

/-- The rim reached from `c` after `k` changes of the rim. -/
def altRim (c : Bool) (k : ℕ) : Bool := Bool.not^[k] c

theorem altRim_zero (c : Bool) : altRim c 0 = c := rfl

theorem altRim_succ (c : Bool) (k : ℕ) : altRim c (k + 1) = altRim (!c) k := rfl

theorem altRim_succ' (c : Bool) (k : ℕ) : altRim c (k + 1) = !altRim c k :=
  Function.iterate_succ_apply' _ _ _

theorem altRim_altRim (c : Bool) (k : ℕ) : altRim (altRim c k) k = c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [altRim_succ, altRim_succ', Bool.not_not, ih]

/-! ### The lifted path -/

/-- The lifted path contains exactly the vertices over the labels of the path. -/
theorem mem_liftedPath {c : Bool} {l : List (Fin n)} {v : Frame.Vertex n} :
    v ∈ Frame.liftedPath c l ↔ v.2 ∈ l := by
  induction l generalizing c with
  | nil => simp [Frame.liftedPath]
  | cons a l ih =>
    obtain ⟨d, u⟩ := v
    simp only [Frame.liftedPath, List.mem_cons, ih, Prod.mk.injEq]
    cases c <;> cases d <;> simp

theorem liftedPath_nodup {l : List (Fin n)} (h : l.Nodup) (c : Bool) :
    (Frame.liftedPath c l).Nodup := by
  induction l generalizing c with
  | nil => simp [Frame.liftedPath]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp only [Frame.liftedPath, List.nodup_cons, List.mem_cons, mem_liftedPath, not_or]
    exact ⟨⟨by cases c <;> simp, h1⟩, h1, ih h2 _⟩

theorem liftedPath_append (c : Bool) (l m : List (Fin n)) :
    Frame.liftedPath c (l ++ m) =
      Frame.liftedPath c l ++ Frame.liftedPath (altRim c l.length) m := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, Frame.liftedPath, ih, List.length_cons, altRim_succ]

/-- The two vertices over the label `a` are consecutive on the lifted path. -/
theorem liftedPath_split (c : Bool) (l m : List (Fin n)) (a : Fin n) :
    Frame.liftedPath c (l ++ a :: m) = Frame.liftedPath c l ++
      (!altRim c l.length, a) :: (altRim c l.length, a) ::
        Frame.liftedPath (altRim c (l.length + 1)) m := by
  rw [liftedPath_append, altRim_succ']
  rfl

theorem liftedPath_reverse (c : Bool) (l : List (Fin n)) :
    Frame.liftedPath (altRim c l.length) l.reverse = (Frame.liftedPath c l).reverse := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, liftedPath_append, List.length_cons, altRim_succ, ih,
      List.length_reverse, altRim_altRim]
    simp [Frame.liftedPath]

/-- The first vertex of the lifted path. -/
theorem liftedPath_head? (c : Bool) (a : Fin n) (l : List (Fin n)) :
    (Frame.liftedPath c (a :: l)).head? = some (!c, a) := rfl

/-- The last vertex of the lifted path. -/
theorem liftedPath_getLast? (c : Bool) (l : List (Fin n)) (a : Fin n) :
    (Frame.liftedPath c (l ++ [a])).getLast? = some (altRim c l.length, a) := by
  rw [liftedPath_split]
  simp [Frame.liftedPath]

/-- The lifted path is its first vertex, its interior vertices and its last vertex. -/
theorem liftedPath_eq_ends {c : Bool} {l : List (Fin n)} (h : l ≠ []) :
    ∃ p q, Frame.liftedPath c l = p :: ((Frame.liftedPath c l).tail.dropLast ++ [q]) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  refine ⟨(!c, a), ((c, a) :: Frame.liftedPath (!c) l).getLast (by simp), ?_⟩
  simp only [Frame.liftedPath, List.tail_cons, List.dropLast_append_getLast]

variable [NeZero n] (F : Frame n)

/-! ### Rim edges -/

theorem adj_symm {c : Bool} {a b : Fin n} (h : F.Adj c a b) : F.Adj c b a := h.symm

theorem adj_ne (hn : 2 ≤ n) {c : Bool} {a b : Fin n} (h : F.Adj c a b) : a ≠ b := by
  rintro rfl
  exact h.elim (S2Dist.succ_ne F c hn a) (S2Dist.succ_ne F c hn a)

theorem rimEdge_fst (c : Bool) (a b : Fin n) : (F.rimEdge c a b).1 = c := rfl

/-- The ends of the rim edge `ab` are `a` and `b`, in one of the two orders. -/
theorem rimEdge_ends {c : Bool} {a b : Fin n} (h : F.Adj c a b) :
    ((F.rimEdge c a b).2 = a ∧ F.succ c (F.rimEdge c a b).2 = b) ∨
      ((F.rimEdge c a b).2 = b ∧ F.succ c (F.rimEdge c a b).2 = a) := by
  unfold Frame.rimEdge
  by_cases h1 : F.succ c a = b
  · simp [h1]
  · simp [h1, h.resolve_left h1]

theorem incident_rimEdge {c : Bool} {a b : Fin n} (h : F.Adj c a b) (u : Fin n) :
    F.Incident (F.rimEdge c a b) u ↔ u = a ∨ u = b := by
  unfold Frame.Incident
  rw [rimEdge_fst]
  rcases rimEdge_ends F h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h1] <;> grind

theorem rimEdge_comm (hn : 3 ≤ n) {c : Bool} {a b : Fin n} (h : F.Adj c a b) :
    F.rimEdge c a b = F.rimEdge c b a := by
  unfold Frame.rimEdge
  by_cases h1 : F.succ c a = b
  · have h2 : F.succ c b ≠ a := fun h2 ↦
      S2Dist.succ_ne_pred F c hn b (h2.trans ((S2Dist.succ_eq_iff F c).1 h1))
    simp [h1, h2]
  · simp [h1, h.resolve_left h1]

/-! ### The rim edges of a label path -/

theorem altChain_append (c : Bool) (l : List (Fin n)) (a b : Fin n) (m : List (Fin n)) :
    F.AltChain c (l ++ a :: b :: m) ↔
      F.AltChain c (l ++ [a]) ∧ F.AltChain (altRim c l.length) (a :: b :: m) := by
  induction l generalizing c with
  | nil => simp [Frame.AltChain, altRim_zero]
  | cons x l ih =>
    rw [List.length_cons, altRim_succ]
    cases l with
    | nil => simp [Frame.AltChain, altRim_zero]
    | cons y l =>
      have h := ih (!c)
      simp only [List.cons_append] at h ⊢
      rw [Frame.AltChain, Frame.AltChain, h, and_assoc]

theorem pathRim_append (c : Bool) (l : List (Fin n)) (a b : Fin n) (m : List (Fin n)) :
    F.pathRim c (l ++ a :: b :: m) =
      F.pathRim c (l ++ [a]) ++ F.pathRim (altRim c l.length) (a :: b :: m) := by
  induction l generalizing c with
  | nil => simp [Frame.pathRim, altRim_zero]
  | cons x l ih =>
    rw [List.length_cons, altRim_succ]
    cases l with
    | nil => simp [Frame.pathRim, altRim_zero]
    | cons y l =>
      have h := ih (!c)
      simp only [List.cons_append] at h ⊢
      rw [Frame.pathRim, Frame.pathRim, h, List.cons_append]

theorem altChain_reverse {c : Bool} {l : List (Fin n)} (h : F.AltChain c l) :
    F.AltChain (altRim c l.length) l.reverse := by
  induction l generalizing c with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b m =>
      obtain ⟨h1, h2⟩ := h
      have h3 := ih h2
      rw [List.reverse_cons] at h3
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        altChain_append, List.length_cons, altRim_succ]
      refine ⟨h3, ?_, trivial⟩
      rw [List.length_reverse, List.length_cons, altRim_succ, Bool.not_not, altRim_altRim]
      exact adj_symm F h1

theorem pathRim_reverse (hn : 3 ≤ n) {c : Bool} {l : List (Fin n)} (h : F.AltChain c l) :
    F.pathRim (altRim c l.length) l.reverse = (F.pathRim c l).reverse := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b m =>
      obtain ⟨h1, h2⟩ := h
      have h3 := ih h2
      rw [List.reverse_cons] at h3
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        pathRim_append, List.length_cons, altRim_succ, h3, List.length_reverse, List.length_cons,
        altRim_succ, Bool.not_not, altRim_altRim]
      simp [Frame.pathRim, rimEdge_comm F hn h1]

/-- The edges of a label path are the edges between consecutive labels. -/
theorem mem_pathRim {c : Bool} {l : List (Fin n)} {e : Bool × Fin n} :
    e ∈ F.pathRim c l ↔
      ∃ p a b q, l = p ++ a :: b :: q ∧ e = F.rimEdge (altRim c p.length) a b := by
  constructor
  · intro h
    induction l generalizing c with
    | nil => simp [Frame.pathRim] at h
    | cons a l ih =>
      cases l with
      | nil => simp [Frame.pathRim] at h
      | cons b m =>
        rw [Frame.pathRim, List.mem_cons] at h
        rcases h with h | h
        · exact ⟨[], a, b, m, rfl, h⟩
        · obtain ⟨p, a', b', q, h1, h2⟩ := ih h
          exact ⟨a :: p, a', b', q, by rw [h1, List.cons_append], h2⟩
  · rintro ⟨p, a, b, q, rfl, rfl⟩
    rw [pathRim_append]
    simp [Frame.pathRim]

/-- Consecutive labels of a label path are adjacent on the rim of their edge. -/
theorem adj_of_append {c : Bool} {p q : List (Fin n)} {a b : Fin n}
    (h : F.AltChain c (p ++ a :: b :: q)) : F.Adj (altRim c p.length) a b :=
  ((altChain_append F c p a b q).1 h).2.1

/-- An edge of a label path joins labels of the path. -/
theorem mem_of_mem_pathRim {c : Bool} {l : List (Fin n)} (h : F.AltChain c l)
    {e : Bool × Fin n} (he : e ∈ F.pathRim c l) {u : Fin n} (hu : F.Incident e u) : u ∈ l := by
  obtain ⟨p, a, b, q, rfl, rfl⟩ := (mem_pathRim F).1 he
  rcases (incident_rimEdge F (adj_of_append F h) u).1 hu with rfl | rfl <;> simp

theorem pathRim_nodup {c : Bool} {l : List (Fin n)} (hl : l.Nodup) (h : F.AltChain c l) :
    (F.pathRim c l).Nodup := by
  induction l generalizing c with
  | nil => simp [Frame.pathRim]
  | cons a l ih =>
    cases l with
    | nil => simp [Frame.pathRim]
    | cons b m =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := List.nodup_cons.1 hl
      rw [Frame.pathRim, List.nodup_cons]
      exact ⟨fun h5 ↦ h3 (mem_of_mem_pathRim F h2 h5 ((incident_rimEdge F h1 a).2 (.inl rfl))),
        ih h4 h2⟩

/-- The interior vertices of the lifted path are covered once by the edges of the label path, its
ends and all other vertices are not covered. -/
theorem countP_pathRim {c : Bool} {l : List (Fin n)} (hl : l.Nodup) (h : F.AltChain c l)
    (v : Frame.Vertex n) :
    (F.pathRim c l).countP (fun e ↦ decide (e.1 = v.1 ∧ F.Incident e v.2)) =
      (Frame.liftedPath c l).tail.dropLast.count v := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b m =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := List.nodup_cons.1 hl
      have h5 : a ≠ b := fun h5 ↦ h3 (by simp [h5])
      have h6 := ih h4 h2
      obtain ⟨d, u⟩ := v
      simp only [Frame.liftedPath, Bool.not_not, List.tail_cons] at h6
      simp only [Frame.pathRim, Frame.liftedPath, Bool.not_not, List.tail_cons,
        List.dropLast_cons_cons, List.countP_cons, List.count_cons, h6, incident_rimEdge F h1,
        rimEdge_fst, beq_iff_eq, Prod.mk.injEq, decide_eq_true_eq]
      grind

/-! ### The matching of a label path -/

theorem inl_mem_pathMatching {c : Bool} {l : List (Fin n)} {e : Bool × Fin n} :
    (.inl e : Frame.Edge n) ∈ F.pathMatching c l ↔ e ∈ F.pathRim c l := by
  simp [Frame.pathMatching]

theorem inr_mem_pathMatching {c : Bool} {l : List (Fin n)} {u : Fin n} :
    (.inr u : Frame.Edge n) ∈ F.pathMatching c l ↔ u ∉ l := by
  simp [Frame.pathMatching]

/-- The degree of a vertex in a set of rim edges and spokes. -/
theorem degreeIn_disjSum (hn : 2 ≤ n) (A : Finset (Bool × Fin n)) (B : Finset (Fin n))
    (v : Frame.Vertex n) :
    F.graph.degreeIn (A.disjSum B) v =
      (A.filter fun e ↦ e.1 = v.1 ∧ F.Incident e v.2).card + if v.2 ∈ B then 1 else 0 := by
  obtain ⟨d, w⟩ := v
  unfold LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_disjSum, Finset.card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨c, u⟩ := e
    have h := S2Dist.succ_ne F c hn u
    simp only [Fin.sum_univ_two, Frame.graph, Frame.Incident, Matrix.cons_val_zero,
      Matrix.cons_val_one, Prod.mk.injEq]
    grind
  · rw [← Finset.sum_ite_eq B w fun _ ↦ 1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Fin.sum_univ_two, Frame.graph, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.mk.injEq]
    cases d <;> simp [eq_comm]

/-- The degree of a vertex in the matching of a label path: a vertex over a label outside the path
is covered by its spoke, and a vertex over a label of the path is covered if and only if it is an
interior vertex of the lifted path. -/
theorem degreeIn_pathMatching (hn : 2 ≤ n) {c : Bool} {l : List (Fin n)} (h : F.IsLabelPath c l)
    (v : Frame.Vertex n) :
    F.graph.degreeIn (F.pathMatching c l) v =
      if v.2 ∉ l ∨ v ∈ (Frame.liftedPath c l).tail.dropLast then 1 else 0 := by
  obtain ⟨-, h1, h2⟩ := h
  have h3 : ((F.pathRim c l).toFinset.filter fun e ↦ e.1 = v.1 ∧ F.Incident e v.2).card =
      (Frame.liftedPath c l).tail.dropLast.count v := by
    rw [← countP_pathRim F h1 h2, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((pathRim_nodup F h1 h2).filter _), List.toFinset_filter]
    simp
  have h4 : (Frame.liftedPath c l).tail.dropLast.Nodup :=
    ((liftedPath_nodup h1 c).sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
  have h5 : v ∈ (Frame.liftedPath c l).tail.dropLast → v.2 ∈ l := fun h5 ↦
    mem_liftedPath.1 (List.mem_of_mem_tail (List.mem_of_mem_dropLast h5))
  rw [Frame.pathMatching, degreeIn_disjSum F hn, h3, h4.count]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h6 : v ∈ (Frame.liftedPath c l).tail.dropLast
  · simp [h6, h5 h6]
  · simp [h6]

/-- The matching of a label path is a matching. -/
theorem isMatching_pathMatching (hn : 2 ≤ n) {c : Bool} {l : List (Fin n)}
    (h : F.IsLabelPath c l) : Frank.IsMatching F.graph (F.pathMatching c l) := fun v ↦ by
  rw [degreeIn_pathMatching F hn h]
  split_ifs <;> omega

/-- The exposed vertices are the vertices of the lifted path that are not interior. -/
theorem mem_missed_pathMatching (hn : 2 ≤ n) {c : Bool} {l : List (Fin n)}
    (h : F.IsLabelPath c l) (v : Frame.Vertex n) :
    v ∈ Frank.missed F.graph (F.pathMatching c l) ↔
      v ∈ Frame.liftedPath c l ∧ v ∉ (Frame.liftedPath c l).tail.dropLast := by
  rw [Frank.missed, Finset.mem_filter, degreeIn_pathMatching F hn h, mem_liftedPath]
  simp

/-- The exposed vertices are the two ends of the lifted path. -/
theorem missed_pathMatching (hn : 2 ≤ n) {c : Bool} {l : List (Fin n)}
    (h : F.IsLabelPath c l) :
    ∃ p q, p ≠ q ∧ Frank.missed F.graph (F.pathMatching c l) = {p, q} ∧
      (Frame.liftedPath c l).head? = some p ∧ (Frame.liftedPath c l).getLast? = some q := by
  have h0 : l ≠ [] := by
    rintro rfl
    exact absurd h.1 (by simp)
  obtain ⟨p, q, h1⟩ := liftedPath_eq_ends (c := c) h0
  have h2 := liftedPath_nodup h.2.1 c
  have h3 := mem_missed_pathMatching F hn h
  generalize (Frame.liftedPath c l).tail.dropLast = m at h1 h3
  rw [h1] at h2 h3 ⊢
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons] at h2 h3
  refine ⟨p, q, fun h4 ↦ h2.1 (.inr (.inl h4)), ?_, rfl, ?_⟩
  · ext v
    rw [h3, Finset.mem_insert, Finset.mem_singleton]
    grind
  · rw [← List.cons_append, List.getLast?_append]
    simp

/-! ### Alternating pairs given by a label path -/

/-- The signs alternate on the edges outside the matching if and only if they alternate on the
spokes of the path and on the rim edges that do not belong to the path. -/
theorem alt_pathMatching_iff (c : Bool) (l : List (Fin n)) (s : Frame.Vertex n → ℤ) :
    (∀ e, e ∉ F.pathMatching c l → s (F.graph.endAt e 0) = -s (F.graph.endAt e 1)) ↔
      (∀ a ∈ l, s (false, a) = -s (true, a)) ∧
        ∀ e : Bool × Fin n, e ∉ F.pathRim c l → s (e.1, e.2) = -s (e.1, F.succ e.1 e.2) := by
  constructor
  · intro h
    exact ⟨fun a ha ↦ h (.inr a) fun h1 ↦ (inr_mem_pathMatching F).1 h1 ha,
      fun e he ↦ h (.inl e) fun h1 ↦ he ((inl_mem_pathMatching F).1 h1)⟩
  · rintro ⟨h1, h2⟩ (e | a) h3
    · exact h2 e fun h4 ↦ h3 ((inl_mem_pathMatching F).2 h4)
    · exact h1 a (by_contra fun h4 ↦ h3 ((inr_mem_pathMatching F).2 h4))

theorem isAlternating_pathMatching_iff (hn : 2 ≤ n) {c : Bool} {l : List (Fin n)}
    (h : F.IsLabelPath c l) {s : Frame.Vertex n → ℤ} (hs : IsSigning s) :
    IsAlternating F.graph (F.pathMatching c l) s ↔
      (∀ a ∈ l, s (false, a) = -s (true, a)) ∧
        ∀ e : Bool × Fin n, e ∉ F.pathRim c l → s (e.1, e.2) = -s (e.1, F.succ e.1 e.2) := by
  rw [← alt_pathMatching_iff]
  refine ⟨fun h1 ↦ h1.alt, fun h1 ↦ ⟨isMatching_pathMatching F hn h, ?_, hs, h1⟩⟩
  obtain ⟨p, q, h2, h3, -⟩ := missed_pathMatching F hn h
  rw [h3, Finset.card_pair h2]

/-! ### Reversal -/

theorem isLabelPath_reverse {c : Bool} {l : List (Fin n)} (h : F.IsLabelPath c l) :
    F.IsLabelPath (altRim c l.length) l.reverse :=
  ⟨by rw [List.length_reverse]; exact h.1, List.nodup_reverse.2 h.2.1, altChain_reverse F h.2.2⟩

theorem pathMatching_reverse (hn : 3 ≤ n) {c : Bool} {l : List (Fin n)} (h : F.AltChain c l) :
    F.pathMatching (altRim c l.length) l.reverse = F.pathMatching c l := by
  unfold Frame.pathMatching
  rw [pathRim_reverse F hn h, List.toFinset_reverse]
  simp only [List.mem_reverse]

/-! ### The edges of the lifted path -/

/-- Two consecutive vertices of the lifted path are either the two ends of the spoke of a label of
the path, in the order in which they are reached, or they are joined by an edge of the label
path, which belongs to the matching. -/
theorem liftedPath_consecutive {c : Bool} {l : List (Fin n)} (h : F.AltChain c l)
    {p q : List (Frame.Vertex n)} {v w : Frame.Vertex n}
    (h1 : Frame.liftedPath c l = p ++ v :: w :: q) :
    (w = (!v.1, v.2) ∧ v.2 ∈ l) ∨
      (F.Adj v.1 v.2 w.2 ∧ w.1 = v.1 ∧ F.rimEdge v.1 v.2 w.2 ∈ F.pathRim c l) := by
  induction l generalizing c p with
  | nil => simp [Frame.liftedPath] at h1
  | cons a l ih =>
    rw [Frame.liftedPath] at h1
    rcases p with - | ⟨x, - | ⟨y, p⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h1
      obtain ⟨rfl, rfl, -⟩ := h1
      simp
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
      obtain ⟨-, rfl, h1⟩ := h1
      cases l with
      | nil => simp [Frame.liftedPath] at h1
      | cons b m =>
        simp only [Frame.liftedPath, Bool.not_not, List.cons.injEq] at h1
        obtain ⟨rfl, -⟩ := h1
        exact .inr ⟨h.1, rfl, List.mem_cons_self ..⟩
    · simp only [List.cons_append, List.cons.injEq] at h1
      obtain ⟨-, -, h1⟩ := h1
      cases l with
      | nil => simp [Frame.liftedPath] at h1
      | cons b m =>
        rcases ih h.2 h1 with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
        · exact .inl ⟨h2, List.mem_cons_of_mem _ h3⟩
        · exact .inr ⟨h2, h3, List.mem_cons_of_mem _ h4⟩

end S3Lab
end NineHalves
end GraphPuzzles
