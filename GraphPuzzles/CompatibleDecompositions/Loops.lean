module

public import GraphPuzzles.CompatibleDecompositions.Corollaries
public import GraphPuzzles.CompatibleDecompositions.Reduction

@[expose] public section

/-!
# Loops (the reduction in the proof of Corollary 1.3, `cor:loops`)

With loops, a transition at `v` is a pair of incidences (half-edges) at `v` that belong to two
distinct edges.  The proof of the paper deletes the loops, discards the pairs that contain an
incidence of a loop, applies Theorem 1.1 to the loopless part, and adds the loops one at a
time to parts that contain none of the (at most two) edges paired with them.

This file proves every step except the application of Theorem 1.1:

* `nonLoopPart G` is loopless (`nonLoopPart_loopless`) and Eulerian (`nonLoopPart_eulerian`);
* the spanning trees of `G` contain no loops and are spanning trees of the loopless part
  (`nonLoopPart_trees`);
* `restrictTransitions T` is the partial `2`-transition system of the remaining pairs;
* a compatible partition of the loopless part extends to `G` (`extend_colouring`);
* a compatible partition gives a compatible circuit decomposition
  (`exists_loopCompatible_decomposition`).
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph
open scoped BigOperators

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- A partial `2`-transition system on a multigraph with loops: at each vertex, pairwise
disjoint transitions, each a pair of incidences at the vertex belonging to distinct edges. -/
structure LoopTransitionSystem (G : LoopMultigraph V E) where
  /-- The transitions prescribed at a vertex, as sets of incidences. -/
  trans : V → Finset (Finset (E × Fin 2))
  card_eq_two : ∀ v, ∀ t ∈ trans v, t.card = 2
  at_vertex : ∀ v, ∀ t ∈ trans v, ∀ x ∈ t, G.endAt x.1 x.2 = v
  distinct : ∀ v, ∀ t ∈ trans v, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x.1 ≠ y.1
  disjoint : ∀ v, ∀ t ∈ trans v, ∀ t' ∈ trans v, t ≠ t' → Disjoint t t'

/-- A partition into at most four even subgraphs compatible with a loop transition system. -/
def IsLoopCompatibleEvenColouring (G : LoopMultigraph V E) (T : LoopTransitionSystem G)
    (c : E → Fin 4) : Prop :=
  (∀ k : Fin 4, G.IsEvenEdgeSet (Finset.univ.filter fun e ↦ c e = k)) ∧
    ∀ v, ∀ t ∈ T.trans v, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x.1 ≠ c y.1

/-- A circuit decomposition is compatible with `T` if no circuit contains the edges of both
incidences of a transition. -/
def LoopCompatibleWith (S : G.OrdinaryCircuitDecomposition) (T : LoopTransitionSystem G) :
    Prop :=
  ∀ C ∈ S.circuits, ∀ v, ∀ t ∈ T.trans v, ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
    ¬ (x.1 ∈ C.edges ∧ y.1 ∈ C.edges)

/-- The non-loop edges. -/
abbrev NonLoop (G : LoopMultigraph V E) := {e : E // G.endAt e 0 ≠ G.endAt e 1}

/-- The loopless multigraph obtained by deleting all loops. -/
def nonLoopPart (G : LoopMultigraph V E) : LoopMultigraph V (NonLoop G) :=
  ⟨fun e i ↦ G.endAt e.1 i⟩

theorem nonLoopPart_loopless : Loopless (nonLoopPart G) := fun e ↦ e.2

theorem edgeIncidence_loop {e : E} (h : G.endAt e 0 = G.endAt e 1) (v : V) :
    G.edgeIncidence v e = 0 := by
  simp only [edgeIncidence, h]
  split_ifs <;> decide

/-- Sums of incidences only see the non-loop edges. -/
theorem sum_edgeIncidence_eq_nonLoop (P : E → Prop) [DecidablePred P] (v : V) :
    ∑ e ∈ Finset.univ.filter P, G.edgeIncidence v e =
      ∑ e ∈ (Finset.univ : Finset (NonLoop G)).filter (fun e ↦ P e.1),
        (nonLoopPart G).edgeIncidence v e := by
  classical
  set g : E → F₂ := fun e ↦ if P e then G.edgeIncidence v e else 0
  have h1 : ∑ e ∈ Finset.univ.filter P, G.edgeIncidence v e =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.endAt e 0 ≠ G.endAt e 1), g e := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hl : G.endAt e 0 = G.endAt e 1
    · simp [g, hl, edgeIncidence_loop hl]
    · simp [g, hl]
  rw [h1, Finset.sum_subtype (Finset.univ.filter fun e ↦ G.endAt e 0 ≠ G.endAt e 1)
    (p := fun e ↦ G.endAt e 0 ≠ G.endAt e 1) (fun x ↦ by simp), Finset.sum_filter]
  rfl

theorem nonLoopPart_eulerian (hEul : Eulerian G) : Eulerian (nonLoopPart G) := by
  classical
  intro v
  rw [← ZMod.natCast_eq_zero_iff_even, ← sum_edgeIncidence]
  have h := sum_edgeIncidence_eq_nonLoop (G := G) (fun _ ↦ True) v
  rw [Finset.filter_true_of_mem (fun _ _ ↦ trivial),
    Finset.filter_true_of_mem (fun _ _ ↦ trivial)] at h
  rw [← h, sum_edgeIncidence, ZMod.natCast_eq_zero_iff_even]
  exact hEul v

/-! ### Spanning trees contain no loops -/

/-- A connecting edge set of a loopless multigraph has at least `|V| - 1` edges. -/
theorem card_vert_le_of_joins (hloop : Loopless G) [Nonempty V] {S : Finset E}
    (h : ∀ u w, JoinedBy G S u w) : Fintype.card V ≤ S.card + 1 := by
  classical
  set H := toFiniteGraph G hloop
  let : Fintype (H.supportGraph S).edgeSet := Fintype.ofFinite _
  have hconn : (H.supportGraph S).Connected := by
    refine ⟨fun u w ↦ ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine Relation.ReflTransGen.mono ?_ u w (h u w)
    rintro x y ⟨e, he, hxy⟩
    rw [CDCLean.FiniteGraph.supportGraph_adj_iff]
    rcases hxy with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · refine ⟨?_, e, he, Or.inl ⟨h0, h1⟩⟩
      rw [← h0, ← h1]; exact hloop e
    · refine ⟨?_, e, he, Or.inr ⟨h0, h1⟩⟩
      rw [← h0, ← h1]; exact (hloop e).symm
  have hlow := hconn.card_vert_le_card_edgeSet_add_one
  have hle : (H.supportGraph S).edgeFinset.card ≤ S.card := by
    rw [H.edgeFinset_supportGraph S]; exact Finset.card_image_le
  have h2 : Nat.card (H.supportGraph S).edgeSet ≤ S.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]; exact hle
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  omega

/-- The non-loop edges of an edge set. -/
def nlPart (S : Finset E) : Finset (NonLoop G) := S.subtype _

theorem card_nlPart (S : Finset E) :
    (nlPart (G := G) S).card = (S.filter fun e ↦ G.endAt e 0 ≠ G.endAt e 1).card :=
  Finset.card_subtype _ _

theorem joinedBy_nlPart {S : Finset E} {u w : V} (h : JoinedBy G S u w) :
    JoinedBy (nonLoopPart G) (nlPart S) u w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, he, hxy⟩ := hstep
    by_cases hl : G.endAt e 0 = G.endAt e 1
    · have : _ := hxy
      rcases this with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [← h1, ← hl, h0]; exact ih
      · rw [← h0, hl, h1]; exact ih
    · exact Relation.ReflTransGen.tail ih ⟨⟨e, hl⟩, by simp [nlPart, he], hxy⟩

/-- A spanning tree contains no loop. -/
theorem IsSpanningTree.noLoop {S : Finset E} (hS : IsSpanningTree G S) :
    ∀ e ∈ S, G.endAt e 0 ≠ G.endAt e 1 := by
  classical
  intro e he hl
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hS.2; omega)
  have h1 := card_vert_le_of_joins (nonLoopPart_loopless (G := G))
    (fun u w ↦ joinedBy_nlPart (hS.1 u w))
  rw [card_nlPart] at h1
  have h2 : (S.filter fun e ↦ G.endAt e 0 ≠ G.endAt e 1).card < S.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
    have := hsub he
    simp only [Finset.mem_filter] at this
    exact this.2 hl
  have h3 := hS.2
  omega

theorem IsSpanningTree.nlPart {S : Finset E} (hS : IsSpanningTree G S) :
    IsSpanningTree (nonLoopPart G) (nlPart S) := by
  refine ⟨fun u w ↦ joinedBy_nlPart (hS.1 u w), ?_⟩
  rw [card_nlPart, Finset.filter_true_of_mem hS.noLoop]
  exact hS.2

/-- The six trees pass to the loopless part. -/
theorem nonLoopPart_trees {k : ℕ} (h : HasDisjointSpanningTrees G k) :
    HasDisjointSpanningTrees (nonLoopPart G) k := by
  obtain ⟨Tr, hTr, hdisj⟩ := h
  refine ⟨fun t ↦ nlPart (Tr t), fun t ↦ (hTr t).nlPart, fun s t hst ↦ ?_⟩
  rw [Finset.disjoint_left]
  intro e hs ht
  simp only [nlPart, Finset.mem_subtype] at hs ht
  exact Finset.disjoint_left.mp (hdisj s t hst) hs ht

/-! ### The remaining pairs -/

/-- The edges of the incidences of a transition, as non-loop edges. -/
def nlEdges (t : Finset (E × Fin 2)) : Finset (NonLoop G) := nlPart (t.image Prod.fst)

theorem mem_nlEdges {t : Finset (E × Fin 2)} {e : NonLoop G} :
    e ∈ nlEdges t ↔ ∃ i, (e.1, i) ∈ t := by
  simp [nlEdges, nlPart, Finset.mem_subtype]

/-- Transitions all of whose incidences belong to non-loop edges. -/
def nlTrans (T : LoopTransitionSystem G) (v : V) : Finset (Finset (E × Fin 2)) :=
  (T.trans v).filter fun t ↦ ∀ x ∈ t, G.endAt x.1 0 ≠ G.endAt x.1 1

/-- The partial `2`-transition system on the loopless part formed by the pairs of `T` that
contain no incidence of a loop. -/
def restrictTransitions (T : LoopTransitionSystem G) : TransitionSystem (nonLoopPart G) where
  trans v := (nlTrans T v).image nlEdges
  card_eq_two := by
    intro v s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    simp only [nlTrans, Finset.mem_filter] at ht
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (T.card_eq_two v t ht.1)
    have hx := ht.2 x (by simp)
    have hy := ht.2 y (by simp)
    have hne : x.1 ≠ y.1 := T.distinct v _ ht.1 x (by simp) y (by simp) hxy
    rw [Finset.card_eq_two]
    refine ⟨⟨x.1, hx⟩, ⟨y.1, hy⟩, fun h ↦ hne (congrArg Subtype.val h), ?_⟩
    ext e
    rw [mem_nlEdges]
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨i, hi | hi⟩
      · left; rw [← hi]
      · right; rw [← hi]
    · rintro (h | h)
      · exact ⟨x.2, Or.inl (by rw [h])⟩
      · exact ⟨y.2, Or.inr (by rw [h])⟩
  incident := by
    intro v s hs e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    simp only [nlTrans, Finset.mem_filter] at ht
    obtain ⟨i, hi⟩ := mem_nlEdges.mp he
    exact ⟨i, T.at_vertex v t ht.1 _ hi⟩
  disjoint := by
    intro v s hs s' hs' hne
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
    simp only [nlTrans, Finset.mem_filter] at ht ht'
    have htt : t ≠ t' := fun h ↦ hne (by rw [h])
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨i, hi⟩ := mem_nlEdges.mp he
    obtain ⟨i', hi'⟩ := mem_nlEdges.mp he'
    have hv := T.at_vertex v t ht.1 _ hi
    have hv' := T.at_vertex v t' ht'.1 _ hi'
    have hii : i = i' := by
      by_contra hii
      apply e.2
      fin_cases i <;> fin_cases i' <;> simp_all
    subst hii
    exact Finset.disjoint_left.mp (T.disjoint v t ht.1 t' ht'.1 htt) hi hi'

/-! ### Adding the loops -/

/-- Edges paired with a given incidence. -/
def partners (T : LoopTransitionSystem G) (x : E × Fin 2) : Finset E :=
  ((T.trans (G.endAt x.1 x.2)).filter (x ∈ ·)).biUnion fun t ↦ (t.erase x).image Prod.fst

theorem card_partners_le (T : LoopTransitionSystem G) (x : E × Fin 2) :
    (partners T x).card ≤ 1 := by
  classical
  have h1 : ((T.trans (G.endAt x.1 x.2)).filter (x ∈ ·)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t ht t' ht'
    simp only [Finset.mem_filter] at ht ht'
    by_contra hne
    exact Finset.disjoint_left.mp (T.disjoint _ t ht.1 t' ht'.1 hne) ht.2 ht'.2
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun t ht ↦ ?_).trans (by simpa using h1)
  simp only [Finset.mem_filter] at ht
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_erase_of_mem ht.2, T.card_eq_two _ t ht.1]

/-- The conflict relation of a loop transition system. -/
def loopConflict (T : LoopTransitionSystem G) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, ∃ t ∈ T.trans v, ∃ i j, (e, i) ∈ t ∧ (f, j) ∈ t

theorem mem_partners_of_conflict (T : LoopTransitionSystem G) {e f : E}
    (h : loopConflict T e f) : f ∈ partners T (e, 0) ∪ partners T (e, 1) := by
  obtain ⟨hef, v, t, ht, i, j, hi, hj⟩ := h
  have hv := T.at_vertex v t ht _ hi
  have key : f ∈ partners T (e, i) := by
    simp only [partners, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    refine ⟨t, ⟨?_, hi⟩, (f, j), ?_, rfl⟩
    · simpa [hv] using ht
    · exact Finset.mem_erase.mpr ⟨fun h ↦ hef (congrArg Prod.fst h).symm, hj⟩
  rw [Finset.mem_union]
  fin_cases i
  · exact Or.inl key
  · exact Or.inr key

theorem card_conflict_le (T : LoopTransitionSystem G) [DecidableRel (loopConflict T)]
    (e : E) (P : E → Prop) [DecidablePred P] :
    (Finset.univ.filter fun f ↦ (loopConflict T e f ∨ loopConflict T f e) ∧ P f).card ≤
      (partners T (e, 0) ∪ partners T (e, 1)).card := by
  apply Finset.card_le_card
  intro f hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  rcases hf.1 with h | h
  · exact mem_partners_of_conflict T h
  · obtain ⟨hfe, v, t, ht, i, j, hi, hj⟩ := h
    exact mem_partners_of_conflict T ⟨hfe.symm, v, t, ht, j, i, hj, hi⟩

/-- **Corollary 1.3, extension step.**  A partition of the loopless part into four even
subgraphs compatible with the remaining pairs extends to a partition of `E(G)` compatible
with `T`: each loop is put into a part containing none of the edges paired with it. -/
theorem extend_colouring (T : LoopTransitionSystem G) {c' : NonLoop G → Fin 4}
    (hc' : IsCompatibleEvenColouring (nonLoopPart G) (restrictTransitions T) c') :
    ∃ c : E → Fin 4, IsLoopCompatibleEvenColouring G T c := by
  classical
  let isLoop : E → Prop := fun e ↦ G.endAt e 0 = G.endAt e 1
  let cb : E → Fin 4 := fun f ↦ if h : G.endAt f 0 ≠ G.endAt f 1 then c' ⟨f, h⟩ else 0
  let Γ : SimpleGraph E := SimpleGraph.fromRel (loopConflict T)
  have hadj : ∀ e f, Γ.Adj e f ↔ e ≠ f ∧ (loopConflict T e f ∨ loopConflict T f e) := by
    intro e f; rfl
  let U : Finset E := Finset.univ.filter isLoop
  let nlN : E → Finset E := fun g ↦ Finset.univ.filter fun f ↦
    (loopConflict T g f ∨ loopConflict T f g) ∧ ¬ isLoop f
  let L : E → Finset (Fin 4) := fun g ↦ Finset.univ \ (nlN g).image cb
  have hdeg : ∀ g ∈ U, (U.filter (Γ.Adj g)).card < (L g).card := by
    intro g _
    have hL : 4 ≤ (L g).card + ((nlN g).image cb).card := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 4)) ((nlN g).image cb)
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      have h2 := Finset.card_sdiff_add_card (s := (nlN g).image cb) (t := Finset.univ)
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      simp only [L]
      omega
    have hU : (U.filter (Γ.Adj g)).card ≤ (Finset.univ.filter fun f ↦
        (loopConflict T g f ∨ loopConflict T f g) ∧ isLoop f).card := by
      apply Finset.card_le_card
      intro f hf
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hadj] at hf ⊢
      exact ⟨hf.2.2, hf.1⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun f ↦ loopConflict T g f ∨ loopConflict T f g) isLoop
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have htot := card_conflict_le T g (fun _ ↦ True)
    simp only [and_true] at htot
    have hp : (partners T (g, 0) ∪ partners T (g, 1)).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by
        have := card_partners_le T (g, 0); have := card_partners_le T (g, 1); omega)
    have himg : ((nlN g).image cb).card ≤ (nlN g).card := Finset.card_image_le
    simp only [nlN] at himg hL
    omega
  obtain ⟨col, hcolL, hcolP⟩ := exists_listColouring Γ L U hdeg
  let c : E → Fin 4 := fun e ↦ if isLoop e then col e else cb e
  have hcnl : ∀ e : NonLoop G, c e.1 = c' e := by
    intro e
    simp [c, cb, isLoop, e.2]
  refine ⟨c, fun k v ↦ ?_, ?_⟩
  · rw [sum_edgeIncidence_eq_nonLoop]
    have := hc'.1 k v
    rw [Finset.filter_congr (fun e _ ↦ by rw [hcnl e])]
    exact this
  · intro v t ht x hx y hy hxy
    have hne : x.1 ≠ y.1 := T.distinct v t ht x hx y hy hxy
    have hconf : loopConflict T x.1 y.1 := ⟨hne, v, t, ht, x.2, y.2, hx, hy⟩
    by_cases hlx : isLoop x.1 <;> by_cases hly : isLoop y.1
    · have := hcolP x.1 (by simp [U, hlx]) y.1 (by simp [U, hly])
        ((hadj _ _).mpr ⟨hne, Or.inl hconf⟩)
      simpa [c, hlx, hly] using this
    · have hmem := hcolL x.1 (by simp [U, hlx])
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      simp only [c, hlx, hly, ite_true, ite_false]
      intro h
      exact hmem ⟨y.1, by simp [nlN, hly, hconf], h.symm⟩
    · have hmem := hcolL y.1 (by simp [U, hly])
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hmem
      simp only [c, hlx, hly, ite_true, ite_false]
      intro h
      exact hmem ⟨x.1, by simp [nlN, hlx, hconf], h⟩
    · -- both edges are non-loops: the pair survives in the restricted system
      have hall : ∀ z ∈ t, G.endAt z.1 0 ≠ G.endAt z.1 1 := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (T.card_eq_two v t ht)
        have hsub : ({x, y} : Finset (E × Fin 2)) = {a, b} := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [Finset.card_pair hab, Finset.card_pair hxy]
        intro z hz
        rw [← hsub] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hlx
        · exact hly
      have hs : nlEdges t ∈ (restrictTransitions T).trans v :=
        Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hall⟩, rfl⟩
      have := hc'.2 v (nlEdges t) hs ⟨x.1, hlx⟩ (mem_nlEdges.mpr ⟨x.2, hx⟩) ⟨y.1, hly⟩
        (mem_nlEdges.mpr ⟨y.2, hy⟩) (fun h ↦ hne (congrArg Subtype.val h))
      rwa [← hcnl ⟨x.1, hlx⟩, ← hcnl ⟨y.1, hly⟩] at this

/-! ### Circuit decompositions -/

/-- **Corollary 1.3, last step.**  A compatible partition gives a compatible circuit
decomposition (loops are circuits of their own). -/
theorem exists_loopCompatible_decomposition {T : LoopTransitionSystem G} {c : E → Fin 4}
    (hc : IsLoopCompatibleEvenColouring G T c) :
    ∃ S : G.OrdinaryCircuitDecomposition, LoopCompatibleWith S T := by
  classical
  choose L hL using fun k : Fin 4 ↦
    G.decompose_even_edge_set_ordinary (Finset.univ.filter fun e ↦ c e = k) (hc.1 k)
  let S : G.OrdinaryCircuitDecomposition :=
    { circuits := L 0 ++ L 1 ++ L 2 ++ L 3
      coveredOnce := by
        intro e
        simp only [List.filter_append, List.length_append, hL, Finset.mem_filter,
          Finset.mem_univ, true_and]
        generalize c e = k
        fin_cases k <;> simp }
  refine ⟨S, ?_⟩
  intro C hC v t ht x hx y hy hxy ⟨hxC, hyC⟩
  have hcol : ∃ k, ∀ e ∈ C.edges, c e = k := by
    simp only [S, List.mem_append] at hC
    have key : ∀ k, C ∈ L k → ∀ e ∈ C.edges, c e = k := by
      intro k hCk e he
      have h1 := mem_edges_of_filter_length hCk he
      rw [hL k e] at h1
      by_contra hne
      simp [hne] at h1
    rcases hC with ((h | h) | h) | h
    · exact ⟨0, key 0 h⟩
    · exact ⟨1, key 1 h⟩
    · exact ⟨2, key 2 h⟩
    · exact ⟨3, key 3 h⟩
  obtain ⟨k, hk⟩ := hcol
  exact hc.2 v t ht x hx y hy hxy ((hk _ hxC).trans (hk _ hyC).symm)

end CompatibleDecompositions
end GraphPuzzles
