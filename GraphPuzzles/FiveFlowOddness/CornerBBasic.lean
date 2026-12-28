module

public import GraphPuzzles.FiveFlowOddness.ForestMain
public import GraphPuzzles.FiveFlowOddness.ShoreMain

@[expose] public section

/-!
# The vertices missed by a frame and their neighbours on the circuits

* `degreeIn_eq_card`: in a loopless graph the degree counts edges;
* `frame_cases`: a vertex missed by `N` has degree 0 or 2 in `F \ N`, any other vertex has
  degree 1 in `F \ N`;
* `IsTriple`: a missed vertex `w` of degree 2 in `F` with its two neighbours `a`, `b` on the
  circuit; `exists_triple`, `IsTriple.subset`, `IsTriple.conn`.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace CornerB

open LoopMultigraph SixFlow

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F N : Finset E}

/-- The edge `e` has an end at `w`. -/
def At (G : LoopMultigraph V E) (w : V) (e : E) : Prop := G.endAt e 0 = w ∨ G.endAt e 1 = w

instance (w : V) : DecidablePred (At G w) := fun e ↦ by unfold At; infer_instance

/-- The edge `e` joins `a` and `b`. -/
def Joins (G : LoopMultigraph V E) (e : E) (a b : V) : Prop :=
  (G.endAt e 0 = a ∧ G.endAt e 1 = b) ∨ (G.endAt e 0 = b ∧ G.endAt e 1 = a)

omit [DecidableEq V] [DecidableEq E] in
theorem At.exists_joins {e : E} {w : V} (h : At G w e) : ∃ a, Joins G e w a := by
  rcases h with h | h
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · exact ⟨_, .inr ⟨rfl, h⟩⟩

omit [DecidableEq E] in
theorem degreeIn_eq_sum (S : Finset E) (w : V) :
    G.degreeIn S w = ∑ e ∈ S, ((if G.endAt e 0 = w then 1 else 0) +
      (if G.endAt e 1 = w then 1 else 0)) := by
  unfold LoopMultigraph.degreeIn
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun e _ ↦ Fin.sum_univ_two _

omit [DecidableEq E] in
/-- In a loopless graph the degree counts edges. -/
theorem degreeIn_eq_card (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (S : Finset E) (w : V) :
    G.degreeIn S w = (S.filter (At G w)).card := by
  rw [degreeIn_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := hl e
  unfold At
  by_cases h0 : G.endAt e 0 = w <;> by_cases h1 : G.endAt e 1 = w <;> simp [h0, h1]
  exact this (h0.trans h1.symm)

omit [DecidableEq E] in
/-- An even edge set of a cubic graph has degrees zero and two. -/
theorem even_cases (hcubic : ∀ w, G.degree w = 3) {S : Finset E} (hS : G.IsEvenEdgeSet S)
    (w : V) : G.degreeIn S w = 0 ∨ G.degreeIn S w = 2 := by
  have h1 : ((G.degreeIn S w : ℕ) : ZMod 2) = 0 := by
    rw [← hS w, degreeIn_eq_sum]
    push_cast
    rfl
  have h2 : G.degreeIn S w ≤ G.degree w := by
    rw [degreeIn_eq_sum, Forest.degree_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h3 := (ZMod.natCast_eq_zero_iff_even).mp h1
  rw [hcubic] at h2
  obtain ⟨k, hk⟩ := h3
  omega

theorem degreeIn_sdiff (hN : N ⊆ F) (w : V) :
    G.degreeIn (F \ N) w + G.degreeIn N w = G.degreeIn F w := by
  simp only [degreeIn_eq_sum]
  exact Finset.sum_sdiff hN

/-- A vertex not missed by `N` has degree one in `F \ N`. -/
theorem degree_rest (hcubic : ∀ w, G.degree w = 3) (hF : G.IsEvenEdgeSet F)
    (hN : IsFrame G F N) {w : V} (hw : w ∉ terminals G N) : G.degreeIn (F \ N) w = 1 := by
  have h1 := hN.matching w
  have h2 : G.degreeIn N w ≠ 0 := fun h ↦ hw (by simp [terminals, h])
  have h3 := degreeIn_sdiff (G := G) hN.sub w
  have h4 := even_cases hcubic hF w
  omega

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.fadj {S : Finset E} {e : E} {a b : V} (h : Joins G e a b) (he : e ∈ S) :
    FAdj G S a b := ⟨e, he, h⟩

omit [DecidableEq V] [DecidableEq E] in
theorem FAdj.symm {S : Finset E} {a b : V} (h : FAdj G S a b) : FAdj G S b a := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, h.symm⟩

omit [DecidableEq V] [DecidableEq E] in
theorem FConn.symm {S : Finset E} {a b : V} (h : FConn G S a b) : FConn G S b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (FAdj.symm hbc) ih

/-- A missed vertex `w` of a circuit with its neighbours `a`, `b` on the circuit. -/
structure IsTriple (G : LoopMultigraph V E) (F N : Finset E) (w a b : V) (e f : E) : Prop where
  he : e ∈ F \ N
  hf : f ∈ F \ N
  hef : e ≠ f
  je : Joins G e w a
  jf : Joins G f w b
  haw : a ≠ w
  hbw : b ≠ w
  hab : a ≠ b
  ha : a ∉ terminals G N
  hb : b ∉ terminals G N

/-- The two edges of `F \ N` at a missed vertex of a circuit. -/
theorem exists_triple (hcubic : ∀ w, G.degree w = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    (hF : G.IsEvenEdgeSet F) (hN : IsFrame G F N) {w : V} (hw : w ∈ terminals G N)
    (h2 : G.degreeIn F w = 2) : ∃ a b e f, IsTriple G F N w a b e f := by
  have hw0 : G.degreeIn N w = 0 := (Finset.mem_filter.mp hw).2
  have hd : G.degreeIn (F \ N) w = 2 := by
    have := degreeIn_sdiff (G := G) hN.sub w
    omega
  rw [degreeIn_eq_card hl] at hd
  obtain ⟨e, f, hef, hS⟩ := Finset.card_eq_two.mp hd
  have he : e ∈ (F \ N).filter (At G w) := by simp [hS]
  have hf : f ∈ (F \ N).filter (At G w) := by simp [hS]
  rw [Finset.mem_filter] at he hf
  obtain ⟨a, ja⟩ := he.2.exists_joins
  obtain ⟨b, jb⟩ := hf.2.exists_joins
  have key : ∀ {g : E} {c : V}, g ∈ F \ N → Joins G g w c → c ≠ w ∧ c ∉ terminals G N := by
    intro g c hg hj
    have hcw : c ≠ w := by
      rintro rfl
      exact hl g (by rcases hj with h | h <;> exact h.1.trans h.2.symm)
    refine ⟨hcw, fun hc ↦ hcw (hN.one c w (Finset.mem_filter.mp hc).2 hw0 ?_)⟩
    exact Relation.ReflTransGen.single (FAdj.symm (hj.fadj (Finset.mem_sdiff.mp hg).1))
  obtain ⟨h1, h2⟩ := key he.1 ja
  obtain ⟨h3, h4⟩ := key hf.1 jb
  refine ⟨a, b, e, f, he.1, hf.1, hef, ja, jb, h1, h3, ?_, h2, h4⟩
  rintro rfl
  have h5 := degree_rest hcubic hF hN h2
  rw [degreeIn_eq_card hl] at h5
  refine hef (Finset.card_le_one.mp h5.le e ?_ f ?_)
  · exact Finset.mem_filter.mpr ⟨he.1, by unfold At; rcases ja with h | h <;> simp [h]⟩
  · exact Finset.mem_filter.mpr ⟨hf.1, by unfold At; rcases jb with h | h <;> simp [h]⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Joins.mem_of_not_crosses {Q : Finset V} {e : E}
    {a b : V} (h : Joins G e a b) (hc : ¬ Crosses G Q e) (ha : a ∈ Q) : b ∈ Q := by
  unfold Crosses at hc
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- No edge of `F \ N` leaves a corner. -/
theorem not_crosses {Q : Finset V} (hQ : crossCard G (F \ N) Q = 0) {e : E} (he : e ∈ F \ N) :
    ¬ Crosses G Q e :=
  Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hQ) he

theorem IsTriple.subset {w a b : V} {e f : E} (h : IsTriple G F N w a b e f) {Q : Finset V}
    (hQ : crossCard G (F \ N) Q = 0) (hw : w ∈ Q) : ({a, w, b} : Finset V) ⊆ Q := by
  have h1 := h.je.mem_of_not_crosses (not_crosses hQ h.he) hw
  have h2 := h.jf.mem_of_not_crosses (not_crosses hQ h.hf) hw
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

theorem IsTriple.card {w a b : V} {e f : E} (h : IsTriple G F N w a b e f) :
    ({a, w, b} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨a, w, b, h.haw, h.hab, h.hbw.symm, rfl⟩

theorem IsTriple.conn {w a b : V} {e f : E} (h : IsTriple G F N w a b e f) {x : V}
    (hx : x ∈ ({a, w, b} : Finset V)) : FConn G F w x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Relation.ReflTransGen.single (h.je.fadj (Finset.mem_sdiff.mp h.he).1)
  · exact .refl
  · exact Relation.ReflTransGen.single (h.jf.fadj (Finset.mem_sdiff.mp h.hf).1)

/-- The triples of different missed vertices are disjoint. -/
theorem IsTriple.disjoint (hN : IsFrame G F N) {w a b w' a' b' : V} {e f e' f' : E}
    (h : IsTriple G F N w a b e f) (h' : IsTriple G F N w' a' b' e' f')
    (hw : w ∈ terminals G N) (hw' : w' ∈ terminals G N) (hne : w ≠ w') :
    Disjoint ({a, w, b} : Finset V) {a', w', b'} :=
  Finset.disjoint_left.mpr fun _ hx hx' ↦ hne (hN.one w w' (Finset.mem_filter.mp hw).2
    (Finset.mem_filter.mp hw').2 ((h.conn hx).trans (FConn.symm (h'.conn hx'))))

omit [DecidableEq E] in
/-- An edge of `S` at a vertex of degree one. -/
theorem exists_edge (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {S : Finset E} {w : V}
    (h : G.degreeIn S w = 1) : ∃ e ∈ S, At G w e := by
  rw [degreeIn_eq_card hl] at h
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (At G w)).card)
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

end CornerB
end FiveFlowOddness
end GraphPuzzles
