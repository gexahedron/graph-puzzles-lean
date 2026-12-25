module

public import GraphPuzzles.Graph.LoopMultigraph
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Transition systems and the conflict graph

Basic notions of the paper *Compatible circuit decompositions from 6 spanning trees*
(Graph Puzzles III.5), Sections 1 and 2:

* loopless and Eulerian multigraphs (`GraphPuzzles.LoopMultigraph`);
* partial `2`-transition systems: at every vertex a family of pairwise disjoint
  transitions, each a set of two edges incident with the vertex;
* compatible partitions into at most four even subgraphs (four colours, empty classes
  allowed);
* spanning trees and edge cuts;
* the conflict graph `Γ` on the edge set and its maximum degree.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The multigraph has no loops. -/
def Loopless (G : LoopMultigraph V E) : Prop :=
  ∀ e, G.endAt e 0 ≠ G.endAt e 1

/-- Every vertex has even degree (incidences counted with multiplicity). -/
def Eulerian (G : LoopMultigraph V E) : Prop :=
  ∀ v, Even (G.degree v)

/-- The edge `e` is incident with the vertex `v`. -/
def Incident (G : LoopMultigraph V E) (v : V) (e : E) : Prop :=
  ∃ i : Fin 2, G.endAt e i = v

/-- A partial `2`-transition system on a loopless multigraph: at each vertex `v` a family of
pairwise disjoint transitions, each a set of two edges incident with `v`. -/
structure TransitionSystem (G : LoopMultigraph V E) where
  /-- The transitions prescribed at a vertex. -/
  trans : V → Finset (Finset E)
  card_eq_two : ∀ v, ∀ t ∈ trans v, t.card = 2
  incident : ∀ v, ∀ t ∈ trans v, ∀ e ∈ t, Incident G v e
  disjoint : ∀ v, ∀ t ∈ trans v, ∀ t' ∈ trans v, t ≠ t' → Disjoint t t'

/-- A colouring of the edges with four colours whose colour classes are even subgraphs and in
which the two edges of every transition receive different colours.  Its colour classes form a
partition of `E(G)` into at most four even subgraphs compatible with `T`. -/
def IsCompatibleEvenColouring (G : LoopMultigraph V E) (T : TransitionSystem G)
    (c : E → Fin 4) : Prop :=
  (∀ k : Fin 4, G.IsEvenEdgeSet (Finset.univ.filter fun e ↦ c e = k)) ∧
    ∀ v, ∀ t ∈ T.trans v, ∀ e ∈ t, ∀ f ∈ t, e ≠ f → c e ≠ c f

/-- The edges of `S` join `u` and `w` by a walk. -/
def JoinedBy (G : LoopMultigraph V E) (S : Finset E) : V → V → Prop :=
  Relation.ReflTransGen fun x y ↦
    ∃ e ∈ S, (G.endAt e 0 = x ∧ G.endAt e 1 = y) ∨ (G.endAt e 1 = x ∧ G.endAt e 0 = y)

/-- A spanning tree: a connected spanning edge set with `|V| - 1` edges. -/
def IsSpanningTree (G : LoopMultigraph V E) (S : Finset E) : Prop :=
  (∀ u w, JoinedBy G S u w) ∧ S.card + 1 = Fintype.card V

/-- The multigraph has `k` pairwise edge-disjoint spanning trees. -/
def HasDisjointSpanningTrees (G : LoopMultigraph V E) (k : ℕ) : Prop :=
  ∃ T : Fin k → Finset E, (∀ t, IsSpanningTree G (T t)) ∧
    ∀ s t, s ≠ t → Disjoint (T s) (T t)

/-- The edge cut of a vertex set. -/
def edgeCut (G : LoopMultigraph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ (G.endAt e 0 ∈ X) ≠ (G.endAt e 1 ∈ X)

/-- `k`-edge-connectivity: every nonempty proper vertex subset is left by at least `k` edges. -/
def IsKEdgeConnected (G : LoopMultigraph V E) (k : ℕ) : Prop :=
  ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → k ≤ (edgeCut G X).card

namespace TransitionSystem

variable {G : LoopMultigraph V E} (T : TransitionSystem G)

/-- The conflict graph `Γ`: two distinct edges are adjacent if they form a transition. -/
def conflict : SimpleGraph E where
  Adj e f := e ≠ f ∧ ∃ v, ∃ t ∈ T.trans v, e ∈ t ∧ f ∈ t
  symm := ⟨fun _ _ ⟨hne, v, t, ht, he, hf⟩ ↦ ⟨hne.symm, v, t, ht, hf, he⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem conflict_adj {e f : E} :
    T.conflict.Adj e f ↔ e ≠ f ∧ ∃ v, ∃ t ∈ T.trans v, e ∈ t ∧ f ∈ t := Iff.rfl

/-- A transition containing `e` and `f ≠ e` is `{e, f}`. -/
theorem eq_pair_of_mem {v : V} {t : Finset E} (ht : t ∈ T.trans v) {e f : E}
    (he : e ∈ t) (hf : f ∈ t) (hef : e ≠ f) : t = {e, f} := by
  have hsub : ({e, f} : Finset E) ⊆ t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({e, f} : Finset E).card = t.card := by
    rw [Finset.card_pair hef, T.card_eq_two v t ht]
  exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm

/-- At a vertex, at most one transition contains a given edge. -/
theorem unique_trans {v : V} {t t' : Finset E} (ht : t ∈ T.trans v) (ht' : t' ∈ T.trans v)
    {e : E} (he : e ∈ t) (he' : e ∈ t') : t = t' := by
  by_contra hne
  exact Finset.disjoint_left.mp (T.disjoint v t ht t' ht' hne) he he'

/-- The partner of `e` in the transition at its end `i`, if any. -/
noncomputable def partner (e : E) (i : Fin 2) : Option E := by
  classical
  exact if h : ∃ f, f ≠ e ∧ ∃ t ∈ T.trans (G.endAt e i), e ∈ t ∧ f ∈ t
    then some h.choose else none

theorem partner_spec {e f : E} {i : Fin 2} (h : T.partner e i = some f) :
    f ≠ e ∧ ∃ t ∈ T.trans (G.endAt e i), e ∈ t ∧ f ∈ t := by
  classical
  unfold partner at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

theorem partner_unique {e f : E} {i : Fin 2}
    (hf : f ≠ e ∧ ∃ t ∈ T.trans (G.endAt e i), e ∈ t ∧ f ∈ t) :
    T.partner e i = some f := by
  classical
  have hex : ∃ f, f ≠ e ∧ ∃ t ∈ T.trans (G.endAt e i), e ∈ t ∧ f ∈ t := ⟨f, hf⟩
  unfold partner
  rw [dite_eq_left hex]
  congr 1
  obtain ⟨hne₁, t₁, ht₁, he₁, hf₁⟩ := hex.choose_spec
  obtain ⟨hne₂, t₂, ht₂, he₂, hf₂⟩ := hf
  have htt : t₁ = t₂ := T.unique_trans ht₁ ht₂ he₁ he₂
  subst htt
  have h1 := T.eq_pair_of_mem ht₁ he₁ hf₁ hne₁.symm
  rw [h1] at hf₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf₂
  rcases hf₂ with h | h
  · exact (hne₂ h).elim
  · exact h.symm

/-- Every neighbour of `e` in `Γ` is its partner at one of the two ends of `e`. -/
theorem adj_iff_partner {e f : E} :
    T.conflict.Adj e f ↔ ∃ i : Fin 2, T.partner e i = some f := by
  constructor
  · rintro ⟨hne, v, t, ht, he, hf⟩
    obtain ⟨i, hi⟩ := T.incident v t ht e he
    refine ⟨i, T.partner_unique ⟨hne.symm, t, ?_, he, hf⟩⟩
    rw [hi]
    exact ht
  · rintro ⟨i, hi⟩
    obtain ⟨hne, t, ht, he, hf⟩ := T.partner_spec hi
    exact ⟨hne.symm, G.endAt e i, t, ht, he, hf⟩

/-- The neighbour set of a position in `Γ`. -/
noncomputable def nbrs (e : E) : Finset E := by
  classical
  exact Finset.univ.filter fun f ↦ T.conflict.Adj e f

theorem mem_nbrs {e f : E} : f ∈ T.nbrs e ↔ T.conflict.Adj e f := by
  classical
  simp [nbrs]

/-- `Γ` has maximum degree at most two. -/
theorem card_nbrs_le_two (e : E) : (T.nbrs e).card ≤ 2 := by
  classical
  have hsub : T.nbrs e ⊆
      ((T.partner e 0).toFinset ∪ (T.partner e 1).toFinset) := by
    intro f hf
    rw [mem_nbrs, adj_iff_partner] at hf
    obtain ⟨i, hi⟩ := hf
    fin_cases i
    · simp [show T.partner e 0 = some f from hi]
    · simp [show T.partner e 1 = some f from hi]
  calc (T.nbrs e).card ≤ ((T.partner e 0).toFinset ∪ (T.partner e 1).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ (T.partner e 0).toFinset.card + (T.partner e 1).toFinset.card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add <;>
        · cases T.partner e _ <;> simp
    _ = 2 := rfl

/-- A triangle component of `Γ`: three pairwise adjacent positions forming a component. -/
def IsTriangleComponent (S : Finset E) : Prop :=
  S.card = 3 ∧ (∀ e ∈ S, ∀ f ∈ S, e ≠ f → T.conflict.Adj e f) ∧
    ∀ e ∈ S, ∀ f, T.conflict.Adj e f → f ∈ S

end TransitionSystem

end CompatibleDecompositions
end GraphPuzzles
