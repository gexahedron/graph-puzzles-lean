module

public import GraphPuzzles.FrankNonStrong.PreCuts
public import GraphPuzzles.FiveFlowOddness.IsoBasic
public import GraphPuzzles.FiveFlowOddness.FrameBasic

@[expose] public section

/-!
# The edges at a vertex of a cubic graph without loops
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Pre

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

theorem atVertex_iff {e : E} {v : V} :
    AtVertex G e v ↔ G.endAt e 0 = v ∨ G.endAt e 1 = v := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

instance (G : LoopMultigraph V E) (v : V) : DecidablePred fun e ↦ AtVertex G e v := fun _ ↦
  decidable_of_iff _ atVertex_iff.symm

/-- The edges at `v`. -/
def star (G : LoopMultigraph V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.endAt e 0 = v ∨ G.endAt e 1 = v

theorem mem_star {e : E} {v : V} : e ∈ star G v ↔ AtVertex G e v := by
  simp [star, atVertex_iff]

theorem mem_star' {e : E} {v : V} : e ∈ star G v ↔ G.endAt e 0 = v ∨ G.endAt e 1 = v := by
  simp [star]

/-- The number of ends at `v` of an edge that is not a loop. -/
theorem ends_eq (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (e : E) (v : V) :
    ((if G.endAt e 0 = v then 1 else 0) + (if G.endAt e 1 = v then 1 else 0) : ℕ) =
      if G.endAt e 0 = v ∨ G.endAt e 1 = v then 1 else 0 := by
  have := hl e
  by_cases h0 : G.endAt e 0 = v
  · by_cases h1 : G.endAt e 1 = v
    · exact absurd (h0.trans h1.symm) this
    · simp [h0, h1]
  · simp [h0]

theorem degreeIn_eq_card (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (F : Finset E) (v : V) :
    G.degreeIn F v = (F ∩ star G v).card := by
  rw [Frame.degreeIn_eq_sum, Finset.sum_congr rfl fun e _ ↦ ends_eq hl e v, ← Finset.card_filter]
  congr 1
  ext e
  simp [mem_star']

theorem star_card (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (v : V) :
    (star G v).card = 3 := by
  rw [← h3 v, Forest.degree_eq_sum, Finset.sum_congr rfl fun e _ ↦ ends_eq hl e v,
    ← Finset.card_filter]
  rfl

/-- The other end of an edge at `v`. -/
theorem exists_joins {e : E} {v : V} (h : AtVertex G e v) : ∃ x, G.Joins e v x := by
  rcases atVertex_iff.1 h with h | h
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · exact ⟨_, .inr ⟨rfl, h⟩⟩

theorem atVertex_of_joins {e : E} {v x : V} (h : G.Joins e v x) : AtVertex G e v := by
  rcases h with h | h
  · exact ⟨0, h.1⟩
  · exact ⟨1, h.2⟩

theorem joins_symm {e : E} {v x : V} (h : G.Joins e v x) : G.Joins e x v := Or.symm h

theorem joins_ne (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1) {e : E} {v x : V} (h : G.Joins e v x) :
    v ≠ x := by
  rintro rfl
  rcases h with h | h
  · exact hl e (h.1.trans h.2.symm)
  · exact hl e (h.1.trans h.2.symm)

theorem joins_right_unique {e : E} {v x y : V} (h : G.Joins e v x) (h' : G.Joins e v y) :
    x = y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact h1.symm.trans h3
  · exact (h1.symm.trans h3).trans (h0.symm.trans h2)
  · exact (h0.symm.trans h2).trans (h1.symm.trans h3)
  · exact h0.symm.trans h2

theorem atVertex_joins_iff {e : E} {v x y : V} (h : G.Joins e v x) :
    AtVertex G e y ↔ y = v ∨ y = x := by
  rw [atVertex_iff]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · exact or_congr eq_comm eq_comm
  · rw [or_comm]
    exact or_congr eq_comm eq_comm

/-- Two edges of a simple graph with the same ends are equal. -/
theorem edge_unique (hs : G.IsSimple) {e f : E} {v x : V} (h : G.Joins e v x)
    (h' : G.Joins f v x) : e = f := by
  refine hs.no_parallel e f ?_
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
  · exact h'
  · exact joins_symm h'

/-- Two different vertices on one edge. -/
theorem joins_of_atVertex {e : E} {v x : V} (h : AtVertex G e v) (h' : AtVertex G e x)
    (hne : v ≠ x) : G.Joins e v x := by
  rw [atVertex_iff] at h h'
  rcases h with h | h <;> rcases h' with h' | h'
  · exact absurd (h.symm.trans h') hne
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h', h⟩
  · exact absurd (h.symm.trans h') hne

/-- The two other edges at a vertex. -/
theorem exists_other_edges (h3 : ∀ v, G.degree v = 3) (hl : ∀ e, G.endAt e 0 ≠ G.endAt e 1)
    {e : E} {v : V} (h : AtVertex G e v) :
    ∃ f g, f ≠ e ∧ g ≠ e ∧ f ≠ g ∧ ∀ x, AtVertex G x v ↔ x = e ∨ x = f ∨ x = g := by
  have h1 : ((star G v).erase e).card = 2 := by
    rw [Finset.card_erase_of_mem (mem_star.2 h), star_card h3 hl]
  obtain ⟨f, g, hfg, hs⟩ := Finset.card_eq_two.1 h1
  have hmem : ∀ x, x ≠ e → (AtVertex G x v ↔ x = f ∨ x = g) := by
    intro x hx
    rw [← mem_star]
    have : x ∈ (star G v).erase e ↔ x ∈ ({f, g} : Finset E) := by rw [hs]
    simpa [hx] using this
  have hf : f ∈ (star G v).erase e := by simp [hs]
  have hg : g ∈ (star G v).erase e := by simp [hs]
  refine ⟨f, g, Finset.ne_of_mem_erase hf, Finset.ne_of_mem_erase hg, hfg, fun x ↦ ?_⟩
  by_cases hx : x = e
  · simp [hx, h]
  · simp [hx, hmem x hx]

theorem atVertex_innerEnd {S : Finset V} {e : E} (h : Meets G S e) :
    AtVertex G e (innerEnd G S e) ∧ innerEnd G S e ∈ S := by
  unfold innerEnd
  split_ifs with h0
  · exact ⟨⟨0, rfl⟩, h0⟩
  · exact ⟨⟨1, rfl⟩, h.resolve_left h0⟩

theorem meets_iff {S : Finset V} {e : E} : Meets G S e ↔ ∃ v ∈ S, AtVertex G e v := by
  constructor
  · intro h
    exact ⟨_, (atVertex_innerEnd h).2, (atVertex_innerEnd h).1⟩
  · rintro ⟨v, hv, h⟩
    rcases atVertex_iff.1 h with rfl | rfl
    · exact .inl hv
    · exact .inr hv

theorem meets_of_port {S : Finset V} {e : E} (h : e ∈ ports G S) : Meets G S e := by
  have := ShoreFlow.mem_ports.1 h
  unfold Crosses at this
  unfold Meets
  tauto

/-- An edge of the cut has exactly one end in `S`. -/
theorem eq_innerEnd {S : Finset V} {e : E} (h : e ∈ ports G S) {v : V} (hv : v ∈ S)
    (he : AtVertex G e v) : v = innerEnd G S e := by
  have := ShoreFlow.mem_ports.1 h
  unfold Crosses at this
  unfold innerEnd
  rcases atVertex_iff.1 he with rfl | rfl
  · simp [hv]
  · have h0 : G.endAt e 0 ∉ S := by tauto
    simp [h0]

end Pre
end FrankNonStrong
end GraphPuzzles
