module

public import GraphPuzzles.FrankNonStrong.FiniteGraph

@[expose] public section

/-!
# Lemma 5.13: the pairs that are not states of a shore of a cyclic five-edge cut

The complement of the shore has a colouring, from a rim that omits a vertex of the shore. Its states
form a graph in which every vertex that is not isolated has degree at least two, by a Kempe
switch, and no state of the complement is a state of the shore.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Finite

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- The complement of `A` has a colouring, if a rim omits `w ∈ A` and its reading begins in
`A`. -/
theorem rim_colouring (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3) {A : Finset V} {w : V}
    {C : Finset E} (hC : IsRim G w C) (hw : w ∈ A) {r : ℕ → V}
    (hr : IsReading G C (Finset.univ.erase w) r) (hrd : Rd G C (Finset.univ.erase w).card r)
    (h0 : r 0 ∈ A) : ∃ c, IsShoreColouring G Aᶜ c := by
  classical
  set n := (Finset.univ.erase w).card with hn
  refine ⟨fun e ↦ if Meets G Aᶜ e then
    (if e ∈ C then (if rimIdx G n r e % 2 = 0 then 1 else 2) else 0) else 0, ?_, ?_⟩
  · intro v hv e f hef he hf
    have hvA := Finset.mem_compl.mp hv
    have hvw : v ≠ w := fun h ↦ hvA (h ▸ hw)
    have hvR : v ∈ (Finset.range n).image r := by
      rw [hr.image]; exact Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ _⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvR
    rw [Finset.mem_range] at hi
    have hi1 : 1 ≤ i := by
      rcases i with _ | i
      · exact absurd h0 hvA
      · omega
    have meets : ∀ e, AtVertex G e (r i) → Meets G Aᶜ e := by
      rintro e ⟨j, hj⟩
      rw [← hj] at hv
      fin_cases j
      · exact Or.inl hv
      · exact Or.inr hv
    simp only [meets e he, meets f hf, ↓reduceIte]
    by_cases heC : e ∈ C <;> by_cases hfC : f ∈ C
    · simp only [heC, hfC, ↓reduceIte]
      rcases hrd.at_vertex hi1 hi heC he with ⟨a, ja⟩ | ⟨a, ja⟩ <;>
        rcases hrd.at_vertex hi1 hi hfC hf with ⟨b, jb⟩ | ⟨b, jb⟩
      · exact absurd (joins_unique hs ja jb) hef
      · rw [a, b]; split_ifs <;> first | decide | omega
      · rw [a, b]; split_ifs <;> first | decide | omega
      · exact absurd (joins_unique hs ja jb) hef
    · simp only [heC, hfC, ↓reduceIte]; split_ifs <;> decide
    · simp only [heC, hfC, ↓reduceIte]; split_ifs <;> decide
    · obtain ⟨g, _, _, hg⟩ := outside_unique hs hd (hC.two _ hvw)
      exact absurd ((hg e heC he).trans (hg f hfC hf).symm) hef
  · intro e he
    simp only [he, ↓reduceIte]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem once_of_card {T : Finset E} {c : E → Fin 3} {a : Fin 3} [DecidableEq E]
    (h : (T.filter fun e ↦ c e = a).card = 1) : ∃ e ∈ T, c e = a ∧ OnceOn T c e := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
  have hm : ∀ f, (f ∈ T ∧ c f = a) ↔ f = e := by
    intro f; rw [← Finset.mem_filter (p := fun e ↦ c e = a), he, Finset.mem_singleton]
  obtain ⟨h1, h2⟩ := (hm e).mpr rfl
  exact ⟨e, h1, h2, fun t ht hne h ↦ hne ((hm t).mp ⟨ht, h.trans h2⟩)⟩

/-- A colouring of a set of odd order with five terminals has a state. -/
theorem exists_state (hpar : ParityStatement.{u, v}) (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3)
    {B : Finset V} (hodd : Odd B.card) (h5 : (ports G B).card = 5) {c : E → Fin 3}
    (hc : IsShoreColouring G B c) : ∃ e f, IsShoreState G B e f := by
  have hp := hpar V E G B c hd hs hc
  have hsum := Finset.card_eq_sum_card_fiberwise (s := ports G B) (t := Finset.univ) (f := c)
    fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [h5, Fin.sum_univ_three] at hsum
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  rw [Nat.odd_iff.mp hodd] at p0 p1 p2
  have key : ∀ a b : Fin 3, a ≠ b → ((ports G B).filter fun e ↦ c e = a).card = 1 →
      ((ports G B).filter fun e ↦ c e = b).card = 1 → ∃ e f, IsShoreState G B e f := by
    intro a b hab ha hb
    obtain ⟨e, he, e1, e2⟩ := once_of_card ha
    obtain ⟨f, hf, f1, f2⟩ := once_of_card hb
    exact ⟨e, f, he, hf, fun h ↦ hab (by rw [← e1, ← f1, h]), c, hc, e2, f2⟩
  have : (((ports G B).filter fun e ↦ c e = 0).card = 1 ∧
      ((ports G B).filter fun e ↦ c e = 1).card = 1) ∨
      (((ports G B).filter fun e ↦ c e = 0).card = 1 ∧
      ((ports G B).filter fun e ↦ c e = 2).card = 1) ∨
      (((ports G B).filter fun e ↦ c e = 1).card = 1 ∧
      ((ports G B).filter fun e ↦ c e = 2).card = 1) := by omega
  rcases this with h | h | h
  · exact key 0 1 (by decide) h.1 h.2
  · exact key 0 2 (by decide) h.1 h.2
  · exact key 1 2 (by decide) h.1 h.2

omit [DecidableEq E] in
theorem state_symm {B : Finset V} {e f : E} (h : IsShoreState G B e f) :
    IsShoreState G B f e := by
  obtain ⟨h1, h2, h3, c, h4, h5, h6⟩ := h
  exact ⟨h2, h1, h3.symm, c, h4, h6, h5⟩

omit [Fintype E] [DecidableEq E] in
theorem third_ne : ∀ a b : Fin 3, a ≠ b → -(a + b) ≠ a ∧ -(a + b) ≠ b := by decide

omit [DecidableEq V] [DecidableEq E] in
theorem sameKempe_colour {S : Finset V} {c : E → Fin 3} {a b : Fin 3} {e f : E}
    (h : SameKempe G S c a b e f) (hne : f ≠ e) : c f = a ∨ c f = b := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨g, _, _, h, _⟩
  · exact absurd h hne
  · exact h

/-- **The Kempe switch**: a terminal in a state is in a second one. -/
theorem second_state (hK : KempeStatement.{u, v}) (hs : G.IsSimple) (hd : ∀ v, G.degree v = 3)
    {B : Finset V} {e f : E} (h : IsShoreState G B e f) :
    ∃ f', f' ≠ f ∧ f' ≠ e ∧ IsShoreState G B e f' := by
  obtain ⟨he, hf, hef, c, hc, o1, o2⟩ := h
  have n1 : c e ≠ c f := o2 e he hef
  obtain ⟨t1, t2⟩ := third_ne _ _ n1
  generalize -(c e + c f) = γ at t1 t2
  obtain ⟨_, k2, k3⟩ := hK V E G B c γ (c f) hd hs hc t2
  obtain ⟨f', ⟨hf', hne, hsame⟩, _⟩ := k2 f hf (Or.inr rfl)
  have hcf' : c f' = γ := (sameKempe_colour hsame hne).resolve_right (o2 f' hf' hne)
  have hne' : f' ≠ e := fun h ↦ t1 (by rw [← hcf', h])
  obtain ⟨hc', _, _, hsw⟩ := k3 f
  obtain ⟨s1, s2, s3⟩ := hsw f' hf hf' hne hsame
  rw [Equiv.swap_apply_right] at s1
  rw [hcf', Equiv.swap_apply_left] at s2
  refine ⟨f', hne, hne', he, hf', hne'.symm, _, hc', ?_, ?_⟩
  · intro t ht hte
    rw [s3 e he hef hne'.symm]
    by_cases h1 : t = f
    · rw [h1, s1]; exact t1
    · by_cases h2 : t = f'
      · rw [h2, s2]; exact n1.symm
      · rw [s3 t ht h1 h2]; exact o1 t ht hte
  · intro t ht htf
    rw [s2]
    by_cases h1 : t = f
    · rw [h1, s1]; exact t2
    · rw [s3 t ht h1 htf]; exact o2 t ht h1

/-- A shore of five edges with different ends has at least five vertices. -/
theorem five_le {A : Finset V} (h5 : (ports G A).card = 5) (hD : DistinctPorts G A) :
    5 ≤ A.card := by
  have h : ((ports G A).image (innerEnd G A)).card = 5 := by
    rw [Finset.card_image_of_injOn, h5]
    intro e he f hf h
    by_contra hne
    exact hD e he f hf hne h
  rw [← h]
  refine Finset.card_le_card fun x hx ↦ ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact Shore.innerEnd_mem he

omit [DecidableEq E] in
theorem isShore_compl {A : Finset V} {k : ℕ} (h : IsShore G A k) : IsShore G Aᶜ k := by
  refine ⟨⟨h.1.2, ?_⟩, ?_⟩
  · rw [compl_compl]; exact h.1.1
  · rw [Shore.cutCard_compl]; exact h.2

/-- **Lemma 5.13** (`nh:states`). -/
theorem statesStatement (hR : ReadingStatement.{u, v}) (hpar : ParityStatement.{u, v})
    (hK : KempeStatement.{u, v}) (hE : EveryRimStatement.{u, v}) (hP : PortsStatement.{u, v}) :
    StatesStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 hnear hno A hA
  have hs := hG.simple
  have hd := hG.cubic
  obtain ⟨_, hDA⟩ := hP V E G hG h5 A hA
  obtain ⟨hoddB, _⟩ := hP V E G hG h5 Aᶜ (isShore_compl hA)
  have hcA : (ports G A).card = 5 := hA.2
  have hcB : (ports G Aᶜ).card = 5 := by rw [ShoreFlow.ports_compl]; exact hcA
  have hA5 := five_le hcA hDA
  obtain ⟨w, hw, m, hm, hne⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨C, hC⟩ := hE V E G hG h5 hnear hno w
  have hdeg := hC.two m hne.symm
  have hex : ∃ e ∈ C, ∃ x, G.Joins e m x := by
    have : 0 < G.degreeIn C m := by omega
    obtain ⟨e, he, hi⟩ := (Iso.degreeIn_pos G).mp this
    exact ⟨e, he, atVertex_iff.mp hi⟩
  obtain ⟨e, he, x, hx⟩ := hex
  obtain ⟨_, hr, _⟩ := hR V E G C (Finset.univ.erase w) hs (by rw [hC.conn]; simp)
    fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv)
  obtain ⟨r, hrr, hr0, _⟩ := hr m (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩) e he x hx
  obtain ⟨c, hc⟩ := rim_colouring hs hd hC hw hrr (rd_of_reading hR hs hC hrr) (hr0 ▸ hm)
  obtain ⟨e0, f0, h0⟩ := exists_state hpar hs hd hoddB hcB hc
  refine ⟨(ports G A).filter fun e ↦ ∃ f, IsShoreState G Aᶜ e f, ⟨e0, ?_⟩, ?_⟩
  · rw [Finset.mem_filter, ← ShoreFlow.ports_compl]
    exact ⟨h0.1, f0, h0⟩
  · intro a ha
    obtain ⟨haA, f, hf⟩ := Finset.mem_filter.mp ha
    obtain ⟨f', n1, n2, hf'⟩ := second_state hK hs hd hf
    have hmem : ∀ f, IsShoreState G Aᶜ a f → f ∈ ports G A := fun f h ↦ by
      rw [← ShoreFlow.ports_compl]; exact h.2.1
    have hrel : ∀ f, IsShoreState G Aᶜ a f →
        a ∈ ports G A ∧ f ∈ ports G A ∧ a ≠ f ∧ ¬ IsShoreState G A a f := fun f h ↦
      ⟨haA, hmem f h, h.2.2.1, fun h' ↦ not_both_states hG.uncolourable h' h⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨hmem f hf, a, state_symm hf⟩, f',
      Finset.mem_filter.mpr ⟨hmem f' hf', a, state_symm hf'⟩, hf.2.2.1.symm, n2, n1.symm, hrel f hf,
      hrel f' hf'⟩

end Finite
end FrankNonStrong
end GraphPuzzles
