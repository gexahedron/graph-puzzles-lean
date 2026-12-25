module

public import GraphPuzzles.Planarity.K4
public import GraphPuzzles.Planarity.Step

@[expose] public section

/-!
# Kuratowski's theorem for 3-connected multigraphs

**Theorem** (Kuratowski 1930; Wagner 1937; Thomassen 1980; Diestel, *Graph Theory*, Lemma 4.4.3).
A loopless 3-connected multigraph with no `K₃,₃` minor and no `K₅` minor is planar.

Diestel's proof, by induction on the number of edges: a parallel edge is deleted and put back
beside its twin; a simple graph on four vertices is a subgraph of `K₄`; otherwise a contractible
edge `e` (Lemma 3.2.1) is contracted, `G / e` is planar by induction, and `G` is planar by
Thomassen's step (`isPlanar_of_planar_contract`).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

/-- Two distinct edges with the same ends, in the same direction or reversed. -/
def ParallelPair (G : LoopMultigraph V E) (e f : E) : Prop :=
  e ≠ f ∧ ((G.endAt f 0 = G.endAt e 0 ∧ G.endAt f 1 = G.endAt e 1) ∨
    (G.endAt f 0 = G.endAt e 1 ∧ G.endAt f 1 = G.endAt e 0))

theorem exists_parallelPair (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (hs : ¬ IsSimple G) :
    ∃ e f, ParallelPair G e f := by
  unfold IsSimple at hs
  push Not at hs
  obtain ⟨e, f, i, j, h1, h2, hef⟩ := hs (fun e ↦ hloop e)
  refine ⟨e, f, hef, ?_⟩
  fin_cases i <;> fin_cases j
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩
  · exact Or.inl ⟨h2.symm, h1.symm⟩

/-- Deleting one edge of a parallel pair keeps connectivity avoiding any vertex set. -/
theorem ParallelPair.connectedAvoid {e f : E} (hp : ParallelPair G e f) {T : V → Prop}
    (h : ConnectedAvoid G T) : ConnectedAvoid (deleteEdge G f) T := by
  intro a b ha hb
  have hT := EqvGen.equivalence (AdjAvoid (deleteEdge G f) T)
  refine eqvGen_le_of_steps hT (fun x y hxy ↦ ?_) (h a b ha hb)
  obtain ⟨g, ⟨h0, h1⟩, rfl, rfl⟩ := hxy
  by_cases hg : g = f
  · subst hg
    have hne : e ≠ g := hp.1
    rcases hp.2 with ⟨k0, k1⟩ | ⟨k0, k1⟩
    · rw [k0] at h0 ⊢
      rw [k1] at h1 ⊢
      exact EqvGen.rel _ _ ⟨⟨e, hne⟩, ⟨h0, h1⟩, rfl, rfl⟩
    · rw [k0] at h0 ⊢
      rw [k1] at h1 ⊢
      exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨⟨e, hne⟩, ⟨h1, h0⟩, rfl, rfl⟩)
  · exact EqvGen.rel _ _ ⟨⟨g, hg⟩, ⟨h0, h1⟩, rfl, rfl⟩

theorem ParallelPair.isThreeConnected {e f : E} (hp : ParallelPair G e f)
    (h : IsThreeConnected G) : IsThreeConnected (deleteEdge G f) :=
  ⟨h.1, fun s t ↦ hp.connectedAvoid (h.2 s t)⟩

/-- A parallel edge can be put back beside its twin. -/
theorem ParallelPair.isPlanar {e f : E} (hp : ParallelPair G e f)
    (h : IsPlanar (deleteEdge G f)) : IsPlanar G := by
  have hne : e ≠ f := hp.1
  have h' := h.addEdge_parallel ⟨e, hne⟩
  refine h'.of_iso
    { vertexEquiv := Equiv.refl V
      edgeEquiv := optionSubtypeNe f
      endEquiv := fun g ↦ g.elim
        (if G.endAt f 0 = G.endAt e 0 ∧ G.endAt f 1 = G.endAt e 1 then Equiv.refl _
          else swap 0 1) fun _ ↦ Equiv.refl _
      map_endAt := ?_ }
  rintro (_ | g) i
  · by_cases hd : G.endAt f 0 = G.endAt e 0 ∧ G.endAt f 1 = G.endAt e 1
    · simp only [Option.elim, ite_eq_left hd, optionSubtypeNe_none, Equiv.refl_apply]
      fin_cases i
      · exact hd.1.symm
      · exact hd.2.symm
    · have hd' := hp.2.resolve_left hd
      simp only [Option.elim, ite_eq_right hd, optionSubtypeNe_none, Equiv.refl_apply]
      fin_cases i
      · exact hd'.2.symm
      · exact hd'.1.symm
  · rfl

/-- **Kuratowski's theorem** for loopless 3-connected multigraphs, stated with minors
(Diestel, Lemma 4.4.3; Thomassen 1980). -/
theorem isPlanar_of_threeConnected_of_no_minor (G : LoopMultigraph V E)
    (hloop : ∀ e, G.endAt e 0 ≠ G.endAt e 1) (h3 : IsThreeConnected G)
    (hK33 : IsEmpty (MinorModel K33 G)) (hK5 : IsEmpty (MinorModel K5 G)) : IsPlanar G := by
  suffices key : ∀ n (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : LoopMultigraph V E), Fintype.card E = n → (∀ e, G.endAt e 0 ≠ G.endAt e 1) →
      IsThreeConnected G → IsEmpty (MinorModel K33 G) → IsEmpty (MinorModel K5 G) →
      IsPlanar G from key _ V E G rfl hloop h3 hK33 hK5
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E _ _ _ _ G hn hloop h3 hK33 hK5
  by_cases hs : IsSimple G
  · rcases Nat.lt_or_ge 4 (Fintype.card V) with h4 | h4
    · obtain ⟨e, he, hH3⟩ := exists_contractible h3 h4
      have hlt : Fintype.card {f // f ≠ e} < n :=
        hn ▸ Fintype.card_subtype_lt (x := e) (by simp)
      have hHloop : ∀ g, (contract G e 0 he).endAt g 0 ≠ (contract G e 0 he).endAt g 1 :=
        fun g h ↦ contract_loopless hs (g, 0) h.symm
      have hHp := ih _ hlt _ _ (contract G e 0 he) rfl hHloop hH3
        ⟨fun M ↦ hK33.false M.ofContract⟩ ⟨fun M ↦ hK5.false M.ofContract⟩
      exact isPlanar_of_planar_contract hs h3 hH3 hHp hK33 hK5
    · exact isPlanar_of_card_four hs (le_antisymm h4 h3.1)
  · obtain ⟨e, f, hp⟩ := exists_parallelPair hloop hs
    have hlt : Fintype.card {g // g ≠ f} < n :=
      hn ▸ Fintype.card_subtype_lt (x := f) (by simp)
    exact hp.isPlanar (ih _ hlt _ _ (deleteEdge G f) rfl (fun g ↦ hloop g.1)
      (hp.isThreeConnected h3) ⟨fun M ↦ hK33.false M.ofDeleteEdge⟩
      ⟨fun M ↦ hK5.false M.ofDeleteEdge⟩)

end GraphPuzzles.Planarity
