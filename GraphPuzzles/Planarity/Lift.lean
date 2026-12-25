module

public import GraphPuzzles.Planarity.FaceSimple

@[expose] public section

/-!
# Minors of minors

A minor model in `G / e` or in `G − f` is a minor model in `G` (Diestel, *Graph Theory*, §1.7:
the minor relation is transitive).
-/

namespace GraphPuzzles.Planarity

open GraphPuzzles GraphPuzzles.LoopMultigraph Equiv Relation

set_option linter.unusedSectionVars false

variable {V E W F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype W]
  [Fintype F] {K : LoopMultigraph W F} {G : LoopMultigraph V E}

/-- A minor model in `G − f` is a minor model in `G`. -/
def MinorModel.ofDeleteEdge {f : E} (M : MinorModel K (deleteEdge G f)) : MinorModel K G where
  branch := M.branch
  nonempty := M.nonempty
  connected w a b ha hb := eqvGen_mono (fun _ _ ⟨h1, h2, g, h3, h4⟩ ↦ ⟨h1, h2, g.1, h3, h4⟩)
    (M.connected w a b ha hb)
  edge k := (M.edge k).1
  edge_injective _ _ h := M.edge_injective (Subtype.ext h)
  endMap := M.endMap
  edge_ends := M.edge_ends

/-- A minor model in `G / e` is a minor model in `G`: the branch set of the merged vertex is
replaced by its preimage, which is connected through `e`. -/
def MinorModel.ofContract {e : E} {he : G.endAt e 0 ≠ G.endAt e (Fin.rev 0)}
    (M : MinorModel K (Planarity.contract G e 0 he)) : MinorModel K G where
  branch g := M.branch (mergeVertex he g)
  nonempty w := by
    obtain ⟨p, hp⟩ := M.nonempty w
    refine ⟨p.1, ?_⟩
    have : mergeVertex he p.1 = p := by unfold mergeVertex; rw [dite_eq_right p.2]
    rw [this]; exact hp
  connected w a b ha hb := by
    set S : V → Prop := fun g ↦ M.branch (mergeVertex he g) = some w
    set σ : {x // x ≠ G.endAt e (Fin.rev 0)} → V := fun p ↦ p.1
    have hσ : ∀ p, mergeVertex he (σ p) = p := fun p ↦ by
      unfold mergeVertex; rw [dite_eq_right p.2]
    -- each vertex is connected to the representative of its image
    have hfib : ∀ g, S g → EqvGen (AdjIn G S) g (σ (mergeVertex he g)) := by
      intro g hg
      by_cases hgy : g = G.endAt e (Fin.rev 0)
      · have hm : mergeVertex he g = ⟨G.endAt e 0, he⟩ := by unfold mergeVertex; rw [dite_eq_left hgy]
        rw [hm]
        have hx : S (G.endAt e 0) := by
          change M.branch (mergeVertex he _) = _
          have : mergeVertex he (G.endAt e 0) = ⟨G.endAt e 0, he⟩ := by
            unfold mergeVertex; rw [dite_eq_right he]
          rw [this, ← hm]; exact hg
        rw [hgy]
        exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨hx, hgy ▸ hg, e, rfl, rfl⟩)
      · have hm : mergeVertex he g = ⟨g, hgy⟩ := by unfold mergeVertex; rw [dite_eq_right hgy]
        rw [hm]
        exact EqvGen.refl _
    have hT : Equivalence (EqvGen (AdjIn G S)) := EqvGen.equivalence _
    have hmain : ∀ p q,
        EqvGen (AdjIn (Planarity.contract G e 0 he) fun p ↦ M.branch p = some w) p q →
        EqvGen (AdjIn G S) (σ p) (σ q) := by
      intro p q hpq
      refine eqvGen_le_of_steps (p := fun p q ↦ EqvGen (AdjIn G S) (σ p) (σ q))
        ⟨fun _ ↦ hT.refl _, fun h ↦ hT.symm h, fun h1 h2 ↦ hT.trans h1 h2⟩ ?_ hpq
      rintro p q ⟨hp, hq, g, rfl, rfl⟩
      have h0 : S (G.endAt g.1 0) := hp
      have h1 : S (G.endAt g.1 1) := hq
      exact hT.trans (hT.symm (hfib _ h0)) (hT.trans (EqvGen.rel _ _ ⟨h0, h1, g.1, rfl, rfl⟩)
        (hfib _ h1))
    exact hT.trans (hfib a ha) (hT.trans (hmain _ _ (M.connected w _ _ ha hb))
      (hT.symm (hfib b hb)))
  edge k := (M.edge k).1
  edge_injective _ _ h := M.edge_injective (Subtype.ext h)
  endMap := M.endMap
  edge_ends := M.edge_ends

end GraphPuzzles.Planarity
