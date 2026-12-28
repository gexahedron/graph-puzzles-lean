module

public import GraphPuzzles.SignedFlowSix.Statements

@[expose] public section

/-!
# Signed cubic graphs with flow number 6: Proposition 6.1 and Theorem 1.6 from their parts

`replacement` chooses the vertex `o` of `H`, the list of its three edge ends, a numbering of the
edge ends of `G` and a bipartition of `H`, and combines the two halves of Proposition 6.1.
`girthFamily` applies it to `G_n` and a graph of large girth.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace Assembly

open LoopMultigraph

/-- In a cubic graph the edge ends can be numbered so that the three ends at each vertex get
different numbers. -/
theorem exists_numbering (G : SG) (h3 : G.IsCubic) : ∃ num, G.IsNumbering num := by
  classical
  let f : ∀ v, G.graph.halfEdgesAt v ≃ Fin 3 := fun v ↦ Fintype.equivFinOfCardEq (h3 v)
  refine ⟨fun h ↦ f (G.graph.endAt h.1 h.2) ⟨h, rfl⟩, ?_⟩
  intro h h' hne hv heq
  have move : ∀ (v : G.V) (p : G.graph.endAt h.1 h.2 = v),
      f (G.graph.endAt h.1 h.2) ⟨h, rfl⟩ = f v ⟨h, p⟩ := by
    intro v p
    subst p
    rfl
  have heq' : f (G.graph.endAt h'.1 h'.2) ⟨h, hv⟩ = f (G.graph.endAt h'.1 h'.2) ⟨h', rfl⟩ := by
    rw [← move _ hv]
    exact heq
  exact hne (congrArg Subtype.val ((f _).injective heq'))

/-- In a cubic graph without loops the three edge ends at a vertex form a star. -/
theorem exists_star (H : SG) (h3 : H.IsCubic)
    (hloop : ∀ e, H.graph.endAt e 0 ≠ H.graph.endAt e 1) (o : H.V) :
    ∃ b : Fin 3 → H.E × Fin 2, H.IsStar o b := by
  classical
  let f : H.graph.halfEdgesAt o ≃ Fin 3 := Fintype.equivFinOfCardEq (h3 o)
  refine ⟨fun i ↦ (f.symm i).1, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact f.symm.injective (Subtype.ext hij)
  · intro i
    exact (f.symm i).2
  · intro h hh
    exact ⟨f ⟨h, hh⟩, congrArg Subtype.val (f.symm_apply_apply ⟨h, hh⟩)⟩
  · intro i hi
    change H.graph.endAt (f.symm i).1.1 (Fin.rev (f.symm i).1.2) = o at hi
    generalize f.symm i = x at hi
    obtain ⟨⟨e, j⟩, hx⟩ := x
    change H.graph.endAt e j = o at hx
    change H.graph.endAt e (Fin.rev j) = o at hi
    fin_cases j
    · exact hloop e (hx.trans hi.symm)
    · exact hloop e (hi.trans hx.symm)

/-- Proposition 6.1. -/
theorem replacement (hs : ReplStructStatement) (hf : ReplFlowStatement) :
    ReplacementStatement := by
  intro G H γ hG3 hGc hGb hH3 hHc hHs hHbip hcol hne hγ hgirth
  obtain ⟨col, hcol⟩ := hcol
  obtain ⟨o⟩ := hne
  obtain ⟨num, hnum⟩ := exists_numbering G hG3
  obtain ⟨b, hb⟩ := exists_star H hH3 hHs.1 o
  obtain ⟨c, hc⟩ := hHbip
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    hs G H o b hb num γ hG3 hGc hGb hnum hH3 hHc hHs ⟨c, hc⟩ hγ hgirth
  obtain ⟨h6, h7⟩ := hf G H o b hb num c col hG3 hnum hH3 hc hcol
  exact ⟨replace G H o b hb num, h1, h2, h3, h4, h5, h6, h7⟩

/-- Theorem 1.6. -/
theorem girthFamily (hH : HighGirthStatement) (hgap : GapFamilyStatement)
    (hr : ReplacementStatement) : GirthFamilyStatement := by
  intro n g hn
  obtain ⟨H, hH3, hHc, hHs, hHb, hcol, hgirth, hne⟩ := hH (max g 4)
  obtain ⟨hG3, hGc, hGb, -, hΦ, hΦc, -⟩ := hgap n (by omega)
  obtain ⟨T, h1, h2, h3, h4, h5, h6, h7⟩ :=
    hr (gapGraph n) H (max g 4) hG3 hGc hGb hH3 hHc hHs hHb hcol hne (le_max_right _ _) hgirth
  refine ⟨T, h1, h2, h3, h4, fun C ↦ le_trans (le_max_left _ _) (h5 C), ?_, ?_⟩
  · have hset : {k | T.HasNZFlow k} = {k | (gapGraph n).HasNZFlow k} := Set.ext h6
    change IsLeast {k | T.HasNZFlow k} 6
    rw [hset]
    exact hΦ
  · have hset : {r | T.HasCircularFlow r} = {r | (gapGraph n).HasCircularFlow r} := Set.ext h7
    change IsGLB {r | T.HasCircularFlow r} (4 + 2 / (n : ℝ))
    rw [hset]
    exact hΦc

end Assembly
end SignedFlowSix
end GraphPuzzles
