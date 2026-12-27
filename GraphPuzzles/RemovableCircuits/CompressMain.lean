module

public import GraphPuzzles.RemovableCircuits.CompressGeo

@[expose] public section

/-!
# Compression of segments: the two contract theorems
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Compress

open MarkedPair

/-- A success of the compression at the root and a point `w` lifts. -/
theorem compressQuadStatement : CompressQuadStatement := by
  rintro N n g g' w right up ⟨h0, φ, -, hR, hP, hQ, hsg⟩ hS
  obtain ⟨OP, iP, zP, pP, lP⟩ := (baseP g).quadOrd id rfl (fun _ ↦ rfl) right
  obtain ⟨OQ, iQ, zQ, pQ, lQ⟩ := (baseQ g).quadOrd g.ht rfl (fun _ ↦ rfl) up
  refine lift_of_ords g g' OP OQ 0 w.succ φ right up
    (fun s ↦ by rw [iP, baseP_inn, Bool.false_xor]) (fun s ↦ by rw [iQ, baseQ_inn])
    zP zQ (pP w) (pQ w) (fun x ↦ ?_) (fun k l h ↦ ?_) (fun k l h ↦ ?_) hsg h0
    (Or.inl zP) (Or.inl zQ) hS
  · refine Fin.cases ?_ (fun z ↦ ?_) x
    · rw [zP]
      exact ⟨fun h ↦ absurd h.1 (lt_irrefl _), fun ⟨k, hk⟩ ↦ absurd hk (Fin.succ_ne_zero _)⟩
    · rw [lP, lQ]
      simp only [pP, pQ, true_and, Fin.succ_inj, id]
      exact hR z
  · rw [lP]; exact (hP k l).1 h
  · rw [lQ]; exact (hQ k l).1 h

/-- A success of the compression at two points `v`, `w` lifts. -/
theorem compressRectStatement : CompressRectStatement := by
  rintro N n g g' v w hvw ⟨h0, φ, -, hR, hP, hQ, hsg⟩ hS
  obtain ⟨OP, iP, zP, oP, pP, bP, lP⟩ := (baseP g).rectOrd id rfl (fun _ ↦ rfl) v w hvw
  obtain ⟨OQ, iQ, zQ, oQ, pQ, bQ, lQ⟩ := (baseQ g).rectOrd g.ht rfl (fun _ ↦ rfl) v w
    (fun h ↦ hvw (g.ht.injective h))
  have hR' : ∀ x : Fin (N + 1), (0 < OP.pos x ∧ OP.pos x < OP.pos w.succ ∧ 0 < OQ.pos x ∧
      OQ.pos x < OQ.pos w.succ) ↔ ∃ k, (φ k).succ = x := by
    intro x
    refine Fin.cases ?_ (fun z ↦ ?_) x
    · exact ⟨fun h ↦ by omega, fun ⟨k, hk⟩ ↦ absurd hk (Fin.succ_ne_zero _)⟩
    · rw [← and_assoc, bP, bQ]
      simp only [Fin.succ_inj, id]
      exact hR z
  have hφ := fun k ↦ (hR' (φ k).succ).2 ⟨k, rfl⟩
  refine lift_of_ords g g' OP OQ v.succ w.succ φ (decide (w < v)) (decide (g.ht w < g.ht v))
    (fun s ↦ by rw [iP, baseP_inn, Bool.false_xor]; rfl) (fun s ↦ by rw [iQ, baseQ_inn])
    zP zQ pP pQ hR' (fun k l h ↦ ?_) (fun k l h ↦ ?_) hsg h0 (Or.inr oP) (Or.inr oQ) hS
  · exact lP _ _ (hφ k).2.1 (hφ l).2.1 ((hP k l).1 h)
  · exact lQ _ _ (hφ k).2.2.2 (hφ l).2.2.2 ((hQ k l).1 h)

end Compress
end RemovableCircuits
end GraphPuzzles
