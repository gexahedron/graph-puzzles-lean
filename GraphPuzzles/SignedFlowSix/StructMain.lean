module

public import GraphPuzzles.SignedFlowSix.StructBasic

@[expose] public section

/-!
# Lemma 3.1 (order) and Proposition 3.6 (i)

Every piece `D_d` is connected and bridgeless, has `6 d + 2` vertices, and becomes cubic when
one edge end is added at its entrance and one at its exit. Hence a ring of pieces is a connected
bridgeless cubic graph.
-/

namespace GraphPuzzles.SignedFlowSix.Struct

theorem digon_connected : digon.S.IsConnected := by
  intro c hc
  have h : c (0 : Fin 2) = c (1 : Fin 2) := hc (0 : Fin 2)
  have h' : ∀ u : Fin 2, c u = c (0 : Fin 2) := by
    intro u
    fin_cases u
    · rfl
    · exact h.symm
  exact fun u w ↦ (h' u).trans (h' w).symm

theorem digon_bridgeless : digon.S.IsBridgeless := by
  intro e c hc
  have h : ∀ e : Fin 2, Fin.rev e ≠ e := by decide
  exact hc (Fin.rev (n := 2) e) (h e)

theorem digon_degree : ∀ v : digon.S.V, digon.S.graph.degree v +
    ((if v = digon.s then 1 else 0) + (if v = digon.f then 1 else 0)) = 3 := by
  decide

theorem piece_connected (d : ℕ) : (piece d).S.IsConnected := by
  induction d with
  | zero => exact digon_connected
  | succ d ih => exact frame_connected digon_connected ih

theorem piece_bridgeless (d : ℕ) : (piece d).S.IsBridgeless := by
  induction d with
  | zero => exact digon_bridgeless
  | succ d ih =>
    exact frame_bridgeless digon_connected (piece_connected d) digon_bridgeless ih

theorem piece_degree (d : ℕ) (v : (piece d).S.V) :
    (piece d).S.graph.degree v +
      ((if v = (piece d).s then 1 else 0) + (if v = (piece d).f then 1 else 0)) = 3 := by
  induction d with
  | zero => exact digon_degree v
  | succ d ih =>
    rcases v with j | v | v
    · refine (congrArg₂ (· + ·) (frame_degree_inl (P := digon) (Q := piece d) j) rfl).trans ?_
      change _ + ((if (Sum.inl j : Fin 4 ⊕ (digon.S.V ⊕ (piece d).S.V)) = .inl 0 then 1 else 0) +
        (if (Sum.inl j : Fin 4 ⊕ (digon.S.V ⊕ (piece d).S.V)) = .inl 2 then 1 else 0)) = 3
      fin_cases j <;> simp
    · exact (frame_degree_left (P := digon) (Q := piece d) v).trans (digon_degree v)
    · exact (frame_degree_right (P := digon) (Q := piece d) v).trans (ih v)

/-- Lemma 3.1: the order of `D_d`. -/
theorem piece_card (d : ℕ) : Fintype.card (piece d).S.V = 6 * d + 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : Fintype.card (piece (d + 1)).S.V =
        Fintype.card (Fin 4 ⊕ (Fin 2 ⊕ (piece d).S.V)) := rfl
    rw [h, Fintype.card_sum, Fintype.card_sum, ih, Fintype.card_fin, Fintype.card_fin]
    omega

/-- Proposition 3.6 (i), with the order from Lemma 3.1. -/
theorem ringStructure : RingStructureStatement := by
  intro k d _
  refine ⟨?_, ring_connected fun i ↦ piece_connected (d i),
    ring_bridgeless (fun i ↦ piece_connected (d i)) fun i ↦ piece_bridgeless (d i), ?_⟩
  · rintro ⟨i, v⟩
    exact (ring_degree (P := fun i ↦ piece (d i)) i v).trans (piece_degree (d i) v)
  · have h : Fintype.card (pieceRing d).V = Fintype.card (Σ i, (piece (d i)).S.V) := rfl
    rw [h, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ piece_card (d i)

end GraphPuzzles.SignedFlowSix.Struct
