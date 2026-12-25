module

public import GraphPuzzles.AK18.WiringStep

@[expose] public section

/-!
# The gadget at a new crossing

After `crossOp`, the crossing `c` is a plain vertex with rotation
`(pe c 0, 1) → (pe c 1, 1) → (pe c 2, 1) → (pe c 3, 1)` and the gadget edge `ec c` parked.  The
gadget of type `P`, `Q` or `I` is built on it (`Ops.lean`); here we check that its six darts
end at their vertices of the configured graph, and the `I`-form.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function Equiv GraphPuzzles.Planarity

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The gadget of type `t` on a plain crossing. -/
def gadget (t : Cfg) (τ : Perm (HalfEdge E)) (a0 a1 a2 a3 : HalfEdge E) (g : E) :
    Perm (HalfEdge E) :=
  match t with
  | .P => gadP τ a0 a1 a3 g
  | .Q => gadQ τ a0 a1 a2 g
  | .I => gadI τ a1 a3 g
  | _ => τ

section Abstract

variable {τ : Perm (HalfEdge E)} {a0 a1 a2 a3 : HalfEdge E} {g : E}
  (h0 : τ a0 = a1) (h1 : τ a1 = a2) (h2 : τ a2 = a3) (h3 : τ a3 = a0)
  (d01 : a0 ≠ a1) (d02 : a0 ≠ a2) (d03 : a0 ≠ a3) (d12 : a1 ≠ a2) (d13 : a1 ≠ a3) (d23 : a2 ≠ a3)
  (hg : ∀ i, τ (g, i) = (g, i))
include h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg

theorem gadget_planar (t : Cfg) (ht : t = .P ∨ t = .Q ∨ t = .I)
    (hp : IsPlanarMap τ (endFlip E)) : IsPlanarMap (gadget t τ a0 a1 a2 a3 g) (endFlip E) := by
  rcases ht with rfl | rfl | rfl
  · exact (gadP_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp).1
  · exact (gadQ_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp).1
  · exact (gadI_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp).1

theorem gadget_other (t : Cfg) (ht : t = .P ∨ t = .Q ∨ t = .I) (hp : IsPlanarMap τ (endFlip E))
    (z : HalfEdge E) (k0 : z ≠ a0) (k1 : z ≠ a1) (k2 : z ≠ a2) (k3 : z ≠ a3) (kg : z.1 ≠ g) :
    gadget t τ a0 a1 a2 a3 g z = τ z := by
  rcases ht with rfl | rfl | rfl
  · exact (gadP_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp).2.2.2.2.2.2.2 z k0 k1 k2 k3 kg
  · exact (gadQ_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp).2.2.2.2.2.2.2 z k0 k1 k2 k3 kg
  · exact (gadI_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp).2.2.2.2.2.2.2 z k0 k1 k2 k3 kg

end Abstract

namespace Wiring

variable {m N : ℕ} (W : Wiring m N) {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S]
  [DecidableEq T] (star : Fin m → S) (capOf : Fin m → T) (κ : Fin N → Cfg)

/-- The configured graph of the wiring diagram. -/
abbrev wG : LoopMultigraph (WV S T N ⊕ (Fin N × Fin 3)) (WE m N) :=
  cfg (W.wK star capOf) (W.wPort star) κ

section Six

variable {W star capOf κ} {c : Fin N} {τ : Perm (HalfEdge (WE m N))}
  (h0 : τ (pe (Fin m) c 0, 1) = (pe (Fin m) c 1, 1)) (h1 : τ (pe (Fin m) c 1, 1) = (pe (Fin m) c 2, 1))
  (h2 : τ (pe (Fin m) c 2, 1) = (pe (Fin m) c 3, 1)) (h3 : τ (pe (Fin m) c 3, 1) = (pe (Fin m) c 0, 1))
  (hg : ∀ i, τ (ec (Fin m) c, i) = (ec (Fin m) c, i)) (hp : IsPlanarMap τ (endFlip _))
include h0 h1 h2 h3 hg hp

/-- The six darts of the gadget end at their vertices. -/
theorem gadget_done (ht : κ c = .P ∨ κ c = .Q ∨ κ c = .I) (z : HalfEdge (WE m N))
    (hz : z = (pe (Fin m) c 0, 1) ∨ z = (pe (Fin m) c 1, 1) ∨ z = (pe (Fin m) c 2, 1) ∨
      z = (pe (Fin m) c 3, 1) ∨ z = (ec (Fin m) c, 0) ∨ z = (ec (Fin m) c, 1)) :
    (W.wG star capOf κ).vertex (gadget (κ c) τ (pe (Fin m) c 0, 1) (pe (Fin m) c 1, 1)
        (pe (Fin m) c 2, 1) (pe (Fin m) c 3, 1) (ec (Fin m) c) z) = (W.wG star capOf κ).vertex z ∧
      gadget (κ c) τ (pe (Fin m) c 0, 1) (pe (Fin m) c 1, 1) (pe (Fin m) c 2, 1)
        (pe (Fin m) c 3, 1) (ec (Fin m) c) z ≠ z := by
  have d01 : ((pe (Fin m) c 0, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 1, 1) := by simp
  have d02 : ((pe (Fin m) c 0, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 2, 1) := by simp
  have d03 : ((pe (Fin m) c 0, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 3, 1) := by simp
  have d12 : ((pe (Fin m) c 1, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 2, 1) := by simp
  have d13 : ((pe (Fin m) c 1, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 3, 1) := by simp
  have d23 : ((pe (Fin m) c 2, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 3, 1) := by simp
  rcases ht with ht | ht | ht
  · obtain ⟨-, v1, v2, v3, v4, v5, v6, -⟩ := gadP_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp
    rw [ht]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [gadget, v1, v2, v3, v4, v5, v6] <;>
      simp [vertex, ht, Cfg.slot, Cfg.ecEnd]
  · obtain ⟨-, v1, v2, v3, v4, v5, v6, -⟩ := gadQ_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp
    rw [ht]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [gadget, v1, v2, v3, v4, v5, v6] <;>
      simp [vertex, ht, Cfg.slot, Cfg.ecEnd]
  · obtain ⟨-, v1, v2, v3, v4, v5, v6, -⟩ := gadI_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp
    rw [ht]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [gadget, v1, v2, v3, v4, v5, v6] <;>
      simp [vertex, ht, Cfg.slot, Cfg.ecEnd]

/-- The gadget `I` is in `I`-form. -/
theorem gadget_iform (ht : κ c = .I) :
    IForm (gadget (κ c) τ (pe (Fin m) c 0, 1) (pe (Fin m) c 1, 1) (pe (Fin m) c 2, 1)
      (pe (Fin m) c 3, 1) (ec (Fin m) c)) c := by
  have d01 : ((pe (Fin m) c 0, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 1, 1) := by simp
  have d02 : ((pe (Fin m) c 0, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 2, 1) := by simp
  have d03 : ((pe (Fin m) c 0, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 3, 1) := by simp
  have d12 : ((pe (Fin m) c 1, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 2, 1) := by simp
  have d13 : ((pe (Fin m) c 1, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 3, 1) := by simp
  have d23 : ((pe (Fin m) c 2, 1) : HalfEdge (WE m N)) ≠ (pe (Fin m) c 3, 1) := by simp
  obtain ⟨-, v1, v2, v3, v4, v5, v6, -⟩ := gadI_spec h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hg hp
  rw [ht]
  exact ⟨v3, v1, v4, v5⟩

end Six

end Wiring

end GraphPuzzles.AK18
