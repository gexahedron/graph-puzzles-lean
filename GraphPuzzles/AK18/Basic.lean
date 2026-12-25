module

public import GraphPuzzles.FlowPolynomial.Glue
public import GraphPuzzles.FlowPolynomial.Evaluator
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-!
# Local configurations at a crossing (Agol–Krushkal, arXiv:1801.00502, §2.2)

A crossing of a plane diagram is replaced by a small gadget: three gadget vertices
`0, 1, 2`, four *port edges* `k = 0, 1, 2, 3` (in the cyclic order of the crossing) running from
the strand ends to the gadget, and one *gadget edge* `e`.  The five configurations are

* `P`, `Q`: the two planar smoothings `{01|23}` and `{12|30}`;
* `X`: the crossing replaced by a 4-valent vertex;
* `I`: the `I`-graph (`u = {0,1,e}`, `v = {2,3,e}`), whose contraction along `e` is `X` and whose
  deletion of `e` is `P`;
* `U`: the crossing uncrossed (strands `0–2` and `1–3`).

In `P`, `Q`, `X`, `U` the gadget edge subdivides the port edge `1` (gadget vertex `2` has degree
two), so that all five configured graphs have the same vertex and edge types.
-/

namespace GraphPuzzles.AK18

/-- The five local configurations of a crossing. -/
inductive Cfg
  | P
  | X
  | Q
  | I
  | U
  deriving DecidableEq, Fintype, Repr

namespace Cfg

/-- The gadget vertex at which the port edge `k` ends. -/
def slot : Cfg → Fin 4 → Fin 3
  | P => ![0, 2, 1, 1]
  | X => ![0, 2, 0, 0]
  | Q => ![1, 2, 0, 1]
  | I => ![0, 0, 1, 1]
  | U => ![0, 2, 0, 1]

/-- The gadget vertices at the two ends of the gadget edge. -/
def ecEnd : Cfg → Fin 2 → Fin 3
  | P => ![2, 0]
  | X => ![2, 0]
  | Q => ![2, 0]
  | I => ![1, 0]
  | U => ![2, 1]

end Cfg

/-- A good configuration: every crossing is resolved planarly (`P`, `Q`) or as `I`. -/
def Good {C : Type*} (κ : C → Cfg) : Prop := ∀ c, κ c = .P ∨ κ c = .Q ∨ κ c = .I

theorem Good.update {C : Type*} [DecidableEq C] {κ : C → Cfg} (h : Good κ) (c : C) (t : Cfg)
    (ht : t = .P ∨ t = .Q ∨ t = .I) : Good (Function.update κ c t) := by
  intro c'
  by_cases hc : c' = c
  · subst hc; rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne hc]; exact h c'

/-- The local piece of one crossing for `FlowPolynomial.glue`: terminals `Fin 4`, gadget vertices
`Fin 3`, port edges `inl k` (end `0` at terminal `k`), gadget edge `inr ()`. -/
def cap1 (t : Cfg) : Fin 4 ⊕ Unit → Fin 2 → Fin 4 ⊕ Fin 3
  | Sum.inl k => ![Sum.inl k, Sum.inr (t.slot k)]
  | Sum.inr _ => fun i ↦ Sum.inr (t.ecEnd i)

end GraphPuzzles.AK18
