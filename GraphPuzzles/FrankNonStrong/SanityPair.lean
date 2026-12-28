module

public import GraphPuzzles.FrankNonStrong.Defs
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The Petersen graph has no Frank pair

Suppose that two strong orientations of the Petersen graph form a Frank pair. At every vertex the
arcs of a strong orientation do not all leave and do not all enter. If an edge is deletable, then
at each of its ends one of the two other arcs leaves and the other one enters. A search over the
directions of the fifteen edges in both orientations, `check`, shows that these local conditions
cannot all hold. The search stops as soon as a condition fails, and the kernel runs it.

Nothing in the formalization depends on this file.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Sanity

open LoopMultigraph Frank FrankPermutation

namespace Pair

/-! ### The search -/

/-- Both values satisfy `f`. -/
def all (f : Bool → Bool) : Bool := f false && f true

/-- An implication that does not evaluate its conclusion if the condition fails. -/
def imp (a b : Bool) : Bool := bif a then b else true

/-- The first of three arcs is the only one of its direction. -/
def lone (a b c : Bool) : Bool := b == c && a != b

/-- The condition at a vertex: in neither orientation do all three arcs have one direction, and no
arc is the only one of its direction in both orientations. -/
def vok (a b c a' b' c' : Bool) : Bool :=
  (a != b || b != c) && (a' != b' || b' != c') && !(lone a b c && lone a' b' c') &&
    !(lone b a c && lone b' a' c') && !(lone c a b && lone c' a' b')

/-- The condition at an edge: in one of the orientations it is at neither end the only arc of its
direction. -/
def eok (p q p' q' : Bool) : Bool := !((p || q) && (p' || q'))

theorem of_all {f : Bool → Bool} (h : all f = true) (b : Bool) : f b = true := by
  simp only [all, Bool.and_eq_true] at h
  cases b
  exacts [h.1, h.2]

theorem of_imp {a b : Bool} (h : imp a b = true) (ha : a = true) : b = true := by
  subst ha
  exact h

/-- The search. The variable `xₑ` says that the arc of the edge `e` starts at the end `1` in the
first orientation, and `yₑ` says it for the second one. -/
def check : Bool :=
  all fun x9 ↦ all fun y9 ↦
  all fun x12 ↦ all fun y12 ↦
  all fun x14 ↦ all fun y14 ↦
  imp (vok x9 x12 (!x14)
    y9 y12 (!y14)) <|
  all fun x6 ↦ all fun y6 ↦
  all fun x11 ↦ all fun y11 ↦
  imp (vok x6 (!x11) x14
    y6 (!y11) y14) <|
  imp (eok (lone (!x14) x9 x12) (lone x14 x6 (!x11))
    (lone (!y14) y9 y12) (lone y14 y6 (!y11))) <|
  all fun x3 ↦ all fun y3 ↦
  all fun x4 ↦ all fun y4 ↦
  imp (vok x3 (!x4) (!x9)
    y3 (!y4) (!y9)) <|
  imp (eok (lone (!x9) x3 (!x4)) (lone x9 x12 (!x14))
    (lone (!y9) y3 (!y4)) (lone y9 y12 (!y14))) <|
  all fun x0 ↦ all fun y0 ↦
  all fun x1 ↦ all fun y1 ↦
  imp (vok x0 (!x1) (!x6)
    y0 (!y1) (!y6)) <|
  imp (eok (lone (!x6) x0 (!x1)) (lone x6 (!x11) x14)
    (lone (!y6) y0 (!y1)) (lone y6 (!y11) y14)) <|
  all fun x5 ↦ all fun y5 ↦
  imp (vok (!x0) x4 (!x5)
    (!y0) y4 (!y5)) <|
  imp (eok (lone (!x0) x4 (!x5)) (lone x0 (!x1) (!x6))
    (lone (!y0) y4 (!y5)) (lone y0 (!y1) (!y6))) <|
  imp (eok (lone (!x4) x3 (!x9)) (lone x4 (!x0) (!x5))
    (lone (!y4) y3 (!y9)) (lone y4 (!y0) (!y5))) <|
  all fun x7 ↦ all fun y7 ↦
  all fun x10 ↦ all fun y10 ↦
  imp (vok x7 x10 (!x12)
    y7 y10 (!y12)) <|
  imp (eok (lone (!x12) x7 x10) (lone x12 x9 (!x14))
    (lone (!y12) y7 y10) (lone y12 y9 (!y14))) <|
  all fun x13 ↦ all fun y13 ↦
  imp (vok x5 (!x10) x13
    y5 (!y10) y13) <|
  imp (eok (lone (!x5) (!x0) x4) (lone x5 (!x10) x13)
    (lone (!y5) (!y0) y4) (lone y5 (!y10) y13)) <|
  imp (eok (lone (!x10) x5 x13) (lone x10 x7 (!x12))
    (lone (!y10) y5 y13) (lone y10 y7 (!y12))) <|
  all fun x2 ↦ all fun y2 ↦
  imp (vok x1 (!x2) (!x7)
    y1 (!y2) (!y7)) <|
  imp (eok (lone (!x1) x0 (!x6)) (lone x1 (!x2) (!x7))
    (lone (!y1) y0 (!y6)) (lone y1 (!y2) (!y7))) <|
  imp (eok (lone (!x7) x1 (!x2)) (lone x7 x10 (!x12))
    (lone (!y7) y1 (!y2)) (lone y7 y10 (!y12))) <|
  all fun x8 ↦ all fun y8 ↦
  imp (vok x2 (!x3) (!x8)
    y2 (!y3) (!y8)) <|
  imp (vok x8 x11 (!x13)
    y8 y11 (!y13)) <|
  imp (eok (lone (!x2) x1 (!x7)) (lone x2 (!x3) (!x8))
    (lone (!y2) y1 (!y7)) (lone y2 (!y3) (!y8))) <|
  imp (eok (lone (!x3) x2 (!x8)) (lone x3 (!x4) (!x9))
    (lone (!y3) y2 (!y8)) (lone y3 (!y4) (!y9))) <|
  imp (eok (lone (!x8) x2 (!x3)) (lone x8 x11 (!x13))
    (lone (!y8) y2 (!y3)) (lone y8 y11 (!y13))) <|
  imp (eok (lone (!x11) x6 x14) (lone x11 x8 (!x13))
    (lone (!y11) y6 y14) (lone y11 y8 (!y13))) <|
  imp (eok (lone (!x13) x8 x11) (lone x13 x5 (!x10))
    (lone (!y13) y8 y11) (lone y13 y5 (!y10))) <|
  false

set_option maxRecDepth 100000 in
theorem check_eq : check = true := by decide +kernel

/-! ### The local conditions -/

/-- The three edge ends at a vertex. -/
def inc : Fin 10 → Fin 3 → Fin 15 × Fin 2 :=
  ![![(0, 0), (4, 1), (5, 0)],
    ![(0, 1), (1, 0), (6, 0)],
    ![(1, 1), (2, 0), (7, 0)],
    ![(2, 1), (3, 0), (8, 0)],
    ![(3, 1), (4, 0), (9, 0)],
    ![(5, 1), (10, 0), (13, 1)],
    ![(6, 1), (11, 0), (14, 1)],
    ![(7, 1), (10, 1), (12, 0)],
    ![(8, 1), (11, 1), (13, 0)],
    ![(9, 1), (12, 1), (14, 0)]]

/-- The two other edge ends at the end `i` of the edge `e`. -/
def oth : Fin 15 → Fin 2 → Fin 2 → Fin 15 × Fin 2 :=
  ![![![(4, 1), (5, 0)], ![(1, 0), (6, 0)]],
    ![![(0, 1), (6, 0)], ![(2, 0), (7, 0)]],
    ![![(1, 1), (7, 0)], ![(3, 0), (8, 0)]],
    ![![(2, 1), (8, 0)], ![(4, 0), (9, 0)]],
    ![![(3, 1), (9, 0)], ![(0, 0), (5, 0)]],
    ![![(0, 0), (4, 1)], ![(10, 0), (13, 1)]],
    ![![(0, 1), (1, 0)], ![(11, 0), (14, 1)]],
    ![![(1, 1), (2, 0)], ![(10, 1), (12, 0)]],
    ![![(2, 1), (3, 0)], ![(11, 1), (13, 0)]],
    ![![(3, 1), (4, 0)], ![(12, 1), (14, 0)]],
    ![![(5, 1), (13, 1)], ![(7, 1), (12, 0)]],
    ![![(6, 1), (14, 1)], ![(8, 1), (13, 0)]],
    ![![(7, 1), (10, 1)], ![(9, 1), (14, 0)]],
    ![![(8, 1), (11, 1)], ![(5, 1), (10, 0)]],
    ![![(9, 1), (12, 1)], ![(6, 1), (11, 0)]]]

/-- The arc leaves at the given end of its edge. -/
def out (x : Fin 15 → Bool) (h : Fin 15 × Fin 2) : Bool :=
  match h.2 with
  | 0 => !x h.1
  | 1 => x h.1

/-- The arc of `e` is the only one of its direction at its end `i`. -/
def loneAt (x : Fin 15 → Bool) (e : Fin 15) (i : Fin 2) : Bool :=
  lone (out x (e, i)) (out x (oth e i 0)) (out x (oth e i 1))

/-- The condition at the vertex `v`. -/
def VertexOK (x y : Fin 15 → Bool) (v : Fin 10) : Prop :=
  vok (out x (inc v 0)) (out x (inc v 1)) (out x (inc v 2))
    (out y (inc v 0)) (out y (inc v 1)) (out y (inc v 2)) = true

/-- The condition at the edge `e`. -/
def EdgeOK (x y : Fin 15 → Bool) (e : Fin 15) : Prop :=
  eok (loneAt x e 0) (loneAt x e 1) (loneAt y e 0) (loneAt y e 1) = true

/-- The local conditions cannot all hold. -/
theorem no_local (x y : Fin 15 → Bool) (hv : ∀ v, VertexOK x y v) (he : ∀ e, EdgeOK x y e) :
    False := by
  have h := check_eq
  replace h := of_all (of_all h (x 9)) (y 9)
  replace h := of_all (of_all h (x 12)) (y 12)
  replace h := of_all (of_all h (x 14)) (y 14)
  replace h := of_imp h (hv 9)
  replace h := of_all (of_all h (x 6)) (y 6)
  replace h := of_all (of_all h (x 11)) (y 11)
  replace h := of_imp h (hv 6)
  replace h := of_imp h (he 14)
  replace h := of_all (of_all h (x 3)) (y 3)
  replace h := of_all (of_all h (x 4)) (y 4)
  replace h := of_imp h (hv 4)
  replace h := of_imp h (he 9)
  replace h := of_all (of_all h (x 0)) (y 0)
  replace h := of_all (of_all h (x 1)) (y 1)
  replace h := of_imp h (hv 1)
  replace h := of_imp h (he 6)
  replace h := of_all (of_all h (x 5)) (y 5)
  replace h := of_imp h (hv 0)
  replace h := of_imp h (he 0)
  replace h := of_imp h (he 4)
  replace h := of_all (of_all h (x 7)) (y 7)
  replace h := of_all (of_all h (x 10)) (y 10)
  replace h := of_imp h (hv 7)
  replace h := of_imp h (he 12)
  replace h := of_all (of_all h (x 13)) (y 13)
  replace h := of_imp h (hv 5)
  replace h := of_imp h (he 5)
  replace h := of_imp h (he 10)
  replace h := of_all (of_all h (x 2)) (y 2)
  replace h := of_imp h (hv 2)
  replace h := of_imp h (he 1)
  replace h := of_imp h (he 7)
  replace h := of_all (of_all h (x 8)) (y 8)
  replace h := of_imp h (hv 3)
  replace h := of_imp h (hv 8)
  replace h := of_imp h (he 2)
  replace h := of_imp h (he 3)
  replace h := of_imp h (he 8)
  replace h := of_imp h (he 11)
  replace h := of_imp h (he 13)
  exact Bool.false_ne_true h

/-! ### Frank pairs satisfy the local conditions -/

/-- The directions of an orientation. -/
def dir (o : Orientation (Fin 15)) (e : Fin 15) : Bool := decide (o e = 1)

theorem out_tail (o : Orientation (Fin 15)) (e : Fin 15) : out (dir o) (e, o e) = true := by
  have key : ∀ i : Fin 2, (match i with | 0 => !decide (i = 1) | 1 => decide (i = 1)) = true := by
    decide
  exact key (o e)

theorem out_head (o : Orientation (Fin 15)) (e : Fin 15) :
    out (dir o) (e, Fin.rev (o e)) = false := by
  have key : ∀ i : Fin 2,
      (match Fin.rev i with | 0 => !decide (i = 1) | 1 => decide (i = 1)) = false := by
    decide
  exact key (o e)

/-- If every vertex reaches every vertex outside `X`, then at each vertex some arc outside `X`
leaves and some arc outside `X` enters. -/
theorem exists_ends {o : Orientation (Fin 15)} {X : Set (Fin 15)}
    (h : ∀ a b, Reaches petersen o X a b) (v : Fin 10) :
    (∃ e i, e ∉ X ∧ petersen.endAt e i = v ∧ out (dir o) (e, i) = true) ∧
      ∃ e i, e ∉ X ∧ petersen.endAt e i = v ∧ out (dir o) (e, i) = false := by
  obtain ⟨w, hw⟩ : ∃ w : Fin 10, w ≠ v := by
    revert v
    decide
  constructor
  · rcases Relation.ReflTransGen.cases_head (h v w) with h | ⟨_, ⟨e, he, ht, -⟩, -⟩
    · exact absurd h.symm hw
    · exact ⟨e, o e, he, ht, out_tail o e⟩
  · rcases Relation.ReflTransGen.cases_tail (h w v) with h | ⟨_, -, e, he, -, ht⟩
    · exact absurd h.symm hw
    · exact ⟨e, Fin.rev (o e), he, ht, out_head o e⟩

theorem inc_cases : ∀ e i v, petersen.endAt e i = v →
    (e, i) = inc v 0 ∨ (e, i) = inc v 1 ∨ (e, i) = inc v 2 := by
  decide +kernel

theorem oth_cases : ∀ e i e' i', e' ≠ e → petersen.endAt e' i' = petersen.endAt e i →
    (e', i') = oth e i 0 ∨ (e', i') = oth e i 1 := by
  decide +kernel

theorem oth_inc : ∀ v,
    (oth (inc v 0).1 (inc v 0).2 0 = inc v 1 ∧ oth (inc v 0).1 (inc v 0).2 1 = inc v 2) ∧
    (oth (inc v 1).1 (inc v 1).2 0 = inc v 0 ∧ oth (inc v 1).1 (inc v 1).2 1 = inc v 2) ∧
    oth (inc v 2).1 (inc v 2).2 0 = inc v 0 ∧ oth (inc v 2).1 (inc v 2).2 1 = inc v 1 := by
  decide +kernel

/-- In a strong orientation the arcs at a vertex do not all have one direction. -/
theorem mixed {o : Orientation (Fin 15)} (h : IsStrong petersen o) (v : Fin 10) :
    (out (dir o) (inc v 0) != out (dir o) (inc v 1) ||
      out (dir o) (inc v 1) != out (dir o) (inc v 2)) = true := by
  obtain ⟨⟨e, i, -, hv, h1⟩, e', i', -, hv', h2⟩ := exists_ends h v
  rcases inc_cases e i v hv with h3 | h3 | h3 <;>
    rcases inc_cases e' i' v hv' with h4 | h4 | h4 <;> rw [h3] at h1 <;> rw [h4] at h2 <;>
    revert h1 h2 <;> generalize out (dir o) (inc v 0) = a <;>
    generalize out (dir o) (inc v 1) = b <;> generalize out (dir o) (inc v 2) = c <;>
    revert a b c <;> decide

/-- A deletable arc is at neither end the only one of its direction. -/
theorem not_lone {o : Orientation (Fin 15)} {e : Fin 15} (h : IsDeletable petersen o e)
    (i : Fin 2) : loneAt (dir o) e i = false := by
  obtain ⟨⟨e₁, i₁, he₁, hv₁, h1⟩, e₂, i₂, he₂, hv₂, h2⟩ := exists_ends h (petersen.endAt e i)
  unfold loneAt
  generalize out (dir o) (e, i) = a
  rcases oth_cases e i e₁ i₁ he₁ hv₁ with h3 | h3 <;>
    rcases oth_cases e i e₂ i₂ he₂ hv₂ with h4 | h4 <;> rw [h3] at h1 <;> rw [h4] at h2 <;>
    revert h1 h2 a <;> generalize out (dir o) (oth e i 0) = b <;>
    generalize out (dir o) (oth e i 1) = c <;> revert b c <;> decide

theorem not_both {o₁ o₂ : Orientation (Fin 15)} (h : IsFrankPair petersen o₁ o₂)
    (h' : Fin 15 × Fin 2) :
    (loneAt (dir o₁) h'.1 h'.2 && loneAt (dir o₂) h'.1 h'.2) = false := by
  rcases h.2.2 h'.1 with hd | hd <;> simp [not_lone hd]

end Pair

/-- **The Petersen graph has no Frank pair**, so its exclusion in Theorem 1.2 is needed. -/
theorem petersen_not_hasPair : ¬ HasPair petersen := by
  rintro ⟨o₁, o₂, h⟩
  refine Pair.no_local (Pair.dir o₁) (Pair.dir o₂) (fun v ↦ ?_) fun e ↦ ?_
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := Pair.oth_inc v
    have h0 := Pair.not_both h (Pair.inc v 0)
    have h1 := Pair.not_both h (Pair.inc v 1)
    have h2 := Pair.not_both h (Pair.inc v 2)
    simp only [Pair.loneAt, a, b, c, d, e, f] at h0 h1 h2
    unfold Pair.VertexOK Pair.vok
    rw [Pair.mixed h.1 v, Pair.mixed h.2.1 v, h0, h1, h2]
    rfl
  · unfold Pair.EdgeOK
    rcases h.2.2 e with hd | hd <;> simp [Pair.eok, Pair.not_lone hd]

/-- The Petersen graph does not have Frank number two. -/
theorem petersen_not_frankNumberEq_two : ¬ FrankNumberEq petersen 2 := by
  rintro ⟨⟨o, hs, hd⟩, -⟩
  refine petersen_not_hasPair ⟨o 0, o 1, hs 0, hs 1, fun e ↦ ?_⟩
  obtain ⟨i, hi⟩ := hd e
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

end Sanity
end FrankNonStrong
end GraphPuzzles
