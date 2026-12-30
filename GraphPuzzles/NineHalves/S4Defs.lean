module

public import GraphPuzzles.NineHalves.S3Statements

@[expose] public section

/-!
# Circular flow numbers of permutation snarks: definitions of Section 4

Active and inactive labels (`sec:ac`). A choice `(x, t, y)` at the label `t` consists of a
neighbour `x` of `t` on the rim `B` and a neighbour `y` of `t` on the rim `A`. It is the label path
`[x, t, y]` whose first edge lies on the rim `B = true`.

`F.pathDist c t y u` is the distance from `C_t` to `C_u` in the path that remains when the edge
`C_t C_y` is removed from the rim `C`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace Frame

variable {n : ℕ} [NeZero n] (F : Frame n)

/-- For adjacent labels `t`, `y` on the rim `c`: the distance from the vertex over `t` to the
vertex over `u` in the rim without the edge between `t` and `y`. If `y` is the successor of `t`,
this path leaves `t` against the direction of the rim, and otherwise in its direction. -/
def pathDist (c : Bool) (t y u : Fin n) : ℕ :=
  if F.succ c t = y then F.dist c u t else F.dist c t u

/-- The sign `1` or `-1` at the label `u` when the signs alternate along the rim `c` without the
edge between `t` and `y`, beginning with `1` at `t`. For odd `n` the value at `y` is `1` too. -/
def pathSign (c : Bool) (t y u : Fin n) : ℤ := if Even (F.pathDist c t y u) then 1 else -1

/-- `(x, t, y)` is a choice at `t` (v1 Definition 4.1). -/
def IsChoice (x t y : Fin n) : Prop := F.Adj true t x ∧ F.Adj false t y

/-- The choice `(x, t, y)` is admissible: the distance from `A_t` to `A_x` in `A - A_t A_y` and the
distance from `B_t` to `B_y` in `B - B_t B_x` are even. -/
def IsAdmissible (x t y : Fin n) : Prop :=
  Even (F.pathDist false t y x) ∧ Even (F.pathDist true t x y)

instance (x t y : Fin n) : Decidable (F.IsChoice x t y) := by
  unfold IsChoice; infer_instance

instance (x t y : Fin n) : Decidable (F.IsAdmissible x t y) := by
  unfold IsAdmissible; infer_instance

/-- The label `t` is active: there is an admissible choice at `t`. It is inactive if
`¬ F.IsActive t`. -/
def IsActive (t : Fin n) : Prop := ∃ x y, F.IsChoice x t y ∧ F.IsAdmissible x t y

instance (t : Fin n) : Decidable (F.IsActive t) := by
  unfold IsActive; infer_instance

/-- The signing of the choice `(x, t, y)`: on `A` it alternates along `A - A_t A_y` and is positive
at the ends `A_t`, `A_y`; on `B` it alternates along `B - B_t B_x` and is negative at the ends
`B_t`, `B_x`. -/
def choiceSigning (x t y : Fin n) : Vertex n → ℤ :=
  fun v ↦ if v.1 then -F.pathSign true t x v.2 else F.pathSign false t y v.2

/-- The matching of the label path `(x, t, y)`. -/
def choiceMatching (x t y : Fin n) : Finset (Edge n) := F.pathMatching true [x, t, y]

/-- The normalized situation in the proof of v1 Lemma 4.6 (`ac:seven`). The labels are numbered in the
forward order of `A`, and `B` contains `3, 0, 2` consecutively in this order; the label `1` is the
split label of the cut. The labels `k` and `x` of the proof are `F.succ true 2` and
`F.succ true 1`, and the last condition is `x ≠ 3`. -/
structure SevenConfig : Prop where
  counter : F.IsCounter
  num : F.IsNumbered
  three : F.succ true 3 = 0
  zero : F.succ true 0 = 2
  one : F.succ true 1 ≠ 3

/-- The set `I` of the labels that are full in the violating set in the last part of the proof of
v1 Lemma 4.6: on `A` the labels of `I ∪ {1}` are the `p` labels before `0`, the labels `0, 1, 2, 3`
and the `q` labels after `3`; on `B` the labels of `I` are the `a` labels before `0`, the label `0`
and the `b` labels after `0`; and `p`, `q`, `a`, `b` are even. At least two labels, among them the
label `1`, do not belong to `I`. -/
structure SevenSet (I : Finset (Fin n)) (p q a b : ℕ) : Prop where
  evenP : Even p
  evenQ : Even q
  evenA : Even a
  evenB : Even b
  smallA : p + q + 4 < n
  smallB : a + b + 3 ≤ n
  one : (1 : Fin n) ∉ I
  onA : ∀ u : Fin n, (u ∈ I ∨ u = 1) ↔ (u.val ≤ 3 + q ∨ n ≤ u.val + p)
  onB : ∀ u : Fin n, u ∈ I ↔ (F.dist true 0 u ≤ b ∨ n ≤ F.dist true 0 u + a)

end Frame
end NineHalves
end GraphPuzzles
