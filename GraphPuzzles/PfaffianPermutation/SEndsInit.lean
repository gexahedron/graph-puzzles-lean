module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.Main

@[expose] public section

/-!
# The initial states of the two searches

The initial states of Section 4.2 of *Graph Puzzles IV.8*: `initAStatement'` for an arrow and
`initBStatement'` for a triangle of the agreement graph.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SEnds

open BergeFulkersonPermutation Search

variable {n : ℕ}

theorem off_add {a b : Fin n} (h : a ≠ b) : off a b + off b a = n := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h' ↦ h (Fin.ext h')
  rw [Fifteen.off_eq, Fifteen.off_eq]
  split_ifs <;> omega

theorem off_pos {a b : Fin n} (h : a ≠ b) : 0 < off a b := by
  refine Nat.pos_of_ne_zero fun h0 ↦ h (Fifteen.off_inj a ?_)
  rw [Fifteen.off_self, h0]

/-- The distance of two labels from their positions counted from `z`. -/
theorem off_base (z x y : Fin n) : off x y = (off z y + n - off z x) % n := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have h : off x y < n := Fifteen.off_lt x y
  have key : off z y + n - off z x = off x y ∨ off z y + n - off z x = off x y + n := by
    rw [Fifteen.off_eq, Fifteen.off_eq, Fifteen.off_eq]
    split_ifs <;> omega
  rcases key with e | e
  · rw [e, Nat.mod_eq_of_lt h]
  · rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt h]

theorem cls_even {m : ℕ} (h : m % 2 = 0) : cls m = 0 ∨ cls m = 2 := by
  unfold cls; split_ifs <;> omega

theorem cls_odd {m : ℕ} (h : m % 2 = 1) : cls m = 1 ∨ cls m = 3 := by
  unfold cls; split_ifs <;> omega

theorem rowGroup_zero {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {l : List Gap}
    (h : ∀ u ∈ l, u.g = 0) : RowGroup f p k (fun _ ↦ 0) l :=
  fun _ _ u hu ↦ (h u hu.1).symm

/-! ### An arrow -/

theorem memA {u v u' v' : ℕ} (hu : u = 0 ∨ u = 2) (hv : v = 1 ∨ v = 3) (hu' : u' = 0 ∨ u' = 2)
    (hv' : v' = 1 ∨ v' = 3) :
    (⟨[⟨0, u, 0⟩, ⟨1, v, 0⟩], [⟨0, u', 0⟩, ⟨1, v', 0⟩]⟩ : State) ∈ initA := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hu' with rfl | rfl <;>
    rcases hv' with rfl | rfl <;> simp [initA]

/-- A row with two placed labels. -/
theorem coreTwo {f : Fin n → ℕ} {p : ℕ → Fin n} (h : f (p 0) < f (p 1)) :
    RowCore f p 2 [⟨0, cls (f (p 1) - f (p 0) - 1), 0⟩, ⟨1, cls (n - f (p 1) - 1), 0⟩] :=
  ⟨rfl, List.Perm.refl [0, 1], h, rfl, rfl⟩

theorem initAStatement' : InitAStatement := by
  intro n π hn x y ⟨hA, hB⟩
  have hne : x ≠ y := by
    rintro rfl
    rw [Fifteen.off_self] at hA
    omega
  let p : ℕ → Fin n := fun i ↦ if i = 0 then x else y
  have a0 : posA π p (p 0) = 0 := Fifteen.off_self _
  have b0 : posB π p (p 0) = 0 := Fifteen.off_self _
  have a1 : posA π p (p 1) % 2 = 1 := hA
  have b1 : posB π p (p 1) % 2 = 1 := hB
  have a2 : posA π p (p 1) < n := Fifteen.off_lt _ _
  have b2 : posB π p (p 1) < n := Fifteen.off_lt _ _
  refine ⟨_, memA (cls_even (m := posA π p (p 1) - posA π p (p 0) - 1) (by omega))
    (cls_odd (m := n - posA π p (p 1) - 1) (by omega))
    (cls_even (m := posB π p (p 1) - posB π p (p 0) - 1) (by omega))
    (cls_odd (m := n - posB π p (p 1) - 1) (by omega)), p, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, coreTwo (by omega), coreTwo (by omega), rowGroup_zero (by simp),
    rowGroup_zero (by simp)⟩
  intro i hi j hj h
  change i < 2 at hi
  change j < 2 at hj
  have h' : (if i = 0 then x else y) = if j = 0 then x else y := h
  split_ifs at h' <;> omega

/-! ### A triangle -/

theorem memB {u v w u' v' w' : ℕ} (hu : u = 1 ∨ u = 3) (hv : v = 1 ∨ v = 3) (hw : w = 0 ∨ w = 2)
    (hu' : u' = 1 ∨ u' = 3) (hv' : v' = 1 ∨ v' = 3) (hw' : w' = 0 ∨ w' = 2) :
    (⟨[⟨0, u, 0⟩, ⟨1, v, 0⟩, ⟨2, w, 0⟩], [⟨0, u', 0⟩, ⟨1, v', 0⟩, ⟨2, w', 0⟩]⟩ : State) ∈
      initB := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
    simp [initB]

/-- A row with three placed labels. -/
theorem coreThree {f : Fin n → ℕ} {p : ℕ → Fin n} (h : f (p 0) < f (p 1))
    (h' : f (p 1) < f (p 2)) :
    RowCore f p 3 [⟨0, cls (f (p 1) - f (p 0) - 1), 0⟩, ⟨1, cls (f (p 2) - f (p 1) - 1), 0⟩,
      ⟨2, cls (n - f (p 2) - 1), 0⟩] :=
  ⟨rfl, List.Perm.refl [0, 1, 2], h, rfl, h', rfl, rfl⟩

/-- On one row: if the distances from `c` to `b`, from `b` to `a` and from `c` to `a` are odd, then
`a`, `b`, `c` stand in this cyclic order at even distances from `a`. -/
theorem row_three (hn : n % 2 = 1) {a b c : Fin n} (h1 : off c b % 2 = 1) (h2 : off b a % 2 = 1)
    (h3 : off c a % 2 = 1) :
    off a b % 2 = 0 ∧ off a c % 2 = 0 ∧ 0 < off a b ∧ off a b < off a c ∧ off a c < n := by
  have hba := Basic.ne_of_off_odd h2
  have hca := Basic.ne_of_off_odd h3
  have e1 := off_add hba
  have e2 := off_add hca
  have p1 := off_pos hba.symm
  have l1 := Fifteen.off_lt a b
  have l2 := Fifteen.off_lt a c
  have l3 := Fifteen.off_lt c b
  have e := off_base a c b
  refine ⟨by omega, by omega, p1, ?_, l2⟩
  by_contra hlt
  rw [show off a b + n - off a c = off a b - off a c + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem agree_of_arrow {π : Equiv.Perm (Fin n)} {x y : Fin n} (h : Arrow π x y) :
    Agree π x y := ⟨Basic.ne_of_off_odd h.1, h.1.trans h.2.symm⟩

theorem agree_comm {π : Equiv.Perm (Fin n)} {x y : Fin n} (h : Agree π x y) : Agree π y x := by
  have e1 := off_add h.1
  have e2 := off_add (π.injective.ne h.1)
  have e3 := h.2
  exact ⟨h.1.symm, by omega⟩

theorem arrow_or (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} {x y : Fin n} (h : Agree π x y) :
    Arrow π x y ∨ Arrow π y x := by
  have e1 := off_add h.1
  have e2 := off_add (π.injective.ne h.1)
  have e3 := h.2
  unfold Arrow
  omega

/-- The initial state of a transitive triangle. -/
theorem initB_of (hn : n % 2 = 1) (π : Equiv.Perm (Fin n)) {a b c : Fin n} (h1 : Arrow π c b)
    (h2 : Arrow π b a) (h3 : Arrow π c a) :
    ∃ s ∈ initB, ∃ p : ℕ → Fin n, s.k = 3 ∧ Agree π (p 0) (p 1) ∧ Agree π (p 1) (p 2) ∧
      Agree π (p 0) (p 2) ∧ Rep π p (fun _ ↦ 0) s := by
  let p : ℕ → Fin n := fun i ↦ if i = 0 then a else if i = 1 then b else c
  have a0 : posA π p (p 0) = 0 := Fifteen.off_self _
  have b0 : posB π p (p 0) = 0 := Fifteen.off_self _
  obtain ⟨a1, a2, a3, a4, a5⟩ : posA π p (p 1) % 2 = 0 ∧ posA π p (p 2) % 2 = 0 ∧
      0 < posA π p (p 1) ∧ posA π p (p 1) < posA π p (p 2) ∧ posA π p (p 2) < n :=
    row_three hn h1.1 h2.1 h3.1
  obtain ⟨b1, b2, b3, b4, b5⟩ : posB π p (p 1) % 2 = 0 ∧ posB π p (p 2) % 2 = 0 ∧
      0 < posB π p (p 1) ∧ posB π p (p 1) < posB π p (p 2) ∧ posB π p (p 2) < n :=
    row_three hn h1.2 h2.2 h3.2
  refine ⟨_, memB (cls_odd (m := posA π p (p 1) - posA π p (p 0) - 1) (by omega))
    (cls_odd (m := posA π p (p 2) - posA π p (p 1) - 1) (by omega))
    (cls_even (m := n - posA π p (p 2) - 1) (by omega))
    (cls_odd (m := posB π p (p 1) - posB π p (p 0) - 1) (by omega))
    (cls_odd (m := posB π p (p 2) - posB π p (p 1) - 1) (by omega))
    (cls_even (m := n - posB π p (p 2) - 1) (by omega)), p, rfl,
    agree_comm (agree_of_arrow h2), agree_comm (agree_of_arrow h1),
    agree_comm (agree_of_arrow h3), ?_⟩
  refine ⟨?_, coreThree (by omega) a4, coreThree (by omega) b4, rowGroup_zero (by simp),
    rowGroup_zero (by simp)⟩
  intro i hi j hj h
  change i < 3 at hi
  change j < 3 at hj
  have h' : posA π p (p i) = posA π p (p j) := congrArg _ h
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals omega

theorem initBStatement' : InitBStatement := by
  rintro n π hn hs ⟨x, -, y, -, z, -, hxy, hyz, hxz⟩
  have hno := noDirectedTriangle n π hn hs
  rcases arrow_or hn hxy with h1 | h1 <;> rcases arrow_or hn hyz with h2 | h2 <;>
    rcases arrow_or hn hxz with h3 | h3
  · exact initB_of hn π h1 h2 h3
  · exact absurd ⟨x, y, z, h1, h2, h3⟩ hno
  · exact initB_of hn π h3 h2 h1
  · exact initB_of hn π h3 h1 h2
  · exact initB_of hn π h1 h3 h2
  · exact initB_of hn π h2 h3 h1
  · exact absurd ⟨x, z, y, h3, h2, h1⟩ hno
  · exact initB_of hn π h2 h1 h3

end SEnds
end PfaffianPermutation
end GraphPuzzles
