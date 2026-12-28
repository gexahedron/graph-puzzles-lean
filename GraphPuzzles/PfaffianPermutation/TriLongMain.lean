module

public import GraphPuzzles.PfaffianPermutation.StatementsTri
public import GraphPuzzles.PfaffianPermutation.BasicMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The length of an induced odd cycle of the agreement graph

Section 3 of *Graph Puzzles IV.8*, "The length of `C`": an induced odd cycle of the agreement graph
has length at most seven. Both rows are read from the vertex `0` of the cycle, and `A i`, `B i` are
the positions of the vertex `i`. `Pos m A B` is the triple rule for the triples containing `0`.
In the notation of the paper `u = 1`, `z = 2`, `v = m - 1`, `w = m - 2`, and the path `T`
consists of `3, …, m - 3`. The symmetries used are the exchange of the
rows, their reversal, and the reversal of the cycle.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace TriLong

open BergeFulkersonPermutation

/-- The triple rule for the triples `{0, i, j}` of an induced cycle of length `m`, the positions
`A i`, `B i` being read from the vertex `0`. -/
structure Pos (m : ℕ) (A B : ℕ → ℤ) : Prop where
  injA : ∀ i j, 1 ≤ i → i < j → j < m → A i ≠ A j
  injB : ∀ i j, 1 ≤ i → i < j → j < m → B i ≠ B j
  /-- Neither `i` nor `j` is a neighbour of `0`. -/
  mid : ∀ i j, 2 ≤ i → i < j → j + 1 < m → ((A i < A j ↔ B i < B j) ↔ j = i + 1)
  /-- The triples with the neighbour `1` of `0`. -/
  one : ∀ j, 2 ≤ j → j + 1 < m → ((A 1 < A j ↔ B 1 < B j) ↔ j ≠ 2)
  /-- The triples with the neighbour `m - 1` of `0`. -/
  last : ∀ i, 2 ≤ i → i + 1 < m → ((A i < A (m - 1) ↔ B i < B (m - 1)) ↔ i + 2 ≠ m)
  /-- The triple with both neighbours of `0`. -/
  ends : ¬ (A 1 < A (m - 1) ↔ B 1 < B (m - 1))

variable {m : ℕ} {A B : ℕ → ℤ}

/-- Exchange of the rows. -/
theorem Pos.swap (h : Pos m A B) : Pos m B A where
  injA := h.injB
  injB := h.injA
  mid i j h1 h2 h3 := by rw [← h.mid i j h1 h2 h3, iff_comm (a := A _ < A _)]
  one j h1 h2 := by rw [← h.one j h1 h2, iff_comm (a := A _ < A _)]
  last i h1 h2 := by rw [← h.last i h1 h2, iff_comm (a := A _ < A _)]
  ends h1 := h.ends h1.symm

/-- Reversal of both rows. -/
theorem Pos.neg (hm : 3 ≤ m) (h : Pos m A B) : Pos m (fun i ↦ -A i) (fun i ↦ -B i) where
  injA i j h1 h2 h3 e := h.injA i j h1 h2 h3 (neg_injective e)
  injB i j h1 h2 h3 e := h.injB i j h1 h2 h3 (neg_injective e)
  mid i j h1 h2 h3 := by
    have a := h.injA i j (by omega) h2 (by omega)
    have b := h.injB i j (by omega) h2 (by omega)
    have c := h.mid i j h1 h2 h3
    omega
  one j h1 h2 := by
    have a := h.injA 1 j (by omega) (by omega) (by omega)
    have b := h.injB 1 j (by omega) (by omega) (by omega)
    have c := h.one j h1 h2
    omega
  last i h1 h2 := by
    have a := h.injA i (m - 1) (by omega) (by omega) (by omega)
    have b := h.injB i (m - 1) (by omega) (by omega) (by omega)
    have c := h.last i h1 h2
    omega
  ends := by
    have a := h.injA 1 (m - 1) (by omega) (by omega) (by omega)
    have b := h.injB 1 (m - 1) (by omega) (by omega) (by omega)
    have c := h.ends
    omega

/-- Reversal of the numbering of the cycle, together with an exchange of the rows. -/
theorem Pos.flip (hm : 3 ≤ m) (h : Pos m A B) :
    Pos m (fun i ↦ B (m - i)) (fun i ↦ A (m - i)) where
  injA i j h1 h2 h3 := (h.injB (m - j) (m - i) (by omega) (by omega) (by omega)).symm
  injB i j h1 h2 h3 := (h.injA (m - j) (m - i) (by omega) (by omega) (by omega)).symm
  mid i j h1 h2 h3 := by
    have a := h.injA (m - j) (m - i) (by omega) (by omega) (by omega)
    have b := h.injB (m - j) (m - i) (by omega) (by omega) (by omega)
    have c := h.mid (m - j) (m - i) (by omega) (by omega) (by omega)
    omega
  one j h1 h2 := by
    have a := h.injA (m - j) (m - 1) (by omega) (by omega) (by omega)
    have b := h.injB (m - j) (m - 1) (by omega) (by omega) (by omega)
    have c := h.last (m - j) (by omega) (by omega)
    omega
  last i h1 h2 := by
    have a := h.injA 1 (m - i) (by omega) (by omega) (by omega)
    have b := h.injB 1 (m - i) (by omega) (by omega) (by omega)
    have c := h.one (m - i) (by omega) (by omega)
    have e : m - (m - 1) = 1 := by omega
    simp only [e]
    omega
  ends := by
    have a := h.injA 1 (m - 1) (by omega) (by omega) (by omega)
    have b := h.injB 1 (m - 1) (by omega) (by omega) (by omega)
    have c := h.ends
    have e : m - (m - 1) = 1 := by omega
    simp only [e]
    omega

/-- Every vertex of `T` precedes both `u` and `v` on both rows, or follows both on both rows. -/
theorem Pos.side (h : Pos m A B) (huv : A 1 < A (m - 1)) {t : ℕ} (h1 : 3 ≤ t) (h2 : t + 2 < m) :
    (A t < A 1 ∧ B t < B (m - 1)) ∨ (A (m - 1) < A t ∧ B 1 < B t) := by
  have a := h.injA 1 t (by omega) (by omega) (by omega)
  have b := h.injB 1 t (by omega) (by omega) (by omega)
  have a' := h.injA t (m - 1) (by omega) (by omega) (by omega)
  have b' := h.injB t (m - 1) (by omega) (by omega) (by omega)
  have b'' := h.injB 1 (m - 1) (by omega) (by omega) (by omega)
  have c := h.one t (by omega) (by omega)
  have c' := h.last t (by omega) (by omega)
  have e := h.ends
  omega

/-- All vertices of `T` lie on one side. -/
theorem Pos.oneSide (hm : 9 ≤ m) (h : Pos m A B) (huv : A 1 < A (m - 1)) :
    (∀ t, 3 ≤ t → t + 2 < m → A t < A 1 ∧ B t < B (m - 1)) ∨
      (∀ t, 3 ≤ t → t + 2 < m → A (m - 1) < A t ∧ B 1 < B t) := by
  have hv : B (m - 1) < B 1 := by
    have b := h.injB 1 (m - 1) (by omega) (by omega) (by omega)
    have e := h.ends
    omega
  -- two vertices of `T` that are not adjacent lie on the same side
  have key : ∀ s t, 3 ≤ s → s + 1 < t → t + 2 < m → (A s < A 1 ↔ A t < A 1) := by
    intro s t h1 h2 h3
    have a := h.side huv h1 (by omega)
    have b := h.side huv (t := t) (by omega) h3
    have c := h.mid s t (by omega) (by omega) (by omega)
    omega
  have h36 := key 3 6 (by omega) (by omega) (by omega)
  have h46 := key 4 6 (by omega) (by omega) (by omega)
  have all : ∀ t, 3 ≤ t → t + 2 < m → (A 3 < A 1 ↔ A t < A 1) := by
    intro t h1 h2
    rcases (by omega : t = 3 ∨ t = 4 ∨ 3 + 1 < t) with rfl | rfl | h3
    · exact Iff.rfl
    · exact h36.trans h46.symm
    · exact key 3 t (by omega) h3 h2
  by_cases h3 : A 3 < A 1
  · left
    intro t h1 h2
    have a := h.side huv h1 h2
    have b := (all t h1 h2).1 h3
    omega
  · right
    intro t h1 h2
    have a := h.side huv h1 h2
    have b := all t h1 h2
    omega

/-- If `T` precedes `u` and `v`, the neighbour `3` of `z` in `T` precedes its neighbour in `T`. -/
theorem Pos.first (hm : 9 ≤ m) (h : Pos m A B) (huv : A 1 < A (m - 1))
    (hT : ∀ t, 3 ≤ t → t + 2 < m → A t < A 1 ∧ B t < B (m - 1)) : A 3 < A 4 ∧ B 3 < B 4 := by
  have a := h.injA 1 2 (by omega) (by omega) (by omega)
  have b := h.injB 1 2 (by omega) (by omega) (by omega)
  have a' := h.injA 2 (m - 1) (by omega) (by omega) (by omega)
  have b' := h.injB 2 (m - 1) (by omega) (by omega) (by omega)
  have b'' := h.injB 1 (m - 1) (by omega) (by omega) (by omega)
  have e := h.ends
  have c := h.one 2 (by omega) (by omega)
  have c' := h.last 2 (by omega) (by omega)
  have t3 := hT 3 (by omega) (by omega)
  have t4 := hT 4 (by omega) (by omega)
  have b3 := h.injB 2 3 (by omega) (by omega) (by omega)
  have b4 := h.injB 2 4 (by omega) (by omega) (by omega)
  have m3 := h.mid 2 3 (by omega) (by omega) (by omega)
  have m4 := h.mid 2 4 (by omega) (by omega) (by omega)
  have m34 := h.mid 3 4 (by omega) (by omega) (by omega)
  omega

/-- The directions of the edges of `T` alternate. -/
theorem Pos.alternate (h : Pos m A B) (h3 : A 3 < A 4) :
    ∀ k, 3 + k + 3 < m → (A (3 + k) < A (3 + k + 1) ↔ k % 2 = 0) := by
  intro k
  induction k with
  | zero => intro _; simpa using h3
  | succ k ih =>
    intro hk
    have c := ih (by omega)
    have a1 := h.injA (3 + k) (3 + k + 1) (by omega) (by omega) (by omega)
    have b1 := h.injB (3 + k) (3 + k + 1) (by omega) (by omega) (by omega)
    have a2 := h.injA (3 + k + 1) (3 + k + 1 + 1) (by omega) (by omega) (by omega)
    have b2 := h.injB (3 + k + 1) (3 + k + 1 + 1) (by omega) (by omega) (by omega)
    have m1 := h.mid (3 + k) (3 + k + 1) (by omega) (by omega) (by omega)
    have m2 := h.mid (3 + k + 1) (3 + k + 1 + 1) (by omega) (by omega) (by omega)
    have m3 := h.mid (3 + k) (3 + k + 1 + 1) (by omega) (by omega) (by omega)
    rw [← Nat.add_assoc]
    omega

/-- The normalised case: `u` precedes `v` on `A`, and `T` precedes both on both rows. -/
theorem Pos.absurd_before (hm : 9 ≤ m) (hodd : m % 2 = 1) (h : Pos m A B)
    (huv : A 1 < A (m - 1)) (hT : ∀ t, 3 ≤ t → t + 2 < m → A t < A 1 ∧ B t < B (m - 1)) :
    False := by
  have hv : B (m - 1) < B 1 := by
    have b := h.injB 1 (m - 1) (by omega) (by omega) (by omega)
    have e := h.ends
    omega
  have e1 : m - (m - 1) = 1 := by omega
  have f1 := (h.first hm huv hT).1
  have f2 := ((h.flip (by omega)).first hm (by simpa only [e1] using hv) (by
    intro t h1 h2
    have a := hT (m - t) (by omega) (by omega)
    simp only [e1]
    exact ⟨a.2, a.1⟩)).2
  have f3 := h.alternate f1 (m - 7) (by omega)
  have e2 : 3 + (m - 7) = m - 4 := by omega
  have e3 : m - 4 + 1 = m - 3 := by omega
  rw [e2, e3] at f3
  omega

/-- The case in which `u` precedes `v` on `A`. -/
theorem Pos.absurd_lt (hm : 9 ≤ m) (hodd : m % 2 = 1) (h : Pos m A B)
    (huv : A 1 < A (m - 1)) : False := by
  rcases h.oneSide hm huv with hT | hT
  · exact h.absurd_before hm hodd huv hT
  · have b := h.injB 1 (m - 1) (by omega) (by omega) (by omega)
    have e := h.ends
    refine (h.neg (by omega)).swap.absurd_before hm hodd (by omega) ?_
    intro t h1 h2
    have a := hT t h1 h2
    omega

theorem Pos.false (hm : 9 ≤ m) (hodd : m % 2 = 1) (h : Pos m A B) : False := by
  by_cases huv : A 1 < A (m - 1)
  · exact h.absurd_lt hm hodd huv
  · have e := h.ends
    exact h.swap.absurd_lt hm hodd (by omega)

/-! ### The positions on the two rows -/

variable {n : ℕ}

theorem off_inj {p x y : Fin n} (h : off p x = off p y) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hp := p.isLt
  apply Fin.ext
  rw [Basic.off_eq, Basic.off_eq] at h
  split_ifs at h <;> omega

theorem pos_of_cycle (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (hm : 9 ≤ m) {d : ℕ → Fin n}
    (hd : IsInducedAgreeCycle π m d) :
    Pos m (fun i ↦ (off (d 0) (d i) : ℤ)) (fun i ↦ (off (π (d 0)) (π (d i)) : ℤ)) := by
  obtain ⟨hinj, hadj⟩ := hd
  -- adjacency without remainders
  have adj : ∀ i j, i < j → j < m →
      (Agree π (d i) (d j) ↔ (j = i + 1 ∨ (i = 0 ∧ j + 1 = m))) := by
    intro i j h1 h2
    rw [hadj i (by omega) j h2, Nat.mod_eq_of_lt (by omega : i + 1 < m)]
    rcases (by omega : j + 1 < m ∨ j + 1 = m) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]; omega
    · rw [h3, Nat.mod_self]; omega
  have rule : ∀ i j, 1 ≤ i → i < j → j < m →
      (((off (d 0) (d i) : ℤ) < off (d 0) (d j) ↔
        (off (π (d 0)) (π (d i)) : ℤ) < off (π (d 0)) (π (d j))) ↔
        ((if i = 1 then 1 else 0) + (if j = i + 1 then 1 else 0) +
          (if j + 1 = m then 1 else 0)) % 2 = 1) := by
    intro i j h1 h2 h3
    have n1 : d 0 ≠ d i := fun e ↦ by have := hinj 0 (by omega) i (by omega) e; omega
    have n2 : d i ≠ d j := fun e ↦ by have := hinj i (by omega) j (by omega) e; omega
    have n3 : d 0 ≠ d j := fun e ↦ by have := hinj 0 (by omega) j (by omega) e; omega
    have t := Basic.tripleStatement n π hn (d 0) (d i) (d j) n1 n2 n3
    rw [Basic.count_triple π hn n1 n2 n3] at t
    have a1 : Agree π (d 0) (d i) ↔ i = 1 := (adj 0 i (by omega) (by omega)).trans (by omega)
    have a2 : Agree π (d i) (d j) ↔ j = i + 1 := (adj i j h2 h3).trans (by omega)
    have a3 : Agree π (d j) (d 0) ↔ j + 1 = m :=
      (Basic.agree_symm π hn _ _).trans ((adj 0 j (by omega) h3).trans (by omega))
    simp only [a1, a2, a3] at t
    rw [Nat.cast_lt, Nat.cast_lt, t]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h1 h2 h3 e
    have := hinj i (by omega) j h3 (off_inj (Nat.cast_injective e))
    omega
  · intro i j h1 h2 h3 e
    have := hinj i (by omega) j h3 (π.injective (off_inj (Nat.cast_injective e)))
    omega
  · intro i j h1 h2 h3
    refine (rule i j (by omega) h2 (by omega)).trans ?_
    split_ifs <;> simp <;> omega
  · intro j h1 h2
    refine (rule 1 j le_rfl (by omega) (by omega)).trans ?_
    split_ifs <;> simp <;> omega
  · intro i h1 h2
    refine (rule i (m - 1) (by omega) (by omega) (by omega)).trans ?_
    split_ifs <;> simp <;> omega
  · refine (rule 1 (m - 1) le_rfl (by omega) (by omega)).not.mpr ?_
    split_ifs <;> simp <;> omega

/-- **Section 3, "The length of `C`".** An induced odd cycle of the agreement graph has length at
most seven. -/
theorem longCycleStatement : LongCycleStatement := by
  intro n π hn m d hodd hd
  by_contra h
  exact (pos_of_cycle π hn (by omega) hd).false (by omega) hodd

end TriLong
end PfaffianPermutation
end GraphPuzzles
