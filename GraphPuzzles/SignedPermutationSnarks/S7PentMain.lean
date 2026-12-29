module

public import GraphPuzzles.SignedPermutationSnarks.S7Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The exceptional display with a block in front (Lemma 7.4 of *Graph Puzzles V.8*)

* `isCS_append`: a current system on the strip of an initial block is continued over the
  remaining labels.
* `s7ArrayStatement`: the rows of (7.1) and (7.2) satisfy the conditions of the paper.
* `s7PentOddStatement`, `s7PentEvenStatement`: Lemma 7.4 (a) and (b).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Pent

/-! ## The arrays -/

theorem oddRows : ∀ r, S7OddRow (s7OddQ r) (s7OddX r) (s7OddY r) := by
  unfold S7OddRow
  decide +kernel

theorem evenRowsPlus : ∀ j, S7EvenRow j (s7QPlus j) (s7PlusX j) (s7PlusY j) := by
  unfold S7EvenRow
  decide +kernel

theorem evenRowsMinus : ∀ j, S7EvenRow j (s7QMinus j) (s7MinusX j) (s7MinusY j) := by
  unfold S7EvenRow
  decide +kernel

/-- The rows of the arrays (7.1) and (7.2) satisfy the conditions checked in the paper. -/
theorem s7ArrayStatement : S7ArrayStatement :=
  ⟨oddRows, fun j ↦ ⟨evenRowsPlus j, evenRowsMinus j⟩⟩

/-! ## Continuation of a current system -/

variable {ι : Type} [DecidableEq ι]

/-- The sequence `x 0, …, x m, X 1, X 2, …`. -/
def glue (m : ℕ) (x X : ℕ → ZMod 5) (j : ℕ) : ZMod 5 := if j ≤ m then x j else X (j - m)

theorem glue_of_le {m : ℕ} {x X : ℕ → ZMod 5} {j : ℕ} (h : j ≤ m) : glue m x X j = x j := by
  simp only [glue, h, ↓reduceIte]

theorem glue_add {m : ℕ} {x X : ℕ → ZMod 5} (h : x m = X 0) (k : ℕ) :
    glue m x X (m + k) = X k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [glue] using h
  · have : ¬ m + k ≤ m := by omega
    simp only [glue, this, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Let the labels of `A` occupy the first places of both rows. A current system on their strip
that ends in `X 0`, `Y 0` is continued by `X` and `Y` if the ratios of the other labels fit. -/
theorem isCS_append (T : Strip ι) {A B C D : List ι} (hAB : A.toFinset = B.toFinset)
    (hα : T.α = A ++ C) (hβ : T.β = B ++ D) {x y X Y : ℕ → ZMod 5}
    (h : (T.restrict A.toFinset).IsCS x y)
    (hx : x (T.restrict A.toFinset).len = X 0) (hy : y (T.restrict A.toFinset).len = Y 0)
    (hX : ∀ k, k ≤ C.length → X k ≠ 0) (hY : ∀ k, k ≤ C.length → Y k ≠ 0)
    (hC : ∀ i ∈ C, ∃ k l, C[k]? = some i ∧ D[l]? = some i ∧
      Y (l + 1) - Y l = sg (T.ρ i) * (X (k + 1) - X k) ∧ X (k + 1) ≠ X k) :
    (T.restrict A.toFinset).len + C.length = T.len ∧
      T.IsCS (glue (T.restrict A.toFinset).len x X) (glue (T.restrict A.toFinset).len y Y) := by
  have hnA : (A ++ C).Nodup := hα ▸ T.nodup
  have hnB : (B ++ D).Nodup := hβ ▸ T.perm.nodup_iff.mp T.nodup
  have hdA := (List.nodup_append'.mp hnA).2.2
  have hdB := (List.nodup_append'.mp hnB).2.2
  have hmem : ∀ i, i ∈ A ↔ i ∈ B := fun i ↦ by
    rw [← List.mem_toFinset, hAB, List.mem_toFinset]
  have hrα : (T.restrict A.toFinset).α = A := by
    rw [Strip.restrict_α, hα, List.filter_append, List.filter_eq_self.mpr (by simp),
      List.filter_eq_nil_iff.mpr (fun i hi ↦ by simpa using fun h' ↦ hdA h' hi), List.append_nil]
  have hrβ : (T.restrict A.toFinset).β = B := by
    rw [Strip.restrict_β, hβ, List.filter_append,
      List.filter_eq_self.mpr (fun i hi ↦ by simpa using (hmem i).mpr hi),
      List.filter_eq_nil_iff.mpr (fun i hi ↦ by simpa using fun h' ↦ hdB ((hmem i).mp h') hi),
      List.append_nil]
  have hlA : (T.restrict A.toFinset).len = A.length := by rw [Strip.len, hrα]
  have hlB : B.length = A.length := by
    rw [← hrα, ← hrβ]; exact (T.restrict A.toFinset).perm.length_eq.symm
  have hlen : A.length + C.length = T.len := by rw [Strip.len, hα, List.length_append]
  rw [hlA] at hx hy ⊢
  refine ⟨hlen, ?_⟩
  have hsplit : ∀ j, j ≤ T.len → j ≤ A.length ∨ ∃ k, k ≤ C.length ∧ j = A.length + k := by
    intro j hj
    rcases Nat.le_total j A.length with h' | h'
    · exact .inl h'
    · exact .inr ⟨j - A.length, by omega, by omega⟩
  -- the two kinds of labels
  have hold : ∀ i ∈ A, T.rkA i = (T.restrict A.toFinset).rkA i ∧
      T.rkB i = (T.restrict A.toFinset).rkB i ∧ T.rkA i + 1 ≤ A.length ∧
      T.rkB i + 1 ≤ A.length := by
    intro i hi
    have hi' := (hmem i).mp hi
    have h1 := List.idxOf_lt_length_iff.mpr hi
    have h2 := List.idxOf_lt_length_iff.mpr hi'
    simp only [Strip.rkA, Strip.rkB, hrα, hrβ, hα, hβ, List.idxOf_append_of_mem hi,
      List.idxOf_append_of_mem hi', true_and]
    omega
  have hnew : ∀ i ∈ C, ∃ k l, T.rkA i = A.length + k ∧ T.rkB i = A.length + l ∧
      Y (l + 1) - Y l = sg (T.ρ i) * (X (k + 1) - X k) ∧ X (k + 1) ≠ X k := by
    intro i hi
    obtain ⟨k, l, hk, hl, h1, h2⟩ := hC i hi
    refine ⟨k, l, T.rkA_eq_of_getElem? ?_, T.rkB_eq_of_getElem? ?_, h1, h2⟩
    · rw [hα, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hk]
    · rw [hβ, ← hlB, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hl]
  have hcase : ∀ i ∈ T.α, i ∈ A ∨ i ∈ C := fun i hi ↦ by
    rwa [hα, List.mem_append] at hi
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rcases hsplit j hj with h' | ⟨k, hk, rfl⟩
    · rw [glue_of_le h']; exact h.x_ne j (hlA ▸ h')
    · rw [glue_add hx]; exact hX k hk
  · rcases hsplit j hj with h' | ⟨k, hk, rfl⟩
    · rw [glue_of_le h']; exact h.y_ne j (hlA ▸ h')
    · rw [glue_add hy]; exact hY k hk
  · rcases hcase i hi with h' | h'
    · obtain ⟨h1, h2, h3, h4⟩ := hold i h'
      rw [glue_of_le h3, glue_of_le h4, glue_of_le (by omega), glue_of_le (by omega), h1, h2]
      exact h.ratio i (by rwa [hrα])
    · obtain ⟨k, l, h1, h2, h3, -⟩ := hnew i h'
      rw [h1, h2, Nat.add_assoc, Nat.add_assoc, glue_add hx, glue_add hx, glue_add hy,
        glue_add hy]
      exact h3
  · rcases hcase i hi with h' | h'
    · obtain ⟨h1, -, h3, -⟩ := hold i h'
      rw [glue_of_le h3, glue_of_le (by omega), h1]
      exact h.step i (by rwa [hrα])
    · obtain ⟨k, l, h1, -, -, h4⟩ := hnew i h'
      rw [h1, Nat.add_assoc, glue_add hx, glue_add hx]
      exact h4

/-- The form of `isCS_append` for `Extends` and `Closed`. -/
theorem closed_append (T : Strip ι) {A B C D : List ι} (hAB : A.toFinset = B.toFinset)
    (hα : T.α = A ++ C) (hβ : T.β = B ++ D) {a b : ZMod 5} {X Y : ℕ → ZMod 5}
    (h : (T.restrict A.toFinset).Extends a (X 0) b (Y 0))
    (hX : ∀ k, k ≤ C.length → X k ≠ 0) (hY : ∀ k, k ≤ C.length → Y k ≠ 0)
    (hC : ∀ i ∈ C, ∃ k l, C[k]? = some i ∧ D[l]? = some i ∧
      Y (l + 1) - Y l = sg (T.ρ i) * (X (k + 1) - X k) ∧ X (k + 1) ≠ X k)
    (ha : a = X C.length) (hb : b = -Y C.length) : T.Closed 1 (-1) := by
  obtain ⟨x, y, hxy, hx0, hx, hy0, hy⟩ := h
  obtain ⟨hlen, hcs⟩ := isCS_append T hAB hα hβ hxy hx hy hX hY hC
  refine ⟨_, _, hcs, ?_, ?_⟩
  · rw [← hlen, glue_add hx, glue_of_le (Nat.zero_le _), hx0, ha]
    simp [sg]
  · rw [← hlen, glue_add hy, glue_of_le (Nat.zero_le _), hy0, hb]
    simp [sg]

/-! ## Lemma 7.4 (a) -/

theorem sg_one_mul (d : ZMod 5) : sg 1 * d = d := by simp [sg]

theorem sg_neg_one_mul (d : ZMod 5) : sg (-1) * d = -d := by simp [sg]

/-- A sequence of five entries, continued periodically. -/
def ext5 (X : Fin 5 → ZMod 5) (k : ℕ) : ZMod 5 := X (Fin.ofNat 5 k)

/-- **Lemma 7.4 (a).** -/
theorem s7PentOddStatement : S7PentOddStatement := by
  intro ι _ T A B c hAB hα hβ h1 h2 h3 h4 ⟨r, hr⟩
  obtain ⟨hne, q0, q1, q2, q3, e1, e2, e3, e4, n1, n2, n3, n4⟩ := oddRows r
  generalize s7OddX r = X at *
  generalize s7OddY r = Y at *
  rw [q0, q1, q2, q3] at hr
  have k1 : X 2 ≠ X 1 := fun h ↦ n1 (sub_eq_zero.mp (by rw [e1, h, sub_self, neg_zero]))
  have k2 : X 4 ≠ X 3 := fun h ↦ n2 (sub_eq_zero.mp (by rw [e2, h, sub_self]))
  have k3 : X 1 ≠ X 0 := fun h ↦ n3 (sub_eq_zero.mp (by rw [e3, h, sub_self, neg_zero]))
  have k4 : X 3 ≠ X 2 := fun h ↦ n4 (sub_eq_zero.mp (by rw [e4, h, sub_self]))
  refine closed_append T hAB hα hβ (X := ext5 X) (Y := ext5 Y) hr
    (fun k _ ↦ (hne _).1) (fun k _ ↦ (hne _).2) ?_ rfl rfl
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · refine ⟨0, 2, rfl, rfl, ?_, k3⟩
    rw [h1, sg_neg_one_mul]; exact e3
  · refine ⟨1, 0, rfl, rfl, ?_, k1⟩
    rw [h2, sg_neg_one_mul]; exact e1
  · refine ⟨2, 3, rfl, rfl, ?_, k4⟩
    rw [h3, sg_one_mul]; exact e4
  · refine ⟨3, 1, rfl, rfl, ?_, k2⟩
    rw [h4, sg_one_mul]; exact e2

/-! ## Lemma 7.4 (b) -/

/-- The sequence `a, X 0, …, X 4`. -/
def cons5 (a : ZMod 5) (X : Fin 5 → ZMod 5) (k : ℕ) : ZMod 5 :=
  if k = 0 then a else X (Fin.ofNat 5 (k - 1))

theorem cons5_ne {a : ZMod 5} {X : Fin 5 → ZMod 5} (ha : a ≠ 0) (hX : ∀ i, X i ≠ 0) (k : ℕ) :
    cons5 a X k ≠ 0 := by
  unfold cons5
  split_ifs
  exacts [ha, hX _]

theorem cons5_delta (X : Fin 5 → ZMod 5) (i : Fin 5) :
    cons5 2 X (i.val + 1) - cons5 2 X i.val = s7Delta X i := by
  fin_cases i <;> rfl

/-- Lemma 7.4 (b) for one row of the array (7.2). -/
theorem closed_of_evenRow (T : Strip ι) {A B : List ι} (c : Fin 5 → ι) (j : Fin 5)
    (hAB : A.toFinset = B.toFinset) (hα : T.α = A ++ [c 0, c 1, c 2, c 3, c 4])
    (hβ : T.β = B ++ [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j])
    (h0 : T.ρ (c j) = 1) (h1 : T.ρ (c (j + 1)) = 1) (h2 : T.ρ (c (j + 2)) = 1)
    (h3 : T.ρ (c (j + 3)) = -1) (h4 : T.ρ (c (j + 4)) = -1) {Q : Fin 4 → ZMod 5}
    {X Y : Fin 5 → ZMod 5} (hrow : S7EvenRow j Q X Y)
    (hE : (T.restrict A.toFinset).Extends (Q 0) (Q 1) (Q 2) (Q 3)) : T.Closed 1 (-1) := by
  obtain ⟨hne, -, q1, x4, y4, e0, e1, e2, e3, e4, hd⟩ := hrow
  have hq3 := hE.ne_zero.2.2.2
  rw [q1] at hE
  have hget : ∀ i : Fin 5, [c 0, c 1, c 2, c 3, c 4][i.val]? = some (c i) := by
    intro i; fin_cases i <;> rfl
  have hstep : ∀ i : Fin 5, cons5 2 X (i.val + 1) ≠ cons5 2 X i.val := fun i h ↦
    hd i (by rw [← cons5_delta, h, sub_self])
  have hperm : ∀ i : Fin 5, i = j + 2 ∨ i = j + 4 ∨ i = j + 1 ∨ i = j + 3 ∨ i = j := by
    clear * -; revert j; decide
  refine closed_append T hAB hα hβ (X := cons5 2 X) (Y := cons5 (Q 3) Y) hE
    (fun k _ ↦ cons5_ne (by decide) (fun i ↦ (hne i).1) k)
    (fun k _ ↦ cons5_ne hq3 (fun i ↦ (hne i).2) k) ?_ x4.symm (by
      change Q 2 = -Y 4
      rw [y4, neg_neg])
  intro i hi
  obtain ⟨i, rfl⟩ : ∃ i', i = c i' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h | h <;> exact ⟨_, h⟩
  rcases hperm i with rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, 0, hget _, rfl, ?_, hstep _⟩
    rw [cons5_delta, h2, sg_one_mul]; exact e0
  · refine ⟨_, 1, hget _, rfl, ?_, hstep _⟩
    rw [cons5_delta, h4, sg_neg_one_mul]; exact e1
  · refine ⟨_, 2, hget _, rfl, ?_, hstep _⟩
    rw [cons5_delta, h1, sg_one_mul]; exact e2
  · refine ⟨_, 3, hget _, rfl, ?_, hstep _⟩
    rw [cons5_delta, h3, sg_neg_one_mul]; exact e3
  · refine ⟨_, 4, hget _, rfl, ?_, hstep _⟩
    rw [cons5_delta, h0, sg_one_mul]; exact e4

/-- **Lemma 7.4 (b).** -/
theorem s7PentEvenStatement : S7PentEvenStatement := by
  intro ι _ T A B c j hAB hα hβ h0 h1 h2 h3 h4 h
  rcases h with h | h
  · exact closed_of_evenRow T c j hAB hα hβ h0 h1 h2 h3 h4 (evenRowsPlus j) h
  · exact closed_of_evenRow T c j hAB hα hβ h0 h1 h2 h3 h4 (evenRowsMinus j) h

end S7Pent
end SignedPermutationSnarks
end GraphPuzzles
