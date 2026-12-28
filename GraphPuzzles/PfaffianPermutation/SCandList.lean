module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# The tests (T1)–(T3): lists

What the functions `turn`, `inOrder`, `someSup`, `alternates` and `mask` of the search compute.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SCand

open Search

/-- The list is `q, 1 - q, q, …`. -/
def Alt : ℕ → List ℕ → Prop
  | _, [] => True
  | q, c :: l => c = q ∧ Alt (1 - q) l

theorem alt_get : ∀ (l : List ℕ) (q : ℕ), q < 2 → Alt q l → ∀ (i : ℕ) (h : i < l.length),
    l[i] = (q + i) % 2
  | [], _, _, _, _, h => absurd h (by simp)
  | c :: l, q, hq, ha, 0, _ => by
    have := ha.1
    simp only [List.getElem_cons_zero]; omega
  | c :: l, q, hq, ha, i + 1, h => by
    have h' : i < l.length := by simpa using h
    have := alt_get l (1 - q) (by omega) ha.2 i h'
    simp only [List.getElem_cons_succ]; omega

theorem someSup_spec (test : List Pt → Bool) (P : ℕ → Pt) (d : ℕ → ℕ) :
    ∀ (l : List ℕ) (q : ℕ) (L : List Pt), q < 2 →
      someSup test q L (l.map fun i ↦ (P i, d i)) = true →
      ∃ M : List ℕ, M.Sublist l ∧ Alt q (M.map d) ∧ (M.length + q) % 2 = 1 ∧
        test ((M.map P).reverse ++ L) = true
  | [], _, _, _, h => by simp [someSup] at h
  | i :: l, q, L, hq, h => by
    simp only [List.map_cons, someSup, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, ⟨h2, h3⟩ | h3⟩ | h3
    · refine ⟨[i], by simp, by simp [Alt, h1], by simp [h2], by simpa using h3⟩
    · obtain ⟨M, m1, m2, m3, m4⟩ := someSup_spec test P d l (1 - q) _ (by omega) h3
      refine ⟨i :: M, m1.cons_cons i, ⟨h1, m2⟩, ?_, by simpa using m4⟩
      simp only [List.length_cons]; omega
    · obtain ⟨M, m1, m2, m3, m4⟩ := someSup_spec test P d l q L hq h3
      exact ⟨M, m1.cons i, m2, m3, m4⟩

theorem alternates_spec (S : ℕ) (e : ℕ → ℕ) : ∀ (l : List ℕ) (q : ℕ),
    alternates S q (l.map fun i ↦ (i, e i)) = true →
      Alt q ((l.filter fun i ↦ S.testBit i).map e)
  | [], _, _ => by simp [Alt]
  | i :: l, q, h => by
    by_cases hi : S.testBit i = true
    · simp only [List.map_cons, alternates, hi, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      rw [List.filter_cons_of_pos hi]
      exact ⟨h.1, alternates_spec S e l _ h.2⟩
    · simp only [List.map_cons, alternates, hi, Bool.false_eq_true, ↓reduceIte] at h
      rw [List.filter_cons_of_neg hi]
      exact alternates_spec S e l _ h

theorem testBit_mask (i : ℕ) : ∀ L : List Pt, (mask L).testBit i = true ↔ ∃ x ∈ L, x.lab = i
  | [] => by simp [mask]
  | x :: L => by
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, testBit_mask i L, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]

theorem filter_range (k i : ℕ) (h : i < k) (P : ℕ → Pt) (hP : ∀ j < k, (P j).lab = j) :
    ((List.range k).map P).filter (fun q ↦ q.lab == i) = [P i] := by
  have : ((List.range k).filter fun j ↦ j == i) = [i] := by
    rw [List.filter_beq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 h)]
    rfl
  rw [List.filter_map]
  have e : (List.range k).filter ((fun q : Pt ↦ q.lab == i) ∘ P)
      = (List.range k).filter fun j ↦ j == i :=
    List.filter_congr fun j hj ↦ by simp only [Function.comp, hP j (List.mem_range.1 hj)]
  rw [e, this]; rfl

theorem inOrder_eq (k : ℕ) (P : ℕ → Pt) (hP : ∀ j < k, (P j).lab = j) :
    ∀ l : List Gap, (∀ u ∈ l, u.lab < k) →
      inOrder ((List.range k).map P) l = (l.map Gap.lab).map P
  | [], _ => rfl
  | u :: l, h => by
    have ih := inOrder_eq k P hP l fun v hv ↦ h v (by simp [hv])
    unfold inOrder at ih ⊢
    rw [List.flatMap_cons, ih, filter_range k _ (h u (by simp)) P hP]
    rfl

theorem rowFits_sorted (n : ℕ) (F : ℕ → ℕ) : ∀ l : List Gap, RowFits n F l →
    (l.map Gap.lab).Pairwise fun i j ↦ F i < F j
  | [], _ => by simp
  | [u], _ => by simp
  | u :: v :: l, h => by
    have ih := rowFits_sorted n F (v :: l) h.2.2
    have h1 : F u.lab < F v.lab := h.1
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun j hj ↦ ?_, ih⟩
    rw [List.map_cons, List.pairwise_cons] at ih
    rw [List.map_cons, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact h1
    · exact h1.trans (ih.1 j hj)

theorem split_sorted (F : ℕ → ℕ) (t : ℕ) : ∀ l : List ℕ, (l.Pairwise fun i j ↦ F i < F j) →
    l = (l.filter fun i ↦ decide (F i < t)) ++ l.filter fun i ↦ !decide (F i < t)
  | [], _ => rfl
  | i :: l, h => by
    rw [List.pairwise_cons] at h
    have ih := split_sorted F t l h.2
    by_cases hi : F i < t
    · rw [List.filter_cons_of_pos (by simp [hi]), List.filter_cons_of_neg (by simp [hi]),
        List.cons_append, ← ih]
    · have hn : l.filter (fun i ↦ decide (F i < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have := h.1 j hj
        simp only [decide_eq_true_eq]; omega
      have hp : l.filter (fun i ↦ !decide (F i < t)) = l := by
        rw [hn, List.nil_append] at ih
        exact ih.symm
      rw [List.filter_cons_of_neg (by simp [hi]), List.filter_cons_of_pos (by simp [hi]), hn, hp]
      rfl

/-- The row of placed labels read from an unplaced label at the position `t`. -/
theorem turn_sorted (n : ℕ) (F D : ℕ → ℕ) (t k m : ℕ) (l : List ℕ) (hl : l.Perm (List.range k))
    (hs : l.Pairwise fun i j ↦ F i < F j) (hF : ∀ i < k, F i < n)
    (hD : ∀ i < k, D i = if t ≤ F i then F i - t else F i + n - t)
    (hm : m + 1 = ((Finset.range k).filter fun i ↦ F i < t).card) (ht : t < n) :
    (turn m l).Perm (List.range k) ∧ (turn m l).Pairwise fun i j ↦ D i < D j := by
  have hlen : (l.filter fun i ↦ decide (F i < t)).length = m + 1 := by
    rw [hm, (hl.filter _).length_eq]
    rfl
  have hsp := split_sorted F t l hs
  have hturn : turn m l
      = (l.filter fun i ↦ !decide (F i < t)) ++ l.filter fun i ↦ decide (F i < t) := by
    unfold turn
    conv_lhs => rw [hsp]
    rw [← hlen, List.drop_left, List.take_left]
  have hk : ∀ i ∈ l, i < k := fun i hi ↦ List.mem_range.1 (hl.mem_iff.1 hi)
  rw [hturn]
  constructor
  · refine List.Perm.trans List.perm_append_comm ?_
    rw [← hsp]; exact hl
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine (hs.filter _).imp_of_mem fun {i j} hi hj hij ↦ ?_
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hi hj
      rw [hD i (hk i hi.1), hD j (hk j hj.1)]
      split_ifs <;> omega
    · refine (hs.filter _).imp_of_mem fun {i j} hi hj hij ↦ ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hi hj
      rw [hD i (hk i hi.1), hD j (hk j hj.1)]
      split_ifs <;> omega
    · intro i hi j hj
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hi hj
      have := hF i (hk i hi.1)
      rw [hD i (hk i hi.1), hD j (hk j hj.1)]
      split_ifs <;> omega

theorem map_turn {α β : Type} (f : α → β) (m : ℕ) (l : List α) :
    turn m (l.map f) = (turn m l).map f := by
  simp only [turn, List.map_append, List.map_drop, List.map_take]

end SCand
end PfaffianPermutation
end GraphPuzzles
