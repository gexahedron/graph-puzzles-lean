module

public import GraphPuzzles.PfaffianPermutation.RecLenRow
public import GraphPuzzles.PfaffianPermutation.WinRowsMain
public import GraphPuzzles.PfaffianPermutation.WinExtMain

@[expose] public section

/-!
# Elementary intervals: gaps, dominoes and unoccupied gaps

Section 6 of *Graph Puzzles IV.8*. The length of a gap of a named copy is the sum of the lengths of
its elementary intervals, and the intervals inside dominoes and those of the unoccupied gaps have
length one. The three rules of the comparison are proved in `RecLenLex.lean`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace RecLen

open RemovableCircuits BergeFulkersonPermutation WinSpec Rec
open Win (Anchored rowB rowList Occurs MatesOn Describes point)

variable {n : ℕ}

theorem ivLen_eq (π : Equiv.Perm (Fin n)) (s : ℕ → Fin n) (P : Points) {r : ℕ} (hr : r < 2)
    (i : ℕ) : ivLen π s P (2 * i + r) = step (fun p ↦ slotOn π r (s p)) (P.on r) i := by
  have h1 : (2 * i + r) % 2 = r := by omega
  have h2 : (2 * i + r) / 2 = i := by omega
  simp only [ivLen, step, h1, h2]

/-- Both rows at once. -/
theorem row_describes {π : Equiv.Perm (Fin n)} {a b : Fin n} {s : ℕ → Fin n} {K : ℕ} {R : Rows}
    (hA : Describes a s K R.A) (hB : Describes b (fun p ↦ π (s p)) K R.B) {r : ℕ} (hr : r < 2) :
    ∃ L : List Slot, R.points.on r = L.map Slot.pt ∧
      Describes (if r = 0 then a else b) (fun p ↦ slotOn π r (s p)) K L := by
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · exact ⟨R.A, rfl, hA⟩
  · exact ⟨R.B, rfl, hB⟩

/-- The slots of a label in a variant. -/
theorem slotOn_var (π : Equiv.Perm (Fin n)) (swap rev : Bool) {r : ℕ} (hr : r < 2) (x : Fin n) :
    slotOn (varPerm π swap rev) r (varName π swap rev x) =
      if rev then (slotOn π (if swap then 1 - r else r) x).rev
      else slotOn π (if swap then 1 - r else r) x := by
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  all_goals cases swap <;> cases rev <;> simp [slotOn, varPerm, varName]

/-- The two anchors of a gap. -/
theorem gapLen_eq (π : Equiv.Perm (Fin n)) (f : Fin 9 → Fin n) {r j : ℕ} (hr : r < 2)
    (hj : j < 9) : ∃ e e' : Fin 9, gapEnds r j = (e.val, e'.val) ∧ e ≠ e' ∧
      gapLen π f (r, j) = off (slotOn π r (f e)) (slotOn π r (f e')) := by
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · refine ⟨Fin.ofNat 9 j, Fin.ofNat 9 (j + 1), ?_, ?_, rfl⟩
    all_goals revert hj; revert j; decide
  · refine ⟨rowB9b (Fin.ofNat 9 j), rowB9b (Fin.ofNat 9 (j + 1)), ?_, ?_, rfl⟩
    all_goals revert hj; revert j; decide

/-- Elementary intervals have positive length, and the length of a gap of a named copy is the sum
of the lengths of its elementary intervals. -/
theorem intervalStatement : IntervalStatement := by
  intro n π a b s K R hA hB hK
  constructor
  · intro u hu
    obtain ⟨L, hL, hD⟩ := row_describes hA hB (Nat.mod_lt u Nat.two_pos)
    have h1 := ivLen_eq π s R.points (Nat.mod_lt u Nat.two_pos) (u / 2)
    rw [Nat.div_add_mod] at h1
    rw [hL, row_length hD] at hu
    rw [h1, hL]
    exact step_pos hD hK hu
  · intro N hN hnd hlt r hr j hj
    obtain ⟨e, e', he, hne, hg⟩ := gapLen_eq (varPerm π N.swap N.rev) (copyMap (m := 8) π s N) hr hj
    have hr' : (if N.swap then 1 - r else r) < 2 := by split_ifs <;> omega
    have hmem : ∀ i : Fin 9, N.names.getD i.val 0 < K := fun i ↦ by
      rw [getD_lt (by omega)]
      exact hlt _ (List.getElem_mem _)
    have hd : N.names.getD e.val 0 ≠ N.names.getD e'.val 0 := by
      rw [getD_lt (by omega), getD_lt (by omega)]
      exact fun h ↦ hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
    rw [hg]
    simp only [copyMap, slotOn_var π N.swap N.rev hr, gapIntervals, he]
    generalize (if N.swap then 1 - r else r) = r' at hr'
    obtain ⟨L, hL, hD⟩ := row_describes hA hB hr'
    have hf : ivLen π s R.points ∘ (fun i ↦ 2 * i + r') =
        step (fun p ↦ slotOn π r' (s p)) (R.points.on r') :=
      funext fun i ↦ ivLen_eq π s R.points hr' i
    rw [List.map_map, hf, hL]
    cases N.rev
    · exact (sum_step hD hK (hmem e) (hmem e') hd).symm
    · simp only [↓reduceIte, off_rev]
      exact (sum_step hD hK (hmem e') (hmem e) hd.symm).symm

/-- The intervals inside dominoes, and those of the unoccupied gaps, have length one. -/
theorem unitsStatement : UnitsStatement := by
  intro n π f hA y c hO
  have h9 : rowList rowB9b = H9b := by decide
  obtain ⟨h1, h2⟩ := WinRows.rowsStatement n 8 π f rowB9b hA y c hO
  rw [h9] at h1 h2
  have hK : 2 ≤ 8 + 1 + c.types.length := by omega
  constructor
  · intro r hr i hi j hj hm
    obtain ⟨L, hL, hD⟩ := row_describes h1 h2 hr
    have hp : ∀ x, point f y (9 + x) = y x := fun x ↦ by
      have h3 : ¬ 9 + x < 8 + 1 := by omega
      simp only [point, h3, ↓reduceDIte, Nat.reduceAdd, Nat.add_sub_cancel_left]
    have key : ∀ x z, x < c.types.length → z < c.types.length →
        (if r = 0 then MateA f (y x) (y z) else MateB π f rowB9b (y x) (y z)) →
        step (fun p ↦ slotOn π r (point f y p)) (L.map Slot.pt)
          (min ((L.map Slot.pt).idxOf (9 + x)) ((L.map Slot.pt).idxOf (9 + z))) = 1 := by
      intro x z hx hz hxz
      refine step_domino hD hK (by omega) (by omega) ?_
      simp only [hp]
      by_cases h0 : r = 0
      · simp only [h0, ↓reduceIte, slotOn] at hxz ⊢
        exact WinExt.mate_off hA.two_le hA.reads.1 hxz
      · simp only [h0, ↓reduceIte, slotOn] at hxz ⊢
        exact WinExt.mate_off (h := rowB π f rowB9b) hA.two_le hA.reads.2 hxz
    rw [dominoUnit, ivLen_eq _ _ _ hr, hL]
    have hm' : (if r = 0 then MateA f (y i) (y j) else MateB π f rowB9b (y i) (y j)) ∨
        (if r = 0 then MateA f (y j) (y i) else MateB π f rowB9b (y j) (y i)) := by
      unfold MatesOn at hm
      split_ifs at hm ⊢ <;> exact hm
    rcases hm' with hm' | hm'
    · exact key i j hi hj hm'
    · rw [min_comm]
      exact key j i hj hi hm'
  · intro r hr j hj hg u hu
    obtain ⟨L, hL, hD⟩ := row_describes h1 h2 hr
    obtain ⟨e, e', he, -, hl⟩ := gapLen_eq π f hr hj
    have hp : ∀ i : Fin 9, point f y i.val = f i := fun i ↦ by
      simp only [point, Nat.reduceAdd, i.isLt, ↓reduceDIte, Fin.eta]
    simp only [emptyUnits, List.map_cons, List.map_nil, List.mem_singleton, he] at hu
    rw [hu, ivLen_eq _ _ _ hr, hL]
    refine step_unit hD hK (q := e'.val) (by omega) (by omega) ?_
    simp only [hp]
    rw [← hl, hg]

/-- The three rules of the comparison of lengths. -/
theorem lexStatement : LexStatement := lex_rules

end RecLen
end PfaffianPermutation
end GraphPuzzles
