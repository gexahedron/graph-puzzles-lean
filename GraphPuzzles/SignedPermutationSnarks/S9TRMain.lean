module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Lemma 9.8: a successful test at a label gives a flow

The values `h_j(c_j)` on `C_A` and `3 - 2 c'_j` on `C_B`, where `c`, `c'` are the bits of a perfect
matching on the two paths, satisfy the balance system of Lemma 9.3.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9TR

variable {ι : Type} [DecidableEq ι]

/-! ## Positions in a cyclic order cut at a label -/

/-- The row `l` rotated to start at `r` is `r` followed by `labelsAfter l r`. -/
theorem cons_labelsAfter {l : List ι} {r : ι} (hr : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hlt := List.idxOf_lt_length_iff.mpr hr
  rw [labelsAfter, List.rotate_eq_drop_append_take hlt.le, List.drop_eq_getElem_cons hlt]
  simp

theorem length_labelsAfter {l : List ι} {r : ι} (hr : r ∈ l) :
    (labelsAfter l r).length + 1 = l.length := by
  have := congrArg List.length (cons_labelsAfter hr)
  simpa using this

/-- The position of `i` in the cyclic order `l`, counted from `r`. -/
def pos (l : List ι) (r i : ι) : ℕ := (r :: labelsAfter l r).idxOf i

theorem pos_self (l : List ι) (r : ι) : pos l r r = 0 := by simp [pos]

theorem pos_of_ne (l : List ι) {r i : ι} (h : i ≠ r) :
    pos l r i = (labelsAfter l r).idxOf i + 1 := by
  simp [pos, List.idxOf_cons_ne _ h.symm]

theorem mem_labelsAfter {l : List ι} {r i : ι} (hr : r ∈ l) (hi : i ∈ l) (h : i ≠ r) :
    i ∈ labelsAfter l r := by
  have : i ∈ r :: labelsAfter l r := by
    rw [cons_labelsAfter hr]; exact List.mem_rotate.mpr hi
  simpa [h] using this

/-- The position of the preceding label. -/
theorem pos_cycPrev {l : List ι} (hl : l.Nodup) {r i : ι} (hr : r ∈ l) (hi : i ∈ l) :
    pos l r (cycPrev l i) = (pos l r i + (l.length - 1)) % l.length := by
  have hk := List.idxOf_lt_length_iff.mpr hr
  have hx := List.idxOf_lt_length_iff.mpr hi
  have hm : (l.idxOf i + l.length - 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hc : cycPrev l i = l[(l.idxOf i + l.length - 1) % l.length] := by
    rw [cycPrev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hci : l.idxOf (cycPrev l i) = (l.idxOf i + l.length - 1) % l.length := by
    rw [hc]; exact hl.idxOf_getElem _ hm
  have hcm : cycPrev l i ∈ l := by rw [hc]; exact List.getElem_mem hm
  rw [pos, pos, cons_labelsAfter hr, idxOf_rotate hl hcm hk.le, idxOf_rotate hl hi hk.le, hci,
    Nat.add_sub_assoc hk.le, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem pos_cycPrev_self {l : List ι} (hl : l.Nodup) {r : ι} (hr : r ∈ l) :
    pos l r (cycPrev l r) = (labelsAfter l r).length := by
  have h := length_labelsAfter hr
  rw [pos_cycPrev hl hr hr, pos_self, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pos_cycPrev_of_ne {l : List ι} (hl : l.Nodup) {r i : ι} (hr : r ∈ l) (hi : i ∈ l)
    (h : i ≠ r) : pos l r (cycPrev l i) = (labelsAfter l r).idxOf i := by
  have h1 := length_labelsAfter hr
  have h2 := List.idxOf_lt_length_iff.mpr (mem_labelsAfter hr hi h)
  rw [pos_cycPrev hl hr hi, pos_of_ne l h,
    show (labelsAfter l r).idxOf i + 1 + (l.length - 1) =
      (labelsAfter l r).idxOf i + l.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-! ## The values -/

/-- The contribution `3 - 2c`. -/
def gg (c : Bool) : ZMod 5 := if c then 1 else 3

theorem gg_ne (c : Bool) : gg c ≠ 0 := by revert c; decide

theorem hh_ne (j : ℕ) (c : Bool) : hh j c ≠ 0 := by
  rcases neg_one_pow_eq_or (ZMod 5) j with h | h <;> rw [hh, h] <;> revert c <;> decide

theorem hh_step_ne (j : ℕ) {c c' : Bool} (h : ¬ (c = true ∧ c' = true)) :
    hh (j + 1) c' ≠ hh j c := by
  rw [hh, hh, pow_succ]
  rcases neg_one_pow_eq_or (ZMod 5) j with e | e <;> rw [e] <;> revert c c' <;> decide

/-- The balance equation at a label of position `j + 1`. -/
theorem balance_step (j : ℕ) {c c' g g' R : Bool} (h : ¬ (c = true ∧ c' = true))
    (hg : ¬ (g = true ∧ g' = true))
    (ht : ((c != c') != (g != g')) = decide (Odd (j + 1 + R.toNat))) :
    gg g' + gg g = (if R then 1 else -1) * (hh (j + 1) c' - hh j c) := by
  rw [hh, hh, pow_succ]
  rcases Nat.even_or_odd j with hj | hj
  · have hd : decide (Odd (j + 1 + R.toNat)) = !R := by
      cases R <;> simp [hj, parity_simps]
    rw [hd] at ht
    rw [hj.neg_one_pow]
    clear hd hj
    revert c c' g g' R; decide
  · have hd : decide (Odd (j + 1 + R.toNat)) = R := by
      cases R <;> simp [Nat.not_even_iff_odd.mpr hj, parity_simps]
    rw [hd] at ht
    rw [hj.neg_one_pow]
    clear hd hj
    revert c c' g g' R; decide

/-! ## Lemma 9.8 -/

/-- **Lemma 9.8.** -/
theorem s9TestRStatement (hBal : S9BalanceStatement) (hBits : S9MatchBitsStatement)
    (hGood : S9TestGoodStatement) : S9TestRStatement := by
  intro ι _ T d r hodd h5 hr hR ⟨hnc, f, hf⟩
  have hG := ((hGood ι T hodd h5).1 d r hr hR).1
  obtain ⟨hA, hE, -, ht, -, -⟩ := hBits ι (T.testR d r) f hG.toValid hnc hf
  refine (hBal ι T d true hodd (by omega)).mpr ?_
  have hPn : (dirRow d T.α).Nodup := by
    cases d
    · exact List.nodup_reverse.mpr T.nodup
    · exact T.nodup
  have hPm : ∀ i, i ∈ dirRow d T.α ↔ i ∈ T.α := by intro i; cases d <;> simp [dirRow]
  have hPl : (dirRow d T.α).length = T.len := by cases d <;> simp [dirRow, Strip.len]
  have hBn : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hBm : ∀ i, i ∈ T.β ↔ i ∈ T.α := fun i ↦ T.perm.mem_iff.symm
  have hBl : T.β.length = T.len := T.perm.length_eq.symm
  have hrP := (hPm r).mpr hr
  have hrB := (hBm r).mpr hr
  have hlA := length_labelsAfter hrP
  have hlB := length_labelsAfter hrB
  have hn : Even (labelsAfter (dirRow d T.α) r).length := by
    rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  -- the prescribed bits
  have a0 : (T.testR d r).bitA f 0 = true := by
    simp [TestGraph.bitA, TestGraph.pathBit, Strip.testR]
  have a1 : (T.testR d r).bitA f (labelsAfter (dirRow d T.α) r).length = false := by
    have : (labelsAfter (dirRow d T.α) r).length ≠ 0 := by omega
    simp only [TestGraph.bitA, TestGraph.pathBit, Strip.testR, this, ↓reduceIte,
      Bool.false_eq_true]
  have e0 : (T.testR d r).bitE f 0 = true := by
    simp [TestGraph.bitE, TestGraph.pathBit, Strip.testR]
  have e1 : (T.testR d r).bitE f (labelsAfter T.β r).length = true := by
    have : (labelsAfter T.β r).length ≠ 0 := by omega
    simp only [TestGraph.bitE, TestGraph.pathBit, Strip.testR, this, ↓reduceIte]
  change ∃ φ ψ, IsBalance (dirRow d T.α) T.β T.bitR φ ψ
  refine ⟨fun i ↦ hh (pos (dirRow d T.α) r i) ((T.testR d r).bitA f (pos (dirRow d T.α) r i)),
    fun i ↦ gg ((T.testR d r).bitE f (pos T.β r i)), fun i hi ↦
      ⟨hh_ne _ _, gg_ne _, ?_⟩⟩
  have hiB := (hBm i).mpr ((hPm i).mp hi)
  by_cases h : i = r
  · subst h
    simp only [pos_self, pos_cycPrev_self hPn hrP, pos_cycPrev_self hBn hrB, a0, a1, e0, e1, hR,
      hh, hn.neg_one_pow, pow_zero]
    decide
  · have hiA := mem_labelsAfter hrP hi h
    have hiE := mem_labelsAfter hrB hiB h
    simp only [pos_of_ne _ h, pos_cycPrev_of_ne hPn hrP hi h, pos_cycPrev_of_ne hBn hrB hiB h]
    have h1 := hA _ (List.idxOf_lt_length_iff.mpr hiA)
    have h2 := hE _ (List.idxOf_lt_length_iff.mpr hiE)
    exact ⟨hh_step_ne _ h1, balance_step _ h1 h2 (ht i hiE)⟩

end S9TR
end SignedPermutationSnarks
end GraphPuzzles
