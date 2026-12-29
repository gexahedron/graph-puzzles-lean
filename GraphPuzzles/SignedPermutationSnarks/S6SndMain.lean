module

public import GraphPuzzles.SignedPermutationSnarks.S6SndRow

@[expose] public section

/-!
# The second test of Lemma 6.7

The test omits the last label `t` of both rows and the label `q` before it in the second row.
Its boundary is `(3, 4; 3, 4)`, it is balanced, and its budget is `K = 3`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Snd

variable {ι : Type} [DecidableEq ι]

/-- The value `(-1)^(j+1) (2 + 2b)`. -/
def val (j : ℕ) (b : Bool) : ZMod 5 := (-1) ^ (j + 1) * (2 + 2 * if b then 1 else 0)

theorem val_even {j : ℕ} (hj : j % 2 = 0) (b : Bool) : val j b = if b then 1 else 3 := by
  have : (-1 : ZMod 5) ^ (j + 1) = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
  rw [val, this]
  cases b <;> decide

theorem val_odd {j : ℕ} (hj : j % 2 = 1) (b : Bool) : val j b = if b then 4 else 2 := by
  have : (-1 : ZMod 5) ^ (j + 1) = 1 := Even.neg_one_pow (by rw [Nat.even_iff]; omega)
  rw [val, this]
  cases b <;> decide

theorem val_ne (j : ℕ) (b : Bool) : val j b ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one j with e | e
  · rw [val_even e]; cases b <;> decide
  · rw [val_odd e]; cases b <;> decide

/-- The bits of the first row. -/
def bitA (p g : ℕ) : Bool := decide ((g = p ∧ p % 2 = 1) ∨ (g = p + 1 ∧ p % 2 = 0))

/-- The second test: `m` is the length of the strip. -/
def test (t q : ι) (p m : ℕ) : S6Test ι where
  om := {t, q}
  dA := true
  dB := true
  curA g := if g = m then 4 else val (if g ≤ p then g else g - 1) (bitA p g)
  curB g := if g = 0 then 3 else if g + 1 = m then 1 else 4
  bitA := bitA p
  bitB g := decide (g + 2 = m)

theorem s6SecondTestStatement (hTest : S6TestStatement) (hHall : S6HallStatement)
    (hPortion : S6PortionStatement) : S6SecondTestStatement := by
  intro ι _ T s t q p hone hodd h5 hts hqs hαt hβt hβq hαq hp hpm
  have hlenA : T.α.length = T.len := rfl
  have hlenB : T.β.length = T.len := T.perm.length_eq.symm
  have hoddm := Nat.odd_iff.mp hodd
  set E : S6Test ι := test t q p T.len with hE
  have hA : ShapeA (E.rowA T) p T.len := by
    refine ⟨hlenA, hodd, hp, hpm, rfl, fun j ↦ ?_, fun _ ↦ rfl⟩
    rw [ord_eq (E.rowA T) T.nodup rfl hαt hαq, decide_eq_decide]
    change j < T.len ∧ _ ↔ _
    omega
  have hB : ShapeB (E.rowB T) T.len := by
    refine ⟨hlenB, hodd, h5, rfl, fun j ↦ ?_, fun _ ↦ rfl⟩
    rw [ord_eq (E.rowB T) (T.perm.nodup_iff.mp T.nodup) rfl hβt hβq, decide_eq_decide]
    change j < T.β.length ∧ _ ↔ _
    omega
  have hcurA : ∀ g, g < T.len →
      E.curA g = val (if g ≤ p then g else g - 1) (bitA p g) := by
    intro g hg
    have : g ≠ T.len := by omega
    simp [hE, test, this]
  have hcurAm : E.curA T.len = 4 := by simp [hE, test]
  have hcurA0 : E.curA 0 = 3 := by
    rw [hcurA 0 (by omega), show bitA p 0 = false from hA.bit_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    exact val_even rfl false
  have hcurA1 : E.curA (T.len - 1) = 2 := by
    rw [hcurA _ (by omega), show bitA p (T.len - 1) = false from hA.bit_last, val_odd]
    · rfl
    · split_ifs <;> omega
  have hcurAp : E.curA (p + 1) - E.curA p = -2 := by
    rw [hcurA _ (by omega), hcurA p (by omega),
      show bitA p p = decide (p % 2 = 1) from hA.bit_p,
      show bitA p (p + 1) = decide (p % 2 = 0) from hA.bit_succ]
    simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self, Nat.add_sub_cancel]
    rcases Nat.mod_two_eq_zero_or_one p with e | e
    · rw [val_even e, val_even e]; simp only [e]; decide
    · rw [val_odd e, val_odd e]; simp only [e]; decide
  have hcurB0 : E.curB 0 = 3 := by simp [hE, test]
  have hcurB2 : E.curB (T.len - 2) = 4 := by
    have h1 : T.len - 2 ≠ 0 := by omega
    have h2 : T.len - 2 + 1 ≠ T.len := by omega
    simp only [hE, test, h1, h2, ↓reduceIte]
  have hcurB1 : E.curB (T.len - 1) = 1 := by
    have h1 : T.len - 1 ≠ 0 := by omega
    have h2 : T.len - 1 + 1 = T.len := by omega
    simp only [hE, test, h1, h2, ↓reduceIte]
  have hcurBm : E.curB T.len = 4 := by
    have h1 : T.len ≠ 0 := by omega
    simp [hE, test, h1]
  have hvalid : E.Valid T s := by
    refine ⟨?_, ?_, hA.valid s ?_ ?_, hB.valid s ?_ ?_ ?_, ?_⟩
    · change s ∉ ({t, q} : Finset ι)
      simp [hts.symm, hqs.symm]
    · have htq : t ≠ q := by
        rintro rfl
        have h1 := T.rkA_eq_of_getElem? hαt
        have h2 := T.rkA_eq_of_getElem? hαq
        omega
      change Odd (T.labels \ {t, q}).card
      rw [Finset.card_sdiff_of_subset, Strip.card_labels, Finset.card_pair htq, Nat.odd_iff]
      · omega
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Strip.mem_labels]
        rcases hi with rfl | rfl
        · exact T.mem_of_getElem?_α hαt
        · exact T.mem_of_getElem?_α hαq
    · intro g hg
      change E.curA g ≠ 0
      rcases hg.lt_or_eq with h | rfl
      · rw [hcurA g h]; exact val_ne _ _
      · rw [hcurAm]; decide
    · intro g hg
      rw [hA.idx g hg]
      exact hcurA g hg
    · intro g _
      change (if g = 0 then 3 else if g + 1 = T.len then 1 else 4 : ZMod 5) ≠ 0
      split_ifs <;> decide
    · exact hcurB0.trans (val_even (j := 0) rfl false).symm
    · exact hcurB2.trans (val_odd (j := T.len - 2) (by omega) true).symm
    · intro i _ hi
      have hi' : i = t ∨ i = q := by
        have : i ∈ ({t, q} : Finset ι) := hi
        simpa using this
      rcases hi' with rfl | rfl
      · rw [T.rkA_eq_of_getElem? hαt, T.rkB_eq_of_getElem? hβt,
          show T.len - 1 + 1 = T.len by omega, hcurAm, hcurA1, hcurBm, hcurB1]
        decide
      · rw [T.rkA_eq_of_getElem? hαq, T.rkB_eq_of_getElem? hβq,
          show T.len - 2 + 1 = T.len - 1 by omega, hcurAp, hcurB1, hcurB2]
        refine ⟨fun h ↦ ?_, by decide⟩
        rw [h, sub_self] at hcurAp
        exact absurd hcurAp (by decide)
  obtain ⟨hf, hf1, hq0, hq1⟩ := hA.counts
  obtain ⟨hf', hf1', hq0', hq1'⟩ := hB.counts
  have hbal : E.Balanced T := by
    simp only [S6Test.Balanced, hf, hf1, hq0, hq1, hf', hf1', hq0', hq1']
    norm_num
  have hK : E.K T = 3 := by
    simp only [S6Test.K, hf1, hq0, hq1, hf1', hq0', hq1']
    norm_num
  by_cases hPM : E.HasPM T s
  · left
    have := hTest ι T s E hone hvalid hPM
    rwa [hcurA0, hcurAm, hcurB0, hcurBm] at this
  · right
    obtain ⟨ζA, ζB, hζ⟩ := hHall ι T s E hone hvalid hbal hPM
    refine ⟨ζA, ζB, (E.rowA T).cost ζA 0 p, (E.rowA T).cost ζA (p + 1) (T.len - 1),
      (E.rowB T).cost ζB 0 (T.len - 2), ?_, ?_, ?_, ?_, ?_⟩
    · have := hPortion ι (E.rowA T) ζA 0 p hA.portion₁
      rwa [hA.pref_zero, hA.pref_p] at this
    · have := hPortion ι (E.rowA T) ζA (p + 1) (T.len - 1) hA.portion₂
      rwa [hA.pref_succ, hA.pref_last] at this
    · have := hPortion ι (E.rowB T) ζB 0 (T.len - 2) hB.portion
      rwa [hB.pref_zero, hB.pref_last] at this
    · have := hζ.z2
      rw [hK, hA.rowCost, hB.rowCost] at this
      exact_mod_cast this
    · intro i hi
      have hsel : (E.rowB T).sel (T.len - 2) = true := by
        simp [S6Row.sel, hB.isTip, hB.bit_last]
      have := hζ.z1B (T.len - 2) (by omega) hsel
      rw [hB.pref_last, hB.tipRank_last] at this
      have hi' : (E.rowB T).l[T.len - 3]? = some i := hi
      simpa [S6Row.valAt, hi'] using this

end S6Snd
end SignedPermutationSnarks
end GraphPuzzles
