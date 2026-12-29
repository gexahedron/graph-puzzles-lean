module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# The tests that omit one label

The test that omits only `r` is valid and balanced. If its graph has a perfect matching, the
quadruple extends; otherwise Lemma 6.6 gives a function `ζ`, and its properties are rewritten as
statements about the two rows.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6Omt

variable {ι : Type} [DecidableEq ι]

theorem tipRank_of_isInit (R : S6Row ι) {g : ℕ} (h : R.isInit g = true) : R.tipRank g = g := by
  simp only [S6Row.tipRank, h, ↓reduceIte]

theorem tipRank_of_isFin (R : S6Row ι) {g : ℕ} (h : R.isFin g = true) :
    R.tipRank g = g - 1 := by
  have h' : R.isInit g = false := by
    simp only [S6Row.isFin, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [S6Row.isInit, h.2]
  simp [S6Row.tipRank, h']

/-- The properties of one row of the test, from (Z1) and the table. -/
theorem rowOK (hTable : S6TableStatement) (hPortion : S6PortionStatement) (l : List ι) (r : ι)
    (n κ : Bool) (hnd : l.Nodup) (hr : r ∈ l) (heven : Even l.length) (h4 : 4 ≤ l.length)
    (hplace : S6Place n κ (l.idxOf r) l.length) (ζ : ι → Bool)
    (hz : ∀ g, g ≤ l.length → (S6sRow l r n κ).sel g = true →
      (S6sRow l r n κ).valAt ζ ((S6sRow l r n κ).tipRank g) = (S6sRow l r n κ).pref g) :
    S6RowOK l r n κ ζ
      (if 0 < l.idxOf r then (S6sRow l r n κ).cost ζ 0 (l.idxOf r) else 0)
      (if l.idxOf r + 1 < l.length then (S6sRow l r n κ).cost ζ (l.idxOf r + 1) l.length
        else 0) := by
  obtain ⟨-, -, hP, hQ, -⟩ := hTable ι l r n κ hnd hr heven h4 hplace
  have hp : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr hr
  have hbit : (S6sRow l r n κ).bit = S6sBit n κ (l.idxOf r) l.length := rfl
  have hval : ∀ j i, l[j]? = some i → (S6sRow l r n κ).valAt ζ j = ζ i := by
    intro j i hi
    have hi' : (S6sRow l r n κ).l[j]? = some i := hi
    simp [S6Row.valAt, hi']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := hP h
    have := hPortion ι _ ζ _ _ h1
    rw [h2, h3] at this
    simp only [h, ↓reduceIte]
    exact this h
  · intro h
    obtain ⟨h1, h2, h3⟩ := hQ h
    have := hPortion ι _ ζ _ _ h1
    rw [h2, h3] at this
    simp only [h, ↓reduceIte]
    exact this h
  · intro hn h i hi
    obtain ⟨h1, h2, -⟩ := hP h
    have hinit := h1.2.2.2.1
    have hb : (S6sRow l r n κ).bit 0 = true := by rw [hbit, ← hn]; rfl
    have := hz 0 (Nat.zero_le _) (by simp [S6Row.sel, S6Row.isTip, hinit, hb])
    rwa [h2, tipRank_of_isInit _ hinit, hval _ _ hi] at this
  · intro h hodd i hi
    obtain ⟨h1, -, h3⟩ := hP h
    have hfin := h1.2.2.2.2
    have := hz (l.idxOf r) hp.le
      (by simp [S6Row.sel, S6Row.isTip, hfin, hbit, S6sBit, h.ne', hp.ne, hodd])
    rwa [h3, tipRank_of_isFin _ hfin, hval _ _ hi] at this
  · intro heven' i hi
    have h : l.idxOf r + 1 < l.length := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨h1, h2, -⟩ := hQ h
    have hinit := h1.2.2.2.1
    have := hz (l.idxOf r + 1) h.le
      (by simp [S6Row.sel, S6Row.isTip, hinit, hbit, S6sBit, h.ne, heven'])
    rwa [h2, tipRank_of_isInit _ hinit, hval _ _ hi] at this

theorem s6OmitStatement (hTable : S6TableStatement) (hTest : S6TestStatement)
    (hHall : S6HallStatement) (hPortion : S6PortionStatement) : S6OmitStatement := by
  intro ι _ T s r nA nB κ hone heven h4 hr hrs hplA hplB hD1A hD1B hD2A hD2B
  have hlenB : T.β.length = T.len := T.perm.length_eq.symm
  have hndB : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hrB : r ∈ T.β := T.perm.mem_iff.mp hr
  have hevB : Even T.β.length := hlenB ▸ heven
  have h4B : 4 ≤ T.β.length := hlenB ▸ h4
  have hplB' : S6Place nB (!κ) (T.β.idxOf r) T.β.length := by rw [hlenB]; exact hplB
  obtain ⟨balA, kA, -, -, costA, loA, hiA, stepA, valA⟩ :=
    hTable ι T.α r nA κ T.nodup hr heven h4 hplA
  obtain ⟨balB, kB, -, -, costB, loB, hiB, stepB, valB⟩ :=
    hTable ι T.β r nB (!κ) hndB hrB hevB h4B hplB'
  set E : S6Test ι := T.S6sTest r nA nB κ with hE
  have hA : E.rowA T = S6sRow T.α r nA κ := rfl
  have hB : E.rowB T = S6sRow T.β r nB (!κ) := rfl
  have hvalid : E.Valid T s := by
    refine ⟨?_, ?_, valA s hrs.symm hD1A hD2A, valB s hrs.symm hD1B hD2B, ?_⟩
    · change s ∉ ({r} : Finset ι)
      simpa using hrs.symm
    · change Odd (T.labels \ {r}).card
      rw [Finset.card_sdiff_of_subset, Strip.card_labels, Finset.card_singleton]
      · exact Nat.Even.sub_odd (by omega) heven odd_one
      · simpa [Strip.mem_labels] using hr
    · intro i _ hi
      obtain rfl : i = r := by
        have : i ∈ ({r} : Finset ι) := hi
        simpa using this
      change (S6sRow T.α i nA κ).cur (T.α.idxOf i + 1) ≠ (S6sRow T.α i nA κ).cur (T.α.idxOf i) ∧
        (S6sRow T.β i nB (!κ)).cur (T.β.idxOf i + 1) - (S6sRow T.β i nB (!κ)).cur (T.β.idxOf i) =
        -((S6sRow T.α i nA κ).cur (T.α.idxOf i + 1) - (S6sRow T.α i nA κ).cur (T.α.idxOf i))
      rw [stepA, stepB]
      refine ⟨fun h ↦ ?_, by cases κ <;> decide⟩
      rw [h, sub_self] at stepA
      revert stepA
      cases κ <;> decide
  have hbal : E.Balanced T := by
    simp only [S6Test.Balanced, hA, hB]
    push_cast
    have h6 : (if κ then (6 : ℤ) else -2) + (if (!κ) then (6 : ℤ) else -2) = 4 := by
      cases κ <;> rfl
    linarith
  by_cases hPM : E.HasPM T s
  · left
    have h := hTest ι T s E hone hvalid hPM
    have e1 : E.curA 0 = S6lo nA := loA
    have e2 : E.curA T.len = S6hi nA := hiA
    have e3 : E.curB 0 = S6lo nB := loB
    have e4 : E.curB T.len = S6hi nB := by rw [← hlenB]; exact hiB
    rwa [e1, e2, e3, e4] at h
  · right
    obtain ⟨ζA, ζB, hζ⟩ := hHall ι T s E hone hvalid hbal hPM
    refine ⟨ζA, ζB, _, _, _, _,
      rowOK hTable hPortion T.α r nA κ T.nodup hr heven h4 hplA ζA hζ.z1A,
      rowOK hTable hPortion T.β r nB (!κ) hndB hrB hevB h4B hplB' ζB
        fun g hg ↦ hζ.z1B g (hlenB ▸ hg), ?_⟩
    have hz2 := hζ.z2
    have hom : E.om = {r} := rfl
    rw [hlenB] at kB
    simp only [S6Test.K, hA, hB, costA, costB, hom] at hz2
    change _ ≤ S6kval nA κ (T.α.idxOf r) T.α.length + S6kval nB (!κ) (T.β.idxOf r) T.len
    omega

end S6Omt
end SignedPermutationSnarks
end GraphPuzzles
