module

public import GraphPuzzles.SixPoles.HexWords

@[expose] public section

/-!
# Unpacking the Boolean checks around a six-cycle
-/

namespace GraphPuzzles
namespace SixPoles

theorem wsum_eq_sum (x : Word 6) : wsum x = ∑ i, x i := by
  simp [wsum, Fin.sum_univ_six]

theorem isId_iff (mF : Fin 6 → Fin 6) : isId mF = true ↔ ∀ i, mF i = i := by
  simp [isId, List.all_eq_true]

theorem pz_five (z : Color) (y : Word 6) : pz z y 5 = z + wsum y := by
  simp only [pz, wsum]
  change z + y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = z + (y 0 + y 1 + y 2 + y 3 + y 4 + y 5)
  abel

/-- The colours of consecutive cycle edges differ by the third colour at their common vertex. -/
theorem pz_step {z : Color} {y : Word 6} (hs : wsum y = 0) (i : Fin 6) :
    pz z y i = pz z y (i - 1) + y i := by
  fin_cases i
  · change z + y 0 = pz z y 5 + y 0
    rw [pz_five, hs, add_zero]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem capValid_spec {y : Word 6} {z : Color} (h : capValid y z = true) :
    wsum y = 0 ∧ z ≠ 0 ∧ (∀ i, y i ≠ 0) ∧ ∀ i, pz z y i ≠ 0 := by
  simp only [capValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, ⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, y4⟩, y5⟩⟩, ⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩⟩ := h
  refine ⟨h1, h2, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> assumption

theorem chordIdx_symm {mF : Fin 6 → Fin 6} (hinv : ∀ i, mF (mF i) = i) (i : Fin 6) :
    chordIdx mF (mF i) = chordIdx mF i := by
  have h : min (mF i) (mF (mF i)) = min i (mF i) := by rw [hinv, min_comm]
  unfold chordIdx
  simp only [h]

/-- A cap colouring for the chord involution `mF`: third colours `y` agreeing with `x` at the
spokes and equal at the two ends of each chord, and a colour `z` of the edge `v₅v₀`. -/
theorem capOK_spec {mF : Fin 6 → Fin 6} (hinv : ∀ i, mF (mF i) = i) {x : Word 6}
    (h : capOK mF x = true) :
    ∃ y z, (∀ i, mF i = i → y i = x i) ∧ (∀ i, y (mF i) = y i) ∧ capValid y z = true := by
  unfold capOK at h
  split_ifs at h with hid
  · have hid' : ∀ i, mF i = i := (isId_iff mF).mp hid
    obtain ⟨z, _, hz⟩ := List.any_eq_true.mp h
    exact ⟨x, z, fun _ _ ↦ rfl, fun i ↦ by rw [hid' i], hz⟩
  · obtain ⟨a, _, h⟩ := List.any_eq_true.mp h
    obtain ⟨b, _, h⟩ := List.any_eq_true.mp h
    obtain ⟨c, _, h⟩ := List.any_eq_true.mp h
    obtain ⟨z, _, hz⟩ := List.any_eq_true.mp h
    refine ⟨yOf mF x ![a, b, c], z, fun i hi ↦ by simp [yOf, hi], fun i ↦ ?_, hz⟩
    by_cases hi : mF i = i
    · rw [hi]
    · have hi' : mF (mF i) ≠ mF i := by rw [hinv]; exact Ne.symm hi
      simp only [yOf, hi, hi', ite_false, chordIdx_symm hinv]

theorem good_iff {mF : Fin 6 → Fin 6} {x : Word 6} :
    good mF x = true ↔ capOK mF x = true ∨ (isId mF = true ∧ isK x = true) := by
  simp [good]

theorem movedMask_eq {m : Fin 6 → Fin 6} {p : Fin 6 → Bool}
    (hp : ∀ i, decide (m i ≠ i) = p i) : movedMask m = mask p := mask_congr hp

theorem switchGood_spec {mF : Fin 6 → Fin 6} {x : Word 6} {γ : Color}
    (h : switchGood mF x γ = true) {m : Fin 6 → Fin 6} (hm : m ∈ invList)
    (hc : Compat m γ x) : ∃ t, m t ≠ t ∧ good mF (swapAt γ {t, m t} x) = true := by
  have hm' : movedMask m = mask fun i ↦ decide (x i ≠ 0 ∧ x i ≠ γ) := by
    refine movedMask_eq fun i ↦ ?_
    rw [decide_eq_decide]
    rw [Ne, hc i]
    tauto
  have := List.all_eq_true.mp h m hm
  simp only [hm', ne_eq, not_true_eq_false, decide_false, Bool.false_or, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact this

theorem good_of_not_id {mF : Fin 6 → Fin 6} (hid : isId mF = false) (x : Word 6) :
    good mF x = capOK mF x := by
  simp [good, hid]

theorem chordOK_spec {x : Word 6} {mF : Fin 6 → Fin 6} (hmF : mF ∈ invList)
    (hid : isId mF = false) (hz : ∀ i, x i = 0 ↔ mF i ≠ i) (hs : wsum x = 0) :
    capOK mF x = true ∨ ∃ γ ∈ [c₁, c₂, c₃], switchGood mF x γ = true := by
  have hall := chordOK_all (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [← eq_w6 x] at hall
  have hmF' : movedMask mF = mask fun i ↦ decide (x i = 0) :=
    movedMask_eq fun i ↦ by rw [decide_eq_decide]; exact (hz i).symm
  have h := List.all_eq_true.mp (hall hs) mF hmF
  simp only [hmF', hid, ne_eq, not_true_eq_false, decide_false, Bool.false_or, chordOK,
    Bool.or_eq_true, List.any_eq_true] at h
  exact h

theorem capOK_of_id {mF : Fin 6 → Fin 6} (hid : ∀ i, mF i = i) (x : Word 6) :
    capOK mF x = capInd x := by
  have : (List.finRange 6).all (fun i ↦ decide (mF i = i)) = true := by simp [hid]
  simp only [capOK, this, ite_true, capInd]

end SixPoles
end GraphPuzzles
