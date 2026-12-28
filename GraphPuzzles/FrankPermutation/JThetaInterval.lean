module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Two overlapping common intervals of the same size

If two different common intervals of the same size meet and some label is in neither, then their
intersection and their difference are common intervals. On each rim the positions are counted
from the label outside both, so that the intervals become ranges of numbers.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JTheta

open RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

theorem off_eq (r i : Fin n) :
    off r i = if r.val ≤ i.val then i.val - r.val else i.val + n - r.val := by
  have hr := r.isLt
  have hi := i.isLt
  unfold off
  split_ifs with h
  · rw [show i.val + (n - r.val) = (i.val - r.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The set `I` consists of the positions with distance in `[a, b)` from `w`. -/
def IsRange (w : Fin n) (I : Finset (Fin n)) (a b : ℕ) : Prop :=
  a < b ∧ b ≤ n ∧ ∀ i, i ∈ I ↔ a ≤ off w i ∧ off w i < b

theorem exists_range {w : Fin n} {I : Finset (Fin n)} (h : IsInterval I) (hw : w ∉ I) :
    ∃ a b, IsRange w I a b := by
  obtain ⟨s, l, h0, hl, h⟩ := h
  have hws : ¬ off s w < l := fun h' ↦ hw ((h w).mpr h')
  have h1 := s.isLt
  have h2 := w.isLt
  refine ⟨off w s, off w s + l, by omega, ?_, fun i ↦ ?_⟩
  · rw [off_eq] at hws ⊢
    split_ifs at hws ⊢ <;> omega
  · have h3 := i.isLt
    rw [h i]
    simp only [off_eq] at hws ⊢
    split_ifs at hws ⊢ <;> omega

theorem isInterval_of_range {w : Fin n} {I : Finset (Fin n)} {a b : ℕ} (h : IsRange w I a b)
    (hn : b - a < n) : IsInterval I := by
  obtain ⟨hab, hb, h⟩ := h
  have hs : off w (sh w a) = a := Cover.off_sh w (by omega)
  generalize sh w a = s at hs
  refine ⟨s, b - a, by omega, hn, fun i ↦ ?_⟩
  have h1 := s.isLt
  have h2 := w.isLt
  have h3 := i.isLt
  rw [h i]
  simp only [off_eq] at hs ⊢
  split_ifs at hs ⊢ <;> omega

theorem card_of_range {w : Fin n} {I : Finset (Fin n)} {a b : ℕ} (h : IsRange w I a b) :
    I.card = b - a := by
  obtain ⟨hab, hb, h⟩ := h
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun i _ ↦ off w i) (fun i hi ↦ Finset.mem_Ico.mpr ((h i).mp hi)) ?_ ?_
  · intro i _ j _ hij
    rw [← Cover.sh_off w i, ← Cover.sh_off w j, hij]
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have h1 := Cover.off_sh w (k := k) (by omega)
    exact ⟨sh w k, (h _).mpr (by rw [h1]; exact hk'), h1⟩

/-- The statement on one rim. -/
theorem interval_split {A B : Finset (Fin n)} (hA : IsInterval A) (hB : IsInterval B)
    {w : Fin n} (hwA : w ∉ A) (hwB : w ∉ B) (hm : (A ∩ B).Nonempty) (hc : A.card = B.card)
    (hne : A ≠ B) : IsInterval (A ∩ B) ∧ IsInterval (A \ B) := by
  obtain ⟨a, b, hAr⟩ := exists_range hA hwA
  obtain ⟨a', b', hBr⟩ := exists_range hB hwB
  rw [card_of_range hAr, card_of_range hBr] at hc
  obtain ⟨hab, hb, hAm⟩ := hAr
  obtain ⟨hab', hb', hBm⟩ := hBr
  obtain ⟨x, hx⟩ := hm
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  rw [hAm] at hx1
  rw [hBm] at hx2
  have haa : a ≠ a' := by
    intro h
    apply hne
    ext i
    rw [hAm, hBm]
    omega
  rcases Nat.lt_or_gt_of_ne haa with h | h
  · refine ⟨isInterval_of_range (w := w) (a := a') (b := b) ⟨by omega, hb, fun i ↦ ?_⟩ (by omega),
      isInterval_of_range (w := w) (a := a) (b := a') ⟨h, by omega, fun i ↦ ?_⟩ (by omega)⟩
    · rw [Finset.mem_inter, hAm, hBm]; omega
    · rw [Finset.mem_sdiff, hAm, hBm]; omega
  · refine ⟨isInterval_of_range (w := w) (a := a) (b := b') ⟨by omega, hb', fun i ↦ ?_⟩ (by omega),
      isInterval_of_range (w := w) (a := b') (b := b) ⟨by omega, hb, fun i ↦ ?_⟩ (by omega)⟩
    · rw [Finset.mem_inter, hAm, hBm]; omega
    · rw [Finset.mem_sdiff, hAm, hBm]; omega

/-- The statement on both rims. -/
theorem common_split {π : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} (hA : CommonInterval π A)
    (hB : CommonInterval π B) {w : Fin n} (hwA : w ∉ A) (hwB : w ∉ B) (hm : (A ∩ B).Nonempty)
    (hc : A.card = B.card) (hne : A ≠ B) :
    CommonInterval π (A ∩ B) ∧ CommonInterval π (A \ B) := by
  have h1 := interval_split hA.1 hB.1 hwA hwB hm hc hne
  have hout : ∀ {S : Finset (Fin n)}, w ∉ S → π w ∉ S.image π := by
    intro S hS h
    obtain ⟨i, hi, hiw⟩ := Finset.mem_image.mp h
    exact hS (π.injective hiw ▸ hi)
  have h2 := interval_split hA.2 hB.2 (hout hwA) (hout hwB)
    (by rw [← Finset.image_inter _ _ π.injective]; exact hm.image π)
    (by rw [Finset.card_image_of_injective _ π.injective,
          Finset.card_image_of_injective _ π.injective, hc])
    (fun h ↦ hne (Finset.image_injective π.injective h))
  rw [← Finset.image_inter _ _ π.injective, ← Finset.image_sdiff _ _ π.injective] at h2
  exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

end JTheta
end FrankPermutation
end GraphPuzzles
