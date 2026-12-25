module

public import GraphPuzzles.SixPoles.Counts

@[expose] public section

/-!
# Finite checks for Lemma prop-rules

The case analysis in the proof of Lemma prop-rules, over the `31` colour types, the three
colours and the `76` involutions of the six positions, as Boolean checks verified by
`decide +kernel`.  They are used in `KempeSets.lean`.
-/

namespace GraphPuzzles
namespace SixPoles

/-! ## Boolean data for Lemma prop-rules -/

/-- Every member of `invList` is an involution. -/
theorem invList_invol : ∀ m ∈ invList, ∀ i, m (m i) = i := by
  have h : (invList.all fun m ↦ fins.all fun i ↦ decide (m (m i) = i)) = true := by
    decide +kernel
  intro m hm i
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h m hm i (mem_fins i)

/-- The type of a single switch. -/
def swt (t : Fin 31) (r : Color) (i j : Fin 6) : Fin 31 := typ (swapAt r {i, j} (typeWord t))

/-- Boolean compatibility of an involution with a colour vector and a colour. -/
def compatB (m : Fin 6 → Fin 6) (t : Fin 31) (r : Color) : Bool :=
  fins.all fun i ↦ decide (m i = i ↔ typeWord t i = r)

theorem compatB_iff {m : Fin 6 → Fin 6} {t : Fin 31} {r : Color} :
    compatB m t r = true ↔ ∀ i, m i = i ↔ typeWord t i = r := by
  simp only [compatB, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i ↦ h i (mem_fins i), fun h i _ ↦ h i⟩

/-- The index of the unordered pair `{i, j}`. -/
def pix (i j : Fin 6) : Fin 15 :=
  ((List.finRange 15).find? fun p ↦ decide (pr p = (i, j)) || decide (pr p = (j, i))).getD 0

/-- The `4`-cycle `a b c d` of the complete graph on the six positions, as a set of pairs. -/
def square (a b c d : Fin 6) : Finset (Fin 15) := {pix a b, pix b c, pix c d, pix d a}

/-- Four distinct positions. -/
def Distinct4 (a b c d : Fin 6) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : Fin 6) : Decidable (Distinct4 a b c d) := by
  unfold Distinct4; infer_instance

/-- Some single switch of an involution has type `z`. -/
def hitB (t : Fin 31) (r : Color) (m : Fin 6 → Fin 6) (z : Fin 31) : Bool :=
  fins.any fun i ↦ decide (m i ≠ i) && decide (swt t r i (m i) = z)

theorem hit_of_hitB {t : Fin 31} {r : Color} {m : Fin 6 → Fin 6} {z : Fin 31}
    (h : hitB t r m z = true) : ∃ i, m i ≠ i ∧ swt t r i (m i) = z := by
  simp only [hitB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, _, h1, h2⟩ := h
  exact ⟨i, h1, h2⟩

/-- Check for condition (i): a colour vector of type `y ∈ L_e` whose colour on `e` is `r` has,
for every Kempe pairing, a single switch of another type of `L_e`. -/
def nec1B : Bool :=
  (List.finRange 15).all fun p ↦ (List.finRange 31).all fun y ↦ !inLeB p y ||
    invList.all fun m ↦ !compatB m y (typeWord y (pr p).1) ||
      fins.any fun i ↦ decide (m i ≠ i) &&
        inLeB p (swt y (typeWord y (pr p).1) i (m i)) &&
          decide (swt y (typeWord y (pr p).1) i (m i) ≠ y)

theorem nec1B_eq : nec1B = true := by decide +kernel

/-- Check for condition (ii): the single switches of `111111` with respect to `3` along a
perfect matching give the types `B_f` of its three pairs. -/
def nec2B : Bool :=
  invList.all fun m ↦ !compatB m tA c₃ || (List.finRange 15).any fun q ↦
    (List.finRange 15).all fun f ↦ !pairIn f q || hitB tA c₃ m (tB f)

theorem nec2B_eq : nec2B = true := by decide +kernel

/-- Check for condition (iii), for the colour `3` absent from `B_e`: the single switches give
`A` and the two other pairs of a perfect matching through `e`, or the three other pairs of a
`4`-cycle through `e`. -/
def nec3B : Bool :=
  (List.finRange 15).all fun p ↦ invList.all fun m ↦ !compatB m (tB p) c₃ ||
    ((List.finRange 15).any fun q ↦ pairIn p q && hitB (tB p) c₃ m tA &&
      (List.finRange 15).all fun f ↦ !pairIn f q || decide (f = p) || hitB (tB p) c₃ m (tB f)) ||
    (fins.any fun a ↦ fins.any fun b ↦ decide (Distinct4 (pr p).1 (pr p).2 a b) &&
      (List.finRange 15).all fun f ↦ !decide (f ∈ square (pr p).1 (pr p).2 a b) ||
        decide (f = p) || hitB (tB p) c₃ m (tB f))

theorem nec3B_eq : nec3B = true := by decide +kernel

/-- Some compatible involution has all its single switches in a set given by a predicate. -/
def someMB (t : Fin 31) (r : Color) (ok : Fin 31 → Bool) : Bool :=
  invList.any fun m ↦ compatB m t r && fins.all fun i ↦ decide (m i = i) || ok (swt t r i (m i))

/-- Colour `r` occupies exactly the pair `pr p` of the representative of `t`. -/
def rOnB (r : Color) (p : Fin 15) (t : Fin 31) : Bool :=
  fins.all fun i ↦ decide (typeWord t i = r ↔ onPair p i)

/-- The case analysis of the converse of Lemma prop-rules for one type and one colour. -/
def convOK (t : Fin 31) (r : Color) : Bool :=
  someMB t r (fun z ↦ decide (z = t)) ||
  (List.finRange 15).any (fun p ↦ rOnB r p t && inLeB p t && (List.finRange 31).all fun z ↦
    !inLeB p z || decide (z = t) || someMB t r (fun w ↦ decide (w = t) || decide (w = z))) ||
  (decide (t = tA) && (List.finRange 15).all fun q ↦
    someMB t r (fun w ↦ (List.finRange 15).any fun f ↦ pairIn f q && decide (w = tB f))) ||
  (List.finRange 15).any fun p ↦ decide (t = tB p) &&
    ((List.finRange 15).all fun q ↦ !pairIn p q ||
      someMB t r (fun w ↦ decide (w = tA) ||
        (List.finRange 15).any fun f ↦ pairIn f q && decide (w = tB f))) &&
    (fins.all fun a ↦ fins.all fun b ↦ !decide (Distinct4 (pr p).1 (pr p).2 a b) ||
      someMB t r (fun w ↦ (List.finRange 15).any fun f ↦
        decide (f ∈ square (pr p).1 (pr p).2 a b) && decide (w = tB f)))

/-- The converse check for the types with numbers in `[a, a + b)` (split to bound the memory
used by the kernel). -/
def convRange (a b : ℕ) : Bool :=
  (List.range' a b).all fun n ↦ if h : n < 31 then cols.all (convOK ⟨n, h⟩) else true

theorem convR0 : convRange 0 4 = true := by decide +kernel
theorem convR1 : convRange 4 4 = true := by decide +kernel
theorem convR2 : convRange 8 4 = true := by decide +kernel
theorem convR3 : convRange 12 4 = true := by decide +kernel
theorem convR4 : convRange 16 4 = true := by decide +kernel
theorem convR5 : convRange 20 4 = true := by decide +kernel
theorem convR6 : convRange 24 4 = true := by decide +kernel
theorem convR7 : convRange 28 3 = true := by decide +kernel

theorem convOK_of_range {a b : ℕ} (hab : convRange a b = true) {n : ℕ} (h1 : a ≤ n)
    (h2 : n < a + b) (h : n < 31) {r : Color} (hr : r ∈ cols) : convOK ⟨n, h⟩ r = true := by
  simp only [convRange, List.all_eq_true, List.mem_range'_1] at hab
  have := hab n ⟨h1, h2⟩
  rw [dite_eq_left h] at this
  exact List.all_eq_true.mp this r hr

theorem convOK_all (t : Fin 31) {r : Color} (hr : r ∈ cols) : convOK t r = true := by
  obtain ⟨n, h⟩ := t
  rcases (by omega : n < 4 ∨ (4 ≤ n ∧ n < 8) ∨ (8 ≤ n ∧ n < 12) ∨ (12 ≤ n ∧ n < 16) ∨
      (16 ≤ n ∧ n < 20) ∨ (20 ≤ n ∧ n < 24) ∨ (24 ≤ n ∧ n < 28) ∨ 28 ≤ n) with
    h' | h' | h' | h' | h' | h' | h' | h'
  · exact convOK_of_range convR0 (by omega) (by omega) h hr
  · exact convOK_of_range convR1 h'.1 (by omega) h hr
  · exact convOK_of_range convR2 h'.1 (by omega) h hr
  · exact convOK_of_range convR3 h'.1 (by omega) h hr
  · exact convOK_of_range convR4 h'.1 (by omega) h hr
  · exact convOK_of_range convR5 h'.1 (by omega) h hr
  · exact convOK_of_range convR6 h'.1 (by omega) h hr
  · exact convOK_of_range convR7 h' (by omega) h hr

end SixPoles
end GraphPuzzles
