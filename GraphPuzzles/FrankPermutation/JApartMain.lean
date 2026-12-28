module

public import GraphPuzzles.FrankPermutation.JApartBasic

@[expose] public section

/-!
# The Petersen graph as reduced graph: four distinct end labels

Lemma 13.9 of *Graph Puzzles IV.9*, first part. The two permutations `ρ` that occur differ by the
reversal of the first rim; both are treated directly by tables, with the matchings and the paths
of the paper.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JApart

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

/-- The two reduced permutations. -/
theorem classify : ∀ ρ : Equiv.Perm (Fin 5), NoCommonAdjacency ρ → EndsApart ρ →
    (ρ 0 = 1 ∧ ρ 1 = 4 ∧ ρ 2 = 2 ∧ ρ 3 = 0 ∧ ρ 4 = 3) ∨
    (ρ 0 = 3 ∧ ρ 1 = 0 ∧ ρ 2 = 2 ∧ ρ 3 = 4 ∧ ρ 4 = 1) := by
  unfold NoCommonAdjacency EndsApart
  decide +kernel

/-! ### The tables

The second rim is the same in both cases: `y` is the position of the label `x`. -/

/-- The rim edges of the second rim, `y` odd. -/
def rBo (y i : ℕ) : ℕ :=
  if i = 0 then 5 else if i = 1 then 6 else if i = 2 then 0
  else if i < y then (if i % 2 = 0 then 1 else 2) else (if i % 2 = 1 then 5 else 6)

/-- The spokes by their positions on the second rim, `y` odd. -/
def tBo (y i : ℕ) : ℕ := if i = 3 then 1 else if i = 2 then 5 else if i = y then 3 else 0

/-- The colours on the second rim, `y` odd. -/
def cBo (i : ℕ) : Bool := if i < 3 then decide (i % 2 = 1) else decide (i % 2 = 0)

/-- The rim edges of the second rim, `y` even. -/
def rBe (y i : ℕ) : ℕ :=
  if i = 0 then 5 else if i = 1 then 0 else if i = 2 then 4 else if i = 3 then 0
  else if i < y then (if i % 2 = 1 then 3 else 4) else (if i % 2 = 0 then 1 else 2)

/-- The spokes by their positions on the second rim, `y` even. -/
def tBe (y i : ℕ) : ℕ :=
  if i = 1 then 6 else if i < 5 then 3 else if i = y then 5 else 0

/-- The colours on the second rim, `y` even. -/
def cBe (i : ℕ) : Bool :=
  if i = 0 then false else if i = 1 then true else if i = 2 then false else if i = 3 then true
  else decide (i % 2 = 0)

/-- First permutation, `y` odd: the first rim, the spokes by their labels, the colours. -/
def rA1 (i : ℕ) : ℕ :=
  if i = 0 then 4 else if i = 1 then 3 else if i = 2 then 1 else if i = 3 then 2
  else if i = 4 then 0 else if i % 2 = 0 then 3 else 4

@[inherit_doc rA1]
def s1 (i : ℕ) : ℕ := if i = 4 then 1 else if i = 5 then 3 else if i = 2 then 5 else 0

@[inherit_doc rA1]
def cA1 (i : ℕ) : Bool := if i < 5 then decide (i % 2 = 0) else decide (i % 2 = 1)

/-- First permutation, `y` even. -/
def rA2 (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then 4 else if i = 2 then 0 else if i = 3 then 4
  else if i = 4 then 0 else if i % 2 = 0 then 5 else 6

@[inherit_doc rA2]
def s2 (i : ℕ) : ℕ := if i = 0 then 6 else if i < 5 then 3 else if i = 5 then 5 else 0

@[inherit_doc rA2]
def cA2 (i : ℕ) : Bool :=
  if i = 0 then false else if i = 1 then false else if i = 2 then true else if i = 3 then true
  else if i = 4 then false else decide (i % 2 = 0)

/-- Second permutation, `y` odd; `l` is the last position. -/
def rA3 (l i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 1 then 1 else if i = 2 then 3 else if i = 3 then 4
  else if i = l then 0 else if i % 2 = 0 then 3 else 4

@[inherit_doc rA3]
def s3 (l i : ℕ) : ℕ := if i = 0 then 1 else if i = l then 3 else if i = 2 then 5 else 0

@[inherit_doc rA3]
def cA3 (i : ℕ) : Bool := decide (i % 2 = 0)

/-- Second permutation, `y` even; `l` is the last position. -/
def rA4 (l i : ℕ) : ℕ :=
  if i = 0 then 4 else if i = 1 then 0 else if i = 2 then 4 else if i = 3 then 0
  else if i = l then 0 else if i % 2 = 0 then 5 else 6

@[inherit_doc rA4]
def s4 (l i : ℕ) : ℕ := if i = 4 then 6 else if i < 4 then 3 else if i = l then 5 else 0

@[inherit_doc rA4]
def cA4 (i : ℕ) : Bool :=
  if i = 0 then false else if i = 1 then true else if i = 2 then true else if i = 3 then false
  else if i = 4 then false else decide (i % 2 = 1)

section Rows

variable {m y i : ℕ}

theorem bool_ne {a b : Bool} (h : a = true ↔ ¬ b = true) : a ≠ b := by
  rintro rfl; tauto

theorem cBo_iff : cBo i = true ↔ (i < 3 ∧ i % 2 = 1) ∨ (3 ≤ i ∧ i % 2 = 0) := by
  unfold cBo; split_ifs <;> simp <;> omega

theorem cBe_iff : cBe i = true ↔ i = 1 ∨ i = 3 ∨ (4 ≤ i ∧ i % 2 = 0) := by
  unfold cBe; split_ifs <;> simp <;> omega

theorem cA1_iff : cA1 i = true ↔ (i < 5 ∧ i % 2 = 0) ∨ (5 ≤ i ∧ i % 2 = 1) := by
  unfold cA1; split_ifs <;> simp <;> omega

theorem cA2_iff : cA2 i = true ↔ i = 2 ∨ i = 3 ∨ (5 ≤ i ∧ i % 2 = 0) := by
  unfold cA2; split_ifs <;> simp <;> omega

theorem cA3_iff : cA3 i = true ↔ i % 2 = 0 := by simp [cA3]

theorem cA4_iff : cA4 i = true ↔ i = 1 ∨ i = 2 ∨ (5 ≤ i ∧ i % 2 = 1) := by
  unfold cA4; split_ifs <;> simp <;> omega

/-- Evaluate three tables, one after the other, and check the numbers. -/
macro "check_row" r:ident s:ident x:term:max y:term:max z:term:max : tactic => `(tactic|
  (generalize ha : $x = a
   generalize hb : $y = b
   generalize hc : $z = c
   unfold $r at ha hb
   unfold $s at hc
   unfold prv at hb
   split_ifs at ha <;> first
     | (exfalso; omega)
     | (split_ifs at hb <;> first
         | (exfalso; omega)
         | (split_ifs at hc <;> first
             | (exfalso; omega)
             | (subst ha hb hc; first | (unfold Ends; decide) | (unfold Inner Two; decide))))))

theorem row_Bo (hm : m % 2 = 0) (h4 : 4 ≤ m) (hy : 5 ≤ y) (hy' : y < 5 + m)
    (hy2 : y % 2 = 1) (hi : i < 5 + m) :
    ((i = y) → Ends (rBo y i) (rBo y (prv (5 + m) i)) (tBo y i)) ∧
      (¬ (i = y) → Inner (rBo y i) (rBo y (prv (5 + m) i)) (tBo y i)) ∧
      (rBo y i ≠ 0 → cBo i ≠ cBo (nxt (5 + m) i)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ bool_ne ?_⟩
  · check_row rBo tBo (rBo y i) (rBo y (prv (5 + m) i)) (tBo y i)
  · check_row rBo tBo (rBo y i) (rBo y (prv (5 + m) i)) (tBo y i)
  · have h' : i ≠ 2 := by
      by_contra hc
      apply h
      unfold rBo
      split_ifs <;> omega
    rw [cBo_iff, cBo_iff]
    unfold nxt
    split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> first | omega | simp

theorem row_Be_ends (hm : m % 2 = 0) (h4 : 4 ≤ m) (hy : 5 ≤ y) (hy' : y < 5 + m)
    (hy2 : y % 2 = 0)
    (h : i = y ∨ i = 0) : Ends (rBe y i) (rBe y (prv (5 + m) i)) (tBe y i) := by
  check_row rBe tBe (rBe y i) (rBe y (prv (5 + m) i)) (tBe y i)

theorem row_Be_inner (hy : 5 ≤ y)
    (hy2 : y % 2 = 0)
    (h : ¬ (i = y ∨ i = 0)) : Inner (rBe y i) (rBe y (prv (5 + m) i)) (tBe y i) := by
  check_row rBe tBe (rBe y i) (rBe y (prv (5 + m) i)) (tBe y i)

theorem row_Be (hm : m % 2 = 0) (h4 : 4 ≤ m) (hy : 5 ≤ y) (hy' : y < 5 + m)
    (hy2 : y % 2 = 0) (hi : i < 5 + m) :
    ((i = y ∨ i = 0) → Ends (rBe y i) (rBe y (prv (5 + m) i)) (tBe y i)) ∧
      (¬ (i = y ∨ i = 0) → Inner (rBe y i) (rBe y (prv (5 + m) i)) (tBe y i)) ∧
      (rBe y i ≠ 0 → cBe i ≠ cBe (nxt (5 + m) i)) := by
  refine ⟨row_Be_ends hm h4 hy hy' hy2, row_Be_inner hy hy2, fun h ↦ bool_ne ?_⟩
  · have h' : i ≠ 1 ∧ i ≠ 3 := by
      by_contra hc
      apply h
      unfold rBe
      split_ifs <;> omega
    rw [cBe_iff, cBe_iff]
    unfold nxt
    split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> first | omega | simp

theorem row_A1 (hm : m % 2 = 0) (h4 : 4 ≤ m) (hi : i < 5 + m) :
    ((i = 2) → Ends (rA1 i) (rA1 (prv (5 + m) i)) (s1 i)) ∧
      (¬ (i = 2) → Inner (rA1 i) (rA1 (prv (5 + m) i)) (s1 i)) ∧
      (rA1 i ≠ 0 → cA1 i ≠ cA1 (nxt (5 + m) i)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ bool_ne ?_⟩
  · check_row rA1 s1 (rA1 i) (rA1 (prv (5 + m) i)) (s1 i)
  · check_row rA1 s1 (rA1 i) (rA1 (prv (5 + m) i)) (s1 i)
  · have h' : i ≠ 4 := by
      by_contra hc
      apply h
      unfold rA1
      split_ifs <;> omega
    rw [cA1_iff, cA1_iff]
    unfold nxt
    split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega

theorem row_A2 (hm : m % 2 = 0) (h4 : 4 ≤ m) (hi : i < 5 + m) :
    Inner (rA2 i) (rA2 (prv (5 + m) i)) (s2 i) ∧
      (rA2 i ≠ 0 → cA2 i ≠ cA2 (nxt (5 + m) i)) := by
  refine ⟨?_, fun h ↦ bool_ne ?_⟩
  · check_row rA2 s2 (rA2 i) (rA2 (prv (5 + m) i)) (s2 i)
  · have h' : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 := by
      by_contra hc
      apply h
      unfold rA2
      split_ifs <;> omega
    rw [cA2_iff, cA2_iff]
    unfold nxt
    split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> first | omega | simp

theorem row_A3 (hm : m % 2 = 0) (h4 : 4 ≤ m) (hi : i < 5 + m) :
    ((i = 2) → Ends (rA3 (4 + m) i) (rA3 (4 + m) (prv (5 + m) i)) (s3 (4 + m) i)) ∧
      (¬ (i = 2) → Inner (rA3 (4 + m) i) (rA3 (4 + m) (prv (5 + m) i)) (s3 (4 + m) i)) ∧
      (rA3 (4 + m) i ≠ 0 → cA3 i ≠ cA3 (nxt (5 + m) i)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ bool_ne ?_⟩
  · check_row rA3 s3 (rA3 (4 + m) i) (rA3 (4 + m) (prv (5 + m) i)) (s3 (4 + m) i)
  · check_row rA3 s3 (rA3 (4 + m) i) (rA3 (4 + m) (prv (5 + m) i)) (s3 (4 + m) i)
  · have h' : i ≠ 4 + m := by
      by_contra hc
      apply h
      unfold rA3
      split_ifs <;> omega
    rw [cA3_iff, cA3_iff]
    unfold nxt
    split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega

theorem row_A4 (hm : m % 2 = 0) (h4 : 4 ≤ m) (hi : i < 5 + m) :
    Inner (rA4 (4 + m) i) (rA4 (4 + m) (prv (5 + m) i)) (s4 (4 + m) i) ∧
      (rA4 (4 + m) i ≠ 0 → cA4 i ≠ cA4 (nxt (5 + m) i)) := by
  refine ⟨?_, fun h ↦ bool_ne ?_⟩
  · check_row rA4 s4 (rA4 (4 + m) i) (rA4 (4 + m) (prv (5 + m) i)) (s4 (4 + m) i)
  · have h' : i ≠ 1 ∧ i ≠ 3 ∧ i ≠ 4 + m := by
      by_contra hc
      apply h
      unfold rA4
      split_ifs <;> omega
    rw [cA4_iff, cA4_iff]
    unfold nxt
    split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega

end Rows

/-! ### The permutation -/

/-- What is used of `π`: the positions of the labels `0, …, 4`, and that all other labels have
other positions. -/
theorem positions {m : ℕ} {π : Equiv.Perm (Fin (5 + m))} {ρ : Equiv.Perm (Fin 5)}
    (h : Reduces π ρ) (u : Fin (5 + m)) :
    (∃ i : Fin 5, u.val = i.val ∧ (π u).val = (ρ i).val) ∨ (5 ≤ u.val ∧ 5 ≤ (π u).val) := by
  rcases Nat.lt_or_ge u.val 5 with hu | hu
  · left
    refine ⟨⟨u.val, hu⟩, rfl, ?_⟩
    have := h ⟨u.val, hu⟩
    rw [show Fin.castAdd m ⟨u.val, hu⟩ = u from Fin.ext rfl] at this
    rw [this]; rfl
  · right
    refine ⟨hu, ?_⟩
    by_contra hc
    have hc' : (π u).val < 5 := by omega
    have := h (ρ.symm ⟨(π u).val, hc'⟩)
    rw [Equiv.apply_symm_apply, show Fin.castAdd m ⟨(π u).val, hc'⟩ = π u from Fin.ext rfl] at this
    have := congrArg Fin.val (π.injective this)
    have h5 := (ρ.symm ⟨(π u).val, hc'⟩).isLt
    simp only [Fin.val_castAdd] at this
    omega

/-- The numbers of the spokes by labels and by positions agree. Here `x` is the label in the block
that belongs to the list of the paper. -/
theorem spokes_agree {m : ℕ} {π : Equiv.Perm (Fin (5 + m))} {ρ : Equiv.Perm (Fin 5)}
    (h : Reduces π ρ) (x : Fin (5 + m)) (s t : ℕ → ℕ) (h1 : ∀ i : Fin 5, s i.val = t (ρ i).val)
    (h2 : s x.val = t (π x).val) (h3 : ∀ i, 5 ≤ i → i ≠ x.val → s i = 0)
    (h4 : ∀ i, 5 ≤ i → i ≠ (π x).val → t i = 0) (u : Fin (5 + m)) : s u.val = t (π u).val := by
  rcases positions h u with ⟨i, hi, hi'⟩ | ⟨hu, hu'⟩
  · rw [hi, hi']; exact h1 i
  · by_cases hx : u = x
    · rw [hx]; exact h2
    · rw [h3 _ hu fun e ↦ hx (Fin.ext e),
        h4 _ hu' fun e ↦ hx (π.injective (Fin.ext e))]

/-- The ends of the spokes outside the matching have different colours. -/
theorem spokes_colour {m : ℕ} {π : Equiv.Perm (Fin (5 + m))} {ρ : Equiv.Perm (Fin 5)}
    (h : Reduces π ρ) (x : Fin (5 + m)) (s : ℕ → ℕ) (c c' : ℕ → Bool)
    (h1 : ∀ i : Fin 5, s i.val ≠ 0 → c i.val ≠ c' (ρ i).val) (h2 : c x.val ≠ c' (π x).val)
    (h3 : ∀ i, 5 ≤ i → i ≠ x.val → s i = 0) (u : Fin (5 + m)) (hu0 : s u.val ≠ 0) :
    c u.val ≠ c' (π u).val := by
  rcases positions h u with ⟨i, hi, hi'⟩ | ⟨hu, -⟩
  · rw [hi] at hu0 ⊢; rw [hi']; exact h1 i hu0
  · by_cases hx : u = x
    · rw [hx]; exact h2
    · exact absurd (h3 _ hu fun e ↦ hx (Fin.ext e)) hu0

/-- **Lemma 13.9**, four distinct end labels. -/
theorem petersenApartStatement : PetersenApartStatement := by
  intro m π ρ h4 hm hred hadj hends
  have pos : ∀ x : Fin (5 + m), 5 ≤ x.val → 5 ≤ (π x).val := fun x hx ↦ by
    rcases positions hred x with ⟨i, hi, -⟩ | h
    · have := i.isLt; omega
    · exact h.2
  have l2 : 2 < 5 + m := by omega
  have l0 : 0 < 5 + m := by omega
  rcases classify ρ hadj hends with ⟨r0, r1, r2, r3, r4⟩ | ⟨r0, r1, r2, r3, r4⟩
  · -- the label following `4`
    let x : Fin (5 + m) := ⟨5, by omega⟩
    have hx : x.val = 5 := rfl
    have hy := pos x le_rfl
    have hy' := (π x).isLt
    rcases Nat.mod_two_eq_zero_or_one (π x).val with hy2 | hy2
    · refine hasTheta_of_table π (fun b ↦ if b then rBe (π x).val else rA2) s2 (tBe (π x).val)
        (fun b ↦ if b then cBe else cA2) (true, π x) (true, ⟨0, l0⟩) ?_ ?_ ?_ ?_ ?_ ?_
      · intro h
        have := congrArg (fun v ↦ v.2.val) h
        simp only at this; omega
      · refine spokes_agree hred x s2 _ ?_ ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, s2, tBe]
        · rw [hx, show s2 5 = 5 from rfl]; unfold tBe; split_ifs <;> omega
        · intro i h5 hi; rw [hx] at hi; unfold s2; split_ifs <;> omega
        · intro i h5 hi; simp only [tBe]; split_ifs <;> omega
      · intro i
        simpa using (row_A2 hm h4 i.isLt).1
      · intro i
        have := row_Be hm h4 hy hy' hy2 i.isLt
        simp only [Prod.mk.injEq, true_and, Fin.ext_iff, ↓reduceIte]
        split_ifs with h
        · exact this.1 h
        · exact this.2.1 h
      · rintro (_ | _) i
        · simpa using (row_A2 hm h4 i.isLt).2
        · simpa using (row_Be hm h4 hy hy' hy2 i.isLt).2.2
      · refine spokes_colour hred x s2 cA2 cBe ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, s2, cA2, cBe]
        · refine bool_ne ?_
          rw [cA2_iff, cBe_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega
        · intro i h5 hi; rw [hx] at hi; unfold s2; split_ifs <;> omega
    · refine hasTheta_of_table π (fun b ↦ if b then rBo (π x).val else rA1) s1 (tBo (π x).val)
        (fun b ↦ if b then cBo else cA1) (false, ⟨2, l2⟩) (true, π x) (by simp) ?_ ?_ ?_ ?_ ?_
      · refine spokes_agree hred x s1 _ ?_ ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, s1, tBo] <;> omega
        · unfold s1 tBo; split_ifs <;> omega
        · intro i h5 hi; rw [hx] at hi; unfold s1; split_ifs <;> omega
        · intro i h5 hi; simp only [tBo]; split_ifs <;> omega
      · intro i
        have := row_A1 hm h4 i.isLt
        simp only [Prod.mk.injEq, true_and, Fin.ext_iff, Bool.false_eq_true, false_and, or_false,
          ↓reduceIte]
        split_ifs with h
        · exact this.1 h
        · exact this.2.1 h
      · intro i
        have := row_Bo hm h4 hy hy' hy2 i.isLt
        simp only [Prod.mk.injEq, true_and, Fin.ext_iff, Bool.true_eq_false, false_and, false_or,
          ↓reduceIte]
        split_ifs with h
        · exact this.1 h
        · exact this.2.1 h
      · rintro (_ | _) i
        · simpa using (row_A1 hm h4 i.isLt).2.2
        · simpa using (row_Bo hm h4 hy hy' hy2 i.isLt).2.2
      · refine spokes_colour hred x s1 cA1 cBo ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, s1, cA1, cBo]
        · refine bool_ne ?_
          rw [cA1_iff, cBo_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega
        · intro i h5 hi; rw [hx] at hi; unfold s1; split_ifs <;> omega
  · -- the label preceding `0`
    let x : Fin (5 + m) := ⟨4 + m, by omega⟩
    have hx : x.val = 4 + m := rfl
    have hy := pos x (by simp only [x]; omega)
    have hy' := (π x).isLt
    rcases Nat.mod_two_eq_zero_or_one (π x).val with hy2 | hy2
    · refine hasTheta_of_table π (fun b ↦ if b then rBe (π x).val else rA4 (4 + m)) (s4 (4 + m))
        (tBe (π x).val)
        (fun b ↦ if b then cBe else cA4) (true, π x) (true, ⟨0, l0⟩) ?_ ?_ ?_ ?_ ?_ ?_
      · intro h
        have := congrArg (fun v ↦ v.2.val) h
        simp only at this; omega
      · refine spokes_agree hred x (s4 (4 + m)) _ ?_ ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, s4, tBe]
        · unfold s4 tBe; split_ifs <;> omega
        · intro i h5 hi; simp only [s4, x] at hi ⊢; split_ifs <;> omega
        · intro i h5 hi; simp only [tBe]; split_ifs <;> omega
      · intro i
        simpa using (row_A4 hm h4 i.isLt).1
      · intro i
        have := row_Be hm h4 hy hy' hy2 i.isLt
        simp only [Prod.mk.injEq, true_and, Fin.ext_iff, ↓reduceIte]
        split_ifs with h
        · exact this.1 h
        · exact this.2.1 h
      · rintro (_ | _) i
        · simpa using (row_A4 hm h4 i.isLt).2
        · simpa using (row_Be hm h4 hy hy' hy2 i.isLt).2.2
      · refine spokes_colour hred x (s4 (4 + m)) cA4 cBe ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, cA4, cBe]
        · refine bool_ne ?_
          rw [cA4_iff, cBe_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega
        · intro i h5 hi; simp only [s4, x] at hi ⊢; split_ifs <;> omega
    · refine hasTheta_of_table π (fun b ↦ if b then rBo (π x).val else rA3 (4 + m)) (s3 (4 + m))
        (tBo (π x).val)
        (fun b ↦ if b then cBo else cA3) (false, ⟨2, l2⟩) (true, π x) (by simp) ?_ ?_ ?_ ?_ ?_
      · refine spokes_agree hred x (s3 (4 + m)) _ ?_ ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, s3, tBo] <;> (try split_ifs) <;> omega
        · unfold s3 tBo; split_ifs <;> omega
        · intro i h5 hi; simp only [s3, x] at hi ⊢; split_ifs <;> omega
        · intro i h5 hi; simp only [tBo]; split_ifs <;> omega
      · intro i
        have := row_A3 hm h4 i.isLt
        simp only [Prod.mk.injEq, true_and, Fin.ext_iff, Bool.false_eq_true, false_and, or_false,
          ↓reduceIte]
        split_ifs with h
        · exact this.1 h
        · exact this.2.1 h
      · intro i
        have := row_Bo hm h4 hy hy' hy2 i.isLt
        simp only [Prod.mk.injEq, true_and, Fin.ext_iff, Bool.true_eq_false, false_and, false_or,
          ↓reduceIte]
        split_ifs with h
        · exact this.1 h
        · exact this.2.1 h
      · rintro (_ | _) i
        · simpa using (row_A3 hm h4 i.isLt).2.2
        · simpa using (row_Bo hm h4 hy hy' hy2 i.isLt).2.2
      · refine spokes_colour hred x (s3 (4 + m)) cA3 cBo ?_ ?_ ?_
        · intro i; fin_cases i <;> simp [r0, r1, r2, r3, r4, s3, cA3, cBo] <;> omega
        · refine bool_ne ?_
          rw [cA3_iff, cBo_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> omega
        · intro i h5 hi; simp only [s3, x] at hi ⊢; split_ifs <;> omega

end JApart
end FrankPermutation
end GraphPuzzles
