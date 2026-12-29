module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S7Statements

@[expose] public section

/-!
# Expanding the exceptional display

Lemma 7.5 of *Graph Puzzles V.8* (`S7ExpandOddStatement`, `S7ExpandEvenStatement`): if the
standard replacement of a replaceable or erasable common interval is exceptional, then the
display has a nowhere-zero `𝔽₅`-flow. The interval occupies the first places of both rows.

`closed_odd` and `closed_even` treat the case in which consecutive labels of the second row of
the exceptional display differ by `2`; the other case is reduced to it by `flip`, which reverses
the direction of `C_A` and keeps the interval at the first places.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Exp

variable {ι : Type} [DecidableEq ι]

/-- A closed current system of `-ρ` gives one of `ρ`. -/
theorem closed_of_negRho (hSame : S7SameStatement) {T : Strip ι}
    (h : T.negRho.Closed 1 (-1)) : T.Closed 1 (-1) :=
  (hSame ι T T.negRho (.negRho .refl)).2.2.2.2.1.mp h

/-- The first row `A ++ A'` is replaced by `A.reverse ++ A'.reverse`: the direction of `C_A` is
reversed, and the labels of `A` stay at the first places. -/
def flip (T : Strip ι) (A A' : List ι) (h : T.α = A ++ A') : Strip ι where
  α := A.reverse ++ A'.reverse
  β := T.β
  ρ := T.ρ
  nodup := by
    have h1 : (A ++ A').Nodup := h ▸ T.nodup
    exact (((List.reverse_perm A).append (List.reverse_perm A')).nodup_iff).mpr h1
  perm := ((List.reverse_perm A).append (List.reverse_perm A')).trans (h ▸ T.perm)

theorem closed_of_flip (hSame : S7SameStatement) (hMoves : S7MovesStatement) {T : Strip ι}
    {A A' : List ι} (h : T.α = A ++ A') (hc : (flip T A A' h).Closed 1 (-1)) :
    T.Closed 1 (-1) := by
  refine (hSame ι T (flip T A A' h) ((hMoves ι T).1 _ (Or.inr ?_) rfl fun _ _ ↦ rfl)).2.2.2.2.1.mp
    hc
  rw [h, List.reverse_append]
  exact List.isRotated_append

/-- The strip of the interval after `flip`. -/
theorem restrict_flip {T : Strip ι} {A A' : List ι} (h : T.α = A ++ A') :
    (flip T A A' h).restrict A.toFinset = (T.restrict A.toFinset).revA := by
  have hd : ∀ a ∈ A', a ∉ A := fun a ha ha' ↦
    (List.nodup_append.mp (h ▸ T.nodup : (A ++ A').Nodup)).2.2 a ha' a ha rfl
  have h1 : A'.filter (· ∈ A.toFinset) = [] := by
    simpa [List.filter_eq_nil_iff] using hd
  have h2 : A'.reverse.filter (· ∈ A.toFinset) = [] := by
    rw [List.filter_reverse, h1, List.reverse_nil]
  apply Strip.ext'
  · change (A.reverse ++ A'.reverse).filter (· ∈ A.toFinset)
      = (T.α.filter (· ∈ A.toFinset)).reverse
    rw [h, List.filter_append, List.filter_append, h1, h2, List.append_nil, List.append_nil,
      List.filter_reverse]
  · rfl
  · rfl

/-! ## Replaceable intervals -/

/-- The conditions on the strip of a replaceable interval, for the ratio `s`. -/
structure OddCtx (W : Strip ι) (s : ℤˣ) : Prop where
  odd : Odd W.len
  three : 3 ≤ W.len
  shape : W.IsPrimitive ∨ W.IsConstant
  cls : Odd (W.ratioClass s).card

theorem isConstant_negRho {W : Strip ι} (h : W.IsConstant) : W.negRho.IsConstant := by
  obtain ⟨τ, h⟩ := h
  exact ⟨-τ, fun i hi ↦ congrArg Neg.neg (h i hi)⟩

theorem isConstant_revA {W : Strip ι} (h : W.IsConstant) : W.revA.IsConstant := by
  obtain ⟨τ, h⟩ := h
  exact ⟨τ, fun i hi ↦ h i (W.mem_revA_α.mp hi)⟩

theorem OddCtx.negRho {W : Strip ι} {s : ℤˣ} (h : OddCtx W s) : OddCtx W.negRho (-s) where
  odd := h.odd
  three := h.three
  shape := h.shape.imp W.isPrimitive_negRho_iff.mpr isConstant_negRho
  cls := by rw [Strip.ratioClass_negRho, neg_neg]; exact h.cls

theorem OddCtx.revA {W : Strip ι} {s : ℤˣ} (h : OddCtx W s) : OddCtx W.revA s where
  odd := by rw [Strip.revA_len]; exact h.odd
  three := by rw [Strip.revA_len]; exact h.three
  shape := h.shape.imp W.isPrimitive_revA_iff.mpr isConstant_revA
  cls := by rw [Strip.ratioClass_revA]; exact h.cls

/-- The odd case for the second row `(0, 2, 4, 1, 3)` and the ratio `τ = 1`. -/
theorem closed_odd_one (hPent : S7PentOddStatement) (hQuad : S7OddQuadStatement) {T : Strip ι}
    {A B : List ι} {c : Fin 5 → ι} (hAB : A.toFinset = B.toFinset)
    (hα : T.α = A ++ [c 1, c 2, c 3, c 4]) (hβ : T.β = B ++ [c 2, c 4, c 1, c 3])
    (h1 : T.ρ (c 1) = -1) (h2 : T.ρ (c 2) = -1) (h3 : T.ρ (c 3) = 1) (h4 : T.ρ (c 4) = 1)
    (hW : OddCtx (T.restrict A.toFinset) 1) : T.Closed 1 (-1) := by
  refine hPent ι T A B c hAB hα hβ h1 h2 h3 h4 ?_
  rcases hQuad ι _ hW.odd hW.three hW.shape hW.cls with h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

/-- The odd case for the second row `(0, 2, 4, 1, 3)`. -/
theorem closed_odd (hSame : S7SameStatement) (hPent : S7PentOddStatement)
    (hQuad : S7OddQuadStatement) {T : Strip ι} {A B : List ι} {c : Fin 5 → ι} {s : ℤˣ}
    (hAB : A.toFinset = B.toFinset)
    (hα : T.α = A ++ [c 1, c 2, c 3, c 4]) (hβ : T.β = B ++ [c 2, c 4, c 1, c 3])
    (h1 : T.ρ (c 1) = -s) (h2 : T.ρ (c 2) = -s) (h3 : T.ρ (c 3) = s) (h4 : T.ρ (c 4) = s)
    (hW : OddCtx (T.restrict A.toFinset) s) : T.Closed 1 (-1) := by
  rcases unit_cases s with rfl | rfl
  · exact closed_odd_one hPent hQuad hAB hα hβ h1 h2 h3 h4 hW
  · refine closed_of_negRho hSame (closed_odd_one hPent hQuad (T := T.negRho) hAB hα hβ
      ?_ ?_ ?_ ?_ ?_)
    · rw [Strip.negRho_ρ, h1, neg_neg]
    · rw [Strip.negRho_ρ, h2, neg_neg]
    · rw [Strip.negRho_ρ, h3, neg_neg]
    · rw [Strip.negRho_ρ, h4, neg_neg]
    · have h := hW.negRho
      rw [neg_neg] at h
      exact h

/-- **Lemma 7.5** for a replaceable interval. -/
theorem s7ExpandOddStatement (hSame : S7SameStatement) (hMoves : S7MovesStatement)
    (hPent : S7PentOddStatement) (hRows : S7PentRowsStatement) (hQuad : S7OddQuadStatement) :
    S7ExpandOddStatement := by
  intro ι _ T I r τ hI h2 hrep hr hτ hex
  obtain ⟨c, j, s, hc, hα, hβ⟩ := hRows ι _ hex
  rw [hI.contract_α hr, List.take_zero, List.nil_append, Nat.zero_add] at hα
  rw [hI.contract_β hr, List.take_zero, List.nil_append, Nat.zero_add] at hβ
  obtain ⟨hr0, hα'⟩ := List.cons.inj hα
  have hA : (T.α.take I.card).toFinset = I := hI.segA_toFinset
  have hB : (T.β.take I.card).toFinset = I := hI.segB_toFinset
  have hαT : T.α = T.α.take I.card ++ [c 1, c 2, c 3, c 4] := by
    rw [← hα', List.take_append_drop]
  have hW : OddCtx (T.restrict (T.α.take I.card).toFinset) τ := by
    rw [hA]
    have h3 : 3 ≤ I.card := by
      obtain ⟨k, hk⟩ := hrep.1
      omega
    exact ⟨by rw [hI.len_restrict]; exact hrep.1, by rw [hI.len_restrict]; exact h3, hrep.2, hτ⟩
  have h0 : (T.contract I r τ).ρ (c 0) = τ := by rw [← hr0, Strip.contract_ρ_self]
  have hne : ∀ i : Fin 5, i ≠ 0 → (T.contract I r τ).ρ (c i) = T.ρ (c i) := fun i hi ↦
    Strip.contract_ρ_of_ne (T := T) I (by rw [hr0]; exact fun h ↦ hi (hc h)) τ
  rcases hβ with ⟨hβ, r0, r1, r2, r3, r4⟩ | ⟨hβ, r0, r1, r2, r3, r4⟩
  · obtain ⟨hj, hβ'⟩ := List.cons.inj hβ
    have hj3 : j = 3 :=
      (by decide : ∀ j : Fin 5, 0 = j + 2 → j = 3) j (hc (hr0.symm.trans hj))
    subst hj3
    obtain rfl : τ = s := h0.symm.trans r2
    have hβT : T.β = T.β.take I.card ++ [c 2, c 4, c 1, c 3] := by
      conv_lhs => rw [← List.take_append_drop I.card T.β, hβ']
      rfl
    exact closed_odd hSame hPent hQuad (hA.trans hB.symm) hαT hβT
      ((hne 1 (by decide)).symm.trans r3) ((hne 2 (by decide)).symm.trans r4)
      ((hne 3 (by decide)).symm.trans r0) ((hne 4 (by decide)).symm.trans r1) hW
  · obtain ⟨hj, hβ'⟩ := List.cons.inj hβ
    have hj2 : j = 2 :=
      (by decide : ∀ j : Fin 5, 0 = j - 2 → j = 2) j (hc (hr0.symm.trans hj))
    subst hj2
    obtain rfl : τ = s := h0.symm.trans r2
    have hβT : T.β = T.β.take I.card ++ [c 3, c 1, c 4, c 2] := by
      conv_lhs => rw [← List.take_append_drop I.card T.β, hβ']
      rfl
    refine closed_of_flip hSame hMoves hαT
      (closed_odd hSame hPent hQuad (A := (T.α.take I.card).reverse) (B := T.β.take I.card)
        (c := fun i ↦ c (-i)) (s := τ) ?_ rfl hβT
        ((hne 4 (by decide)).symm.trans r3) ((hne 3 (by decide)).symm.trans r4)
        ((hne 2 (by decide)).symm.trans r0) ((hne 1 (by decide)).symm.trans r1) ?_)
    · rw [List.toFinset_reverse]; exact hA.trans hB.symm
    · rw [List.toFinset_reverse, restrict_flip]; exact hW.revA

/-! ## Erasable intervals -/

/-- The conditions on the strip of an erasable interval. -/
structure EvenCtx (W : Strip ι) : Prop where
  even : Even W.len
  two : 2 ≤ W.len
  shape : W.IsPrimitive ∨ W.IsConstant
  cls : Even (W.ratioClass 1).card

theorem EvenCtx.negRho {W : Strip ι} (h : EvenCtx W) : EvenCtx W.negRho where
  even := h.even
  two := h.two
  shape := h.shape.imp W.isPrimitive_negRho_iff.mpr isConstant_negRho
  cls := by
    rw [Strip.ratioClass_negRho]
    exact (W.even_card_ratioClass_neg_iff 1 h.even).mpr h.cls

theorem EvenCtx.revA {W : Strip ι} (h : EvenCtx W) : EvenCtx W.revA where
  even := by rw [Strip.revA_len]; exact h.even
  two := by rw [Strip.revA_len]; exact h.two
  shape := h.shape.imp W.isPrimitive_revA_iff.mpr isConstant_revA
  cls := by rw [Strip.ratioClass_revA]; exact h.cls

/-- The quadruples `q⁺_j` are jumps of ratio `1` to which Lemma 5.1 (b) applies. -/
theorem qPlus_jump : ∀ j : Fin 5,
    IsJump 1 (s7QPlus j 0) (s7QPlus j 1) (s7QPlus j 2) (s7QPlus j 3) ∧
      s7QPlus j 1 ≠ -s7QPlus j 0 ∧ s7QPlus j 3 ≠ -s7QPlus j 2 := by
  unfold IsJump; decide

/-- The quadruples `q⁻_j` are jumps of ratio `-1` to which Lemma 5.1 (b) applies. -/
theorem qMinus_jump : ∀ j : Fin 5,
    IsJump (-1) (s7QMinus j 0) (s7QMinus j 1) (s7QMinus j 2) (s7QMinus j 3) ∧
      s7QMinus j 1 ≠ -s7QMinus j 0 ∧ s7QMinus j 3 ≠ -s7QMinus j 2 := by
  unfold IsJump; decide

/-- The even case for the second row `(j+2, j+4, j+1, j+3, j)` and `ρ_j = 1`. -/
theorem closed_even_one (hPent : S7PentEvenStatement) (hEasy : EasyBStatement) {T : Strip ι}
    {A B : List ι} {c : Fin 5 → ι} {j : Fin 5} (hAB : A.toFinset = B.toFinset)
    (hα : T.α = A ++ [c 0, c 1, c 2, c 3, c 4])
    (hβ : T.β = B ++ [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j])
    (h0 : T.ρ (c j) = 1) (h1 : T.ρ (c (j + 1)) = 1) (h2 : T.ρ (c (j + 2)) = 1)
    (h3 : T.ρ (c (j + 3)) = -1) (h4 : T.ρ (c (j + 4)) = -1)
    (hW : EvenCtx (T.restrict A.toFinset)) : T.Closed 1 (-1) := by
  refine hPent ι T A B c j hAB hα hβ h0 h1 h2 h3 h4 ?_
  have hE := (hEasy ι _ hW.even hW.two hW.cls hW.shape).2
  obtain ⟨i, hi, -⟩ := (T.restrict A.toFinset).exists_rkA_eq (j := 0) (by have := hW.two; omega)
  rcases unit_cases ((T.restrict A.toFinset).ρ i) with h | h
  · obtain ⟨hq, hq1, hq2⟩ := qPlus_jump j
    exact Or.inl (hE 1 _ _ _ _ ⟨i, (Strip.mem_ratioClass _).mpr ⟨hi, h⟩⟩ hq hq1 hq2)
  · obtain ⟨hq, hq1, hq2⟩ := qMinus_jump j
    exact Or.inr (hE (-1) _ _ _ _ ⟨i, (Strip.mem_ratioClass _).mpr ⟨hi, h⟩⟩ hq hq1 hq2)

/-- The even case for the second row `(j+2, j+4, j+1, j+3, j)`. -/
theorem closed_even (hSame : S7SameStatement) (hPent : S7PentEvenStatement)
    (hEasy : EasyBStatement) {T : Strip ι} {A B : List ι} {c : Fin 5 → ι} {j : Fin 5} {s : ℤˣ}
    (hAB : A.toFinset = B.toFinset) (hα : T.α = A ++ [c 0, c 1, c 2, c 3, c 4])
    (hβ : T.β = B ++ [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j])
    (h0 : T.ρ (c j) = s) (h1 : T.ρ (c (j + 1)) = s) (h2 : T.ρ (c (j + 2)) = s)
    (h3 : T.ρ (c (j + 3)) = -s) (h4 : T.ρ (c (j + 4)) = -s)
    (hW : EvenCtx (T.restrict A.toFinset)) : T.Closed 1 (-1) := by
  rcases unit_cases s with rfl | rfl
  · exact closed_even_one hPent hEasy hAB hα hβ h0 h1 h2 h3 h4 hW
  · refine closed_of_negRho hSame (closed_even_one hPent hEasy (T := T.negRho) hAB hα hβ
      ?_ ?_ ?_ ?_ ?_ hW.negRho)
    · rw [Strip.negRho_ρ, h0, neg_neg]
    · rw [Strip.negRho_ρ, h1, neg_neg]
    · rw [Strip.negRho_ρ, h2, neg_neg]
    · rw [Strip.negRho_ρ, h3, neg_neg]
    · rw [Strip.negRho_ρ, h4, neg_neg]

/-- **Lemma 7.5** for an erasable interval. -/
theorem s7ExpandEvenStatement (hSame : S7SameStatement) (hMoves : S7MovesStatement)
    (hPent : S7PentEvenStatement) (hRows : S7PentRowsStatement) (hEasy : EasyBStatement) :
    S7ExpandEvenStatement := by
  intro ι _ T I hI hera hex
  obtain ⟨c, j, s, -, hα, hβ⟩ := hRows ι _ hex
  rw [hI.erase_α, List.take_zero, List.nil_append, Nat.zero_add] at hα
  rw [hI.erase_β, List.take_zero, List.nil_append, Nat.zero_add] at hβ
  have hA : (T.α.take I.card).toFinset = I := hI.segA_toFinset
  have hB : (T.β.take I.card).toFinset = I := hI.segB_toFinset
  have hαT : T.α = T.α.take I.card ++ [c 0, c 1, c 2, c 3, c 4] := by
    rw [← hα, List.take_append_drop]
  have hW : EvenCtx (T.restrict (T.α.take I.card).toFinset) := by
    rw [hA]
    have h2 : 2 ≤ I.card := by
      obtain ⟨k, hk⟩ := hera.1
      have := hI.card_pos
      omega
    exact ⟨by rw [hI.len_restrict]; exact hera.1, by rw [hI.len_restrict]; exact h2,
      hera.2.2, hera.2.1⟩
  rcases hβ with ⟨hβ, r0, r1, r2, r3, r4⟩ | ⟨hβ, r0, r1, r2, r3, r4⟩
  · have hβT := (List.take_append_drop I.card T.β).symm
    rw [hβ] at hβT
    exact closed_even hSame hPent hEasy (hA.trans hB.symm) hαT hβT r0 r1 r2 r3 r4 hW
  · have hβT := (List.take_append_drop I.card T.β).symm
    rw [hβ] at hβT
    have e : ∀ j : Fin 5, 4 - (4 - j) = j ∧ 4 - (4 - j + 1) = j - 1 ∧ 4 - (4 - j + 2) = j - 2 ∧
        4 - (4 - j + 3) = j - 3 ∧ 4 - (4 - j + 4) = j - 4 := by decide
    obtain ⟨e0, e1, e2, e3, e4⟩ := e j
    refine closed_of_flip hSame hMoves hαT
      (closed_even hSame hPent hEasy (A := (T.α.take I.card).reverse) (B := T.β.take I.card)
        (c := fun i ↦ c (4 - i)) (j := 4 - j) (s := s) ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [List.toFinset_reverse]; exact hA.trans hB.symm
    · simp only [e0, e1, e2, e3, e4]; exact hβT
    · simp only [e0]; exact r0
    · simp only [e1]; exact r1
    · simp only [e2]; exact r2
    · simp only [e3]; exact r3
    · simp only [e4]; exact r4
    · rw [List.toFinset_reverse, restrict_flip]; exact hW.revA

end S7Exp
end SignedPermutationSnarks
end GraphPuzzles
