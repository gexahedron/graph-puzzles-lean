module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Signed permutation snarks: adapted strips (Section 8.1)

Concatenation of current systems, the maximality of `E` (`eq:blk:max`), and the existence and
the basic properties of adapted strips (`eq:blk:oddsum`).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Ada

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ## Concatenation -/

/-- Two current systems on an initial block and on the rest of a strip are combined. -/
theorem s8ConcatStatement : S8ConcatStatement := by
  intro ι _ T J a a' a'' b b' b'' hJ _ h1 h2
  obtain ⟨x₁, y₁, c₁, rfl, rfl, rfl, rfl⟩ := h1
  obtain ⟨x₂, y₂, c₂, hx, rfl, hy, rfl⟩ := h2
  have l₁ : (T.restrict J).len = J.card := hJ.len_restrict
  have l₂ : (T.erase J).len = T.len - J.card := hJ.len_erase
  have hle := hJ.card_le
  rw [l₁] at hx hy
  -- the combined sequences and their values on the two parts
  let X : ℕ → ZMod 5 := fun j ↦ if j ≤ J.card then x₁ j else x₂ (j - J.card)
  let Y : ℕ → ZMod 5 := fun j ↦ if j ≤ J.card then y₁ j else y₂ (j - J.card)
  have X1 : ∀ j, j ≤ J.card → X j = x₁ j := fun j h ↦ by simp only [X, h, ↓reduceIte]
  have Y1 : ∀ j, j ≤ J.card → Y j = y₁ j := fun j h ↦ by simp only [Y, h, ↓reduceIte]
  have X2 : ∀ j, X (J.card + j) = x₂ j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.add_zero, X1 _ le_rfl, hx]
    · have : ¬ J.card + j ≤ J.card := by omega
      simp only [X, this, ↓reduceIte, Nat.add_sub_cancel_left]
  have Y2 : ∀ j, Y (J.card + j) = y₂ j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [Nat.add_zero, Y1 _ le_rfl, hy]
    · have : ¬ J.card + j ≤ J.card := by omega
      simp only [Y, this, ↓reduceIte, Nat.add_sub_cancel_left]
  have key : ∀ i ∈ T.α,
      Y (T.rkB i + 1) - Y (T.rkB i) = sg (T.ρ i) * (X (T.rkA i + 1) - X (T.rkA i)) ∧
        X (T.rkA i + 1) ≠ X (T.rkA i) := by
    intro i hi
    by_cases hiJ : i ∈ J
    · have m : i ∈ (T.restrict J).α := hJ.mem_restrict.mpr hiJ
      have e1 := hJ.rkA_eq_add hiJ
      have e2 := hJ.rkB_eq_add hiJ
      have b1 := hJ.rkA_lt hiJ
      have b2 := hJ.rkB_lt hiJ
      rw [X1 _ (by omega), X1 _ (by omega), Y1 _ (by omega), Y1 _ (by omega), e1, e2,
        Nat.zero_add, Nat.zero_add]
      exact ⟨c₁.ratio i m, c₁.step i m⟩
    · have m : i ∈ (T.erase J).α := T.mem_erase_α.mpr ⟨hi, hiJ⟩
      have b1 : 0 + J.card ≤ T.rkA i := (hJ.rkA_of_notMem hi hiJ).resolve_left (by omega)
      have b2 : 0 + J.card ≤ T.rkB i := (hJ.rkB_of_notMem hi hiJ).resolve_left (by omega)
      have e1 := hJ.rkA_erase_of_le hi b1
      have e2 := hJ.rkB_erase_of_le hi b2
      have f1 : T.rkA i = J.card + (T.erase J).rkA i := by omega
      have f2 : T.rkB i = J.card + (T.erase J).rkB i := by omega
      rw [f1, f2, Nat.add_assoc, Nat.add_assoc, X2, X2, Y2, Y2]
      exact ⟨c₂.ratio i m, c₂.step i m⟩
  refine ⟨X, Y, ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ (key i hi).1, fun i hi ↦ (key i hi).2⟩,
    X1 0 (Nat.zero_le _), ?_, Y1 0 (Nat.zero_le _), ?_⟩
  · by_cases h : j ≤ J.card
    · rw [X1 j h]; exact c₁.x_ne j (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
      rw [X2]; exact c₂.x_ne k (by omega)
  · by_cases h : j ≤ J.card
    · rw [Y1 j h]; exact c₁.y_ne j (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
      rw [Y2]; exact c₂.y_ne k (by omega)
  · rw [l₂, ← X2, Nat.add_sub_cancel' hle]
  · rw [l₂, ← Y2, Nat.add_sub_cancel' hle]

/-! ## Ratio classes of a set of labels -/

/-- The ratio classes of `T|J` as subsets of `J`. -/
theorem ratioClass_restrict_eq {J : Finset ι} (hJ : J ⊆ T.labels) (τ : ℤˣ) :
    (T.restrict J).ratioClass τ = J.filter fun i ↦ T.ρ i = τ := by
  ext i
  rw [Strip.mem_ratioClass, Strip.mem_restrict_α, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨T.mem_labels.mp (hJ h.1), h.1⟩, h.2⟩⟩

/-- The sizes of the two ratio classes of `J` add up to `|J|`. -/
theorem card_filter_add {J : Finset ι} (hJ : J ⊆ T.labels) :
    (J.filter fun i ↦ T.ρ i = 1).card + (J.filter fun i ↦ T.ρ i = -1).card = J.card := by
  rw [← ratioClass_restrict_eq hJ, ← ratioClass_restrict_eq hJ, Strip.card_ratioClass_add,
    T.len_restrict_of_subset hJ]

/-- `T.multBits lam` has multiplier `lam`. -/
theorem hasMult_multBits (T : Strip ι) (lam : ℤˣ) : T.HasMult (T.multBits lam) lam :=
  fun _ _ ↦ decide_eq_true_iff

/-! ## The interval `E` -/

/-- Equation (29) (`eq:blk:max`), and the independence of the choice of `E` from the cut form. -/
theorem s8MaxStatement (hSame : S7SameStatement) (hDO : S7DoublyOddStatement)
    (hHyp : S7HypStatement) : S8MaxStatement := by
  intro ι _ T E hE
  refine ⟨fun U hU ↦ ⟨(hHyp ι T U hU).2.2.2.2 E hE.1, fun J hJ ↦
    hE.2 J ((hHyp ι U T (hSame ι T U hU).1).2.2.2.2 J hJ)⟩, fun X hX hev hlen hEX ↦ ?_⟩
  have hlt := Finset.card_lt_card hEX
  have h2 := hE.1.1.2.1
  have hsub := hX.subset
  have hnot : ¬ T.DoublyOdd X := fun h ↦ absurd (hE.2 X h) (by omega)
  rw [hDO ι T T X .refl hX (by omega) hlen, ratioClass_restrict_eq hsub,
    ratioClass_restrict_eq hsub] at hnot
  have hsum := card_filter_add hsub
  rw [Nat.odd_iff, Nat.odd_iff] at hnot
  rw [Nat.even_iff] at hev ⊢
  rw [Nat.even_iff]
  omega

/-! ## Adapted strips -/

/-- A block of `T|P` is a block of `T`, with offsets increased by `|R|`. -/
theorem isBlockAt_of_erase {R J : Finset ι} {p q : ℕ} (hR : T.IsBlockAt R 0 0)
    (h : (T.erase R).IsBlockAt J p q) : T.IsBlockAt J (R.card + p) (R.card + q) := by
  have hr : ∀ i ∈ J, T.rkA i = R.card + (T.erase R).rkA i ∧
      T.rkB i = R.card + (T.erase R).rkB i ∧ i ∈ T.α := by
    intro i hi
    obtain ⟨m, n⟩ := T.mem_erase_α.mp (h.mem_α hi)
    have b1 := (hR.rkA_of_notMem m n).resolve_left (by omega)
    have b2 := (hR.rkB_of_notMem m n).resolve_left (by omega)
    have e1 := hR.rkA_erase_of_le m b1
    have e2 := hR.rkB_erase_of_le m b2
    exact ⟨by omega, by omega, m⟩
  refine Strip.isBlockAt_of_bounds h.nonempty
    (fun i hi ↦ T.mem_labels.mpr (hr i hi).2.2) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have := h.le_rkA hi; have := h.rkA_lt hi; have := (hr i hi).1; omega
  · have := h.le_rkB hi; have := h.rkB_lt hi; have := (hr i hi).2.1; omega

/-- Adapted strips: existence, the strip `T|P`, and the parity of `t(P)`. -/
theorem s8AdaptedStatement (hMoves : S7MovesStatement) (hBlock : S7BlockStatement)
    (hDO : S7DoublyOddStatement) (hSum : BlockSumStatement) : S8AdaptedStatement := by
  intro ι _ T R hodd hR
  obtain ⟨⟨hCI, h2, hle⟩, -⟩ := id hR
  -- the parities of the two ratio classes of `R` in a cut form in which `R` is a block
  have classes : ∀ U : Strip ι, T.SameDisplay U → U.IsBlock R →
      Odd (R.filter fun i ↦ U.ρ i = 1).card ∧ Odd (R.filter fun i ↦ U.ρ i = -1).card := by
    intro U hU hUR
    have := (hDO ι T U R hU hUR h2 hle).mp hR
    rwa [ratioClass_restrict_eq hUR.subset, ratioClass_restrict_eq hUR.subset] at this
  refine ⟨?_, fun hA ↦ ?_⟩
  · obtain ⟨p, q, -, hq, -, -, -, hF⟩ := (hBlock ι T R).2.2 hCI |>.2
    have hU := ((hMoves ι T).2.2.2.2 p q hq.le).2
    have hUlen : (T.cutAt p q).len = T.len := List.length_rotate ..
    generalize T.cutAt p q = U at hF hU hUlen
    by_cases hev : Even ((U.erase R).ratioClass 1).card
    · exact ⟨U, hU, hF, hev⟩
    · refine ⟨U.negRho, hU.negRho, U.negRho_isBlockAt_iff.mpr hF, ?_⟩
      have e : U.negRho.erase R = (U.erase R).negRho := rfl
      have hc := (classes U hU hF.isBlock)
      have hs := card_filter_add (T := U) hF.subset
      have hl := hF.len_erase
      have ho : Odd (U.erase R).len := by
        have := hc.1; have := hc.2
        rw [Nat.odd_iff] at *
        omega
      rw [e, Strip.ratioClass_negRho]
      by_contra hne
      exact hev ((Strip.odd_card_ratioClass_neg_iff _ 1 ho).mp (Nat.not_even_iff_odd.mp hne))
  · obtain ⟨hB, hev⟩ := hA
    have hc := classes T .refl hB.isBlock
    have hs := card_filter_add (T := T) hB.subset
    have hl := hB.len_erase
    have hRe : Even R.card := by rw [← hs]; exact hc.1.add_odd hc.2
    have ho : Odd (T.erase R).len := by
      rw [Nat.odd_iff] at *; rw [Nat.even_iff] at hRe; omega
    have h3 : 3 ≤ (T.erase R).len := by rw [Nat.odd_iff] at ho; omega
    refine ⟨hRe, h2, hB.subset, by omega, ho, h3, T.labels_erase R, hc.1, hc.2,
      fun i hi ↦ ?_, fun J p q h ↦ isBlockAt_of_erase hB h, ?_⟩
    · obtain ⟨m, n⟩ := T.mem_erase_α.mp hi
      have b1 := (hB.rkA_of_notMem m n).resolve_left (by omega)
      have b2 := (hB.rkB_of_notMem m n).resolve_left (by omega)
      have e1 := hB.rkA_erase_of_le m b1
      have e2 := hB.rkB_erase_of_le m b2
      exact ⟨by omega, by omega⟩
    · have hb : (T.erase R).IsBlockAt (T.erase R).labels 0 0 :=
        (T.erase R).isBlockAt_labels (by omega)
      rw [hSum ι (T.erase R) _ 1 _ 0 0 (hasMult_multBits _ 1) hb, Nat.add_zero, Nat.mul_zero,
        Nat.zero_add]
      have e : ((T.erase R).labels.filter fun i ↦ (T.erase R).ρ i ≠ 1) =
          (T.erase R).ratioClass (-1) := by
        ext i
        rw [Finset.mem_filter, Strip.mem_ratioClass, Strip.mem_labels, unit_ne_one_iff]
      rw [e]
      exact (Strip.odd_card_ratioClass_neg_iff _ 1 ho).mpr hev

end S8Ada
end SignedPermutationSnarks
end GraphPuzzles
