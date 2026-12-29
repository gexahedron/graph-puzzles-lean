module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S7Statements
public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Signed permutation snarks: the facts of Section 7 used in Section 9

The number of breaks outside a set of labels does not depend on the positions of the closing
edges. With this, `S9NeedOutsideStatement` follows from Lemma 7.3 (b), applied to a front form.
`S9NeedNoConstantStatement` is Lemma 7.7.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Need

variable {ι : Type} [DecidableEq ι]

/-- A front form is a cut form. -/
theorem sameDisplay_shiftPN (T : Strip ι) (a b : ℕ) : T.SameDisplay (T.shiftPN a b) := by
  have hA : ∀ a, T.SameDisplay ((fun U : Strip ι ↦ U.rotA 1)^[a] T) := by
    intro a
    induction a with
    | zero => exact .refl
    | succ a ih => rw [Function.iterate_succ_apply']; exact ih.rotA
  rw [Strip.shiftPN]
  induction b with
  | zero => exact hA a
  | succ b ih => rw [Function.iterate_succ_apply']; exact ih.rotB

theorem mem_outBreaks {T : Strip ι} {I : Finset ι} {k : ℕ} :
    k ∈ T.outBreaks I ↔ k < T.len ∧ T.IsBreakAt k ∧ (∀ i, T.β[k]? = some i → i ∉ I) ∧
      ∀ i, T.β[(k + 1) % T.len]? = some i → i ∉ I := by
  classical rw [Strip.outBreaks, Finset.mem_filter, Finset.mem_range]

/-- The two sets of breaks outside `I`, of the two designs, have the same size. -/
theorem card_outBreaks (T : Strip ι) (I : Finset ι) :
    (T.outBreaks I).card = T.breaksOutside I := by
  classical
  rw [Strip.outBreaks, Strip.breaksOutside]
  refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ and_congr_right fun _ ↦ ?_)
  rw [Strip.InFootprint]
  constructor
  · rintro ⟨h1, h2⟩ ⟨i, hi, h | h⟩
    exacts [h1 i h hi, h2 i h hi]
  · intro h
    exact ⟨fun i hi hI ↦ h ⟨i, hI, .inl hi⟩, fun i hi hI ↦ h ⟨i, hI, .inr hi⟩⟩

theorem getElem?_rotB (T : Strip ι) {k : ℕ} (hk : k < T.len) :
    (T.rotB (-1)).β[k]? = T.β[(k + 1) % T.len]? := by
  have hl : T.β.length = T.len := T.perm.length_eq.symm
  rw [Strip.rotB_β, List.getElem?_rotate (by omega), hl]

/-- The ratio of the label at the `β`-rank `k` after the closing edge of `C_B` is moved. -/
theorem rotB_ρ_at (T : Strip ι) {k : ℕ} {i : ι} (h : T.β[k]? = some i) :
    (T.rotB (-1)).ρ i = if k = 0 then -T.ρ i else T.ρ i := by
  have h0 : T.β.head? = some i ↔ k = 0 := by
    rw [List.head?_eq_getElem?, Strip.getElem?_β_iff]
    have := T.getElem?_β_iff.mp h
    constructor
    · rintro ⟨-, h'⟩; omega
    · rintro rfl; exact this
  rw [Strip.rotB_ρ]
  simp only [h0, neg_one_mul]

/-- Moving the closing edge of `C_B` moves every break by one place. -/
theorem isBreakAt_rotB (T : Strip ι) (h2 : 2 ≤ T.len) {k : ℕ} (hk : k < T.len) :
    (T.rotB (-1)).IsBreakAt k ↔ T.IsBreakAt ((k + 1) % T.len) := by
  have hm : (k + 1) % T.len < T.len := Nat.mod_lt _ (by omega)
  rw [Strip.IsBreakAt, Strip.IsBreakAt, Strip.rotB_len, getElem?_rotB T hk, getElem?_rotB T hm]
  refine exists_congr fun i ↦ exists_congr fun i' ↦ and_congr_right fun hi ↦
    and_congr_right fun hi' ↦ ?_
  rw [rotB_ρ_at T hi, rotB_ρ_at T hi']
  have hu : ∀ a b : ℤˣ, (-a = b ↔ a ≠ b) ∧ (a ≠ -b ↔ a = b) := by decide
  rcases Nat.lt_or_ge (k + 1) T.len with h | h
  · have e1 : (k + 1) % T.len = k + 1 := Nat.mod_eq_of_lt h
    rw [e1]
    rcases Nat.lt_or_ge (k + 2) T.len with h' | h'
    · have e2 : (k + 1 + 1) % T.len = k + 2 := Nat.mod_eq_of_lt h'
      have n1 : k + 1 ≠ T.len := by omega
      have n2 : k + 1 + 1 ≠ T.len := by omega
      simp [e2, n1, n2]
    · have e : k + 1 + 1 = T.len := by omega
      have n1 : k + 1 ≠ T.len := by omega
      simp only [e, n1, Nat.mod_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      exact (hu _ _).2
  · have e : k + 1 = T.len := by omega
    have e2 : (0 + 1) % T.len = 1 := Nat.mod_eq_of_lt (by omega)
    have n1 : 0 + 1 ≠ T.len := by omega
    simp only [e, e2, n1, Nat.mod_self, ↓reduceIte, one_ne_zero]
    exact (hu _ _).1

theorem card_outBreaks_rotA (T : Strip ι) (I : Finset ι) :
    ((T.rotA 1).outBreaks I).card = (T.outBreaks I).card := by
  classical
  have hρ : (T.rotA 1).ρ = T.ρ := by funext i; simp [Strip.rotA]
  have h : ∀ k, (T.rotA 1).IsBreakAt k ↔ T.IsBreakAt k := fun k ↦ by
    rw [Strip.IsBreakAt, Strip.IsBreakAt, Strip.rotA_len, Strip.rotA_β, hρ]
  rw [Strip.outBreaks, Strip.outBreaks, Strip.rotA_len, Strip.rotA_β]
  exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ by rw [h k])

theorem card_outBreaks_rotB (T : Strip ι) (I : Finset ι) (h2 : 2 ≤ T.len) :
    ((T.rotB (-1)).outBreaks I).card = (T.outBreaks I).card := by
  classical
  have key : ∀ k < T.len, (k ∈ (T.rotB (-1)).outBreaks I ↔ (k + 1) % T.len ∈ T.outBreaks I) := by
    intro k hk
    have hm : (k + 1) % T.len < T.len := Nat.mod_lt _ (by omega)
    rw [mem_outBreaks, mem_outBreaks, Strip.rotB_len, isBreakAt_rotB T h2 hk,
      getElem?_rotB T hk, getElem?_rotB T hm]
    exact and_congr_left fun _ ↦ iff_of_true hk hm
  have back : ∀ k < T.len, ((k + T.len - 1) % T.len + 1) % T.len = k := by
    intro k hk
    rw [Nat.mod_add_mod, show k + T.len - 1 + 1 = k + T.len by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hk]
  refine Finset.card_bij (fun k _ ↦ (k + 1) % T.len) (fun k hk ↦ (key k (mem_outBreaks.mp hk).1).mp hk) ?_ ?_
  · intro k hk l hl h
    have hk' : k < T.len := (mem_outBreaks.mp hk).1
    have hl' : l < T.len := (mem_outBreaks.mp hl).1
    have : k + 1 ≡ l + 1 [MOD T.len] := h
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 this) hk' hl'
  · intro k hk
    have hk' : k < T.len := (mem_outBreaks.mp hk).1
    refine ⟨(k + T.len - 1) % T.len, ?_, back k hk'⟩
    rw [key _ (Nat.mod_lt _ (by omega)), back k hk']
    exact hk

/-- The length and the number of breaks outside `I` are the same in every front form. -/
theorem shiftPN_outBreaks (T : Strip ι) (I : Finset ι) (h2 : 2 ≤ T.len) (a b : ℕ) :
    (T.shiftPN a b).len = T.len ∧ ((T.shiftPN a b).outBreaks I).card = (T.outBreaks I).card := by
  have hA : ∀ a, ((fun U : Strip ι ↦ U.rotA 1)^[a] T).len = T.len ∧
      (((fun U : Strip ι ↦ U.rotA 1)^[a] T).outBreaks I).card = (T.outBreaks I).card := by
    intro a
    induction a with
    | zero => exact ⟨rfl, rfl⟩
    | succ a ih =>
      rw [Function.iterate_succ_apply', Strip.rotA_len, card_outBreaks_rotA]
      exact ih
  rw [Strip.shiftPN]
  induction b with
  | zero => exact hA a
  | succ b ih =>
    rw [Function.iterate_succ_apply', Strip.rotB_len, card_outBreaks_rotB _ _ (by omega)]
    exact ih

/-- From **Lemma 7.3 (b)**. -/
theorem s9NeedOutsideStatement (hB : S7StandardBStatement) : S9NeedOutsideStatement := by
  intro ι _ T U I hodd hI hU
  obtain ⟨-, hc, hn⟩ := hI
  obtain ⟨a, b, rfl, hbl⟩ := hU
  obtain ⟨hl, ho⟩ := shiftPN_outBreaks T I (by omega) a b
  rw [← ho, card_outBreaks]
  refine ⟨fun r hr τ ↦ (hB ι _ _ I ⟨0, 0, hbl⟩ (.inl ⟨by omega, r, hr, τ, rfl⟩)).2.2,
    fun he ↦ (hB ι _ _ I ⟨0, 0, hbl⟩ (.inr ⟨?_, rfl⟩)).2.2⟩
  obtain ⟨s, hs⟩ := hodd
  obtain ⟨t, ht⟩ := he
  omega

/-- **Lemma 7.7.** -/
theorem s9NeedNoConstantStatement (hC : S7NoConstantStatement) : S9NeedNoConstantStatement := by
  intro ι _ T U I h1 h3 hI hU hconst
  obtain ⟨-, hc, hn⟩ := hI
  obtain ⟨a, b, rfl, hbl⟩ := hU
  by_contra he
  exact hC ι T _ I h1 h3 (sameDisplay_shiftPN T a b) ⟨0, 0, hbl⟩ (Nat.not_even_iff_odd.mp he)
    hc hn hconst

end S9Need
end SignedPermutationSnarks
end GraphPuzzles
