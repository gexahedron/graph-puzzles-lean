module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 9.5: counting breaks by lists, and the bits of a cut form

* `chg l`: the number of places where the list `l` of ratios changes.
* `breaks_eq`: the number of breaks of a strip from the ratios along its second row.
* `bitR_shiftPN`: the normalised bits do not depend on the positions of the closing edges.
* `bit_parity`: the bit of a label from its ratio, its rank and the size of a ratio class.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Thr

open Strip

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ### Changes along a list -/

/-- The number of pairs of consecutive entries that are different. -/
def chg : List ℤˣ → ℕ
  | x :: y :: l => (if x = y then 0 else 1) + chg (y :: l)
  | _ => 0

theorem chg_append {A B : List ℤˣ} (hA : A ≠ []) (hB : B ≠ []) :
    chg (A ++ B) = chg A + (if A.getLast? = B.head? then 0 else 1) + chg B := by
  induction A with
  | nil => exact absurd rfl hA
  | cons x A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons y B => simp [chg]
    | cons y A =>
      have := ih (by simp)
      simp only [List.cons_append, chg, List.getLast?_cons_cons] at this ⊢
      omega

theorem eq_of_chg_eq_zero {l : List ℤˣ} (h : chg l = 0) : ∀ x ∈ l, ∀ y ∈ l, x = y := by
  have key : ∀ x ∈ l, l.head? = some x := by
    induction l with
    | nil => simp
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
        rw [chg] at h
        have hab : a = b := by by_contra hne; simp [hne] at h
        have := ih (by omega)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · rw [← this x hx, hab]; rfl
  intro x hx y hy
  exact Option.some.inj ((key x hx).symm.trans (key y hy))

theorem chg_eq_zero {l : List ℤˣ} (h : ∀ k x y, l[k]? = some x → l[k + 1]? = some y → x = y) :
    chg l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have h0 : a = b := h 0 a b rfl rfl
      have := ih fun k x y hx hy ↦ h (k + 1) x y (by simpa using hx) (by simpa using hy)
      simp [chg, h0, this]

theorem chg_eq_sum (l : List ℤˣ) :
    chg l = ∑ k ∈ Finset.range (l.length - 1), if l[k]? = l[k + 1]? then 0 else 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      rw [chg, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', add_comm]
      simp

/-! ### Breaks -/

theorem len_β (T : Strip ι) : T.β.length = T.len := T.perm.length_eq.symm

/-- The ratios along the second row. -/
def row (T : Strip ι) : List ℤˣ := T.β.map T.ρ

theorem row_length (T : Strip ι) : (row T).length = T.len := by
  rw [row, List.length_map, len_β]

theorem isBreakAt_of {k : ℕ} {i j : ι} (hi : T.β[k]? = some i)
    (hj : T.β[(k + 1) % T.len]? = some j) :
    T.IsBreakAt k ↔ if k + 1 = T.len then T.ρ i = T.ρ j else T.ρ i ≠ T.ρ j := by
  rw [Strip.IsBreakAt, hi, hj]
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    cases ha; cases hb; exact h
  · intro h; exact ⟨i, j, rfl, rfl, h⟩

theorem isBreakAt_inner {k : ℕ} (hk : k + 1 < T.len) :
    T.IsBreakAt k ↔ (row T)[k]? ≠ (row T)[k + 1]? := by
  obtain ⟨i, hi, hki⟩ := exists_rkB_eq (T := T) (k := k) (by omega)
  obtain ⟨j, hj, hkj⟩ := exists_rkB_eq hk
  have h1 := T.getElem?_β_iff.mpr ⟨hi, hki⟩
  have h2 := T.getElem?_β_iff.mpr ⟨hj, hkj⟩
  have hne : k + 1 ≠ T.len := by omega
  rw [isBreakAt_of h1 (by rw [Nat.mod_eq_of_lt hk]; exact h2), row, List.getElem?_map,
    List.getElem?_map, h1, h2]
  simp [hne]

theorem isBreakAt_closing (hn : 1 ≤ T.len) :
    T.IsBreakAt (T.len - 1) ↔ (row T).head? = (row T).getLast? := by
  obtain ⟨i, hi, hki⟩ := exists_rkB_eq (T := T) (k := T.len - 1) (by omega)
  obtain ⟨j, hj, hkj⟩ := exists_rkB_eq (T := T) (k := 0) (by omega)
  have h1 := T.getElem?_β_iff.mpr ⟨hi, hki⟩
  have h2 := T.getElem?_β_iff.mpr ⟨hj, hkj⟩
  have he : T.len - 1 + 1 = T.len := by omega
  rw [isBreakAt_of h1 (by rw [he, Nat.mod_self]; exact h2), List.head?_eq_getElem?,
    List.getLast?_eq_getElem?, row_length, row, List.getElem?_map,
    List.getElem?_map, h1, h2]
  simp [he, eq_comm]

/-- The number of breaks from the ratios along the second row. -/
theorem breaks_eq (hn : 1 ≤ T.len) :
    T.breaks = chg (row T) + if (row T).head? = (row T).getLast? then 1 else 0 := by
  classical
  rw [Strip.breaks, Finset.card_filter]
  obtain ⟨N, hN⟩ : ∃ N, T.len = N + 1 := ⟨T.len - 1, by omega⟩
  have hc := isBreakAt_closing hn
  have hin := fun k (hk : k + 1 < T.len) ↦ isBreakAt_inner hk
  rw [chg_eq_sum, row_length]
  rw [hN] at hc hin ⊢
  rw [Nat.add_sub_cancel] at hc ⊢
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := hin k (by have := Finset.mem_range.mp hk; omega)
    by_cases h : (row T)[k]? = (row T)[k + 1]? <;> simp [this, h]
  · by_cases h : (row T).head? = (row T).getLast? <;> simp [hc, h]

/-! ### The cut forms -/

theorem shiftPN_α (a b : ℕ) : (T.shiftPN a b).α = T.α.rotate a := by
  rw [shiftPN, rotB_iterate_α, rotA_iterate_α]

theorem shiftPN_β (a b : ℕ) : (T.shiftPN a b).β = T.β.rotate b := by
  rw [shiftPN, rotB_iterate_β, rotA_iterate_β]

theorem shiftPN_len (a b : ℕ) : (T.shiftPN a b).len = T.len := by
  rw [shiftPN, rotB_iterate_len, rotA_iterate_len]

/-- A property that is kept by both rotations is kept by `shiftPN`. -/
theorem shiftPN_induction {p : Strip ι → Prop} (h0 : p T) (hA : ∀ U, p U → p (U.rotA 1))
    (hB : ∀ U, p U → p (U.rotB (-1))) (a b : ℕ) : p (T.shiftPN a b) := by
  have h1 : p ((fun U : Strip ι ↦ U.rotA 1)^[a] T) := by
    induction a with
    | zero => exact h0
    | succ a ih => rw [Function.iterate_succ_apply']; exact hA _ ih
  rw [shiftPN]
  induction b with
  | zero => exact h1
  | succ b ih => rw [Function.iterate_succ_apply']; exact hB _ ih

theorem breaks_shiftPN (hS : BreaksSymStatement) (hn : 1 ≤ T.len) (a b : ℕ) :
    (T.shiftPN a b).breaks = T.breaks :=
  (shiftPN_induction (p := fun U ↦ 1 ≤ U.len ∧ U.breaks = T.breaks) ⟨hn, rfl⟩
    (fun U h ↦ ⟨by rw [rotA_len]; exact h.1, by rw [(hS ι U h.1).1]; exact h.2⟩)
    (fun U h ↦ ⟨by rw [rotB_len]; exact h.1, by rw [(hS ι U h.1).2.1]; exact h.2⟩) a b).2

theorem bAdj_shiftPN {i j : ι} (a b : ℕ) : (T.shiftPN a b).BAdj i j ↔ T.BAdj i j :=
  shiftPN_induction (p := fun U ↦ U.BAdj i j ↔ T.BAdj i j) Iff.rfl
    (fun U h ↦ by rw [bAdj_rotA]; exact h) (fun U h ↦ by rw [bAdj_rotB]; exact h) a b

/-! ### Bits -/

/-- The common flip in the definition of `bitR`. -/
def flip (T : Strip ι) : Bool :=
  decide ((T.labels.filter fun a ↦ T.rawBit a = true).card % 2 ≠ (T.len / 2) % 2)

theorem bitR_def (T : Strip ι) (i : ι) : T.bitR i = (T.rawBit i != flip T) := rfl

omit [DecidableEq ι] in
theorem card_eq_sum (s : Finset ι) (f : ι → Bool) :
    (s.filter fun i ↦ f i = true).card = ∑ i ∈ s, (f i).toNat := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by cases f i <;> rfl

omit [DecidableEq ι] in
theorem sum_bne (s : Finset ι) (f : ι → Bool) (c : Bool) :
    (∑ i ∈ s, (f i != c).toNat) % 2 = (∑ i ∈ s, (f i).toNat + s.card * c.toNat) % 2 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_nat_mod,
    Finset.sum_nat_mod _ _ fun i ↦ (f i).toNat + 1 * c.toNat]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by cases f i <;> cases c <;> rfl

/-- **(52)**, in the form in which it is used here: the flip is determined by the raw bits. -/
theorem flip_parity (T : Strip ι) :
    (∑ i ∈ T.labels, (T.rawBit i).toNat + (flip T).toNat) % 2 = (T.len / 2) % 2 := by
  rw [flip, card_eq_sum]
  generalize ∑ i ∈ T.labels, (T.rawBit i).toNat = s
  by_cases h : s % 2 = (T.len / 2) % 2
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, decide_true, Bool.toNat_true]
    omega

/-- Raw bits that agree up to a common flip give the same normalised bits. -/
theorem bitR_congr {U : Strip ι} (hT : Odd T.len) (hl : U.labels = T.labels) (c : Bool)
    (h : ∀ i ∈ T.α, U.rawBit i = (T.rawBit i != c)) : ∀ i ∈ T.α, U.bitR i = T.bitR i := by
  have hn : U.len = T.len := by rw [← card_labels, hl, card_labels]
  have h1 := flip_parity T
  have h2 := flip_parity U
  have h3 := sum_bne T.labels T.rawBit c
  rw [hl, Finset.sum_congr rfl fun i hi ↦ by rw [h i (T.mem_labels.mp hi)], hn] at h2
  rw [card_labels] at h3
  have h4 : (T.len * c.toNat) % 2 = c.toNat % 2 := by
    rw [Nat.mul_mod, Nat.odd_iff.mp hT, one_mul, Nat.mod_mod]
  intro i hi
  rw [bitR_def, bitR_def, h i hi]
  have h5 : (flip U).toNat % 2 = ((flip T).toNat + c.toNat) % 2 := by omega
  revert h5
  cases flip U <;> cases flip T <;> cases c <;> cases T.rawBit i <;> decide

theorem rawBit_rotA (i : ι) : (T.rotA 1).rawBit i = T.rawBit i := by
  rw [rawBit, rawBit, rotA_one_ρ, rotA_rkB]

theorem rawBit_rotB (hT : Odd T.len) {i : ι} (hi : i ∈ T.α) :
    (T.rotB (-1)).rawBit i = !T.rawBit i := by
  have hT' := Nat.odd_iff.mp hT
  rw [rawBit, rawBit]
  rcases Nat.eq_zero_or_pos (T.rkB i) with h0 | h0
  · have e1 : ¬ Odd (T.len - 1) := by rw [Nat.odd_iff]; omega
    rw [rotB_ρ_of_eq_zero _ hi h0, rotB_rkB_of_eq_zero _ hi h0, h0]
    rcases Int.units_eq_one_or (T.ρ i) with h | h <;> simp [h, e1]
  · have e : Odd (T.rkB i - 1) ↔ ¬ Odd (T.rkB i) := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    rw [rotB_ρ_of_pos _ h0, rotB_rkB_of_pos _ hi h0, decide_eq_decide.mpr e, decide_not]
    cases decide (T.ρ i = 1) <;> cases decide (Odd (T.rkB i)) <;> rfl

theorem bitR_shiftPN (hT : Odd T.len) (a b : ℕ) {i : ι} (hi : i ∈ T.α) :
    (T.shiftPN a b).bitR i = T.bitR i :=
  (shiftPN_induction (p := fun U ↦ Odd U.len ∧ i ∈ U.α ∧ U.bitR i = T.bitR i) ⟨hT, hi, rfl⟩
    (fun U h ↦ ⟨by rw [rotA_len]; exact h.1, (mem_rotA_α _ _).mpr h.2.1,
      (bitR_congr h.1 (by simp) false (fun j _ ↦ by rw [rawBit_rotA, Bool.bne_false]) i
        h.2.1).trans h.2.2⟩)
    (fun U h ↦ ⟨by rw [rotB_len]; exact h.1, by rw [rotB_α]; exact h.2.1,
      (bitR_congr h.1 (by simp) true (fun j hj ↦ by rw [rawBit_rotB h.1 hj, Bool.bne_true]) i
        h.2.1).trans h.2.2⟩) a b).2.2

/-- The bit of a label is determined by its ratio, its rank and the size of a ratio class. -/
theorem bit_parity (hT : Odd T.len) (i : ι) :
    Even ((T.bitR i).toNat + (decide (T.ρ i = 1)).toNat + T.rkB i + (T.ratioClass 1).card) := by
  have h1 := flip_parity T
  have hb : ∀ x y : Bool, (x != y).toNat % 2 = (x.toNat + y.toNat) % 2 := by decide
  have ho : ∀ k : ℕ, (decide (Odd k)).toNat % 2 = k % 2 := fun k ↦ by
    by_cases h : Odd k
    · simp [h, Nat.odd_iff.mp h]
    · simp [h, Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)]
  have hraw : ∀ j, (T.rawBit j).toNat % 2 = ((decide (T.ρ j = 1)).toNat + T.rkB j) % 2 :=
    fun j ↦ by rw [rawBit, hb, Nat.add_mod, ho, ← Nat.add_mod]
  have h2 : (∑ j ∈ T.labels, (T.rawBit j).toNat) % 2 =
      ((T.ratioClass 1).card + ∑ k ∈ Finset.range T.len, k) % 2 := by
    rw [← image_rkB, Finset.sum_image T.rkB_injOn, ratioClass, Finset.card_filter,
      ← Finset.sum_add_distrib, Finset.sum_nat_mod, Finset.sum_nat_mod T.labels 2 fun j ↦ _ + _]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hraw]
    by_cases h : T.ρ j = 1 <;> simp [h]
  obtain ⟨k, hk⟩ := hT
  have h3 : ∑ j ∈ Finset.range T.len, j = 2 * (k * k) + k := by
    have := Finset.sum_range_id_mul_two T.len
    rw [hk, Nat.add_sub_cancel] at this
    rw [hk]
    have e : (2 * k + 1) * (2 * k) = 2 * (2 * (k * k) + k) := by ring
    omega
  have h4 := hb (T.rawBit i) (flip T)
  have h5 := hraw i
  rw [bitR_def, Nat.even_iff]
  omega

end S9Thr
end SignedPermutationSnarks
end GraphPuzzles
