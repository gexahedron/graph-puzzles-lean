module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# The bits of the all-negative form (Section 9)

Lemma 9.4, the normalisation (53), its uniqueness, and the count (55) for the breaks of each bit.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Bit

variable {ι : Type} [DecidableEq ι]

/-! ## Raw and normalised bits -/

/-- The number of labels with raw bit `1`. -/
def rawCount (T : Strip ι) : ℕ := (T.labels.filter fun a ↦ T.rawBit a = true).card

theorem bitR_def (T : Strip ι) (i : ι) :
    T.bitR i = (T.rawBit i != decide (rawCount T % 2 ≠ (T.len / 2) % 2)) := rfl

theorem bitR_eq_iff (T : Strip ι) (i j : ι) :
    T.bitR i = T.bitR j ↔ T.rawBit i = T.rawBit j := by
  rw [bitR_def, bitR_def]
  generalize decide (rawCount T % 2 ≠ (T.len / 2) % 2) = c
  cases T.rawBit i <;> cases T.rawBit j <;> cases c <;> decide

omit [DecidableEq ι] in
/-- The number of labels with bit `1` after the bits are flipped. -/
theorem card_flip (s : Finset ι) (f : ι → Bool) :
    (s.filter fun i ↦ (!f i) = true).card + (s.filter fun i ↦ f i = true).card = s.card := by
  rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := s) (fun i ↦ f i = true)]
  congr 2

/-- **(53)**. -/
theorem s9NormaliseStatement : S9NormaliseStatement := by
  intro ι _ T hT
  have hc := card_flip T.labels T.rawBit
  rw [Strip.card_labels] at hc
  have hr : (T.labels.filter fun i ↦ T.rawBit i = true).card = rawCount T := rfl
  rw [Nat.odd_iff] at hT
  by_cases h : rawCount T % 2 = (T.len / 2) % 2
  · have : ∀ i, T.bitR i = T.rawBit i := fun i ↦ by simp [bitR_def, h]
    simp only [this]
    exact h
  · have : ∀ i, T.bitR i = !T.rawBit i := fun i ↦ by simp [bitR_def, h]
    simp only [this]
    omega

/-- Uniqueness of the normalised form: raw bits that agree up to a common flip give the same
normalised bits. -/
theorem bitR_congr {T U : Strip ι} (hT : Odd T.len) (hl : U.labels = T.labels) (c : Bool)
    (h : ∀ i ∈ T.α, U.rawBit i = (T.rawBit i != c)) : ∀ i ∈ T.α, U.bitR i = T.bitR i := by
  have hn : U.len = T.len := by rw [← Strip.card_labels, hl, Strip.card_labels]
  have hc := card_flip T.labels T.rawBit
  rw [Strip.card_labels] at hc
  have hr : (T.labels.filter fun i ↦ T.rawBit i = true).card = rawCount T := rfl
  have hU : rawCount U = (T.labels.filter fun i ↦ (T.rawBit i != c) = true).card := by
    rw [rawCount, hl]
    exact congrArg _ (Finset.filter_congr fun i hi ↦ by rw [h i (T.mem_labels.mp hi)])
  rw [Nat.odd_iff] at hT
  intro i hi
  rw [bitR_def, bitR_def, h i hi, hn]
  cases c with
  | false => simp only [Bool.bne_false] at hU ⊢; rw [hU, hr]
  | true =>
    simp only [Bool.bne_true] at hU ⊢
    have : (rawCount U % 2 ≠ (T.len / 2) % 2) ↔ ¬ (rawCount T % 2 ≠ (T.len / 2) % 2) := by omega
    rw [decide_eq_decide.mpr this, decide_not]
    cases T.rawBit i <;> cases decide (rawCount T % 2 ≠ (T.len / 2) % 2) <;> rfl

theorem rawBit_same {T U : Strip ι} {i : ι} (h : U.ρ i = T.ρ i)
    (hk : Odd (U.rkB i) ↔ Odd (T.rkB i)) : U.rawBit i = (T.rawBit i != false) := by
  rw [Strip.rawBit, Strip.rawBit, h, decide_eq_decide.mpr hk, Bool.bne_false]

theorem neg_eq_one_iff (u : ℤˣ) : -u = 1 ↔ ¬ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem rawBit_neg {T U : Strip ι} {i : ι} (h : U.ρ i = -T.ρ i)
    (hk : Odd (U.rkB i) ↔ Odd (T.rkB i)) : U.rawBit i = (T.rawBit i != true) := by
  rw [Strip.rawBit, Strip.rawBit, h, decide_eq_decide.mpr hk,
    decide_eq_decide.mpr (neg_eq_one_iff _), decide_not]
  cases decide (T.ρ i = 1) <;> cases decide (Odd (T.rkB i)) <;> rfl

theorem rawBit_shift {T U : Strip ι} {i : ι} (h : U.ρ i = T.ρ i)
    (hk : Odd (U.rkB i) ↔ ¬ Odd (T.rkB i)) : U.rawBit i = (T.rawBit i != true) := by
  rw [Strip.rawBit, Strip.rawBit, h, decide_eq_decide.mpr hk, decide_not]
  cases decide (T.ρ i = 1) <;> cases decide (Odd (T.rkB i)) <;> rfl

/-- The normalised bits do not depend on the cut form. -/
theorem s9BitSymStatement : S9BitSymStatement := by
  intro ι _ T hT i hi
  have hT' := Nat.odd_iff.mp hT
  refine ⟨bitR_congr hT (by simp) false (fun j _ ↦ rawBit_same (by simp) (by simp)) i hi,
    bitR_congr hT (by simp) true (fun j hj ↦ ?_) i hi,
    bitR_congr hT (by simp) false (fun j _ ↦ rawBit_same (by simp) (by simp)) i hi,
    bitR_congr hT (by simp) false (fun j hj ↦ rawBit_same (by simp) ?_) i hi,
    bitR_congr hT (by simp) true (fun j _ ↦ rawBit_neg (by simp) (by simp)) i hi⟩
  · rcases Nat.eq_zero_or_pos (T.rkB j) with h0 | h0
    · refine rawBit_neg (by rw [Strip.rotB_ρ_of_eq_zero _ hj h0, neg_one_mul]) ?_
      rw [Strip.rotB_rkB_of_eq_zero _ hj h0, h0, Nat.odd_iff, Nat.odd_iff]
      omega
    · refine rawBit_shift (Strip.rotB_ρ_of_pos _ h0) ?_
      rw [Strip.rotB_rkB_of_pos _ hj h0, Nat.odd_iff, Nat.odd_iff]
      omega
  · have := Strip.rkB_lt hj
    rw [Strip.revB_rkB hj, Nat.odd_iff, Nat.odd_iff]
    omega

/-! ## Breaks and bits -/

theorem len_β (T : Strip ι) : T.β.length = T.len := T.perm.length_eq.symm

/-- **Lemma 9.4**, for two labels at consecutive cyclic `β`-ranks. -/
theorem isBreakAt_iff {T : Strip ι} (hT : Odd T.len) {k : ℕ} {i j : ι} (hi : T.β[k]? = some i)
    (hj : T.β[(k + 1) % T.len]? = some j) : T.IsBreakAt k ↔ T.bitR i = T.bitR j := by
  have h1 : T.IsBreakAt k ↔ if k + 1 = T.len then T.ρ i = T.ρ j else T.ρ i ≠ T.ρ j := by
    rw [Strip.IsBreakAt, hi, hj]
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      cases ha; cases hb; exact h
    · intro h; exact ⟨i, j, rfl, rfl, h⟩
  obtain ⟨hia, hki⟩ := T.getElem?_β_iff.mp hi
  obtain ⟨hja, hkj⟩ := T.getElem?_β_iff.mp hj
  have hk : k < T.len := hki ▸ Strip.rkB_lt hia
  rw [h1, bitR_eq_iff, Strip.rawBit, Strip.rawBit, hki, hkj]
  rw [Nat.odd_iff] at hT
  split_ifs with h
  · have e1 : ¬ Odd k := by rw [Nat.odd_iff]; omega
    have e2 : ¬ Odd ((k + 1) % T.len) := by rw [h, Nat.mod_self]; decide
    simp only [e1, e2, decide_false, Bool.bne_false, decide_eq_decide]
    rcases Int.units_eq_one_or (T.ρ i) with h | h <;>
      rcases Int.units_eq_one_or (T.ρ j) with h' | h' <;> rw [h, h'] <;> decide
  · rw [Nat.mod_eq_of_lt (by omega : k + 1 < T.len)]
    have e : Odd (k + 1) ↔ ¬ Odd k := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    rw [decide_eq_decide.mpr e, decide_not]
    rcases Int.units_eq_one_or (T.ρ i) with h | h <;>
      rcases Int.units_eq_one_or (T.ρ j) with h' | h' <;> rw [h, h'] <;>
      cases decide (Odd k) <;> decide

/-- The bit at the cyclic `β`-position `k`. -/
def rowBit (T : Strip ι) (k : ℕ) : Option Bool := (T.β[k % T.len]?).map T.bitR

theorem isBreakAt_iff_rowBit {T : Strip ι} (hT : Odd T.len) {k : ℕ} (hk : k < T.len) :
    T.IsBreakAt k ↔ rowBit T k = rowBit T (k + 1) := by
  obtain ⟨i, hi, hki⟩ := Strip.exists_rkB_eq hk
  obtain ⟨j, hj, hkj⟩ := Strip.exists_rkB_eq (Nat.mod_lt (k + 1) hT.pos)
  have h1 := T.getElem?_β_iff.mpr ⟨hi, hki⟩
  have h2 := T.getElem?_β_iff.mpr ⟨hj, hkj⟩
  rw [isBreakAt_iff hT h1 h2, rowBit, rowBit, Nat.mod_eq_of_lt hk, h1, h2]
  simp

theorem breaks_eq_sum {T : Strip ι} (hT : Odd T.len) :
    T.breaks = ∑ k ∈ Finset.range T.len, if rowBit T k = rowBit T (k + 1) then 1 else 0 := by
  classical
  rw [Strip.breaks, Finset.card_filter]
  exact Finset.sum_congr rfl fun k hk ↦
    if_congr (isBreakAt_iff_rowBit hT (Finset.mem_range.mp hk)) rfl rfl

theorem sum_shift {n : ℕ} (F : ℕ → ℕ) (hF : ∀ k, F (k + n) = F k) (p : ℕ) :
    ∑ k ∈ Finset.range n, F (k + p) = ∑ k ∈ Finset.range n, F k := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun k ↦ F (k + p)) n
    have h2 := Finset.sum_range_succ' (fun k ↦ F (k + p)) n
    have h3 : F (n + p) = F (0 + p) := by rw [add_comm n p, hF, zero_add]
    have h4 : ∀ k, F (k + (p + 1)) = F (k + 1 + p) := fun k ↦ by congr 1; omega
    simp only [h4]
    omega

omit [DecidableEq ι] in
theorem eqCount_eq_sum (R : ι → Bool) (l : List ι) :
    eqCount R l = ∑ k ∈ Finset.range (l.length - 1),
      if (l[k]?).map R = (l[k + 1]?).map R then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases l with
    | nil => rfl
    | cons j l =>
      rw [eqCount, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', add_comm]
      simp

theorem cons_labelsAfter {l : List ι} {r : ι} (hr : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hlt := List.idxOf_lt_length_iff.mpr hr
  have h : (l.rotate (l.idxOf r))[0]? = some r := by
    rw [List.getElem?_rotate (by omega), zero_add, Nat.mod_eq_of_lt hlt,
      List.getElem?_eq_getElem hlt, List.getElem_idxOf]
  rw [labelsAfter]
  cases hl : l.rotate (l.idxOf r) with
  | nil => rw [hl] at h; simp at h
  | cons a l' => rw [hl] at h; simp at h; rw [h, List.tail_cons]

/-- The number of breaks along the closed walk from `r` around `C_B`. -/
theorem breaks_eq_eqCount {T : Strip ι} (hT : Odd T.len) {r : ι} (hr : r ∈ T.α) :
    T.breaks = eqCount T.bitR (r :: labelsAfter T.β r ++ [r]) := by
  have hrβ : r ∈ T.β := T.perm.mem_iff.mp hr
  have hlt : T.rkB r < T.len := Strip.rkB_lt hr
  have hper : ∀ k, rowBit T (k + T.len) = rowBit T k := fun k ↦ by
    rw [rowBit, rowBit, Nat.add_mod_right]
  have hget : ∀ k ≤ T.len, ((T.β.rotate (T.rkB r) ++ [r])[k]?).map T.bitR =
      rowBit T (k + T.rkB r) := by
    intro k hk
    rw [rowBit]
    rcases Nat.lt_or_eq_of_le hk with hk | hk
    · rw [List.getElem?_append_left (by rw [List.length_rotate, len_β]; exact hk),
        List.getElem?_rotate (by rw [len_β]; exact hk), len_β]
    · have : (T.β.rotate (T.rkB r)).length = k := by rw [List.length_rotate, len_β, hk]
      rw [List.getElem?_append_right this.le, this, Nat.sub_self, hk, Nat.add_mod_left,
        Nat.mod_eq_of_lt hlt, Strip.getElem?_rkB hr]
      rfl
  rw [cons_labelsAfter hrβ, ← T.rkB_def, eqCount_eq_sum, breaks_eq_sum hT]
  rw [List.length_append, List.length_rotate, len_β, List.length_singleton, Nat.add_sub_cancel,
    ← sum_shift _ (fun k ↦ by
      rw [show k + T.len + 1 = k + 1 + T.len by omega, hper, hper]) (T.rkB r)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk := Finset.mem_range.mp hk
  rw [hget k hk.le, hget (k + 1) hk, show k + T.rkB r + 1 = k + 1 + T.rkB r by omega]

theorem getElem?_cycNext {T : Strip ι} {i : ι} (hi : i ∈ T.α) :
    T.β[(T.rkB i + 1) % T.len]? = some (cycNext T.β i) := by
  have h : (T.rkB i + 1) % T.len < T.β.length := by
    rw [len_β]; exact Nat.mod_lt _ (Strip.len_pos_of_mem hi)
  have h2 : cycNext T.β i = T.β.getD ((T.rkB i + 1) % T.len) i := by
    rw [cycNext, len_β]; rfl
  rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **Lemma 9.4.** -/
theorem s9BreakBitStatement : S9BreakBitStatement := fun _ _ _ hT ↦
  ⟨fun _ hi ↦ isBreakAt_iff hT (Strip.getElem?_rkB hi) (getElem?_cycNext hi),
    fun _ hr ↦ breaks_eq_eqCount hT hr⟩

/-! ## The number of breaks of each bit -/

/-- The bit at a cyclic `β`-position as an integer. -/
def rowInt (T : Strip ι) (k : ℕ) : ℤ := if rowBit T k = some true then 1 else 0

theorem exists_rowBit {T : Strip ι} (hn : 0 < T.len) (k : ℕ) : ∃ b, rowBit T k = some b := by
  obtain ⟨i, hi, hki⟩ := Strip.exists_rkB_eq (Nat.mod_lt k hn)
  exact ⟨T.bitR i, by rw [rowBit, T.getElem?_β_iff.mpr ⟨hi, hki⟩]; rfl⟩

theorem breaksOfBit_eq {T : Strip ι} (hT : Odd T.len) (b : Bool) :
    T.breaksOfBit b = ∑ k ∈ Finset.range T.len,
      if rowBit T k = some b ∧ rowBit T (k + 1) = some b then 1 else 0 := by
  classical
  rw [Strip.breaksOfBit, Finset.card_filter]
  refine Finset.sum_congr rfl fun k hk ↦ if_congr ?_ rfl rfl
  have hk := Finset.mem_range.mp hk
  obtain ⟨i, hi, hki⟩ := Strip.exists_rkB_eq hk
  have h1 := T.getElem?_β_iff.mpr ⟨hi, hki⟩
  have h2 : rowBit T k = some (T.bitR i) := by rw [rowBit, Nat.mod_eq_of_lt hk, h1]; rfl
  rw [isBreakAt_iff_rowBit hT hk, h1, h2]
  constructor
  · rintro ⟨h, h'⟩
    rw [← h, h' i rfl]; exact ⟨rfl, rfl⟩
  · rintro ⟨h, h'⟩
    refine ⟨h.trans h'.symm, ?_⟩
    rintro a ⟨⟩
    exact Option.some.inj h

theorem sum_rowInt (T : Strip ι) : ∑ k ∈ Finset.range T.len, rowInt T k =
    ((T.labels.filter fun i ↦ T.bitR i = true).card : ℤ) := by
  rw [← Strip.image_rkB, Finset.sum_image T.rkB_injOn, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := T.mem_labels.mp hi
  rw [rowInt, rowBit, Nat.mod_eq_of_lt (Strip.rkB_lt hi), Strip.getElem?_rkB hi]
  simp

theorem sum_rowInt_succ {T : Strip ι} :
    ∑ k ∈ Finset.range T.len, rowInt T (k + 1) = ∑ k ∈ Finset.range T.len, rowInt T k := by
  have h1 := Finset.sum_range_succ (rowInt T) T.len
  have h2 := Finset.sum_range_succ' (rowInt T) T.len
  have h3 : rowInt T T.len = rowInt T 0 := by
    rw [rowInt, rowInt, rowBit, rowBit, Nat.mod_self, Nat.zero_mod]
  omega

/-- The count before (55): `d_1 - d_0 = 2 ∑ R_i - n`. -/
theorem breaksOfBit_sub {T : Strip ι} (hT : Odd T.len) :
    (T.breaksOfBit true : ℤ) - T.breaksOfBit false =
      2 * ((T.labels.filter fun i ↦ T.bitR i = true).card : ℤ) - T.len := by
  have h : ∀ k, ((if rowBit T k = some true ∧ rowBit T (k + 1) = some true then 1 else 0 : ℕ) : ℤ)
      - ((if rowBit T k = some false ∧ rowBit T (k + 1) = some false then 1 else 0 : ℕ) : ℤ) =
      rowInt T k + rowInt T (k + 1) - 1 := by
    intro k
    obtain ⟨b, hb⟩ := exists_rowBit hT.pos k
    obtain ⟨c, hc⟩ := exists_rowBit hT.pos (k + 1)
    rw [rowInt, rowInt, hb, hc]
    cases b <;> cases c <;> decide
  rw [breaksOfBit_eq hT, breaksOfBit_eq hT, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_rowInt_succ, sum_rowInt]
  simp
  ring

theorem breaksOfBit_add {T : Strip ι} (hT : Odd T.len) :
    T.breaksOfBit true + T.breaksOfBit false = T.breaks := by
  rw [breaksOfBit_eq hT, breaksOfBit_eq hT, breaks_eq_sum hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨b, hb⟩ := exists_rowBit hT.pos k
  obtain ⟨c, hc⟩ := exists_rowBit hT.pos (k + 1)
  rw [hb, hc]
  cases b <;> cases c <;> decide

/-- A break of bit `b` gives two `B`-adjacent labels of bit `b`. -/
theorem exists_bAdj {T : Strip ι} (hT : Odd T.len) (h3 : 3 ≤ T.len) {b : Bool}
    (h : 0 < T.breaksOfBit b) : ∃ r s, T.BAdj r s ∧ T.bitR r = b ∧ T.bitR s = b := by
  classical
  rw [Strip.breaksOfBit, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨hk, hb, hbit⟩ := Finset.mem_filter.mp hk
  have hk := Finset.mem_range.mp hk
  obtain ⟨i, hi, hki⟩ := Strip.exists_rkB_eq hk
  obtain ⟨j, hj, hkj⟩ := Strip.exists_rkB_eq (Nat.mod_lt (k + 1) hT.pos)
  have h1 := T.getElem?_β_iff.mpr ⟨hi, hki⟩
  have h2 := T.getElem?_β_iff.mpr ⟨hj, hkj⟩
  have hij := (isBreakAt_iff hT h1 h2).mp hb
  have hbi := hbit i h1
  refine ⟨i, j, T.bAdj_iff.mpr ⟨hi, hj, ?_, Or.inl (by rw [hki, hkj])⟩, hbi, hij ▸ hbi⟩
  rintro rfl
  rw [hki] at hkj
  rcases Nat.lt_or_ge (k + 1) T.len with h | h
  · rw [Nat.mod_eq_of_lt h] at hkj; omega
  · rw [show k + 1 = T.len by omega, Nat.mod_self] at hkj; omega

/-- **(55)** and the remarks after it. -/
theorem s9ThreeBitsStatement : S9ThreeBitsStatement := by
  intro ι _ T hT
  have h1 := breaksOfBit_add hT
  have h2 := breaksOfBit_sub hT
  have h3 := s9NormaliseStatement ι T hT
  have hT' := Nat.odd_iff.mp hT
  have h4 : (4 : ℤ) ∣ (T.breaksOfBit true : ℤ) - T.breaksOfBit false + 1 := by omega
  refine ⟨h1, h4, fun hD ↦ ?_⟩
  have h5 : T.breaksOfBit true = 1 ∨ T.breaksOfBit true = 3 := by omega
  exact ⟨h5, fun hn ↦ exists_bAdj hT hn (by omega)⟩

end S9Bit
end SignedPermutationSnarks
end GraphPuzzles
