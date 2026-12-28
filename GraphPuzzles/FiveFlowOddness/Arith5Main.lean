module

public import GraphPuzzles.FiveFlowOddness.Statements

@[expose] public section

/-!
# The arithmetic of five cut edges

Two counts with linear forms and disjoint supports on the nonzero 5-tuples of sum zero, which
both realize the three pairs of a triangle, are separated by a matching of one or two pairs.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Arith5

universe v

variable {E : Type v} [DecidableEq E]

/-- The sum of `b` over the ordered pairs that are opposite in `y`. -/
def oppSum (P : Finset E) (b : E → E → ℤ) (y : E → ZMod 5) : ℤ :=
  ∑ p ∈ P.offDiag.filter (fun p ↦ y p.1 + y p.2 = 0), b p.1 p.2

/-- The coefficient of an unordered pair. -/
def sym (b : E → E → ℤ) (p q : E) : ℤ := b p q + b q p

omit [DecidableEq E] in
lemma sym_comm (b : E → E → ℤ) (p q : E) : sym b p q = sym b q p := add_comm _ _

omit [DecidableEq E] in
lemma oppSum_swap (P : Finset E) (b : E → E → ℤ) (y : E → ZMod 5) :
    oppSum P (fun p q ↦ b q p) y = oppSum P b y := by
  unfold oppSum
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ h
    simp only [Finset.mem_filter, Finset.mem_offDiag, Prod.swap] at h ⊢
    exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, by rw [add_comm]; exact h.2⟩
  · rintro ⟨p, q⟩ h
    simp only [Finset.mem_filter, Finset.mem_offDiag, Prod.swap] at h ⊢
    exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, by rw [add_comm]; exact h.2⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

omit [DecidableEq E] in
lemma oppSum_sym (P : Finset E) (b : E → E → ℤ) (y : E → ZMod 5) :
    oppSum P (sym b) y = 2 * oppSum P b y := by
  have h : oppSum P (sym b) y = oppSum P b y + oppSum P (fun p q ↦ b q p) y := by
    unfold oppSum sym
    exact Finset.sum_add_distrib
  rw [h, oppSum_swap]; ring

omit [DecidableEq E] in
/-- A nonzero sum has a nonzero term. -/
lemma exists_opp {P : Finset E} {b : E → E → ℤ} {y : E → ZMod 5} (h : oppSum P b y ≠ 0) :
    ∃ r s, r ∈ P ∧ s ∈ P ∧ r ≠ s ∧ y r + y s = 0 ∧ sym b r s ≠ 0 := by
  have h2 : oppSum P (sym b) y ≠ 0 := by rw [oppSum_sym]; omega
  obtain ⟨⟨r, s⟩, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  simp only [Finset.mem_filter, Finset.mem_offDiag] at hm
  exact ⟨r, s, hm.1.1, hm.1.2.1, hm.1.2.2, hm.2, hne⟩

omit [DecidableEq E] in
/-- With nonnegative coefficients an opposite pair with positive coefficient makes the sum
positive. -/
lemma oppSum_pos {P : Finset E} {b : E → E → ℤ} {y : E → ZMod 5}
    (h0 : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → 0 ≤ sym b r s) {p q : E} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p ≠ q) (hy : y p + y q = 0) (hb : 0 < sym b p q) : 0 < oppSum P b y := by
  have h2 : 0 < oppSum P (sym b) y := by
    refine Finset.sum_pos' ?_ ⟨(p, q), ?_, hb⟩
    · rintro ⟨r, s⟩ hm
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hm
      exact h0 r hm.1.1 s hm.1.2.1 hm.1.2.2
    · simp only [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hp, hq, hpq⟩, hy⟩
  rw [oppSum_sym] at h2; omega

/-! ### Enumerations and test tuples -/

/-- `P = {i, j, k, l, m}` without repetition. -/
structure Enum (P : Finset E) (i j k l m : E) : Prop where
  eq : P = {i, j, k, l, m}
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  im : i ≠ m
  jk : j ≠ k
  jl : j ≠ l
  jm : j ≠ m
  kl : k ≠ l
  km : k ≠ m
  lm : l ≠ m

lemma exists_enum {P : Finset E} (hP : P.card = 5) {i j : E} (hi : i ∈ P) (hj : j ∈ P)
    (hij : i ≠ j) : ∃ k l m, Enum P i j k l m := by
  have hj' : j ∈ P.erase i := Finset.mem_erase.2 ⟨hij.symm, hj⟩
  have hc : ((P.erase i).erase j).card = 3 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hP]
  obtain ⟨k, l, m, hkl, hkm, hlm, he⟩ := Finset.card_eq_three.1 hc
  have hmem : ∀ x ∈ ({k, l, m} : Finset E), x ≠ j ∧ x ≠ i := by
    intro x hx
    rw [← he, Finset.mem_erase, Finset.mem_erase] at hx
    exact ⟨hx.1, hx.2.1⟩
  have hk := hmem k (by simp)
  have hl := hmem l (by simp)
  have hm := hmem m (by simp)
  refine ⟨k, l, m, ?_, hij, hk.2.symm, hl.2.symm, hm.2.symm, hk.1.symm, hl.1.symm, hm.1.symm,
    hkl, hkm, hlm⟩
  rw [← Finset.insert_erase hi, ← Finset.insert_erase hj', he]

lemma Enum.sum {P : Finset E} {i j k l m : E} (h : Enum P i j k l m) {M : Type*}
    [AddCommMonoid M] (f : E → M) : ∑ e ∈ P, f e = f i + (f j + (f k + (f l + f m))) := by
  rw [h.eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton] <;>
  simp [h.ij, h.ik, h.il, h.im, h.jk, h.jl, h.jm, h.kl, h.km, h.lm]

lemma Enum.forall {P : Finset E} {i j k l m : E} (h : Enum P i j k l m) {p : E → Prop}
    (hi : p i) (hj : p j) (hk : p k) (hl : p l) (hm : p m) : ∀ e ∈ P, p e := by
  intro e he
  rw [h.eq] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> assumption

lemma oppSum_eq (P : Finset E) (b : E → E → ℤ) (y : E → ZMod 5) :
    oppSum P b y = ∑ p ∈ P, ∑ q ∈ P, if p ≠ q ∧ y p + y q = 0 then b p q else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  unfold oppSum
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
  tauto

/-- The function with values `1, vj, vk, vl, vm` at `i, j, k, l, m`. -/
def tup (i j k l : E) (vj vk vl vm : ZMod 5) (e : E) : ZMod 5 :=
  if e = i then 1 else if e = j then vj else if e = k then vk else if e = l then vl else vm

section Tup

variable {P : Finset E} {i j k l m : E} (h : Enum P i j k l m) (vj vk vl vm : ZMod 5)
include h

omit h in
lemma tup_i : tup i j k l vj vk vl vm i = 1 := by simp [tup]
lemma tup_j : tup i j k l vj vk vl vm j = vj := by simp [tup, h.ij.symm]
lemma tup_k : tup i j k l vj vk vl vm k = vk := by simp [tup, h.ik.symm, h.jk.symm]
lemma tup_l : tup i j k l vj vk vl vm l = vl := by
  simp [tup, h.il.symm, h.jl.symm, h.kl.symm]
lemma tup_m : tup i j k l vj vk vl vm m = vm := by
  simp [tup, h.im.symm, h.jm.symm, h.km.symm, h.lm.symm]

lemma isTuple_tup (hj : vj ≠ 0) (hk : vk ≠ 0) (hl : vl ≠ 0) (hm : vm ≠ 0)
    (hs : 1 + (vj + (vk + (vl + vm))) = 0) : IsTuple P (tup i j k l vj vk vl vm) := by
  refine ⟨h.forall ?_ ?_ ?_ ?_ ?_, ?_⟩
  · rw [tup_i]; decide
  · rwa [tup_j h]
  · rwa [tup_k h]
  · rwa [tup_l h]
  · rwa [tup_m h]
  · rw [h.sum, tup_i, tup_j h, tup_k h, tup_l h, tup_m h, hs]

lemma oppSum_ones (b : E → E → ℤ) : oppSum P b (tup i j k l 1 1 1 1) = 0 := by
  have e : ¬ ((1 : ZMod 5) + 1 = 0) := by decide
  rw [oppSum_eq]
  simp only [h.sum, tup_i, tup_j h, tup_k h, tup_l h, tup_m h, e, and_false, ite_false,
    add_zero]

lemma oppSum_two (b : E → E → ℤ) :
    oppSum P b (tup i j k l 4 4 3 3) = sym b i j + sym b i k := by
  have e1 : ¬ ((1 : ZMod 5) + 1 = 0) := by decide
  have e2 : (1 : ZMod 5) + 4 = 0 := by decide
  have e3 : (4 : ZMod 5) + 1 = 0 := by decide
  have e4 : ¬ ((1 : ZMod 5) + 3 = 0) := by decide
  have e5 : ¬ ((3 : ZMod 5) + 1 = 0) := by decide
  have e6 : ¬ ((4 : ZMod 5) + 4 = 0) := by decide
  have e7 : ¬ ((4 : ZMod 5) + 3 = 0) := by decide
  have e8 : ¬ ((3 : ZMod 5) + 4 = 0) := by decide
  have e9 : ¬ ((3 : ZMod 5) + 3 = 0) := by decide
  rw [oppSum_eq]
  simp only [h.sum, tup_i, tup_j h, tup_k h, tup_l h, tup_m h, e1, e2, e3, e4, e5, e6, e7, e8,
    e9, and_false, and_true, ite_false, add_zero, zero_add, h.ij, h.ik, h.ij.symm, h.ik.symm,
    ne_eq, not_false_eq_true, ite_true, sym]
  ring

lemma oppSum_three (b : E → E → ℤ) :
    oppSum P b (tup i j k l 4 4 4 2) = sym b i j + sym b i k + sym b i l := by
  have e1 : ¬ ((1 : ZMod 5) + 1 = 0) := by decide
  have e2 : (1 : ZMod 5) + 4 = 0 := by decide
  have e3 : (4 : ZMod 5) + 1 = 0 := by decide
  have e4 : ¬ ((1 : ZMod 5) + 2 = 0) := by decide
  have e5 : ¬ ((2 : ZMod 5) + 1 = 0) := by decide
  have e6 : ¬ ((4 : ZMod 5) + 4 = 0) := by decide
  have e7 : ¬ ((4 : ZMod 5) + 2 = 0) := by decide
  have e8 : ¬ ((2 : ZMod 5) + 4 = 0) := by decide
  have e9 : ¬ ((2 : ZMod 5) + 2 = 0) := by decide
  rw [oppSum_eq]
  simp only [h.sum, tup_i, tup_j h, tup_k h, tup_l h, tup_m h, e1, e2, e3, e4, e5, e6, e7, e8,
    e9, and_false, and_true, ite_false, add_zero, zero_add, h.ij, h.ik, h.il, h.ij.symm,
    h.ik.symm, h.il.symm, ne_eq, not_false_eq_true, ite_true, sym]
  ring

end Tup

/-- Two disjoint pairs of a tuple are not both opposite. -/
lemma pairs_meet {P : Finset E} (hP : P.card = 5) {y : E → ZMod 5} (hy : IsTuple P y)
    {p q r s : E} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hs : s ∈ P) (hpq : p ≠ q)
    (hrs : r ≠ s) (h1 : y p + y q = 0) (h2 : y r + y s = 0) :
    r = p ∨ r = q ∨ s = p ∨ s = q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hrp, hrq, hsp, hsq⟩ := hcon
  have hc : (({p, q, r, s} : Finset E)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hpq, hrs, hrp.symm, hrq.symm, hsp.symm, hsq.symm]
  have hsub : ({p, q, r, s} : Finset E) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hd : (P \ {p, q, r, s}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hP, hc]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 hd
  have htP : t ∈ P := by
    have : t ∈ P \ {p, q, r, s} := by rw [ht]; simp
    exact (Finset.mem_sdiff.1 this).1
  have hsum := hy.2
  rw [← Finset.sum_sdiff hsub, ht, Finset.sum_singleton, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton, h2, add_zero, h1, add_zero] at hsum
  · exact hy.1 t htP hsum
  all_goals simp [hpq, hrs, hrp.symm, hrq.symm, hsp.symm, hsq.symm]

/-! ### One centre -/

/-- The integers at one centre: `0` and `c` are the constants, `a` and `b` the coefficients. -/
lemma centre {c a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ}
    (h12 : (0 ≤ a₁ + a₂ ∧ 0 ≤ c + (b₁ + b₂)) ∧ (a₁ + a₂ = 0 ∨ c + (b₁ + b₂) = 0))
    (h13 : (0 ≤ a₁ + a₃ ∧ 0 ≤ c + (b₁ + b₃)) ∧ (a₁ + a₃ = 0 ∨ c + (b₁ + b₃) = 0))
    (h14 : (0 ≤ a₁ + a₄ ∧ 0 ≤ c + (b₁ + b₄)) ∧ (a₁ + a₄ = 0 ∨ c + (b₁ + b₄) = 0))
    (h23 : (0 ≤ a₂ + a₃ ∧ 0 ≤ c + (b₂ + b₃)) ∧ (a₂ + a₃ = 0 ∨ c + (b₂ + b₃) = 0))
    (h24 : (0 ≤ a₂ + a₄ ∧ 0 ≤ c + (b₂ + b₄)) ∧ (a₂ + a₄ = 0 ∨ c + (b₂ + b₄) = 0))
    (h34 : (0 ≤ a₃ + a₄ ∧ 0 ≤ c + (b₃ + b₄)) ∧ (a₃ + a₄ = 0 ∨ c + (b₃ + b₄) = 0))
    (h123 : a₁ + a₂ + a₃ = 0 ∨ c + (b₁ + b₂ + b₃) = 0)
    (h124 : a₁ + a₂ + a₄ = 0 ∨ c + (b₁ + b₂ + b₄) = 0)
    (h134 : a₁ + a₃ + a₄ = 0 ∨ c + (b₁ + b₃ + b₄) = 0)
    (h234 : a₂ + a₃ + a₄ = 0 ∨ c + (b₂ + b₃ + b₄) = 0) (ha : a₁ ≠ 0) :
    b₂ = 0 ∧ b₃ = 0 ∧ b₄ = 0 ∧ b₁ = -c ∧ (0 < c → 0 < a₁) := by
  rcases lt_or_gt_of_ne ha with h | h
  · have := h23.2.resolve_left (by omega)
    have := h24.2.resolve_left (by omega)
    have := h34.2.resolve_left (by omega)
    have := h234.resolve_left (by omega)
    have := h123.resolve_left (by omega)
    omega
  · by_cases h2 : a₂ < 0
    · have := h13.2.resolve_left (by omega)
      have := h14.2.resolve_left (by omega)
      have := h34.2.resolve_left (by omega)
      have := h134.resolve_left (by omega)
      have := h123.resolve_left (by omega)
      omega
    by_cases h3 : a₃ < 0
    · have := h12.2.resolve_left (by omega)
      have := h14.2.resolve_left (by omega)
      have := h24.2.resolve_left (by omega)
      have := h124.resolve_left (by omega)
      have := h123.resolve_left (by omega)
      omega
    by_cases h4 : a₄ < 0
    · have := h12.2.resolve_left (by omega)
      have := h13.2.resolve_left (by omega)
      have := h23.2.resolve_left (by omega)
      have := h123.resolve_left (by omega)
      have := h124.resolve_left (by omega)
      omega
    have := h12.2.resolve_left (by omega)
    have := h13.2.resolve_left (by omega)
    have := h14.2.resolve_left (by omega)
    have := h123.resolve_left (by omega)
    have := h124.resolve_left (by omega)
    have := h134.resolve_left (by omega)
    omega

/-- The counts in explicit form, with the constant of the first count equal to zero. -/
structure Data (P : Finset E) (a b : E → E → ℤ) (c : ℤ) : Prop where
  card : P.card = 5
  nonneg : ∀ y, IsTuple P y → 0 ≤ oppSum P a y ∧ 0 ≤ c + oppSum P b y
  disj : ∀ y, IsTuple P y → oppSum P a y = 0 ∨ c + oppSum P b y = 0

lemma Data.two {P : Finset E} {a b : E → E → ℤ} {c : ℤ} (D : Data P a b c) {i j k l m : E}
    (h : Enum P i j k l m) :
    (0 ≤ sym a i j + sym a i k ∧ 0 ≤ c + (sym b i j + sym b i k)) ∧
      (sym a i j + sym a i k = 0 ∨ c + (sym b i j + sym b i k) = 0) := by
  have ht : IsTuple P (tup i j k l 4 4 3 3) :=
    isTuple_tup h _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := D.nonneg _ ht
  have h2 := D.disj _ ht
  rw [oppSum_two h, oppSum_two h] at h1 h2
  exact ⟨h1, h2⟩

lemma Data.three {P : Finset E} {a b : E → E → ℤ} {c : ℤ} (D : Data P a b c) {i j k l m : E}
    (h : Enum P i j k l m) :
    sym a i j + sym a i k + sym a i l = 0 ∨ c + (sym b i j + sym b i k + sym b i l) = 0 := by
  have ht : IsTuple P (tup i j k l 4 4 4 2) :=
    isTuple_tup h _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := D.disj _ ht
  rwa [oppSum_three h, oppSum_three h] at h2

lemma Enum.swap_jk {P : Finset E} {i j k l m : E} (h : Enum P i j k l m) :
    Enum P i k j l m :=
  ⟨by rw [h.eq, Finset.insert_comm j k], h.ik, h.ij, h.il, h.im, h.jk.symm, h.kl, h.km, h.jl,
    h.jm, h.lm⟩

lemma Enum.swap_kl {P : Finset E} {i j k l m : E} (h : Enum P i j k l m) :
    Enum P i j l k m :=
  ⟨by rw [h.eq, Finset.insert_comm k l], h.ij, h.il, h.ik, h.im, h.jl, h.jk, h.jm, h.kl.symm,
    h.lm, h.km⟩

lemma Enum.swap_lm {P : Finset E} {i j k l m : E} (h : Enum P i j k l m) :
    Enum P i j k m l :=
  ⟨by rw [h.eq, Finset.pair_comm l m], h.ij, h.ik, h.im, h.il, h.jk, h.jm, h.jl, h.km, h.kl,
    h.lm.symm⟩

/-- Steps 1 and 2 of the note: a nonzero coefficient of the first count at `{i, j}`. -/
lemma Data.centre {P : Finset E} {a b : E → E → ℤ} {c : ℤ} (D : Data P a b c)
    {i j : E} (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j) (ha : sym a i j ≠ 0) :
    (∀ k ∈ P, k ≠ i → k ≠ j → sym b i k = 0) ∧ sym b i j = -c ∧ (0 < c → 0 < sym a i j) := by
  obtain ⟨k, l, m, h⟩ := exists_enum D.card hi hj hij
  obtain ⟨h2, h3, h4, h1, h5⟩ := Arith5.centre
    (D.two h) (D.two h.swap_kl) (D.two h.swap_lm.swap_kl)
    (D.two h.swap_jk.swap_kl) (D.two h.swap_jk.swap_lm.swap_kl)
    (D.two h.swap_kl.swap_jk.swap_lm.swap_kl)
    (D.three h) (D.three h.swap_lm) (D.three h.swap_kl.swap_lm)
    (D.three h.swap_jk.swap_kl.swap_lm) ha
  refine ⟨h.forall ?_ ?_ ?_ ?_ ?_, h1, h5⟩
  · intro h; exact absurd rfl h
  · intro _ h; exact absurd rfl h
  · intro _ _; exact h2
  · intro _ _; exact h3
  · intro _ _; exact h4

/-- Both constants zero: no triangle of pairs is realized by both counts. -/
lemma no_triangle {P : Finset E} {a b : E → E → ℤ} (D : Data P a b 0) {t₁ t₂ t₃ : E}
    (h₁ : t₁ ∈ P) (h₂ : t₂ ∈ P) (h₃ : t₃ ∈ P) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (hA : ∀ p q, (p = t₁ ∧ q = t₂) ∨ (p = t₁ ∧ q = t₃) ∨ (p = t₂ ∧ q = t₃) →
      (∃ y, IsTuple P y ∧ 0 < oppSum P a y ∧ y p + y q = 0) ∧
      (∃ y, IsTuple P y ∧ 0 < oppSum P b y ∧ y p + y q = 0)) : False := by
  have key : ∀ (d : E → E → ℤ) (p q : E), p ∈ P → q ∈ P → p ≠ q →
      (∃ y, IsTuple P y ∧ 0 < oppSum P d y ∧ y p + y q = 0) →
      (∃ s ∈ P, p ≠ s ∧ sym d p s ≠ 0) ∨ (∃ s ∈ P, q ≠ s ∧ sym d q s ≠ 0) := by
    rintro d p q hp hq hpq ⟨y, hy, hpos, hy0⟩
    obtain ⟨r, s, hr, hs, hrs, hrs0, hne⟩ := exists_opp hpos.ne'
    rcases pairs_meet D.card hy hp hq hr hs hpq hrs hy0 hrs0 with rfl | rfl | rfl | rfl
    · exact .inl ⟨s, hs, hrs, hne⟩
    · exact .inr ⟨s, hs, hrs, hne⟩
    · exact .inl ⟨r, hr, hrs.symm, by rwa [sym_comm]⟩
    · exact .inr ⟨r, hr, hrs.symm, by rwa [sym_comm]⟩
  have excl : ∀ p ∈ P, (∃ s ∈ P, p ≠ s ∧ sym a p s ≠ 0) → (∃ s ∈ P, p ≠ s ∧ sym b p s ≠ 0) →
      False := by
    rintro p hp ⟨s, hs, hps, ha⟩ ⟨r, hr, hpr, hb⟩
    obtain ⟨h1, h2, -⟩ := D.centre hp hs hps ha
    by_cases hrs : r = s
    · subst hrs; exact hb (by simpa using h2)
    · exact hb (h1 r hr hpr.symm hrs)
  have a12 := hA t₁ t₂ (by simp)
  have a13 := hA t₁ t₃ (by simp)
  have a23 := hA t₂ t₃ (by simp)
  have k1 := key a _ _ h₁ h₂ h12 a12.1
  have k2 := key b _ _ h₁ h₂ h12 a12.2
  have k3 := key a _ _ h₁ h₃ h13 a13.1
  have k4 := key b _ _ h₁ h₃ h13 a13.2
  have k5 := key a _ _ h₂ h₃ h23 a23.1
  have k6 := key b _ _ h₂ h₃ h23 a23.2
  have x1 := excl t₁ h₁
  have x2 := excl t₂ h₂
  have x3 := excl t₃ h₃
  rcases k1 with a1 | a2
  · have b2 := k2.resolve_left (x1 a1)
    have a3 := k5.resolve_left fun h ↦ x2 h b2
    exact k4.elim (x1 a1) (x3 a3)
  · have b1 := k2.resolve_right (x2 a2)
    have a3 := k3.resolve_left fun h ↦ x1 h b1
    exact k6.elim (x2 a2) (x3 a3)

/-- Six different elements do not fit into five places. -/
lemma no_six {P : Finset E} (hP : P.card = 5) {p q r s t u : E} (hp : p ∈ P) (hq : q ∈ P)
    (hr : r ∈ P) (hs : s ∈ P) (ht : t ∈ P) (hu : u ∈ P) (hpq : p ≠ q) (hrs : r ≠ s)
    (htu : t ≠ u) (h1 : r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q) (h2 : t ≠ p ∧ t ≠ q ∧ u ≠ p ∧ u ≠ q)
    (h3 : t ≠ r ∧ t ≠ s ∧ u ≠ r ∧ u ≠ s) : False := by
  have hc : (({t, u, p, q, r, s} : Finset E)).card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [hpq, hrs, htu, h1.1.symm, h1.2.1.symm, h1.2.2.1.symm, h1.2.2.2.symm, h2, h3]
  have hsub : ({t, u, p, q, r, s} : Finset E) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  omega

/-- Second constant positive: the pairs with positive coefficient form the matching. -/
lemma matching {P : Finset E} {a b : E → E → ℤ} {c : ℤ} (D : Data P a b c) (hc : 0 < c)
    (hA : ∃ y, IsTuple P y ∧ 0 < oppSum P a y) :
    ∃ p q r s, p ∈ P ∧ q ∈ P ∧ r ∈ P ∧ s ∈ P ∧ p ≠ q ∧ r ≠ s ∧
      ((r = p ∧ s = q) ∨ (r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q)) ∧
      (∀ y, IsTuple P y → 0 < oppSum P a y → y p + y q = 0 ∨ y r + y s = 0) ∧
      (∀ y, IsTuple P y → 0 < c + oppSum P b y → y p + y q ≠ 0 ∧ y r + y s ≠ 0) := by
  have hpos : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → sym a r s ≠ 0 → 0 < sym a r s :=
    fun r hr s hs hrs h ↦ (D.centre hr hs hrs h).2.2 hc
  have h0 : ∀ r ∈ P, ∀ s ∈ P, r ≠ s → 0 ≤ sym a r s := by
    intro r hr s hs hrs
    by_cases h : sym a r s = 0
    · exact h.ge
    · exact (hpos r hr s hs hrs h).le
  -- positive pairs with a common index agree
  have huniq : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, i ≠ j → i ≠ k → sym a i j ≠ 0 → sym a i k ≠ 0 →
      k = j := by
    intro i hi j hj k hk hij hik h1 h2
    by_contra hkj
    have e1 := (D.centre hi hj hij h1).1 k hk hik.symm hkj
    have e2 := (D.centre hi hk hik h2).2.1
    omega
  have hmeet : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, p ≠ q → r ≠ s → sym a p q ≠ 0 →
      sym a r s ≠ 0 → (r = p ∧ s = q) ∨ (r = q ∧ s = p) ∨
        (r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q) := by
    intro p hp q hq r hr s hs hpq hrs h1 h2
    have h1' : sym a q p ≠ 0 := by rwa [sym_comm]
    have h2' : sym a s r ≠ 0 := by rwa [sym_comm]
    by_cases e1 : r = p
    · subst e1; exact .inl ⟨rfl, huniq _ hr _ hq _ hs hpq hrs h1 h2⟩
    by_cases e2 : r = q
    · subst e2; exact .inr (.inl ⟨rfl, huniq _ hr _ hp _ hs hpq.symm hrs h1' h2⟩)
    by_cases e3 : s = p
    · subst e3; exact absurd (huniq _ hs _ hq _ hr hpq hrs.symm h1 h2') e2
    by_cases e4 : s = q
    · subst e4; exact absurd (huniq _ hs _ hp _ hr hpq.symm hrs.symm h1' h2') e1
    exact .inr (.inr ⟨e1, e2, e3, e4⟩)
  have havoid : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → sym a p q ≠ 0 → ∀ y, IsTuple P y →
      0 < c + oppSum P b y → y p + y q ≠ 0 := by
    intro p hp q hq hpq h y hy hb hy0
    have h1 := oppSum_pos h0 hp hq hpq hy0 (hpos p hp q hq hpq h)
    rcases D.disj y hy with h2 | h2 <;> omega
  obtain ⟨y₀, -, hy₀⟩ := hA
  obtain ⟨p, q, hp, hq, hpq, -, hne⟩ := exists_opp hy₀.ne'
  by_cases hex : ∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ sym a r s ≠ 0 ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q
  · obtain ⟨r, hr, s, hs, hrs, hne', hd⟩ := hex
    refine ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, .inr hd, ?_, fun y hy hb ↦
      ⟨havoid p hp q hq hpq hne y hy hb, havoid r hr s hs hrs hne' y hy hb⟩⟩
    intro y hy hy1
    obtain ⟨t, u, ht, hu, htu, h, hn⟩ := exists_opp hy1.ne'
    rcases hmeet p hp q hq t ht u hu hpq htu hne hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2
    · exact .inl h
    · exact .inl (by rwa [add_comm])
    rcases hmeet r hr s hs t ht u hu hrs htu hne' hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h3
    · exact .inr h
    · exact .inr (by rwa [add_comm])
    exact (no_six D.card hp hq hr hs ht hu hpq hrs htu hd h2 h3).elim
  · refine ⟨p, q, p, q, hp, hq, hp, hq, hpq, hpq, .inl ⟨rfl, rfl⟩, ?_, fun y hy hb ↦
      ⟨havoid p hp q hq hpq hne y hy hb, havoid p hp q hq hpq hne y hy hb⟩⟩
    intro y hy hy1
    obtain ⟨t, u, ht, hu, htu, h, hn⟩ := exists_opp hy1.ne'
    rcases hmeet p hp q hq t ht u hu hpq htu hne hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h2
    · exact .inl h
    · exact .inl (by rwa [add_comm])
    exact (hex ⟨t, ht, u, hu, htu, hn, h2⟩).elim

/-- The statement when the constant of the first count is zero. -/
lemma separated {P : Finset E} (hP : P.card = 5) {nA nB : (E → ZMod 5) → ℤ}
    {a b : E → E → ℤ} {c : ℤ} (hc : 0 ≤ c) (hA : ∀ y, IsTuple P y → nA y = oppSum P a y)
    (hB : ∀ y, IsTuple P y → nB y = c + oppSum P b y)
    (hn : ∀ y, IsTuple P y → 0 ≤ nA y ∧ 0 ≤ nB y) (hd : ∀ y, IsTuple P y → nA y = 0 ∨ nB y = 0)
    (ht : ∃ t₁ t₂ t₃, t₁ ∈ P ∧ t₂ ∈ P ∧ t₃ ∈ P ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ ∧
      ∀ p q, (p = t₁ ∧ q = t₂) ∨ (p = t₁ ∧ q = t₃) ∨ (p = t₂ ∧ q = t₃) →
        (∃ y, IsTuple P y ∧ 0 < nA y ∧ y p + y q = 0) ∧
        (∃ y, IsTuple P y ∧ 0 < nB y ∧ y p + y q = 0)) :
    ∃ p q r s, p ∈ P ∧ q ∈ P ∧ r ∈ P ∧ s ∈ P ∧ p ≠ q ∧ r ≠ s ∧
      ((r = p ∧ s = q) ∨ (r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q)) ∧
      Hits P nA p q r s ∧ Avoids P nB p q r s := by
  have D : Data P a b c := by
    refine ⟨hP, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← hA y hy, ← hB y hy]; exact hn y hy
    · rw [← hA y hy, ← hB y hy]; exact hd y hy
  obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, h12, h13, h23, H⟩ := ht
  rcases hc.eq_or_lt with rfl | hc
  · refine (no_triangle D h₁ h₂ h₃ h12 h13 h23 fun p q hpq ↦ ?_).elim
    obtain ⟨⟨y, hy, h, h'⟩, ⟨z, hz, k, k'⟩⟩ := H p q hpq
    rw [hA y hy] at h
    rw [hB z hz, zero_add] at k
    exact ⟨⟨y, hy, h, h'⟩, ⟨z, hz, k, k'⟩⟩
  · obtain ⟨⟨y, hy, h, -⟩, -⟩ := H t₁ t₂ (by simp)
    rw [hA y hy] at h
    obtain ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hm, hh, hv⟩ := matching D hc ⟨y, hy, h⟩
    refine ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hm, fun y hy h ↦ hh y hy ?_,
      fun y hy h ↦ hv y hy ?_⟩
    · rwa [← hA y hy]
    · rwa [← hB y hy]

/-- Five cut edges: the arithmetic of two counts with disjoint supports. -/
theorem arith5Statement : Arith5Statement.{v} := by
  intro E _ P hP nA nB hA hB hn hd ht
  obtain ⟨CA, a, hA⟩ := hA
  obtain ⟨CB, b, hB⟩ := hB
  change ∀ y, IsTuple P y → nA y = CA + oppSum P a y at hA
  change ∀ y, IsTuple P y → nB y = CB + oppSum P b y at hB
  have hones : (0 ≤ CA ∧ 0 ≤ CB) ∧ (CA = 0 ∨ CB = 0) := by
    obtain ⟨t₁, t₂, -, h₁, h₂, -, h12, -⟩ := ht
    obtain ⟨k, l, m, h⟩ := exists_enum hP h₁ h₂ h12
    have hy : IsTuple P (tup t₁ t₂ k l 1 1 1 1) :=
      isTuple_tup h _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h1 := hn _ hy
    have h2 := hd _ hy
    rw [hA _ hy, hB _ hy, oppSum_ones h, oppSum_ones h, add_zero, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨⟨hA0, hB0⟩, rfl | rfl⟩ := hones
  · obtain ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hm, h⟩ :=
      separated hP hB0 (fun y hy ↦ by rw [hA y hy, zero_add]) hB hn hd ht
    exact ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hm, .inl h⟩
  · obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, h12, h13, h23, H⟩ := ht
    obtain ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hm, h⟩ :=
      separated hP hA0 (fun y hy ↦ by rw [hB y hy, zero_add]) hA
        (fun y hy ↦ (hn y hy).symm) (fun y hy ↦ (hd y hy).symm)
        ⟨t₁, t₂, t₃, h₁, h₂, h₃, h12, h13, h23, fun p q hpq ↦ (H p q hpq).symm⟩
    exact ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hm, .inr h⟩

end Arith5
end FiveFlowOddness
end GraphPuzzles
