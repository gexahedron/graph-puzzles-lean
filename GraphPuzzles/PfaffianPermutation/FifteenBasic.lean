module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-!
# The fifteen types: cutting the rows elsewhere

The parity of the number of inversions of a set of odd size, and the property `AltRow`, do not
depend on the slots where the rows are cut. Consequence (`sign_list`): the sign rule for a set of
labels given by a list in the order of the row `A` and a rearrangement of this list in the order
of the row `B`.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Fifteen

open BergeFulkersonPermutation

variable {n : ℕ}

theorem off_eq (i j : Fin n) :
    off i j = if i.val ≤ j.val then j.val - i.val else j.val + n - i.val := by
  have hi := i.isLt
  have hj := j.isLt
  unfold off
  split_ifs with h
  · rw [show j.val + (n - i.val) = (j.val - i.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem off_lt (i j : Fin n) : off i j < n := Nat.mod_lt _ i.pos

theorem off_self (i : Fin n) : off i i = 0 := by simp [off_eq]

theorem off_inj (r : Fin n) {x y : Fin n} (h : off r x = off r y) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hr := r.isLt
  rw [off_eq, off_eq] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem exists_off (r : Fin n) {k : ℕ} (hk : k < n) : ∃ x, off r x = k := by
  have hr := r.isLt
  by_cases h : r.val + k < n
  · refine ⟨⟨r.val + k, h⟩, ?_⟩
    rw [off_eq]; simp
  · refine ⟨⟨r.val + k - n, by omega⟩, ?_⟩
    rw [off_eq]; simp only; split_ifs <;> omega

/-! ### Inversions -/

/-- The indicator of a proposition modulo 2. -/
def ind (p : Prop) [Decidable p] : ZMod 2 := if p then 1 else 0

theorem sum_symm_zero {S : Finset (Fin n)} (h : Fin n → Fin n → ZMod 2)
    (hs : ∀ x y, h x y = h y x) (hd : ∀ x, h x x = 0) : ∑ p ∈ S ×ˢ S, h p.1 p.2 = 0 := by
  refine Finset.sum_involution (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ -
    simp only [hs y x]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨x, y⟩ - hne heq
    simp only [Prod.mk.injEq] at heq
    apply hne
    simp only [heq.1, hd]
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_product] at hp ⊢
    exact ⟨hp.2, hp.1⟩
  · rintro ⟨x, y⟩ -
    rfl

/-- Inversions of the pairs of `S` for the rows cut at `r` and at `s`. -/
def invAt (π : Equiv.Perm (Fin n)) (r s : Fin n) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p ↦ off r p.1 < off r p.2 ∧ off s (π p.2) < off s (π p.1)).card

theorem order_cut (r x y : Fin n) (h : x ≠ y) :
    decide (off r x < off r y) = (decide (x < y) ^^ (decide (x < r) ^^ decide (y < r))) := by
  have hx := x.isLt
  have hy := y.isLt
  have hr := r.isLt
  have hxy : x.val ≠ y.val := fun e ↦ h (Fin.ext e)
  rw [off_eq, off_eq]
  by_cases h1 : x.val < y.val <;> by_cases h2 : x.val < r.val <;> by_cases h3 : y.val < r.val <;>
    simp only [Fin.lt_def, h1, h2, h3, decide_true, decide_false, Bool.xor_false, Bool.xor_true,
      Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not] <;>
    split_ifs <;> omega

/-- The parity of the number of inversions of a set of odd size does not depend on the cuts. -/
theorem inv_cut (π : Equiv.Perm (Fin n)) (r s : Fin n) (S : Finset (Fin n))
    (hS : S.card % 2 = 1) : inv π S % 2 = invAt π r s S % 2 := by
  rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
  unfold inv invAt
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  let g : Fin n → ZMod 2 := fun x ↦ ind (x < r) + ind (π x < s)
  let h : Fin n → Fin n → ZMod 2 := fun x y ↦
    if x = y then 0 else (ind (x < r) + ind (y < r)) * (ind (x < y) + ind (π x < π y))
  let P : Fin n → Fin n → ZMod 2 := fun x y ↦ ind (off r x < off r y)
  have key : ∀ x y : Fin n,
      (if x < y ∧ π y < π x then (1 : ZMod 2) else 0)
        = (if off r x < off r y ∧ off s (π y) < off s (π x) then (1 : ZMod 2) else 0)
          + h x y + (P x y * g x + P x y * g y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [h, P, ind]
    have h1 := order_cut r x y hxy
    have h2 := order_cut s (π y) (π x) (fun e ↦ hxy (π.injective e).symm)
    have h3 : decide (π y < π x) = !decide (π x < π y) := by
      have : (π x).val ≠ (π y).val := fun e ↦ hxy (π.injective (Fin.ext e))
      by_cases h : (π x).val < (π y).val
      · have h' : ¬ (π y).val < (π x).val := by omega
        simp [Fin.lt_def, h, h']
      · have h' : (π y).val < (π x).val := by omega
        simp [Fin.lt_def, h, h']
    have h4 : ∀ (p q : Prop) [Decidable p] [Decidable q],
        (if p ∧ q then (1 : ZMod 2) else 0) = bif (decide p && decide q) then 1 else 0 := by
      intro p q _ _
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
    have h5 : ∀ (p : Prop) [Decidable p], ind p = bif decide p then 1 else 0 := by
      intro p _
      by_cases hp : p <;> simp [ind, hp]
    simp only [h, P, g, h4, h5, hxy, ↓reduceIte, h1, h2, h3]
    generalize decide (x < y) = a
    generalize decide (π x < π y) = b
    generalize decide (x < r) = c
    generalize decide (y < r) = d
    generalize decide (π x < s) = e
    generalize decide (π y < s) = f
    revert a b c d e f
    decide
  rw [Finset.sum_congr rfl (fun p _ ↦ key p.1 p.2), Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_symm_zero h, add_zero, add_eq_left]
  · rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product_right,
      ← Finset.sum_add_distrib]
    have hx : ∀ x ∈ S, (∑ y ∈ S, P x y * g x + ∑ y ∈ S, P y x * g x) = 0 := by
      intro x hx
      rw [← Finset.sum_add_distrib]
      have : ∀ y ∈ S, P x y * g x + P y x * g x = g x + (if y = x then g x else 0) := by
        intro y _
        by_cases hxy : y = x
        · subst hxy
          simp [P, ind, CharTwo.add_self_eq_zero]
        · have : off r x ≠ off r y := fun e ↦ hxy (off_inj r e).symm
          by_cases hl : off r x < off r y
          · have h' : ¬ off r y < off r x := by omega
            simp [P, ind, hl, h', hxy]
          · have h' : off r y < off r x := by omega
            simp [P, ind, hl, h', hxy]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' S x]
      simp only [hx, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      have : ((S.card : ℕ) : ZMod 2) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact hS
      rw [this, one_mul]
      exact CharTwo.add_self_eq_zero _
    exact Finset.sum_eq_zero hx
  · intro x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hyx : ¬ y = x := fun e ↦ hxy e.symm
      have e1 : ∀ {a b : Fin n}, a ≠ b → ind (a < b) = 1 + ind (b < a) := by
        intro a b hab
        have : a.val ≠ b.val := fun e ↦ hab (Fin.ext e)
        by_cases hl : a.val < b.val
        · have h' : ¬ b.val < a.val := by omega
          simp [ind, Fin.lt_def, hl, h']
        · have h' : b.val < a.val := by omega
          simp only [ind, Fin.lt_def, hl, h', ↓reduceIte]
          decide
      simp only [h, hxy, hyx, ↓reduceIte]
      rw [e1 hxy, e1 (fun e ↦ hxy (π.injective e) : π x ≠ π y), add_comm (ind (x < r))]
      congr 1
      generalize ind (y < x) = a
      generalize ind (π y < π x) = b
      revert a b
      decide
  · intro x
    simp [h]

/-! ### Alternation -/

/-- The number of slots of `T` before `x` on the row cut at `r`. -/
def rk (T : Finset (Fin n)) (r x : Fin n) : ℕ := (T.filter fun z ↦ off r z < off r x).card

theorem rk_cut (T : Finset (Fin n)) (r x : Fin n) :
    rk T r x + (T.filter fun z ↦ z < r).card
      = (T.filter fun z ↦ z < x).card + if r ≤ x then 0 else T.card := by
  have hc : (if r ≤ x then 0 else T.card) = ∑ _z ∈ T, if r ≤ x then 0 else 1 := by
    split_ifs <;> simp
  rw [rk, hc, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hx := x.isLt
  have hz := z.isLt
  have hr := r.isLt
  rw [off_eq, off_eq]
  simp only [Fin.lt_def, Fin.le_def]
  split_ifs <;> omega

theorem rank_between (T : Finset (Fin n)) {x y : Fin n} (hx : x ∈ T) (hxy : x < y) :
    (T.filter fun z ↦ z < y).card
      = (T.filter fun z ↦ z < x).card + 1 + (T.filter fun z ↦ x < z ∧ z < y).card := by
  have h1 : 1 = ∑ z ∈ T, if z = x then 1 else 0 := by
    rw [Finset.sum_ite_eq' T x]; simp [hx]
  conv_rhs => rw [h1]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> omega

theorem altRow_iff (hn : n % 2 = 1) (T : Finset (Fin n)) (hT : T.card % 2 = 1) (r : Fin n) :
    AltRow T ↔ ∀ x ∈ T, ∀ y ∈ T, (off r x + rk T r x) % 2 = (off r y + rk T r y) % 2 := by
  have hr := r.isLt
  have main : ∀ x ∈ T, ∀ y ∈ T, x < y →
      ((y.val - x.val + (T.filter fun z ↦ x < z ∧ z < y).card) % 2 = 1 ↔
        (off r x + rk T r x) % 2 = (off r y + rk T r y) % 2) := by
    intro x hx y _ hxy
    have h1 := rk_cut T r x
    have h2 := rk_cut T r y
    have h3 := rank_between T hx hxy
    have hxn := x.isLt
    have hyn := y.isLt
    rw [off_eq, off_eq]
    simp only [Fin.lt_def, Fin.le_def] at *
    split_ifs at * <;> omega
  constructor
  · intro h x hx y hy
    rcases lt_trichotomy x y with hl | rfl | hl
    · exact (main x hx y hy hl).1 (h x hx y hy hl)
    · rfl
    · exact ((main y hy x hx hl).1 (h y hy x hx hl)).symm
  · intro h x hx y hy hl
    exact (main x hx y hy hl).2 (h x hx y hy)

theorem rk_list {m : ℕ} (g : Fin m → Fin n) (r : Fin n) (hg : StrictMono fun i ↦ off r (g i))
    (i : Fin m) : rk (Finset.univ.image g) r (g i) = i.val := by
  have hinj : Function.Injective g := fun a b h ↦ hg.injective (by simp only [h])
  unfold rk
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have : (Finset.univ.filter fun a ↦ off r (g a) < off r (g i)) = Finset.Iio i := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact hg.lt_iff_lt
  rw [this, Fin.card_Iio]

theorem card_list {m : ℕ} (g : Fin m → Fin n) (r : Fin n) (hg : StrictMono fun i ↦ off r (g i)) :
    (Finset.univ.image g).card = m := by
  have hinj : Function.Injective g := fun a b h ↦ hg.injective (by simp only [h])
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A list whose positions alternate in parity, beginning with an even one, alternates. -/
theorem altRow_of_list (hn : n % 2 = 1) {m : ℕ} (hm : m % 2 = 1) (g : Fin m → Fin n) (r : Fin n)
    (hg : StrictMono fun i ↦ off r (g i)) (hp : ∀ i, off r (g i) % 2 = i.val % 2) :
    AltRow (Finset.univ.image g) := by
  rw [altRow_iff hn _ (by rw [card_list g r hg]; exact hm) r]
  intro x hx y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
  rw [rk_list g r hg, rk_list g r hg]
  have := hp i
  have := hp j
  omega

/-- Conversely, the positions of an alternating list cut at its first member alternate. -/
theorem list_of_altRow (hn : n % 2 = 1) {m : ℕ} (hm : (m + 1) % 2 = 1) (g : Fin (m + 1) → Fin n)
    (hg : StrictMono fun i ↦ off (g 0) (g i)) (h : AltRow (Finset.univ.image g)) (i : Fin (m + 1)) :
    off (g 0) (g i) % 2 = i.val % 2 := by
  rw [altRow_iff hn _ (by rw [card_list g _ hg]; exact hm) (g 0)] at h
  have := h (g i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (g 0)
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [rk_list g _ hg, rk_list g _ hg, off_self] at this
  simp only [Fin.val_zero] at this
  omega

/-- The sign rule for a list `g` of labels in the order of the row `A`, for which `g ∘ σ` is the
order of the row `B`, the position parities alternating on both rows. -/
theorem sign_list (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} (hsign : SignRule π) {m : ℕ}
    (hm : m % 2 = 1) (g : Fin m → Fin n) (r s : Fin n) (σ : Fin m → Fin m)
    (hσ : Function.Surjective σ)
    (hA : StrictMono fun i ↦ off r (g i)) (hB : StrictMono fun i ↦ off s (π (g (σ i))))
    (pA : ∀ i, off r (g i) % 2 = i.val % 2) (pB : ∀ i, off s (π (g (σ i))) % 2 = i.val % 2) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card % 2
      = (m - 1) / 2 % 2 := by
  have hinj : Function.Injective g := fun a b h ↦ hA.injective (by simp only [h])
  have hσi : Function.Injective σ := Finite.injective_iff_surjective.2 hσ
  have hcard := card_list g r hA
  have him : (Finset.univ.image g).image π = Finset.univ.image fun i ↦ π (g (σ i)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := hσ a
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨σ b, rfl⟩
  have hsup : IsSupport π (Finset.univ.image g) := by
    refine ⟨by rw [hcard]; exact hm, altRow_of_list hn hm g r hA pA, ?_⟩
    rw [him]
    exact altRow_of_list hn hm (fun i ↦ π (g (σ i))) s hB pB
  have h := hsign _ hsup
  rw [inv_cut π r s _ (by rw [hcard]; exact hm), hcard] at h
  rw [← h]
  congr 1
  unfold invAt
  refine Finset.card_bij (fun p _ ↦ (g (σ p.2), g (σ p.1))) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and,
      exists_apply_eq_apply, and_self]
    exact ⟨hA hp.2, hB hp.1⟩
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ he
    simp only [Prod.mk.injEq] at he
    rw [hσi (hinj he.1), hσi (hinj he.2)]
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    obtain ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, h1, h2⟩ := hp
    obtain ⟨a, rfl⟩ := hσ a
    obtain ⟨b, rfl⟩ := hσ b
    refine ⟨(b, a), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hB.lt_iff_lt.1 h2, hA.lt_iff_lt.1 h1⟩

end Fifteen
end PfaffianPermutation
end GraphPuzzles
