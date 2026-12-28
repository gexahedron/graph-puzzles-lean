module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.RemovableCircuits.TaitMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Alternating squares and the sign rule

The four labels of an alternating square can be removed from the support of all labels. If the
four links are arranged so that the paths of the two rows pair the labels in the same way, the
numbers of inversions of the two supports have different parities, contrary to the sign rule.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Square

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-! ### Supports -/

theorem sum_four {M : Type*} [AddCommMonoid M] {a b c d : Fin n} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) (f : Fin n → M) :
    ∑ x ∈ ({a, b, c, d} : Finset (Fin n)), f x = f a + (f b + (f c + f d)) := by
  rw [Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]

theorem card_between (x y : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun z ↦ x < z ∧ z < y).card = y.val - x.val - 1 := by
  rw [← Fin.card_Ioo]
  congr 1
  ext z
  simp

theorem altRow_univ : AltRow (Finset.univ : Finset (Fin n)) := by
  intro x _ y _ h
  rw [card_between]
  have : x.val < y.val := h
  omega

/-- The two slots of a link lie on the same side of any other slot, unless the link passes the
cut; in both cases they lie together between two other slots or outside. -/
theorem link_between {a b x y : Fin n} (h : finRotate n a = b) (h1 : x ≠ a) (h2 : x ≠ b)
    (h3 : y ≠ a) (h4 : y ≠ b) : (x < a ∧ a < y) ↔ (x < b ∧ b < y) := by
  have hb := congrArg Fin.val h
  rw [Tait.rotate_val] at hb
  have := x.isLt
  have := y.isLt
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def] at *
  split_ifs at hb <;> omega

/-- Removing two disjoint links from a full row leaves a row that alternates. -/
theorem altRow_remove {a b c d : Fin n} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (hab : finRotate n a = b) (hcd : finRotate n c = d) :
    AltRow (Finset.univ \ {a, b, c, d}) := by
  intro x hx y hy h
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hx hy
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  have e := card_between x y
  rw [Finset.card_filter, ← Finset.sum_sdiff (Finset.subset_univ {a, b, c, d}),
    ← Finset.card_filter, sum_four h1 h2 h3 h4 h5 h6] at e
  simp only [link_between hab x1 x2 y1 y2, link_between hcd x3 x4 y3 y4] at e
  have : x.val < y.val := h
  omega

/-! ### Counting inversions -/

/-- One if `p < q`. -/
def lt01 (p q : ℕ) : ℕ := if p < q then 1 else 0

/-- One if the labels `x < y` stand in opposite orders. -/
def J (π : Equiv.Perm (Fin n)) (x y : Fin n) : ℕ := if x < y ∧ π y < π x then 1 else 0

theorem J_self (π : Equiv.Perm (Fin n)) (x : Fin n) : J π x x = 0 := by simp [J]

theorem inv_eq (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    inv π S = ∑ x ∈ S, ∑ y ∈ S, J π x y := by
  rw [inv, Finset.card_filter, Finset.sum_product]
  rfl

theorem J_pair (π : Equiv.Perm (Fin n)) {x y : Fin n} (h : x ≠ y) :
    (J π x y + J π y x) % 2 = (lt01 x.val y.val + lt01 (π x).val (π y).val) % 2 := by
  have h' : π x ≠ π y := fun e ↦ h (π.injective e)
  simp only [ne_eq, Fin.ext_iff] at h h'
  simp only [J, lt01, Fin.lt_def]
  split_ifs <;> omega

/-- One if one of the links starting at the slots `p`, `q` passes the cut. -/
def wrap (n p q : ℕ) : ℕ := if p + 1 = n ∨ q + 1 = n then 1 else 0

/-- The slots after `x` among the slots of two links. -/
theorem row_outside {x p p' q q' : ℕ} (hp : p' = if p + 1 = n then 0 else p + 1)
    (hq : q' = if q + 1 = n then 0 else q + 1) (hpq : p ≠ q) (hx : x < n)
    (h1 : x ≠ p) (h2 : x ≠ p') (h3 : x ≠ q) (h4 : x ≠ q') :
    (lt01 x p + lt01 x p' + lt01 x q + lt01 x q') % 2 = wrap n p q := by
  have key : ∀ {p p' : ℕ}, p' = (if p + 1 = n then 0 else p + 1) → x ≠ p → x ≠ p' →
      (lt01 x p + lt01 x p') % 2 = if p + 1 = n then 1 else 0 := by
    intro p p' h h1 h2
    unfold lt01
    split_ifs at * <;> omega
  have a := key hp h1 h2
  have b := key hq h3 h4
  unfold wrap
  split_ifs at * <;> omega

/-- The row that reads `p₀ p₁ … p₃ p₂ …`. -/
theorem row_insideA {p0 p1 p2 p3 : ℕ} (h1 : p1 = if p0 + 1 = n then 0 else p0 + 1)
    (h2 : p2 = if p3 + 1 = n then 0 else p3 + 1) (l0 : p0 < n) (l3 : p3 < n)
    (d03 : p0 ≠ p3) (d02 : p0 ≠ p2) (d13 : p1 ≠ p3) (d01 : p0 ≠ p1) (d23 : p2 ≠ p3) :
    (lt01 p0 p1 + lt01 p0 p2 + lt01 p0 p3 + lt01 p1 p2 + lt01 p1 p3 + lt01 p2 p3 +
      wrap n p0 p3) % 2 = 1 := by
  unfold lt01 wrap
  rcases Nat.lt_or_gt_of_ne d03 with h | h <;> split_ifs at h1 h2 <;> subst h1 h2 <;>
    split_ifs <;> omega

/-- The row that reads `p₁ p₂ … p₀ p₃ …`. -/
theorem row_insideB {p0 p1 p2 p3 : ℕ} (h1 : p2 = if p1 + 1 = n then 0 else p1 + 1)
    (h2 : p3 = if p0 + 1 = n then 0 else p0 + 1) (l0 : p0 < n) (l1 : p1 < n)
    (d01 : p0 ≠ p1) (d02 : p0 ≠ p2) (d13 : p1 ≠ p3) (d12 : p1 ≠ p2) (d03 : p0 ≠ p3) :
    (lt01 p0 p1 + lt01 p0 p2 + lt01 p0 p3 + lt01 p1 p2 + lt01 p1 p3 + lt01 p2 p3 +
      wrap n p1 p0) % 2 = 0 := by
  unfold lt01 wrap
  rcases Nat.lt_or_gt_of_ne d01 with h | h <;> split_ifs at h1 h2 <;> subst h1 h2 <;>
    split_ifs <;> omega

theorem sum_mod_const (R : Finset (Fin n)) (f : Fin n → ℕ) (e : ℕ)
    (h : ∀ x ∈ R, f x % 2 = e % 2) : (∑ x ∈ R, f x) % 2 = (R.card * e) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, ← Finset.sum_nat_mod, Finset.sum_const,
    smul_eq_mul]

/-- **The bad case.** If the row `A` reads `w₀ w₁ … w₃ w₂ …` and the row `B` reads
`w₁ w₂ … w₀ w₃ …` with these four links, the sign rule fails. -/
theorem bad_square (hn : n % 2 = 1) {π : Equiv.Perm (Fin n)} (hS : SignRule π)
    {w0 w1 w2 w3 : Fin n} (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h03 : w0 ≠ w3) (h12 : w1 ≠ w2)
    (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (a1 : finRotate n w0 = w1) (a2 : finRotate n w3 = w2)
    (b1 : finRotate n (π w1) = π w2) (b2 : finRotate n (π w0) = π w3) : False := by
  set W : Finset (Fin n) := {w0, w1, w2, w3} with hW
  have hne : ∀ {x y}, x ≠ y → π x ≠ π y := fun h e ↦ h (π.injective e)
  have hWc : W.card = 4 := by
    rw [Finset.card_eq_sum_ones, hW, sum_four h01 h02 h03 h12 h13 h23]
    rfl
  have hRc : (Finset.univ \ W).card + 4 = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    rwa [hWc, Finset.card_univ, Fintype.card_fin] at this
  have s1 : IsSupport π Finset.univ := by
    refine ⟨by simpa using hn, altRow_univ, ?_⟩
    rw [Finset.image_univ_of_surjective π.surjective]
    exact altRow_univ
  have s2 : IsSupport π (Finset.univ \ W) := by
    refine ⟨by omega, ?_, ?_⟩
    · have : W = {w0, w1, w3, w2} := by rw [hW, Finset.pair_comm w2 w3]
      rw [this]
      exact altRow_remove h01 h03 h02 h13 h12 h23.symm a1 a2
    · have : (Finset.univ \ W).image π = Finset.univ \ {π w1, π w2, π w0, π w3} := by
        ext y
        obtain ⟨x, rfl⟩ := π.surjective y
        simp only [hW, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, π.injective.eq_iff, exists_eq_right]
        tauto
      rw [this]
      exact altRow_remove (hne h12) (hne h01.symm) (hne h13) (hne h02.symm) (hne h23) (hne h03)
        b1 b2
  have r1 := hS _ s1
  have r2 := hS _ s2
  rw [Finset.card_univ, Fintype.card_fin] at r1
  -- the values of the slots
  have va1 := congrArg Fin.val a1
  have va2 := congrArg Fin.val a2
  have vb1 := congrArg Fin.val b1
  have vb2 := congrArg Fin.val b2
  rw [Tait.rotate_val] at va1 va2 vb1 vb2
  have hv : ∀ {x y : Fin n}, x ≠ y → x.val ≠ y.val := fun h e ↦ h (Fin.ext e)
  have eA := row_insideA va1.symm va2.symm w0.isLt w3.isLt (hv h03) (hv h02) (hv h13) (hv h01)
    (hv h23)
  have eB := row_insideB vb1.symm vb2.symm (π w0).isLt (π w1).isLt (hv (hne h01)) (hv (hne h02))
    (hv (hne h13)) (hv (hne h12)) (hv (hne h03))
  -- a label outside the square
  have out : ∀ x ∈ Finset.univ \ W, (∑ w ∈ W, (J π x w + J π w x)) % 2 =
      (wrap n w0 w3 + wrap n (π w1) (π w0)) % 2 := by
    intro x hx
    simp only [hW, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    obtain ⟨x0, x1, x2, x3⟩ := hx
    rw [hW, sum_four h01 h02 h03 h12 h13 h23]
    have oA := row_outside va1.symm va2.symm (hv h03) x.isLt (hv x0) (hv x1) (hv x3) (hv x2)
    have oB := row_outside vb1.symm vb2.symm (hv (hne h01.symm)) (π x).isLt (hv (hne x1))
      (hv (hne x2)) (hv (hne x0)) (hv (hne x3))
    have := J_pair π x0
    have := J_pair π x1
    have := J_pair π x2
    have := J_pair π x3
    omega
  have sout := sum_mod_const _ _ _ out
  -- the splitting of the number of inversions
  have split : inv π Finset.univ = inv π (Finset.univ \ W) +
      ∑ x ∈ Finset.univ \ W, ∑ w ∈ W, (J π x w + J π w x) + ∑ x ∈ W, ∑ y ∈ W, J π x y := by
    have two : ∀ f : Fin n → ℕ, ∑ x, f x = ∑ x ∈ Finset.univ \ W, f x + ∑ x ∈ W, f x :=
      fun f ↦ (Finset.sum_sdiff (Finset.subset_univ W)).symm
    simp only [inv_eq, two, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := W) (t := Finset.univ \ W)]
    omega
  have inside : (∑ x ∈ W, ∑ y ∈ W, J π x y + wrap n w0 w3 + wrap n (π w1) (π w0)) % 2 = 1 := by
    simp only [hW, sum_four h01 h02 h03 h12 h13 h23, J_self]
    have := J_pair π h01
    have := J_pair π h02
    have := J_pair π h03
    have := J_pair π h12
    have := J_pair π h13
    have := J_pair π h23
    omega
  have hodd : (Finset.univ \ W).card % 2 = 1 := s2.1
  rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at sout
  omega

end Square
end PfaffianPermutation
end GraphPuzzles
