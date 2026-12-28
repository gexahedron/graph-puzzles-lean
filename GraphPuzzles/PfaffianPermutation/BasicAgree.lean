module

public import GraphPuzzles.PfaffianPermutation.Statements
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# The agreement graph: counting pairs (Lemma 2.2)

`agree_parity` compares, for two labels, adjacency in the agreement graph with the order of the
two labels on the rows; `count_parity` sums this over all pairs of a set; `count_triple` counts
the pairs of a set of three labels.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Basic

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

theorem off_eq (x y : Fin n) :
    off x y = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val := by
  have hx := x.isLt
  have hy := y.isLt
  unfold off
  split_ifs with h
  · have e : y.val + (n - x.val) = y.val - x.val + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The sum of the two positions of a label. -/
def b (π : Equiv.Perm (Fin n)) (x : Fin n) : ℕ := x.val + (π x).val

theorem val_ne {x y : Fin n} (h : x ≠ y) : x.val ≠ y.val := fun e ↦ h (Fin.ext e)

theorem agree_parity (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {x a : Fin n} (h : x < a) :
    ((if Agree π x a then 1 else 0) + (if π a < π x then 1 else 0) + 1 + b π x + b π a) % 2
      = 0 := by
  have h1 : x ≠ a := ne_of_lt h
  have h2 := val_ne (π.injective.ne h1)
  have h3 : x.val < a.val := h
  have hx := (π x).isLt
  have ha := (π a).isLt
  simp only [Agree, off_eq, b, Fin.lt_def, ne_eq, h1, not_false_eq_true, true_and]
  split_ifs <;> omega

/-- The number of pairs `x < y` of `S` with `R x y`. -/
def pc (R : Fin n → Fin n → Prop) [∀ x y, Decidable (R x y)] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ R p.1 p.2).card

theorem pc_insert (R : Fin n → Fin n → Prop) [∀ x y, Decidable (R x y)] {S : Finset (Fin n)}
    {a : Fin n} (h : ∀ x ∈ S, x < a) :
    pc R (insert a S) = pc R S + ∑ x ∈ S, if R x a then 1 else 0 := by
  rw [← Finset.card_filter]
  have e : ((insert a S ×ˢ insert a S).filter fun p ↦ p.1 < p.2 ∧ R p.1 p.2) =
      ((S ×ˢ S).filter fun p ↦ p.1 < p.2 ∧ R p.1 p.2) ∪
        (S.filter fun x ↦ R x a).image fun x ↦ (x, a) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx | hx, hy | hy⟩, hlt, hR⟩
      · subst hx; subst hy; exact absurd hlt (lt_irrefl _)
      · subst hx; exact absurd (hlt.trans (h y hy)) (lt_irrefl _)
      · subst hy; exact .inr ⟨x, ⟨hx, hR⟩, rfl, rfl⟩
      · exact .inl ⟨⟨hx, hy⟩, hlt, hR⟩
    · rintro (⟨⟨hx, hy⟩, hlt, hR⟩ | ⟨z, ⟨hz, hR⟩, rfl, rfl⟩)
      · exact ⟨⟨.inr hx, .inr hy⟩, hlt, hR⟩
      · exact ⟨⟨.inr hz, .inl rfl⟩, h _ hz, hR⟩
  unfold pc
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · intro x y hxy
    exact (Prod.mk.inj hxy).1
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨z, _, rfl, rfl⟩ := h2
    exact lt_irrefl _ (h _ h1.1.2)

theorem sum_parity (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (a : Fin n) (S : Finset (Fin n)) :
    (∀ x ∈ S, x < a) →
    ((∑ x ∈ S, if Agree π x a then 1 else 0) + (∑ x ∈ S, if π a < π x then 1 else 0) + S.card +
      (∑ x ∈ S, b π x) + (if S.card % 2 = 1 then b π a else 0)) % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    intro h
    have h1 := ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy)
    have h2 := agree_parity π hn (h x (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
      Finset.card_insert_of_notMem hx]
    generalize (if Agree π x a then 1 else 0) = u at *
    generalize (if π a < π x then 1 else 0) = v at *
    split_ifs at h1 ⊢ <;> omega

theorem count_parity (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (S : Finset (Fin n)) :
    (pc (Agree π) S + pc (fun x y ↦ π y < π x) S + S.card.choose 2 +
      (if S.card % 2 = 0 then ∑ x ∈ S, b π x else 0)) % 2 = 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp [pc]
  | insert a S h ih =>
    have ha : a ∉ S := fun h' ↦ lt_irrefl _ (h a h')
    have h1 := sum_parity π hn a S h
    have h2 : (S.card + 1).choose 2 = S.card + S.card.choose 2 := by
      rw [Nat.choose_succ_succ' S.card 1, Nat.choose_one_right]
    rw [pc_insert _ h, pc_insert _ h, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, h2]
    split_ifs at ih h1 ⊢ <;> omega

/-! ### Three labels -/

theorem pc_symm_pair (R : Fin n → Fin n → Prop) [∀ x y, Decidable (R x y)] {a b c : Fin n}
    (h1 : a < b) (h2 : b < c) :
    pc R {a, b, c} = (if R a b then 1 else 0) + (if R b c then 1 else 0) +
      (if R a c then 1 else 0) := by
  have e : ({a, b, c} : Finset (Fin n)) = insert c (insert b (insert a ∅)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
    tauto
  have h3 := h1.trans h2
  rw [e, pc_insert _ (by simp [h2, h3]), pc_insert _ (by simp [h1]), pc_insert _ (by simp)]
  have h4 : b ∉ insert a (∅ : Finset (Fin n)) := by simp [ne_of_gt h1]
  rw [Finset.sum_insert h4]
  simp only [insert_empty_eq, Finset.sum_singleton, Finset.sum_empty, pc]
  simp
  omega

theorem agree_symm (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) (x y : Fin n) :
    Agree π x y ↔ Agree π y x := by
  by_cases h : x = y
  · rw [h]
  have h1 := val_ne h
  have h2 := val_ne (π.injective.ne h)
  have := x.isLt
  have := y.isLt
  have := (π x).isLt
  have := (π y).isLt
  simp only [Agree, off_eq, ne_eq, h, Ne.symm h, not_false_eq_true, true_and]
  split_ifs <;> omega

/-- The number of edges of the agreement graph on three labels. -/
theorem count_triple (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {x y z : Fin n} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    agreeCount π {x, y, z} = (if Agree π x y then 1 else 0) + (if Agree π y z then 1 else 0) +
      (if Agree π z x then 1 else 0) := by
  change pc (Agree π) {x, y, z} = _
  have s : ∀ u v, (if Agree π u v then 1 else 0) = if Agree π v u then 1 else 0 := fun u v ↦ by
    simp only [agree_symm π hn u v]
  have p1 : ({x, y, z} : Finset (Fin n)) = {x, z, y} := by ext; simp; tauto
  have p2 : ({x, y, z} : Finset (Fin n)) = {y, x, z} := by ext; simp; tauto
  have p3 : ({x, y, z} : Finset (Fin n)) = {y, z, x} := by ext; simp; tauto
  have p4 : ({x, y, z} : Finset (Fin n)) = {z, x, y} := by ext; simp; tauto
  have p5 : ({x, y, z} : Finset (Fin n)) = {z, y, x} := by ext; simp; tauto
  rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hyz with b | b <;>
    rcases lt_or_gt_of_ne hxz with c | c
  · rw [pc_symm_pair _ a b, s z x]
  · exact absurd (a.trans b) c.asymm
  · rw [p1, pc_symm_pair _ c b, s z x, s z y]; omega
  · rw [p4, pc_symm_pair _ c a, s z y]; omega
  · rw [p2, pc_symm_pair _ a c, s y x, s z x]; omega
  · rw [p3, pc_symm_pair _ b c, s y x]; omega
  · exact absurd (b.trans a) c.asymm
  · rw [p5, pc_symm_pair _ b a, s z y, s y x]; omega

/-- The number of descents on the closed walk `x, y, z, x` in a row. -/
def desc (x y z : Fin n) : ℕ :=
  (if y.val < x.val then 1 else 0) + (if z.val < y.val then 1 else 0) +
    (if x.val < z.val then 1 else 0)

theorem off_lt_iff {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    off x y < off x z ↔ desc x y z = 1 := by
  have := val_ne hxy
  have := val_ne hyz
  have := val_ne hxz
  have := x.isLt
  have := y.isLt
  have := z.isLt
  simp only [off_eq, desc]
  split_ifs <;> omega

theorem desc_range {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    desc x y z = 1 ∨ desc x y z = 2 := by
  have := val_ne hxy
  have := val_ne hyz
  have := val_ne hxz
  simp only [desc]
  split_ifs <;> omega

theorem agree_desc (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {x y : Fin n} (h : x ≠ y) :
    ((if Agree π x y then 1 else 0) + 1 + b π x + b π y + (if y.val < x.val then 1 else 0) +
      (if (π y).val < (π x).val then 1 else 0)) % 2 = 0 := by
  have h2 := val_ne (π.injective.ne h)
  have := val_ne h
  have := x.isLt
  have := y.isLt
  have := (π x).isLt
  have := (π y).isLt
  simp only [Agree, off_eq, b, ne_eq, h, not_false_eq_true, true_and]
  split_ifs <;> omega

theorem count_desc (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1) {x y z : Fin n} (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) :
    (agreeCount π {x, y, z} + 1 + desc x y z + desc (π x) (π y) (π z)) % 2 = 0 := by
  rw [count_triple π hn hxy hyz hxz]
  have h1 := agree_desc π hn hxy
  have h2 := agree_desc π hn hyz
  have h3 := agree_desc π hn hxz.symm
  unfold desc
  omega

/-! ### Directed triangles -/

theorem altRow_three {a b c : Fin n} (h1 : a < b) (h2 : b < c) (o1 : (b.val - a.val) % 2 = 1)
    (o2 : (c.val - b.val) % 2 = 1) : AltRow {a, b, c} := by
  have v1 : a.val < b.val := h1
  have v2 : b.val < c.val := h2
  have e1 : (({a, b, c} : Finset (Fin n)).filter fun z ↦ a < z ∧ z < b) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, Fin.lt_def]
    rintro ⟨rfl | rfl | rfl, h⟩ <;> omega
  have e2 : (({a, b, c} : Finset (Fin n)).filter fun z ↦ b < z ∧ z < c) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, Fin.lt_def]
    rintro ⟨rfl | rfl | rfl, h⟩ <;> omega
  have e3 : (({a, b, c} : Finset (Fin n)).filter fun z ↦ a < z ∧ z < c) = {b} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.lt_def]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · omega
      · rfl
      · omega
    · rintro rfl
      exact ⟨.inr (.inl rfl), v1, v2⟩
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hxy' : x.val < y.val := hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | omega
    | (rw [e1, Finset.card_empty]; omega)
    | (rw [e2, Finset.card_empty]; omega)
    | (rw [e3, Finset.card_singleton]; omega)

theorem altRow_cyclic (hn : n % 2 = 1) {x y z : Fin n} (h1 : off x y % 2 = 1)
    (h2 : off y z % 2 = 1) (h3 : off z x % 2 = 1) : AltRow {x, y, z} := by
  have := x.isLt
  have := y.isLt
  have := z.isLt
  have p3 : ({x, y, z} : Finset (Fin n)) = {y, z, x} := by ext; simp; tauto
  have p4 : ({x, y, z} : Finset (Fin n)) = {z, x, y} := by ext; simp; tauto
  rw [off_eq] at h1 h2 h3
  have key : (x.val < y.val ∧ y.val < z.val) ∨ (y.val < z.val ∧ z.val < x.val) ∨
      (z.val < x.val ∧ x.val < y.val) := by
    split_ifs at h1 h2 h3 <;> omega
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact altRow_three a b (by split_ifs at h1 <;> omega) (by split_ifs at h2 <;> omega)
  · rw [p3]
    exact altRow_three a b (by split_ifs at h2 <;> omega) (by split_ifs at h3 <;> omega)
  · rw [p4]
    exact altRow_three a b (by split_ifs at h3 <;> omega) (by split_ifs at h1 <;> omega)

theorem ne_of_off_odd {x y : Fin n} (h : off x y % 2 = 1) : x ≠ y := by
  rintro rfl
  simp [off_eq] at h

end Basic
end PfaffianPermutation
end GraphPuzzles
