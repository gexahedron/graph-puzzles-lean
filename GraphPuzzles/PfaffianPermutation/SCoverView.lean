module

public import GraphPuzzles.PfaffianPermutation.SCoverPattern

@[expose] public section

/-!
# The view of the points from one root

`D rev r x` is the distance from the root `r` to `x`, or backwards from `r` to `x` if
`rev = true`. The numbers in `Search.view` have the parities and the order of these distances
(`view_parity`, `view_before`), and the masks satisfy (V2) (`view_mask`).
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SCover

open BergeFulkersonPermutation Search

variable {n : ℕ}

/-- The distance from `r` to `x` in the direction of reading. -/
def D (rev : Bool) (r x : Fin n) : ℕ := if rev then off x r else off r x

/-- The arrow from `x` to `y` in the direction of reading. -/
def DArrow (π : Equiv.Perm (Fin n)) (rev : Bool) (x y : Fin n) : Prop :=
  D rev x y % 2 = 1 ∧ D rev (π x) (π y) % 2 = 1

theorem dArrow_iff (π : Equiv.Perm (Fin n)) (rev : Bool) (x y : Fin n) :
    DArrow π rev x y ↔ if rev then Arrow π y x else Arrow π x y := by
  cases rev <;> rfl

theorem D_lt (rev : Bool) (r x : Fin n) : D rev r x < n := by
  cases rev
  · exact Fifteen.off_lt r x
  · exact Fifteen.off_lt x r

theorem D_root (rev : Bool) (r a b : Fin n) :
    D rev a b = if D rev r a ≤ D rev r b then D rev r b - D rev r a
      else D rev r b + n - D rev r a := by
  have := a.isLt
  have := b.isLt
  have := r.isLt
  cases rev <;> simp only [D, Fifteen.off_eq, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

theorem qmod {q r m : ℕ} (hq : q < m) (hr : r < m) :
    (q + m - r) % m = if r ≤ q then q - r else q + m - r := by
  split_ifs with h
  · rw [show q + m - r = (q - r) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The key counted from the key `r` of the root. -/
def Q (rev : Bool) (m r q : ℕ) : ℕ := if rev then (r + m - q) % m else (q + m - r) % m

/-- The keys counted from the root have the order of the distances. -/
theorem row_before (rev : Bool) (c : Fin n) {r a b : Fin n} (har : a ≠ r) (hbr : b ≠ r)
    {m kr ka kb : ℕ} (hr : kr < m) (ha : ka < m) (hb : kb < m) (nbr : kr ≠ kb)
    (oa : kr < ka ↔ off c r < off c a) (ob : kr < kb ↔ off c r < off c b)
    (oab : ka ≠ kb → (ka < kb ↔ off c a < off c b)) (h : D rev r a < D rev r b) :
    Q rev m kr ka < Q rev m kr kb ∨ ka = kb := by
  by_cases e : ka = kb
  · exact .inr e
  left
  have oab := oab e
  have h1 : off c a ≠ off c r := fun e ↦ har (Fifteen.off_inj c e)
  have h2 : off c b ≠ off c r := fun e ↦ hbr (Fifteen.off_inj c e)
  have h3 := Fifteen.off_lt c a
  have h4 := Fifteen.off_lt c b
  have h5 := Fifteen.off_lt c r
  cases rev
  · simp only [D, Bool.false_eq_true, ↓reduceIte] at h
    rw [off_root c r a, off_root c r b] at h
    simp only [Q, Bool.false_eq_true, ↓reduceIte]
    rw [qmod ha hr, qmod hb hr]
    split_ifs at * <;> omega
  · simp only [D, ↓reduceIte] at h
    rw [off_root c a r, off_root c b r] at h
    simp only [Q, ↓reduceIte]
    rw [qmod hr ha, qmod hr hb]
    split_ifs at * <;> omega

variable {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}

theorem key_lt {f : Fin n → ℕ} {k : ℕ} {l : List Gap} {x : Fin n} {q c l' w d : ℕ}
    (h : DescRow f p k l x q c l' w d) : q < 2 * k := by
  obtain ⟨-, ⟨⟨i, hi, rfl⟩, rfl, -⟩ | ⟨-, hq, -⟩⟩ := h
  · have : before' f p k (p i) < (Finset.range k).card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_range.2 hi, lt_irrefl _⟩)
    rw [Finset.card_range] at this
    omega
  · have : before' f p k x ≤ (Finset.range k).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at this
    omega

theorem width_zero {f : Fin n → ℕ} {k : ℕ} {l : List Gap} {i : ℕ} (hi : i < k) {q c l' w d : ℕ}
    (h : DescRow f p k l (p i) q c l' w d) : w = 0 := by
  obtain ⟨-, ⟨-, -, h⟩ | ⟨h, -⟩⟩ := h
  · exact h
  · exact absurd rfl (h i hi)

/-- The root: a placed label with its point. -/
structure Root (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State) (t : Pt)
    (r : Fin n) : Prop where
  odd : n % 2 = 1
  rep : Rep π p γ s
  desc : Desc π p γ s t r
  wa : t.wa = 0
  wb : t.wb = 0

theorem view_pt (k : ℕ) (rev : Bool) (t z : Pt) : (view k rev t z).pt = z := by
  cases rev <;> rfl

theorem view_qa (k : ℕ) (rev : Bool) (t z : Pt) :
    (view k rev t z).qa = Q rev (2 * k) t.ka z.ka := by
  cases rev <;> rfl

theorem view_qb (k : ℕ) (rev : Bool) (t z : Pt) :
    (view k rev t z).qb = Q rev (2 * k) t.kb z.kb := by
  cases rev <;> rfl

theorem view_ta (k : ℕ) (rev : Bool) (t z : Pt) : (view k rev t z).ta = Nat.ble 2 z.wa := by
  cases rev <;> rfl

theorem view_tb (k : ℕ) (rev : Bool) (t z : Pt) : (view k rev t z).tb = Nat.ble 2 z.wb := by
  cases rev <;> rfl

section

variable (hD : DistStatement) {t : Pt} {r : Fin n} (R : Root π p γ s t r)
include hD R

/-- The keys of the root and of another label differ. -/
theorem root_ne {z : Pt} {x : Fin n} (hx : x ≠ r) (hz : Desc π p γ s z x) :
    t.ka ≠ z.ka ∧ t.kb ≠ z.kb := by
  have h := hD n π p γ s R.odd R.rep t z r x hx.symm R.desc hz
  have := R.wa
  have := R.wb
  exact ⟨fun e ↦ by have := h.2.2.1 e; omega, fun e ↦ by have := h.2.2.2 e; omega⟩

/-- The parities of the distances from the root. -/
theorem view_parity (rev : Bool) {z : Pt} {x : Fin n} (hx : x ≠ r) (hz : Desc π p γ s z x) :
    (view s.k rev t z).da = D rev r x % 2 ∧
      (view s.k rev t z).db = D rev (π r) (π x) % 2 := by
  obtain ⟨na, nb⟩ := root_ne hD R hx hz
  cases rev
  · have h := hD n π p γ s R.odd R.rep t z r x hx.symm R.desc hz
    exact ⟨(h.1 na).1, (h.2.1 nb).1⟩
  · have h := hD n π p γ s R.odd R.rep z t x r hx hz R.desc
    exact ⟨(h.1 na.symm).1, (h.2.1 nb.symm).1⟩

/-- The keys of two labels are in the order of the distances from the root. -/
theorem view_before (rev : Bool) {y z : Pt} {a b : Fin n} (ha : a ≠ r) (hb : b ≠ r)
    (hab : a ≠ b) (hy : Desc π p γ s y a) (hz : Desc π p γ s z b) (tie : Bool) :
    (D rev r a < D rev r b → (tie = (view s.k rev t y).ta ∨ tie = (view s.k rev t z).ta) →
      before (view s.k rev t y).qa (view s.k rev t z).qa tie = true) ∧
    (D rev (π r) (π a) < D rev (π r) (π b) →
      (tie = (view s.k rev t y).tb ∨ tie = (view s.k rev t z).tb) →
      before (view s.k rev t y).qb (view s.k rev t z).qb tie = true) := by
  obtain ⟨nya, nyb⟩ := root_ne hD R ha hy
  obtain ⟨nza, nzb⟩ := root_ne hD R hb hz
  have h1 := hD n π p γ s R.odd R.rep t y r a ha.symm R.desc hy
  have h2 := hD n π p γ s R.odd R.rep t z r b hb.symm R.desc hz
  have h3 := hD n π p γ s R.odd R.rep y z a b hab hy hz
  have fin : ∀ {u v : ℕ}, (u < v ∨ (u = v ∧ tie = true)) → before u v tie = true := by
    intro u v h
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq]
    exact h
  constructor
  · intro hd ht
    rw [view_ta, view_ta] at ht
    rw [view_qa, view_qa]
    apply fin
    rcases row_before rev (p 0) ha hb (key_lt R.desc.rowA) (key_lt hy.rowA) (key_lt hz.rowA)
      nza (h1.1 nya).2 (h2.1 nza).2 (fun e ↦ (h3.1 e).2) hd with h | h
    · exact .inl h
    · refine .inr ⟨by rw [h], ?_⟩
      have := h3.2.2.1 h
      rcases ht with rfl | rfl
      · exact Nat.ble_eq_true_of_le this.1
      · exact Nat.ble_eq_true_of_le this.2
  · intro hd ht
    rw [view_tb, view_tb] at ht
    rw [view_qb, view_qb]
    apply fin
    rcases row_before rev (π (p 0)) (fun e ↦ ha (π.injective e)) (fun e ↦ hb (π.injective e))
      (key_lt R.desc.rowB) (key_lt hy.rowB) (key_lt hz.rowB)
      nzb (h1.2.1 nyb).2 (h2.2.1 nzb).2 (fun e ↦ (h3.2.1 e).2) hd with h | h
    · exact .inl h
    · refine .inr ⟨by rw [h], ?_⟩
      have := h3.2.2.2 h
      rcases ht with rfl | rfl
      · exact Nat.ble_eq_true_of_le this.1
      · exact Nat.ble_eq_true_of_le this.2

end

/-- Condition (V2). -/
theorem view_mask (hn : n % 2 = 1) (hs : SignRule π) (rev : Bool) (t : Pt) {y z : Pt}
    {a b : Fin n} (hy : Desc π p γ s y a) (hz : Desc π p γ s z b) (h : DArrow π rev a b) :
    ((view s.k rev t z).out &&& (view s.k rev t y).inn) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, Nat.testBit_and, Bool.eq_false_iff]
  intro hi
  rw [Bool.and_eq_true] at hi
  apply Basic.noDirectedTriangleStatement n π hn hs
  cases rev
  · exact ⟨a, b, p i, h, ((hz.out i).1 hi.1).2, ((hy.inn i).1 hi.2).2⟩
  · exact ⟨b, a, p i, h, ((hy.out i).1 hi.2).2, ((hz.inn i).1 hi.1).2⟩

end SCover
end PfaffianPermutation
end GraphPuzzles
