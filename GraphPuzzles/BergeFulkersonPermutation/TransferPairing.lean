module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# The boundary expansion: two involutions

For a fixed-point-free involution `a` and an involution `b` of a finite type `X`, whose fixed
points are the terminals `ι t`, the functions on `X` invariant under `a` and `b` are counted
through their values at the terminals: either every such count is even, or the terminals are
paired by the orbits of `⟨a, b⟩` and the count is that of the words constant on the pairs.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Transfer

/-- A finite type with a fixed-point-free involution has an even number of elements. -/
theorem card_even_of_involution {α : Type*} [Finite α] (g : α → α) (hg : ∀ x, g (g x) = x)
    (hne : ∀ x, g x ≠ x) : Nat.card α % 2 = 0 := by
  classical
  have := Fintype.ofFinite α
  have h : (∑ _x : α, (1 : ZMod 2)) = 0 :=
    Finset.sum_involution (fun x _ ↦ g x) (fun _ _ ↦ by decide) (fun x _ _ ↦ hne x)
      (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ hg x)
  rw [Nat.card_eq_fintype_card, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  simpa using h

section Orbit

variable {X : Type*} (a b : X → X)

/-- The orbit relation of the two maps. -/
def Conn : X → X → Prop := Relation.EqvGen fun x y ↦ y = a x ∨ y = b x

variable {a b}

/-- An invariant function is constant on the orbits. -/
theorem Conn.apply_eq {β : Sort*} {f : X → β} (ha : ∀ x, f (a x) = f x)
    (hb : ∀ x, f (b x) = f x) {x y : X} (h : Conn a b x y) : f x = f y := by
  induction h with
  | rel x y h => rcases h with rfl | rfl <;> simp [ha, hb]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem conn_left (x : X) : Conn a b x (a x) := .rel _ _ (.inl rfl)
theorem conn_right (x : X) : Conn a b x (b x) := .rel _ _ (.inr rfl)

/-- The orbit of a fixed point `x` of `b` contains exactly one other fixed point of `b`. -/
theorem exists_other [Finite X] (ha : ∀ x, a (a x) = x) (ha' : ∀ x, a x ≠ x)
    (hb : ∀ x, b (b x) = x) {x : X} (hx : b x = x) :
    ∃ y, y ≠ x ∧ b y = y ∧ Conn a b x y ∧
      ∀ z, Conn a b x z → b z = z → z = x ∨ z = y := by
  let α : Equiv.Perm X := ⟨a, a, ha, ha⟩
  let β : Equiv.Perm X := ⟨b, b, hb, hb⟩
  let g : Equiv.Perm X := α * β
  have hαα : α * α = 1 := Equiv.ext ha
  have hββ : β * β = 1 := Equiv.ext hb
  have hαi : α⁻¹ = α := inv_eq_of_mul_eq_one_left hαα
  have hβi : β⁻¹ = β := inv_eq_of_mul_eq_one_left hββ
  have hconj : β * g * β⁻¹ = g⁻¹ := by
    simp only [g, mul_inv_rev, hαi, hβi]
    rw [mul_assoc, mul_assoc, hββ, mul_one]
  have hbg : ∀ k : ℤ, b ((g ^ k) x) = (g ^ (-k)) x := by
    intro k
    have h1 : β * g ^ k = g ^ (-k) * β := by
      rw [zpow_neg, ← inv_zpow, ← hconj, conj_zpow]; group
    have h2 := congrArg (fun p : Equiv.Perm X ↦ p x) h1
    simpa [β, hx] using h2
  have hag : ∀ k : ℤ, a ((g ^ k) x) = (g ^ (1 - k)) x := by
    intro k
    have h1 : a ((g ^ k) x) = g (b ((g ^ k) x)) := by
      change a _ = a (b (b _)); rw [hb]
    rw [h1, hbg, sub_eq_add_neg, zpow_add, zpow_one]; rfl
  have horb : ∀ z, Conn a b x z → ∃ k : ℤ, z = (g ^ k) x := by
    intro z hz
    have hinv : ∀ (e : X → X), (∀ y, e (e y) = y) →
        (∀ k : ℤ, ∃ l : ℤ, e ((g ^ k) x) = (g ^ l) x) → ∀ y,
        (∃ k : ℤ, e y = (g ^ k) x) = (∃ k : ℤ, y = (g ^ k) x) := by
      intro e he h y
      apply propext
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨l, hl⟩ := h k
        exact ⟨l, by rw [← hl, ← hk, he]⟩
      · rintro ⟨k, rfl⟩
        exact h k
    have := Conn.apply_eq (f := fun y ↦ ∃ k : ℤ, y = (g ^ k) x)
      (hinv a ha fun k ↦ ⟨_, hag k⟩) (hinv b hb fun k ↦ ⟨_, hbg k⟩) hz
    exact this.mp ⟨0, by simp⟩
  have hconn : ∀ k : ℕ, Conn a b x ((g ^ k) x) := by
    intro k
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [pow_succ']
      exact .trans _ _ _ ih (.trans _ _ _ (conn_right _) (conn_left _))
  let m := Function.minimalPeriod g x
  have hper : ∀ k : ℤ, (g ^ k) x = x ↔ (m : ℤ) ∣ k := fun k ↦
    MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := g) (b := x)
  have heq : ∀ k l : ℤ, (g ^ k) x = (g ^ l) x ↔ (m : ℤ) ∣ k - l := by
    intro k l
    rw [← hper, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq]
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      have h1 : (g ^ (orderOf g : ℤ)) x = x := by
        rw [zpow_natCast, pow_orderOf_eq_one]; rfl
      rw [hper, h0] at h1
      have h2 := orderOf_pos g
      simp only [Nat.cast_zero, zero_dvd_iff] at h1
      omega
    · exact h0
  obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := by
    rcases Nat.even_or_odd' m with ⟨q, h | h⟩
    · exact ⟨q, h⟩
    · exfalso
      refine ha' ((g ^ ((q : ℤ) + 1)) x) ?_
      rw [hag, heq, h]
      exact ⟨-1, by push_cast; ring⟩
  refine ⟨(g ^ (q : ℤ)) x, ?_, ?_, ?_, ?_⟩
  · rw [Ne, hper, hq]
    intro h
    have := Int.le_of_dvd (by omega) h
    omega
  · rw [hbg, heq, hq]
    exact ⟨-1, by push_cast; ring⟩
  · rw [zpow_natCast]; exact hconn q
  · intro z hz hbz
    obtain ⟨k, rfl⟩ := horb z hz
    rw [hbg, heq, hq] at hbz
    obtain ⟨r, hr⟩ := hbz
    have hk : k = -(q * r) := by push_cast at hr; linarith
    rcases Int.even_or_odd' r with ⟨s, h | h⟩
    · left
      rw [hper, hq, hk, h]
      exact ⟨-s, by push_cast; ring⟩
    · right
      rw [heq, hq, hk, h]
      exact ⟨-s - 1, by push_cast; ring⟩

end Orbit

/-- The fixed-point-free involution `(0 1)(2 3)` of the colours. -/
def flip : Fin 4 → Fin 4 := ![1, 0, 3, 2]

theorem flip_flip : ∀ i, flip (flip i) = i := by decide
theorem flip_ne : ∀ i, flip i ≠ i := by decide

/-- The count of invariant functions through the terminals. -/
theorem pairing {X T : Type*} [Finite X] [Finite T] (a b : X → X)
    (ha : ∀ x, a (a x) = x) (ha' : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x)
    (ι : T → X) (hι : Function.Injective ι) (hfix : ∀ x, b x = x ↔ ∃ t, ι t = x) :
    (∀ S : Set (T → Fin 4), Nat.card {f : X → Fin 4 // (∀ x, f (a x) = f x) ∧
      (∀ x, f (b x) = f x) ∧ (fun t ↦ f (ι t)) ∈ S} % 2 = 0) ∨
    ∃ J : Equiv.Perm T, (∀ x, J (J x) = x) ∧ (∀ x, J x ≠ x) ∧
      ∀ S : Set (T → Fin 4), Nat.card {f : X → Fin 4 // (∀ x, f (a x) = f x) ∧
        (∀ x, f (b x) = f x) ∧ (fun t ↦ f (ι t)) ∈ S} =
          Nat.card {t : T → Fin 4 // t ∈ S ∧ ∀ x, t (J x) = t x} := by
  classical
  by_cases hall : ∀ x, ∃ t, Conn a b x (ι t)
  · right
    have hex : ∀ t, ∃ t', t' ≠ t ∧ Conn a b (ι t) (ι t') ∧
        ∀ s, Conn a b (ι t) (ι s) → s = t ∨ s = t' := by
      intro t
      obtain ⟨y, hy, hby, hc, hu⟩ := exists_other ha ha' hb ((hfix (ι t)).mpr ⟨t, rfl⟩)
      obtain ⟨t', rfl⟩ := (hfix y).mp hby
      refine ⟨t', fun h ↦ hy (h ▸ rfl), hc, fun s hs ↦ ?_⟩
      exact (hu _ hs ((hfix _).mpr ⟨s, rfl⟩)).imp (fun h ↦ hι h) (fun h ↦ hι h)
    choose j hj hjc hju using hex
    have hjj : ∀ t, j (j t) = t := fun t ↦
      ((hju (j t) t (.symm _ _ (hjc t))).resolve_left (hj t).symm).symm
    refine ⟨⟨j, j, hjj, hjj⟩, hjj, hj, fun S ↦ ?_⟩
    choose r hr using hall
    have hconst : ∀ t : T → Fin 4, (∀ x, t (j x) = t x) → ∀ x y, Conn a b x y →
        t (r x) = t (r y) := by
      intro t ht x y hxy
      rcases hju (r x) (r y) (.trans _ _ _ (.symm _ _ (hr x)) (.trans _ _ _ hxy (hr y)))
        with h | h
      · rw [h]
      · rw [h, ht]
    have hterm : ∀ t : T → Fin 4, (∀ x, t (j x) = t x) → ∀ s, t (r (ι s)) = t s := by
      intro t ht s
      rcases hju s (r (ι s)) (hr (ι s)) with h | h
      · rw [h]
      · rw [h, ht]
    refine Nat.card_congr
      { toFun := fun f ↦ ⟨fun t ↦ f.1 (ι t), f.2.2.2,
          fun x ↦ (Conn.apply_eq f.2.1 f.2.2.1 (hjc x)).symm⟩
        invFun := fun t ↦ ⟨fun x ↦ t.1 (r x),
          fun x ↦ (hconst t.1 t.2.2 _ _ (conn_left x)).symm,
          fun x ↦ (hconst t.1 t.2.2 _ _ (conn_right x)).symm, by
            rw [show (fun s ↦ t.1 (r (ι s))) = t.1 from funext (hterm t.1 t.2.2)]
            exact t.2.1⟩
        left_inv := fun f ↦ Subtype.ext <| funext fun x ↦
          (Conn.apply_eq f.2.1 f.2.2.1 (hr x)).symm
        right_inv := fun t ↦ Subtype.ext <| funext (hterm t.1 t.2.2) }
  · left
    push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    intro S
    have hca : ∀ x, Conn a b x₀ (a x) ↔ Conn a b x₀ x := fun x ↦
      ⟨fun h ↦ .trans _ _ _ h (.symm _ _ (conn_left x)), fun h ↦ .trans _ _ _ h (conn_left x)⟩
    have hcb : ∀ x, Conn a b x₀ (b x) ↔ Conn a b x₀ x := fun x ↦
      ⟨fun h ↦ .trans _ _ _ h (.symm _ _ (conn_right x)), fun h ↦ .trans _ _ _ h (conn_right x)⟩
    refine card_even_of_involution
      (fun f ↦ ⟨fun x ↦ if Conn a b x₀ x then flip (f.1 x) else f.1 x, ?_, ?_, ?_⟩) ?_ ?_
    · intro x; simp only [hca, f.2.1]
    · intro x; simp only [hcb, f.2.2.1]
    · simp only [hx₀, ↓reduceIte]; exact f.2.2.2
    · intro f
      apply Subtype.ext
      funext x
      by_cases h : Conn a b x₀ x <;> simp [h, flip_flip]
    · intro f h
      have := congrFun (congrArg Subtype.val h) x₀
      simp only [show Conn a b x₀ x₀ from .refl _, ↓reduceIte] at this
      exact flip_ne _ this

end Transfer
end BergeFulkersonPermutation
end GraphPuzzles
