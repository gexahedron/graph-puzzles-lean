module

public import GraphPuzzles.RemovableCircuits.ChainDefs

@[expose] public section

/-!
# The distance between marks: records of links

The ends of a chord `a` of a chord diagram are the positions `lo c a < hi c a`.  The record of the
link `m` is the set of chords `a` with `Rcd c a m`, that is, with exactly one end among the points
`0, …, m`.  In a valid diagram different links have different records: an interval of points that
is a union of whole chords would be left by only one link of one of the two Hamilton circuits
at a time.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Dist

variable {k : ℕ} (c : Chords k)

/-- The first end of a chord. -/
def lo (a : Fin k) : ℕ := min (c (a, false)).val (c (a, true)).val

/-- The second end of a chord. -/
def hi (a : Fin k) : ℕ := max (c (a, false)).val (c (a, true)).val

/-- The chord `a` belongs to the record of the link `m`. -/
def Rcd (a : Fin k) (m : ℕ) : Prop := lo c a ≤ m ∧ m < hi c a

instance (a : Fin k) (m : ℕ) : Decidable (Rcd c a m) := by unfold Rcd; infer_instance

theorem val_ne {x y : Fin k × Bool} (h : x ≠ y) : (c x).val ≠ (c y).val :=
  fun e ↦ h (c.injective (Fin.ext e))

theorem lo_lt_hi (a : Fin k) : lo c a < hi c a := by
  have := val_ne c (x := (a, false)) (y := (a, true)) (by simp)
  unfold lo hi; omega

theorem hi_lt (a : Fin k) : hi c a < 2 * k := by
  unfold hi; have := (c (a, false)).isLt; have := (c (a, true)).isLt; omega

theorem ends_ne {a b : Fin k} (h : a ≠ b) :
    lo c a ≠ lo c b ∧ lo c a ≠ hi c b ∧ hi c a ≠ lo c b ∧ hi c a ≠ hi c b := by
  have h' : ∀ s t, (c (a, s)).val ≠ (c (b, t)).val := fun s t ↦ val_ne c (by simp [h])
  have := h' false false; have := h' false true; have := h' true false; have := h' true true
  unfold lo hi; omega

theorem ends_or (x : Fin k × Bool) : (c x).val = lo c x.1 ∨ (c x).val = hi c x.1 := by
  obtain ⟨a, b⟩ := x
  unfold lo hi; cases b <;> dsimp only <;> omega

theorem flip_or (x : Fin k × Bool) :
    ((c x).val = lo c x.1 ∧ (c (flipSlot x)).val = hi c x.1) ∨
      ((c x).val = hi c x.1 ∧ (c (flipSlot x)).val = lo c x.1) := by
  obtain ⟨a, b⟩ := x
  unfold lo hi flipSlot; cases b <;> simp only [Bool.not_false, Bool.not_true] <;> omega

theorem exists_end {x : ℕ} (hx : x < 2 * k) : ∃ a, x = lo c a ∨ x = hi c a := by
  have := ends_or c (c.symm ⟨x, hx⟩)
  rw [Equiv.apply_symm_apply] at this
  exact ⟨_, this⟩

theorem sep_iff (a : Fin k) (m : Fin (2 * k)) : Sep c a m ↔ Rcd c a m.val := by
  unfold Sep Rcd lo hi
  simp only [Fin.le_def, Fin.lt_def, Fin.val_min, Fin.val_max]

theorem cross_iff (i j : Fin k) : c.Cross i j ↔
    (lo c i < lo c j ∧ lo c j < hi c i ∧ hi c i < hi c j) ∨
      (lo c j < lo c i ∧ lo c i < hi c j ∧ hi c j < hi c i) := by
  have e : c.Cross i j ↔ ((lo c i < (c (j, false)).val ∧ (c (j, false)).val < hi c i) ↔
      ¬ (lo c i < (c (j, true)).val ∧ (c (j, true)).val < hi c i)) := by
    unfold Chords.Cross lo hi
    simp only [Fin.lt_def, Fin.val_min, Fin.val_max]
  have hj := flip_or c (j, false)
  simp only [flipSlot, Bool.not_false] at hj
  have := lo_lt_hi c i
  have := lo_lt_hi c j
  rw [e]
  by_cases h : i = j
  · subst h; omega
  · have := ends_ne c h
    omega

theorem cross_symm {i j : Fin k} (h : c.Cross i j) : c.Cross j i := by
  rw [cross_iff] at h ⊢; omega

/-! ### The links -/

theorem rot_val {n : ℕ} (y : Fin n) (h : y.val + 1 < n) : (finRotate n y).val = y.val + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_of_lt (k := y.val) (by omega))

theorem rot_symm_val {n : ℕ} (y : Fin n) (h : 0 < y.val) :
    ((finRotate n).symm y).val = y.val - 1 := by
  have hy := y.isLt
  have : (finRotate n).symm y = ⟨y.val - 1, by omega⟩ := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [rot_val _ (by dsimp only; omega)]
    dsimp only; omega
  rw [this]

/-- The number of points between two links. -/
theorem card_between {m m' : ℕ} (h' : m' < 2 * k) :
    (Finset.univ.filter fun x ↦ m < (c x).val ∧ (c x).val ≤ m').card = m' - m := by
  have e : (Finset.univ.filter fun x ↦ m < (c x).val ∧ (c x).val ≤ m').map
      (c.toEmbedding.trans Fin.valEmbedding) = Finset.Ioc m m' := by
    ext x
    simp only [Finset.mem_map, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      refine ⟨c.symm ⟨x, by omega⟩, ?_, ?_⟩ <;> simp [hx]
  rw [← Finset.card_map (c.toEmbedding.trans Fin.valEmbedding), e, Nat.card_Ioc]

/-- Different links have different records. -/
theorem rcd_ne {root : Fin k} (hv : (c.toMarkedPair root).IsValid) {m m' : ℕ} (h : m < m')
    (h' : m' < 2 * k) (hr : ∀ a, Rcd c a m ↔ Rcd c a m') : False := by
  -- the slots with positions in the interval
  let T : Fin k × Bool → Prop := fun x ↦ m < (c x).val ∧ (c x).val ≤ m'
  have hflip : ∀ x, T x → T (flipSlot x) := by
    intro x hx
    have h1 := hr x.1
    have h2 := lo_lt_hi c x.1
    have h3 := flip_or c x
    simp only [T, Rcd] at *
    omega
  -- a closed set of slots contains everything
  have key : ∀ f : Fin k × Bool → Fin k × Bool, (∀ x, T x → T (f x)) →
      (∀ x y, Relation.ReflTransGen (fun a b ↦ b = flipSlot a ∨ b = f a) x y) → False := by
    intro f hf hc
    have hall : ∀ x y, T x → T y := by
      intro x y hx
      induction hc x y with
      | refl => exact hx
      | tail _ hs ih =>
        rcases hs with rfl | rfl
        · exact hflip _ ih
        · exact hf _ ih
    have h0 := hall (c.symm ⟨m', h'⟩) (c.symm ⟨0, by omega⟩)
      (by simp only [T, Equiv.apply_symm_apply]; omega)
    simp only [T, Equiv.apply_symm_apply] at h0
    omega
  -- the number of points of the interval is even
  have hpar : m % 2 = m' % 2 := by
    by_contra hne
    let I : Finset (Fin k × Bool) := Finset.univ.filter T
    have hI : I.card = m' - m := card_between c h'
    have hJ : I.card = 2 * (Finset.univ.filter fun a : Fin k ↦ T (a, false)).card := by
      have e : I = (Finset.univ.filter fun a : Fin k ↦ T (a, false)) ×ˢ Finset.univ := by
        ext ⟨a, b⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
        cases b
        · exact Iff.rfl
        · exact ⟨hflip (a, true), hflip (a, false)⟩
      rw [e, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    omega
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · refine key (c.toMarkedPair root).q ?_ hv.hamQ
    intro x hx
    simp only [T, Chords.toMarkedPair, Equiv.apply_symm_apply, Chords.stepOdd] at hx ⊢
    split_ifs with hy
    · rw [rot_symm_val _ (by omega)]; omega
    · rw [rot_val _ (by omega)]; omega
  · refine key (c.toMarkedPair root).p ?_ hv.hamP
    intro x hx
    simp only [T, Chords.toMarkedPair, Equiv.apply_symm_apply, Chords.stepEven] at hx ⊢
    split_ifs with hy
    · rw [rot_val _ (by omega)]; omega
    · rw [rot_symm_val _ (by omega)]; omega

end Dist
end RemovableCircuits
end GraphPuzzles
