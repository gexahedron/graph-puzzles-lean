module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# The weighted statement: a shortest path in the intersection graph

`IsPath R A m p`: the nodes `p 0, …, p m` start in `A`, consecutive ones related by `R`.
If every path from `A` to `B` uses all nodes, then a shortest one is induced: `A` and `B` are
single nodes, and the alternate colouring of the path separates related nodes.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Weighted

variable {ι : Type*}

/-- A path from `A` with `m` steps. -/
def IsPath (R : ι → ι → Prop) (A : ι → Prop) (m : ℕ) (p : ℕ → ι) : Prop :=
  A (p 0) ∧ ∀ k < m, R (p k) (p (k + 1))

theorem path_colour {R : ι → ι → Prop} (hR : ∀ i j, R i j → R j i) {A B : ι → Prop}
    (hex : ∃ m p, IsPath R A m p ∧ B (p m))
    (hall : ∀ m p, IsPath R A m p → B (p m) → ∀ i, ∃ k ≤ m, p k = i) :
    (∀ i j, A i → A j → i = j) ∧ (∀ i j, B i → B j → i = j) ∧
      ∃ col : ι → Bool, ∀ i j, i ≠ j → R i j → col i ≠ col j := by
  classical
  obtain ⟨p, hp, hB⟩ := Nat.find_spec hex
  have hmin : ∀ m' q, IsPath R A m' q → B (q m') → Nat.find hex ≤ m' :=
    fun m' q hq hq' ↦ Nat.find_min' hex ⟨q, hq, hq'⟩
  set m := Nat.find hex
  choose pos hpos hpp using hall m p hp hB
  have hA0 : ∀ i, A i → pos i = 0 := by
    intro i hi
    have h1 := hpos i
    have := hmin (m - pos i) (fun k ↦ p (k + pos i))
      ⟨by simpa [hpp i] using hi, fun k hk ↦ by
        have := hp.2 (k + pos i) (by omega)
        rwa [show k + pos i + 1 = k + 1 + pos i by omega] at this⟩
      (by simpa [Nat.sub_add_cancel h1] using hB)
    omega
  have hBm : ∀ i, B i → pos i = m := by
    intro i hi
    have h1 := hpos i
    have := hmin (pos i) p ⟨hp.1, fun k hk ↦ hp.2 k (by omega)⟩ (by rwa [hpp i])
    omega
  have hstep : ∀ i j, R i j → pos i < pos j → pos j = pos i + 1 := by
    intro i j hij hlt
    have h1 := hpos j
    have := hmin (m - (pos j - pos i - 1))
      (fun k ↦ if k ≤ pos i then p k else p (k + (pos j - pos i - 1)))
      ⟨by simpa using hp.1, fun k hk ↦ by
        rcases Nat.lt_trichotomy k (pos i) with h | h | h
        · simpa [h.le, Nat.succ_le_of_lt h] using hp.2 k (by omega)
        · subst h
          have : pos i + 1 + (pos j - pos i - 1) = pos j := by omega
          simpa [this, hpp] using hij
        · have h2 := hp.2 (k + (pos j - pos i - 1)) (by omega)
          rw [show k + (pos j - pos i - 1) + 1 = k + 1 + (pos j - pos i - 1) by omega] at h2
          simpa [show ¬ k ≤ pos i by omega, show ¬ k + 1 ≤ pos i by omega] using h2⟩
      (by
        have h2 : ¬ m - (pos j - pos i - 1) ≤ pos i := by omega
        have h3 : m - (pos j - pos i - 1) + (pos j - pos i - 1) = m := by omega
        simpa [h2, h3] using hB)
    omega
  refine ⟨fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i ↦ decide (pos i % 2 = 0), ?_⟩
  · rw [← hpp i, ← hpp j, hA0 i hi, hA0 j hj]
  · rw [← hpp i, ← hpp j, hBm i hi, hBm j hj]
  · intro i j hne hij heq
    have hne' : pos i ≠ pos j := fun h ↦ hne (by rw [← hpp i, ← hpp j, h])
    rw [decide_eq_decide] at heq
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have := hstep i j hij h
      omega
    · have := hstep j i (hR i j hij) h
      omega

end Weighted
end RemovableCircuits
end GraphPuzzles
