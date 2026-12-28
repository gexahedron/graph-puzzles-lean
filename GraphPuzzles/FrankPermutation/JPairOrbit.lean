module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-!
# Orbits of two involutions

The orbit of a fixed point of `b` under two involutions `a`, `b` of a finite set contains at most
one other fixed point of `b`. This is the statement that a path has only two ends, in the form
used for the paths through the block of Lemma 13.6.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open Function

/-- The orbit of a fixed point `x` of `b` under the involutions `a` and `b`. -/
theorem exists_orbit {α : Type*} [Fintype α] [DecidableEq α] (a b : α → α)
    (ha : Involutive a) (hb : Involutive b) (x : α) (hx : b x = x) :
    ∃ W : Finset α, x ∈ W ∧ (∀ v, v ∈ W → a v ∈ W) ∧ (∀ v, v ∈ W → b v ∈ W) ∧
      (∀ P : α → Prop, P x → (∀ v, P v → P (a v)) → (∀ v, P v → P (b v)) → ∀ v ∈ W, P v) ∧
      ∀ y ∈ W, ∀ z ∈ W, b y = y → b z = z → y ≠ x → z ≠ x → y = z := by
  classical
  let g : α → α := fun v ↦ b (a v)
  have hg : Injective g := fun u v h ↦ ha.injective (hb.injective h)
  have hper : 0 < minimalPeriod g x :=
    minimalPeriod_pos_of_mem_periodicPts (hg.mem_periodicPts x)
  have hback : ∀ i v, g^[i] (b (g^[i] v)) = b v := by
    intro i
    induction i with
    | zero => intro v; rfl
    | succ i ih =>
      intro v
      rw [iterate_succ_apply, iterate_succ_apply' g i v]
      have : g (b (g (g^[i] v))) = b (g^[i] v) := by
        change b (a (b (b (a _)))) = _
        rw [hb, ha]
      rw [this, ih]
  have hbW : ∀ i, ∃ j, g^[j] x = b (g^[i] x) := by
    intro i
    refine ⟨minimalPeriod g x * i - i, hg.iterate i ?_⟩
    rw [hback, hx, ← iterate_add_apply]
    have : i + (minimalPeriod g x * i - i) = minimalPeriod g x * i :=
      Nat.add_sub_of_le (Nat.le_mul_of_pos_left i hper)
    rw [this]
    exact (isPeriodicPt_minimalPeriod g x).mul_const i
  have hfix : ∀ i, b (g^[i] x) = g^[i] x → g^[i] x ≠ x →
      2 * (i % minimalPeriod g x) = minimalPeriod g x := by
    intro i h1 h2
    have h3 := hback i x
    rw [h1, hx, ← iterate_add_apply] at h3
    obtain ⟨c, hc⟩ := (show IsPeriodicPt g (i + i) x from h3).minimalPeriod_dvd
    have h4 : ¬ minimalPeriod g x ∣ i := fun h ↦
      h2 ((isPeriodicPt_minimalPeriod g x).trans_dvd h)
    have h5 : i % minimalPeriod g x < minimalPeriod g x := Nat.mod_lt _ hper
    have h6 := Nat.div_add_mod i (minimalPeriod g x)
    generalize minimalPeriod g x = p at *
    have h7 : i % p ≠ 0 := fun h ↦ h4 (Nat.dvd_of_mod_eq_zero h)
    generalize i % p = r at *
    generalize i / p = t at *
    have h8 : p * c = p * (2 * t) + 2 * r := by rw [← hc, ← h6]; ring
    have h9 : 2 * t < c := by
      by_contra h
      have := Nat.mul_le_mul_left p (not_lt.mp h)
      omega
    have h10 : c < 2 * t + 2 := by
      by_contra h
      have := Nat.mul_le_mul_left p (not_lt.mp h)
      rw [Nat.mul_add] at this
      omega
    have h11 : c = 2 * t + 1 := by omega
    rw [h11, Nat.mul_add] at h8
    omega
  refine ⟨Finset.univ.filter fun v ↦ ∃ i, g^[i] x = v, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
  · intro v hv
    obtain ⟨-, i, rfl⟩ := Finset.mem_filter.mp hv
    obtain ⟨j, hj⟩ := hbW (i + 1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, ?_⟩
    rw [hj, iterate_succ_apply']
    exact hb _
  · intro v hv
    obtain ⟨-, i, rfl⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbW i⟩
  · intro P h0 h1 h2 v hv
    obtain ⟨-, i, rfl⟩ := Finset.mem_filter.mp hv
    induction i with
    | zero => exact h0
    | succ i ih =>
      rw [iterate_succ_apply']
      exact h2 _ (h1 _ (ih (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩)))
  · intro y hy z hz h1 h2 h3 h4
    obtain ⟨-, i, rfl⟩ := Finset.mem_filter.mp hy
    obtain ⟨-, j, rfl⟩ := Finset.mem_filter.mp hz
    have h5 := hfix i h1 h3
    have h6 := hfix j h2 h4
    rw [← iterate_mod_minimalPeriod_eq (f := g) (x := x) (n := i),
      ← iterate_mod_minimalPeriod_eq (f := g) (x := x) (n := j)]
    congr 1
    omega

end JPair
end FrankPermutation
end GraphPuzzles
