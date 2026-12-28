module

public import GraphPuzzles.Core.Tactics
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-!
# Alternating walks of two involutions

Two fixed-point-free involutions `M false`, `M true` of a finite set. Applying them alternately
to a point gives a periodic sequence whose labels in one period are distinct.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Circuit

variable {α : Type*}

/-- One step of the walk: apply the involution named by the second entry, then switch it. -/
def step (M : Bool → α → α) (s : α × Bool) : α × Bool := (M s.2 s.1, !s.2)

/-- The involution applied to the `i`-th label of the walk that starts with `M r`. -/
def dir (r : Bool) (i : ℕ) : Bool := decide ((i + r.toNat) % 2 = 1)

theorem dir_zero (r : Bool) : dir r 0 = r := by cases r <;> decide

theorem dir_succ (r : Bool) (i : ℕ) : dir r (i + 1) = !dir r i := by
  unfold dir
  rw [← decide_not, decide_eq_decide]
  omega

theorem dir_eq {r : Bool} {i j : ℕ} (h : dir r i = dir r j) : i % 2 = j % 2 := by
  unfold dir at h
  rw [decide_eq_decide] at h
  omega

theorem dir_mod {r : Bool} {i j : ℕ} (h : i % 2 = j % 2) : dir r i = dir r j := by
  unfold dir
  rw [decide_eq_decide]
  omega

variable {M : Bool → α → α} (hM : ∀ b x, M b (M b x) = x) (hne : ∀ b x, M b x ≠ x)

theorem step_iterate_snd (x : α) (r : Bool) (i : ℕ) : ((step M)^[i] (x, r)).2 = dir r i := by
  induction i with
  | zero => exact (dir_zero r).symm
  | succ i ih => rw [Function.iterate_succ_apply', dir_succ, ← ih]; rfl

include hM in
theorem step_injective : Function.Injective (step M) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  simp only [step, Prod.mk.injEq, Bool.not_inj_iff] at h
  obtain ⟨h1, rfl⟩ := h
  rw [← hM a x, h1, hM]

include hM hne in
/-- The walk does not come back to a label with the other involution. -/
theorem iterate_ne_flip (k : ℕ) : ∀ v : α × Bool, (step M)^[2 * k + 1] v ≠ (v.1, !v.2) := by
  induction k with
  | zero =>
    intro v h
    exact hne v.2 v.1 (congrArg Prod.fst h)
  | succ k ih =>
    intro v h
    refine ih (step M v) (step_injective hM ?_)
    rw [← Function.iterate_succ_apply' (step M), ← Function.iterate_succ_apply (step M)]
    refine h.trans ?_
    simp only [step, Bool.not_not, hM]

include hM hne in
/-- The alternating walk from `x` that starts with the involution `M r`. -/
theorem exists_walk [Finite α] (x : α) (r : Bool) :
    ∃ (z : ℕ → α) (p : ℕ), z 0 = x ∧ (∀ i, z (i + 1) = M (dir r i) (z i)) ∧ 0 < p ∧ p % 2 = 0 ∧
      (∀ i, z (i + p) = z i) ∧ (∀ i < p, ∀ j < p, z i = z j → i = j) ∧
      ∀ i b, ∃ j < p, z j = M b (z i) := by
  have hinj := step_injective hM
  let s : α × Bool := (x, r)
  let p := Function.minimalPeriod (step M) s
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts s)
  have hper : (step M)^[p] s = s := Function.iterate_minimalPeriod
  have hstep : ∀ i, ((step M)^[i + 1] s).1 = M (dir r i) ((step M)^[i] s).1 := by
    intro i
    rw [Function.iterate_succ_apply', ← step_iterate_snd (M := M) x r i]
    rfl
  have hadd : ∀ i, (step M)^[i + p] s = (step M)^[i] s := by
    intro i
    rw [Function.iterate_add_apply, hper]
  have hpar : p % 2 = 0 := by
    have h1 := step_iterate_snd (M := M) x r p
    have h2 : ((step M)^[p] s).2 = r := by rw [hper]
    have h3 : dir r p = dir r 0 := by rw [dir_zero, ← h1]; exact h2
    exact dir_eq h3
  have hlt : ∀ i j, i < j → j < p → ((step M)^[i] s).1 ≠ ((step M)^[j] s).1 := by
    intro i j hij hj h
    have hi2 := step_iterate_snd (M := M) x r i
    have hj2 := step_iterate_snd (M := M) x r j
    by_cases hpij : i % 2 = j % 2
    · have h1 : (step M)^[i] s = (step M)^[j] s :=
        Prod.ext h (hi2.trans ((dir_mod hpij).trans hj2.symm))
      have h2 := Function.iterate_injOn_Iio_minimalPeriod (f := step M) (x := s)
        (Set.mem_Iio.mpr (hij.trans hj)) (Set.mem_Iio.mpr hj) h1
      omega
    · obtain ⟨k, hk⟩ : ∃ k, j = (2 * k + 1) + i := ⟨(j - i) / 2, by omega⟩
      refine iterate_ne_flip hM hne k ((step M)^[i] s) ?_
      rw [← Function.iterate_add_apply, ← hk]
      refine Prod.ext h.symm (hj2.trans ?_)
      change dir r j = !((step M)^[i] (x, r)).2
      rw [hi2, ← dir_succ]
      exact dir_mod (by omega)
  have hmod : ∀ k, ∃ j < p, ((step M)^[j] s).1 = ((step M)^[k] s).1 := fun k ↦
    ⟨k % p, Nat.mod_lt _ hp, by rw [Function.iterate_mod_minimalPeriod_eq]⟩
  refine ⟨fun i ↦ ((step M)^[i] s).1, p, rfl, hstep, hp, hpar, fun i ↦ by simp only [hadd],
    ?_, ?_⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with hl | hl | hl
    · exact absurd h (hlt i j hl hj)
    · exact hl
    · exact absurd h.symm (hlt j i hl hi)
  · intro i b
    by_cases hb : b = dir r i
    · obtain ⟨j, hj, h⟩ := hmod (i + 1)
      exact ⟨j, hj, by rw [hb, ← hstep]; exact h⟩
    · obtain ⟨j, hj, h⟩ := hmod (i + p - 1)
      refine ⟨j, hj, h.trans ?_⟩
      have h1 := hstep (i + p - 1)
      rw [show i + p - 1 + 1 = i + p by omega, hadd] at h1
      have h2 : b = dir r (i + p - 1) := by
        have h3 := dir_succ r (i + p - 1)
        rw [show i + p - 1 + 1 = i + p by omega,
          dir_mod (r := r) (show (i + p) % 2 = i % 2 by omega)] at h3
        rw [h3] at hb
        generalize dir r (i + p - 1) = c at hb
        cases b <;> cases c <;> simp_all
      change _ = M b ((step M)^[i] s).1
      rw [h1, ← h2, hM]

end Circuit
end PfaffianPermutation
end GraphPuzzles
