module

public import GraphPuzzles.Planarity.FaceSimple

@[expose] public section

/-!
# First returns of a permutation

`FirstHit σ P x z`: `z` is the first point after `x` on the `σ`-orbit of `x` with property `P`.
Splicing a list of darts out of a rotation (`spliceList`) replaces the rotation by its first
return to the remaining darts (`firstHit_spliceList`).
-/

namespace GraphPuzzles.Planarity

open Equiv

section FirstHit

variable {D : Type*}

/-- `z` is the first point after `x` on the `σ`-orbit of `x` with property `P`. -/
def FirstHit (σ : Perm D) (P : D → Prop) (x z : D) : Prop :=
  ∃ k : ℕ, 0 < k ∧ (σ ^ k) x = z ∧ P z ∧ ∀ j, 0 < j → j < k → ¬ P ((σ ^ j) x)

theorem FirstHit.prop {σ : Perm D} {P : D → Prop} {x z : D} (h : FirstHit σ P x z) : P z := by
  obtain ⟨_, _, _, hP, _⟩ := h; exact hP

theorem FirstHit.unique {σ : Perm D} {P : D → Prop} {x z z' : D} (h : FirstHit σ P x z)
    (h' : FirstHit σ P x z') : z = z' := by
  obtain ⟨k, hk, rfl, hP, hmin⟩ := h
  obtain ⟨k', hk', rfl, hP', hmin'⟩ := h'
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · exact absurd hP (hmin' k hk hlt)
  · rfl
  · exact absurd hP' (hmin k' hk' hgt)

theorem FirstHit.mono {σ : Perm D} {P Q : D → Prop} {x z : D} (h : FirstHit σ P x z)
    (hPQ : ∀ t, P t ↔ Q t) : FirstHit σ Q x z := by
  obtain ⟨k, hk, hz, hP, hmin⟩ := h
  exact ⟨k, hk, hz, (hPQ z).mp hP, fun j hj hjk hQ ↦ hmin j hj hjk ((hPQ _).mpr hQ)⟩

theorem firstHit_one {σ : Perm D} {P : D → Prop} {x : D} (h : P (σ x)) :
    FirstHit σ P x (σ x) :=
  ⟨1, one_pos, by simp, h, fun j hj hj1 ↦ absurd hj1 (by omega)⟩

theorem pow_succ_apply' (σ : Perm D) (j : ℕ) (x : D) : (σ ^ (j + 1)) x = (σ ^ j) (σ x) := by
  rw [pow_succ, Perm.mul_apply]

theorem firstHit_succ_iff {σ : Perm D} {P : D → Prop} {x z : D} (h : ¬ P (σ x)) :
    FirstHit σ P x z ↔ FirstHit σ P (σ x) z := by
  constructor
  · rintro ⟨k, hk, hz, hP, hmin⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simp at hz; subst hz; exact absurd hP h
      · exact hk'
    refine ⟨k, hk', by rw [← pow_succ_apply']; exact hz, hP, fun j hj hjk ↦ ?_⟩
    rw [← pow_succ_apply']
    exact hmin (j + 1) (by omega) (by omega)
  · rintro ⟨k, hk, hz, hP, hmin⟩
    refine ⟨k + 1, by omega, by rw [pow_succ_apply']; exact hz, hP, fun j hj hjk ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simpa using h
    · rw [pow_succ_apply']
      exact hmin j hj' (by omega)

theorem exists_firstHit [Finite D] {σ : Perm D} {P : D → Prop} {x g : D} (hg : σ.SameCycle x g)
    (hPg : P g) : ∃ z, FirstHit σ P x z := by
  classical
  obtain ⟨i, hi, -, hix⟩ := hg.exists_pow_eq''
  have hex : ∃ k, 0 < k ∧ P ((σ ^ k) x) := ⟨i, hi, hix ▸ hPg⟩
  refine ⟨(σ ^ Nat.find hex) x, Nat.find hex, (Nat.find_spec hex).1, rfl, (Nat.find_spec hex).2,
    fun j hj hjk hP ↦ ?_⟩
  exact Nat.find_min hex hjk ⟨hj, hP⟩

/-- Composition of first returns. -/
theorem FirstHit.trans {σ τ : Perm D} {P Q : D → Prop}
    (hτ : ∀ z, Q z → FirstHit σ Q z (τ z)) {x w : D} (hx : Q x) (h : FirstHit τ P x w) :
    FirstHit σ (fun t ↦ P t ∧ Q t) x w := by
  have hQτ : ∀ m, Q ((τ ^ m) x) := by
    intro m
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ', Perm.mul_apply]; exact (hτ _ ih).prop
  have key : ∀ m, ∃ n, m ≤ n ∧ (m = 0 → n = 0) ∧ (σ ^ n) x = (τ ^ m) x ∧
      ∀ j, j < n → Q ((σ ^ j) x) →
      ∃ m', m' < m ∧ (σ ^ j) x = (τ ^ m') x ∧ (0 < j → 0 < m') := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, fun _ ↦ rfl, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨n, hmn, hm0, hn, hj⟩ := ih
      obtain ⟨k, hk, hkz, -, hkmin⟩ := hτ _ (hQτ m)
      refine ⟨n + k, by omega, fun h ↦ absurd h (by omega), ?_, fun j hjnk hQj ↦ ?_⟩
      · rw [add_comm, pow_add, Perm.mul_apply, hn, hkz, pow_succ', Perm.mul_apply]
      · rcases lt_trichotomy j n with hjn | rfl | hjn
        · obtain ⟨m', hm', h1, h2⟩ := hj j hjn hQj
          exact ⟨m', by omega, h1, h2⟩
        · refine ⟨m, by omega, hn, fun hj0 ↦ ?_⟩
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · have := hm0 rfl; omega
          · exact hm
        · exfalso
          obtain ⟨t, rfl⟩ : ∃ t, j = n + t := ⟨j - n, by omega⟩
          refine hkmin t (by omega) (by omega) ?_
          rwa [add_comm n t, pow_add, Perm.mul_apply, hn] at hQj
  obtain ⟨K, hK, hKw, hPw, hKmin⟩ := h
  obtain ⟨n, hKn, -, hn, hj⟩ := key K
  refine ⟨n, by omega, by rw [hn, hKw], ⟨hPw, hKw ▸ hQτ K⟩, fun j hj0 hjn ⟨hP, hQ⟩ ↦ ?_⟩
  obtain ⟨m', hm', h1, h2⟩ := hj j hjn hQ
  exact hKmin m' (h2 hj0) hm' (h1 ▸ hP)

variable [DecidableEq D]

theorem firstHit_splice (σ : Perm D) {x y : D} (hxy : x ≠ y) :
    FirstHit σ (· ≠ y) x (splice σ y x) := by
  by_cases h : σ x = y
  · have hx : x = σ⁻¹ y := by rw [← h]; simp
    have hy : σ y ≠ y := fun h' ↦ hxy (σ.injective (h.trans h'.symm))
    rw [hx, splice_apply_prev]
    rw [← hx]
    refine ⟨2, by norm_num, by rw [pow_two, Perm.mul_apply, h], hy, fun j hj hj2 ↦ ?_⟩
    obtain rfl : j = 1 := by omega
    simpa using h
  · rw [splice_apply_of_ne σ hxy (fun h' ↦ h (by rw [h']; simp))]
    exact firstHit_one h

/-- Splicing a list out of a rotation gives the first return to the remaining points. -/
theorem firstHit_spliceList (σ : Perm D) (L : List D) {x : D} (hx : x ∉ L) :
    FirstHit σ (· ∉ L) x (spliceList σ L x) := by
  induction L generalizing σ with
  | nil => exact firstHit_one (by simp)
  | cons y L ih =>
    simp only [List.mem_cons, not_or] at hx
    have h := (ih (splice σ y) hx.2).trans (σ := σ) (Q := (· ≠ y))
      (fun z hz ↦ firstHit_splice σ hz) hx.1
    exact h.mono fun t ↦ by simp [and_comm]

end FirstHit

end GraphPuzzles.Planarity
