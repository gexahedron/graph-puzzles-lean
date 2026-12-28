module

public import GraphPuzzles.PfaffianPermutation.SignModel

@[expose] public section

/-!
# Lemma 2.1: Pfaffian orientations and the sign rule

`signConverseStatement`: with the sign rule, the orientation that directs every rim edge forwards
and every spoke from `A` to `B` is Pfaffian. `signStatement`: if the graph of an arrangement is
Pfaffian, the sign rule holds after a suitable choice of the directions of the rims.

For the second statement the sign of a rim edge in a Pfaffian orientation is written as
`ρ b * (φ v * φ w)` with `v`, `w` the ends of the edge and `ρ b` constant on the rim `b`
(`exists_potential`). This is the normalisation of the paper: `φ v = -1` means that the edges at
`v` are reversed, and `ρ b = -1` means that the rim is then directed backwards.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace Sign

open LoopMultigraph RemovableCircuits BergeFulkersonPermutation

variable {n : ℕ}

/-- The sign rule in terms of the pairs in the same order. -/
theorem even_asc_iff (π : Equiv.Perm (Fin n)) {S : Finset (Fin n)} (hS : S.card % 2 = 1) :
    inv π S % 2 = (S.card - 1) / 2 % 2 ↔ asc π S % 2 = 0 := by
  have := asc_parity π hS
  omega

theorem neg_one_pow_even {k : ℕ} (h : k % 2 = 0) : (-1 : ℤˣ) ^ k = 1 :=
  Even.neg_one_pow (Nat.even_iff.2 h)

/-- **Lemma 2.1**, the last assertion. -/
theorem signConverseStatement : SignConverseStatement := by
  intro n π hn _ h
  rw [pfaffian_iff _ _ (numb n)]
  have key : ∀ M : Finset (PEdge n), (permGraph π).IsPerfectMatching M →
      (∏ e ∈ M, ws (fun _ ↦ false) e) * msign (permGraph π) (fun v ↦ (numb n v).val) M = 1 := by
    intro M hM
    have hS := support_of_matching hn hM
    rw [msign_perm hn hM, neg_one_pow_even ((even_asc_iff π hS.1).1 (h _ hS))]
    simp [ws]
  intro M M' hM hM'
  rw [key M hM, key M' hM']

/-- Normalisation of the signs of the edges along a circuit of odd length. -/
theorem exists_potential (hn : n % 2 = 1) (w : Fin n → ℤˣ) :
    ∃ (ρ : ℤˣ) (φ : Fin n → ℤˣ), ∀ i, w i = ρ * (φ i * φ (finRotate n i)) := by
  let ρ : ℤˣ := ∏ i, w i
  let w' : ℕ → ℤˣ := fun j ↦ if h : j < n then ρ * w ⟨j, h⟩ else 1
  let Φ : ℕ → ℤˣ := fun k ↦ ∏ j ∈ Finset.range k, w' j
  have hw : ∀ i : Fin n, w' i.val = ρ * w i := fun i ↦ by
    simp only [w', i.isLt, ↓reduceDIte, Fin.eta]
  have hΦ : Φ n = 1 := by
    simp only [Φ]
    rw [Finset.prod_range, Finset.prod_congr rfl fun i _ ↦ hw i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change ρ ^ n * ρ = 1
    rw [← pow_succ, Int.units_pow_eq_pow_mod_two, show (n + 1) % 2 = 0 by omega, pow_zero]
  have hs : ∀ i : Fin n, Φ (i.val + 1) = Φ i.val * (ρ * w i) := fun i ↦ by
    simp only [Φ]
    rw [Finset.prod_range_succ, hw]
  refine ⟨ρ, fun i ↦ Φ i.val, fun i ↦ ?_⟩
  have key : Φ i.val * Φ (finRotate n i).val = ρ * w i := by
    rw [rot_val]
    split_ifs with h
    · have h1 := hs i
      rw [h, hΦ] at h1
      have h0 : Φ 0 = 1 := by simp [Φ]
      rw [h0, mul_one, eq_mul_inv_of_mul_eq h1.symm, one_mul, Int.units_inv_eq_self]
    · rw [hs, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [key, ← mul_assoc, Int.units_mul_self, one_mul]

theorem altRow_rev {T : Finset (Fin n)} (h : AltRow (T.image Fin.revPerm)) : AltRow T := by
  intro x hx y hy hxy
  have h1 := h (Fin.revPerm y) (Finset.mem_image_of_mem _ hy) (Fin.revPerm x)
    (Finset.mem_image_of_mem _ hx) (by simpa using hxy)
  have h2 : ((T.image Fin.revPerm).filter fun z ↦ Fin.revPerm y < z ∧ z < Fin.revPerm x) =
      (T.filter fun z ↦ x < z ∧ z < y).image Fin.revPerm := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, h3, h4⟩
      exact ⟨u, ⟨hu, by simpa using h4, by simpa using h3⟩, rfl⟩
    · rintro ⟨u, ⟨hu, h3, h4⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by simpa using h4, by simpa using h3⟩
  rw [h2, Finset.card_image_of_injective _ Fin.revPerm.injective] at h1
  simp only [Fin.revPerm_apply, Fin.val_rev] at h1
  have := x.isLt
  have := y.isLt
  have := Fin.lt_def.1 hxy
  omega

theorem support_rev {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (h : IsSupport (Fin.revPerm * π) S) : IsSupport π S := by
  refine ⟨h.1, h.2.1, altRow_rev ?_⟩
  rw [Finset.image_image]
  exact h.2.2

theorem inv_rev (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    inv (Fin.revPerm * π) S = asc π S := by
  simp [inv, asc]

theorem support_singleton (π : Equiv.Perm (Fin n)) (x : Fin n) : IsSupport π {x} := by
  refine ⟨by simp, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab.ne
  · intro a ha b hb hab
    rw [Finset.image_singleton, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab.ne

theorem asc_singleton (π : Equiv.Perm (Fin n)) (x : Fin n) : asc π {x} = 0 := by
  simp [asc]

/-- The weight of a perfect matching in an arbitrary orientation. -/
theorem exists_weight (hn : n % 2 = 1) (π : Equiv.Perm (Fin n)) (o : PEdge n → Bool) :
    ∃ (σ κ : ℤˣ) (ω : Fin n → ℤˣ), ∀ M : Finset (PEdge n), (permGraph π).IsPerfectMatching M →
      ∏ e ∈ M, ws o e = σ ^ ((n - (spokes M).card) / 2) * κ * ∏ x ∈ spokes M, ω x := by
  choose ρ φ hφ using fun b : Bool ↦ exists_potential hn fun i ↦ ws o (.inl (b, i))
  let ψ : Bool × Fin n → ℤˣ := fun v ↦ φ v.1 v.2
  let ω : Fin n → ℤˣ := fun x ↦ ws o (.inr x) * (ψ (false, x) * ψ (true, π x))
  refine ⟨ρ false * ρ true, ∏ v, ψ v, ω, fun M hM ↦ ?_⟩
  have hc : ∀ b, (Finset.univ.filter fun q : Fin n ↦ (Sum.inl (b, q) : PEdge n) ∈ M).card =
      (n - (spokes M).card) / 2 := fun b ↦ by
    have := card_row hM b
    omega
  have h1 : ∏ r ∈ rims M, ρ r.1 = (ρ false * ρ true) ^ ((n - (spokes M).card) / 2) := by
    rw [rims, Finset.prod_filter, Fintype.prod_prod_type, Fintype.prod_bool,
      ← Finset.prod_filter, ← Finset.prod_filter]
    simp only [Finset.prod_const, hc]
    rw [mul_pow, mul_comm]
  have h2 := prod_ends (permGraph π) hM ψ
  rw [prod_split] at h2
  have h3 : ∏ r ∈ rims M, ws o (.inl r) = (∏ r ∈ rims M, ρ r.1) *
      ∏ r ∈ rims M, (ψ ((permGraph π).endAt (.inl r) 0) * ψ ((permGraph π).endAt (.inl r) 1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ hφ r.1 r.2
  have h4 : ∏ x ∈ spokes M, ws o (.inr x) =
      (∏ x ∈ spokes M, (ψ ((permGraph π).endAt (.inr x) 0) * ψ ((permGraph π).endAt (.inr x) 1))) *
        ∏ x ∈ spokes M, ω x := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    change _ = (ψ (false, x) * ψ (true, π x)) * (ws o (.inr x) * (ψ (false, x) * ψ (true, π x)))
    rw [mul_left_comm, Int.units_mul_self, mul_one]
  rw [prod_split, h3, h4, h1, ← h2]
  simp only [mul_assoc]

/-- **Lemma 2.1**: the sign rule holds for the given directions or with the rim `B` reversed. -/
theorem sign_strong (n : ℕ) (π : Equiv.Perm (Fin n)) (hn : n % 2 = 1)
    (h : IsPfaffian (permGraph π)) : SignRule π ∨ SignRule (Fin.revPerm * π) := by
  obtain ⟨o, ho⟩ := h
  rw [pfaffian_iff _ _ (numb n)] at ho
  obtain ⟨σ, κ, ω, hω⟩ := exists_weight hn π o
  have x₀ : Fin n := ⟨0, by omega⟩
  have key : ∀ S S' : Finset (Fin n), IsSupport π S → IsSupport π S' →
      σ ^ ((n - S.card) / 2) * κ * (∏ x ∈ S, ω x) * (-1) ^ asc π S =
        σ ^ ((n - S'.card) / 2) * κ * (∏ x ∈ S', ω x) * (-1) ^ asc π S' := by
    intro S S' hS hS'
    obtain ⟨M, hM, rfl⟩ := matching_of_support hn hS
    obtain ⟨M', hM', rfl⟩ := matching_of_support hn hS'
    have := ho M M' hM hM'
    rwa [msign_perm hn hM, msign_perm hn hM', hω M hM, hω M' hM'] at this
  have h1 : ∀ x, ω x = ω x₀ := by
    intro x
    have := key {x} {x₀} (support_singleton π x) (support_singleton π x₀)
    simpa [asc_singleton] using this
  have h2 : ∀ S : Finset (Fin n), IsSupport π S →
      σ ^ ((n - S.card) / 2) * (-1) ^ asc π S = σ ^ ((n - 1) / 2) := by
    intro S hS
    have h3 := key S {x₀} hS (support_singleton π x₀)
    rw [Finset.prod_congr rfl fun x _ ↦ h1 x, Finset.prod_const,
      Int.units_pow_eq_pow_mod_two (ω x₀), hS.1, pow_one, Finset.prod_singleton, asc_singleton, pow_zero, mul_one,
      Finset.card_singleton, mul_right_comm, mul_right_comm _ κ] at h3
    exact mul_right_cancel (mul_right_cancel h3)
  have h5 : ∀ k : ℕ, (-1 : ℤˣ) ^ k = 1 → k % 2 = 0 := by
    intro k hk
    by_contra hk'
    rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at hk
    exact absurd hk (by decide)
  rcases Int.units_eq_one_or σ with rfl | rfl
  · left
    intro S hS
    rw [even_asc_iff π hS.1]
    have := h2 S hS
    simp only [one_pow, one_mul] at this
    exact h5 _ this
  · right
    intro S hS
    have hS' := support_rev hS
    have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
    have h3 := h2 S hS'
    rw [← pow_add] at h3
    have h4 := h5 ((n - S.card) / 2 + asc π S + (n - 1) / 2) (by
      rw [pow_add, h3, Int.units_mul_self])
    have h6 := hS'.1
    rw [inv_rev]
    omega

/-- **Lemma 2.1.** -/
theorem signStatement : SignStatement := by
  intro n π hn _ h
  rcases sign_strong n π hn h with h | h
  · exact .inl h
  · exact .inr (.inr (.inl h))

end Sign
end PfaffianPermutation
end GraphPuzzles
