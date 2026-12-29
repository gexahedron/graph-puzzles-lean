module

public import GraphPuzzles.SignedPermutationSnarks.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Both rims negative: switching, and the flow read from matching data

* `sumAtIn_model`: the sum of the contributions at a vertex of the model display.
* `exists_switch`: a switching makes all rim edges negative and the number of positive spokes even.
* `hasIntFlow_of_data`: matched rim edges `r` with the properties of a perfect matching of the
  subdivided graph give an integer flow with values in `{±1, ±2, ±3}`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace NN

open LoopMultigraph SignedFlowSix RemovableCircuits

variable {n : ℕ}

/-- The sum at a vertex of the model: two rim edge ends and one spoke end. -/
theorem sumAtIn_model {R : Type} [CommRing R] (π : Equiv.Perm (Fin n))
    (neg : (Bool × Fin n) ⊕ Fin n → Bool)
    (φ : (Bool × Fin n) ⊕ Fin n → Fin 2 → R) (b : Bool) (i : Fin n) :
    sumAtIn (model π neg) φ (b, i) =
      φ (.inl (b, i)) 0 + φ (.inl (b, (finRotate n).symm i)) 1 +
        (if b then φ (.inr (π.symm i)) 1 else φ (.inr i) 0) := by
  have h1 : sumAtIn (model π neg) φ (b, i) =
      ∑ e : (Bool × Fin n) ⊕ Fin n, ∑ k : Fin 2,
        if (permGraph π).endAt e k = (b, i) then φ e k else 0 := by
    unfold sumAtIn
    rw [Finset.sum_filter]
    exact Fintype.sum_prod_type _
  have h2 : ∀ j : Fin n, finRotate n j = i ↔ j = (finRotate n).symm i := fun j ↦
    (Equiv.eq_symm_apply _).symm
  have h3 : ∀ j : Fin n, π j = i ↔ j = π.symm i := fun j ↦ (Equiv.eq_symm_apply _).symm
  rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases b <;>
    simp [permGraph, Fin.sum_univ_two, Finset.sum_add_distrib, h2, h3, -finRotate_apply, -finRotate_symm_apply]

/-- A cyclic word with an even number of `true` entries is a coboundary. -/
theorem exists_potential (g : Fin n → Bool)
    (hg : Even ((Finset.univ : Finset (Fin n)).filter fun i ↦ g i = true).card) :
    ∃ x : Fin n → Bool, ∀ i, xor (x i) (x (finRotate n i)) = g i := by
  obtain _ | m := n
  · exact ⟨fun _ ↦ false, fun i ↦ i.elim0⟩
  let G : ℕ → ℕ := fun k ↦ if h : k < m + 1 then (g ⟨k, h⟩).toNat else 0
  have hG : ∀ i : Fin (m + 1), G i.val = (g i).toNat := fun i ↦ by
    simp only [G, i.isLt, ↓reduceDIte]
  have htot : Even (∑ k ∈ Finset.range (m + 1), G k) := by
    rw [Finset.sum_range]
    have : ∑ i : Fin (m + 1), G i.val =
        ((Finset.univ : Finset (Fin (m + 1))).filter fun i ↦ g i = true).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hG]
      cases g i <;> simp
    rwa [this]
  refine ⟨fun i ↦ decide (Odd (∑ k ∈ Finset.range i.val, G k)), fun i ↦ ?_⟩
  by_cases hi : i = Fin.last m
  · subst hi
    rw [Finset.sum_range_succ] at htot
    have hl := hG (Fin.last m)
    rw [Fin.val_last] at hl
    rw [hl] at htot
    rw [finRotate_last]
    cases hgl : g (Fin.last m) <;> simp [hgl, parity_simps] at htot ⊢ <;> exact htot
  · have hv : ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = i.val + 1 := by
      rw [coe_finRotate_of_ne_last hi]
    simp only [hv, Finset.sum_range_succ, hG]
    cases hgl : g i <;> by_cases ho : Odd (∑ k ∈ Finset.range i.val, G k) <;>
      simp [ho, parity_simps]

/-- After a switching all rim edges are negative and the number of positive spokes is even. -/
theorem exists_switch (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool)
    (hn : Odd n) (hA : RimNeg neg false) (hB : RimNeg neg true) :
    ∃ x : Bool × Fin n → Bool,
      (∀ b i, xor (neg (.inl (b, i))) (xor (x (b, i)) (x (b, finRotate n i))) = true) ∧
      Even ((Finset.univ : Finset (Fin n)).filter fun i ↦
        (!xor (neg (.inr i)) (xor (x (false, i)) (x (true, π i)))) = true).card := by
  have compl : ∀ f : Fin n → Bool,
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ f i = true).card +
      ((Finset.univ : Finset (Fin n)).filter fun i ↦ (!f i) = true).card = n := by
    intro f
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i ↦ f i = true)
    simpa using this
  have hrim : ∀ b, ∃ x : Fin n → Bool, ∀ i,
      xor (x i) (x (finRotate n i)) = !neg (.inl (b, i)) := by
    intro b
    apply exists_potential
    have h0 : RimNeg neg b := by cases b <;> assumption
    have h1 := compl fun i ↦ neg (.inl (b, i))
    unfold RimNeg at h0
    rw [← h1] at hn
    exact (Nat.odd_add.1 hn).1 h0
  choose y hy using hrim
  let c : Fin n → Bool := fun i ↦ !xor (neg (.inr i)) (xor (y false i) (y true (π i)))
  by_cases hc : Even ((Finset.univ : Finset (Fin n)).filter fun i ↦ c i = true).card
  · refine ⟨fun v ↦ y v.1 v.2, fun b i ↦ ?_, hc⟩
    rw [hy]
    cases neg (.inl (b, i)) <;> rfl
  · refine ⟨fun v ↦ xor v.1 (y v.1 v.2), fun b i ↦ ?_, ?_⟩
    · have := hy b i
      revert this
      dsimp only
      cases neg (.inl (b, i)) <;> cases y b i <;> cases y b (finRotate n i) <;> cases b <;> decide
    · have h1 := compl c
      rw [← h1] at hn
      have h2 := (Nat.odd_add.1 hn).1 (Nat.not_even_iff_odd.1 hc)
      convert h2 using 5 with i
      simp only [c]
      cases neg (.inr i) <;> cases y false i <;> cases y true (π i) <;> rfl

/-- The predecessor on the rim. -/
def prv (v : Bool × Fin n) : Bool × Fin n := (v.1, (finRotate n).symm v.2)

/-- The flow of the paper. `x` is a switching after which all rim edges are negative, `p i` says
that the spoke `i` is positive after the switching, and `r` is the set of matched rim edges. -/
theorem hasIntFlow_of_data (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool)
    (x : Bool × Fin n → Bool)
    (hx : ∀ b i, xor (neg (.inl (b, i))) (xor (x (b, i)) (x (b, finRotate n i))) = true)
    (r : Bool × Fin n → Bool)
    (hr : ∀ v, (r v && r (prv v)) = false)
    (hs : ∀ i, xor (r (false, i) || r (prv (false, i))) (r (true, π i) || r (prv (true, π i))) =
      !xor (neg (.inr i)) (xor (x (false, i)) (x (true, π i)))) :
    HasIntFlow (model π neg) 4 := by
  let s : Bool × Fin n → ℤ := fun v ↦ if x v then -1 else 1
  let a : Bool × Fin n → ℤ := fun v ↦ if r v then -3 else 1
  let c : Bool × Fin n → ℤ := fun v ↦ if r v || r (prv v) then 2 else -2
  let ψ : (Bool × Fin n) ⊕ Fin n → Fin 2 → ℤ := fun e ↦ match e with
    | .inl (b, i) => ![s (b, i) * a (b, i), s (b, finRotate n i) * a (b, i)]
    | .inr i => ![s (false, i) * c (false, i), s (true, π i) * c (true, π i)]
  refine ⟨ψ, ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨b, i⟩ | i)
    · have h := hx b i
      change s (b, finRotate n i) * a (b, i) =
        -(if neg (.inl (b, i)) then -1 else 1) * (s (b, i) * a (b, i))
      simp only [s]
      revert h
      cases neg (.inl (b, i)) <;> cases x (b, i) <;> cases x (b, finRotate n i) <;> simp
    · have h := hs i
      change s (true, π i) * c (true, π i) =
        -(if neg (.inr i) then -1 else 1) * (s (false, i) * c (false, i))
      simp only [s, c]
      revert h
      generalize (r (false, i) || r (prv (false, i))) = p
      generalize (r (true, π i) || r (prv (true, π i))) = q
      cases neg (.inr i) <;> cases x (false, i) <;> cases x (true, π i) <;> cases p <;>
        cases q <;> simp
  · rintro ⟨b, i⟩
    have h := hr (b, i)
    have h1 : sumAtIn (model π neg) ψ (b, i) =
        s (b, i) * a (b, i) + s (b, i) * a (prv (b, i)) + s (b, i) * c (b, i) := by
      refine (sumAtIn_model π neg ψ b i).trans ?_
      cases b <;> simp [ψ, prv, -finRotate_apply, -finRotate_symm_apply]
    rw [h1, ← mul_add, ← mul_add]
    have h2 : a (b, i) + a (prv (b, i)) + c (b, i) = 0 := by
      simp only [a, c]
      revert h
      cases r (b, i) <;> cases r (prv (b, i)) <;> simp
    rw [h2, mul_zero]
  · rintro (⟨b, i⟩ | i)
    · change 1 ≤ |s (b, i) * a (b, i)| ∧ |s (b, i) * a (b, i)| ≤ 4 - 1
      simp only [s, a]
      cases x (b, i) <;> cases r (b, i) <;> simp
    · change 1 ≤ |s (false, i) * c (false, i)| ∧ |s (false, i) * c (false, i)| ≤ 4 - 1
      simp only [s, c]
      cases x (false, i) <;> cases (r (false, i) || r (prv (false, i))) <;> simp

end NN
end SignedPermutationSnarks
end GraphPuzzles
