module

public import GraphPuzzles.FrankPermutation.JPairDir

@[expose] public section

/-!
# Functions on the edges of `G` that extend functions on the edges of `H`

`Agrees φ φ'`: the function `φ` on the edges of `G` has the values of `φ'` outside the block, and
the value of the cap on both boundary edges of each rim. The three edges at a vertex outside the
block then have the values of the three edges at the vertex of `H`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {k m : ℕ} {α : Type*}

/-- The function `φ` on the edges of `G` extends the function `φ'` on the edges of `H`. -/
structure Agrees (φ : PEdge (k + m) → α) (φ' : PEdge k → α) : Prop where
  lift : ∀ e, φ (liftE m e) = φ' e
  last : ∀ (b : Bool) (i : Fin (k + m)) (j : Fin k), i.val + 1 = k + m → j.val + 1 = k →
    φ (.inl (b, i)) = φ' (.inl (b, j))

theorem reduces_ge {π : Equiv.Perm (Fin (k + m))} {ρ : Equiv.Perm (Fin k)} (hr : Reduces π ρ)
    (i : Fin (k + m)) : k ≤ (π i).val ↔ k ≤ i.val := by
  refine not_iff_not.mp ?_
  rw [not_le, not_le]
  constructor
  · intro h
    have h1 := hr (ρ.symm ⟨(π i).val, h⟩)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : i = Fin.castAdd m (ρ.symm ⟨(π i).val, h⟩) := π.injective (by rw [h1]; rfl)
    rw [h2]
    exact (ρ.symm _).isLt
  · intro h
    have h1 : i = Fin.castAdd m ⟨i.val, h⟩ := rfl
    rw [h1, hr]
    exact (ρ _).isLt

theorem agrees_at {π : Equiv.Perm (Fin (k + m))} {ρ : Equiv.Perm (Fin k)} (hr : Reduces π ρ)
    {φ : PEdge (k + m) → α} {φ' : PEdge k → α} (h : Agrees φ φ') (x : Bool × Fin k) :
    φ (.inl (liftV m x)) = φ' (.inl x) ∧ φ (inE (liftV m x)) = φ' (inE x) ∧
      φ (spE π (liftV m x)) = φ' (spE ρ x) := by
  obtain ⟨b, i⟩ := x
  refine ⟨h.lift (.inl (b, i)), ?_, ?_⟩
  · have h1 := prv_val i
    have h2 := prv_val (Fin.castAdd m i)
    have hi := i.isLt
    rw [Fin.val_castAdd] at h2
    change φ (.inl (b, (finRotate _).symm (Fin.castAdd m i))) =
      φ' (.inl (b, (finRotate _).symm i))
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte] at h1 h2
      exact h.last b _ _ (by omega) (by omega)
    · simp only [h0, ↓reduceIte] at h1 h2
      have h3 : (finRotate _).symm (Fin.castAdd m i) = Fin.castAdd m ((finRotate _).symm i) :=
        Fin.ext (by rw [Fin.val_castAdd, h1, h2])
      rw [h3]
      exact h.lift (.inl (b, _))
  · cases b
    · exact h.lift (.inr i)
    · have h3 : π.symm (Fin.castAdd m i) = Fin.castAdd m (ρ.symm i) := by
        rw [Equiv.symm_apply_eq, hr, Equiv.apply_symm_apply]
      change φ (.inr (π.symm (Fin.castAdd m i))) = φ' (.inr (ρ.symm i))
      rw [h3]
      exact h.lift (.inr _)

/-- A function at the block with the values of the caps on the boundary edges and a function on
the edges of `H` have a common extension. -/
theorem exists_glue (hm : 0 < m) (φ' : PEdge k → α) (φ : PEdge (k + m) → α)
    (h : ∀ (b : Bool) (i : Fin (k + m)) (j : Fin k), (i.val + 1 = k ∨ i.val + 1 = k + m) →
      j.val + 1 = k → φ (.inl (b, i)) = φ' (.inl (b, j))) :
    ∃ ψ : PEdge (k + m) → α, Agrees ψ φ' ∧ ∀ e, touch e → ψ e = φ e := by
  let ψ : PEdge (k + m) → α := fun e ↦ match e with
    | .inl (b, i) => if h : i.val < k then φ' (.inl (b, ⟨i.val, h⟩)) else φ (.inl (b, i))
    | .inr i => if h : i.val < k then φ' (.inr ⟨i.val, h⟩) else φ (.inr i)
  have hge : ∀ b (i : Fin (k + m)), k ≤ i.val → ψ (.inl (b, i)) = φ (.inl (b, i)) := fun b i hi ↦
    dite_eq_right (not_lt.mpr hi)
  refine ⟨ψ, ⟨?_, fun b i j hi hj ↦ ?_⟩, ?_⟩
  · rintro (⟨b, i⟩ | i)
    · exact dite_eq_left (show (Fin.castAdd m i).val < k from i.isLt)
    · exact dite_eq_left (show (Fin.castAdd m i).val < k from i.isLt)
  · rw [hge b i (by omega)]
    exact h b i j (Or.inr hi) hj
  · rintro (⟨b, i⟩ | i) he
    · by_cases hi : k ≤ i.val
      · exact hge b i hi
      · have h1 : k ≤ i.val + 1 := he
        have h2 : i.val < k := by omega
        exact (dite_eq_left h2).trans
          (h b i ⟨i.val, h2⟩ (Or.inl (by omega)) (by dsimp only; omega)).symm
    · exact dite_eq_right (not_lt.mpr he)

theorem edge_cases (e : PEdge (k + m)) : touch e ∨ ∃ e' : PEdge k, liftE m e' = e := by
  rcases e with ⟨b, i⟩ | i
  · by_cases h : i.val < k
    · exact Or.inr ⟨.inl (b, ⟨i.val, h⟩), rfl⟩
    · exact Or.inl (show k ≤ i.val + 1 by omega)
  · by_cases h : i.val < k
    · exact Or.inr ⟨.inr ⟨i.val, h⟩, rfl⟩
    · exact Or.inl (show k ≤ i.val by omega)

theorem vertex_cases (x : Bool × Fin (k + m)) :
    k ≤ x.2.val ∨ ∃ x' : Bool × Fin k, liftV m x' = x := by
  obtain ⟨b, i⟩ := x
  by_cases h : i.val < k
  · exact Or.inr ⟨(b, ⟨i.val, h⟩), rfl⟩
  · exact Or.inl (not_lt.mp h)

theorem liftV_lt (x : Bool × Fin k) : (liftV m x).2.val < k := x.2.isLt

theorem liftV_inj : Function.Injective (liftV (k := k) m) := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x : Bool × Fin (k + m) ↦ x.2.val) h
  exact Prod.ext h1 (Fin.ext h2)

end JPair
end FrankPermutation
end GraphPuzzles
