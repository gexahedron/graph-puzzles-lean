module

public import GraphPuzzles.FrankPermutation.JPairLocal

@[expose] public section

/-!
# Directions of the edges at the block

The symbols of the edges with an end in the block, and a direction of those edges with a symbol
other than `X` that has divergence zero at every vertex of the block.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JPair

open LoopMultigraph RemovableCircuits Frank BergeFulkersonPermutation

variable {k m : ℕ}

/-- The value `z` is zero on the symbol `X` and `1` or `-1` on the other symbols. -/
def Sg (X t : Fin 3) (z : ℤ) : Prop := (t = X → z = 0) ∧ (t ≠ X → z = 1 ∨ z = -1)

theorem Sg.scale {X t : Fin 3} {z ε : ℤ} (h : Sg X t z) (hε : ε = 1 ∨ ε = -1) :
    Sg X t (ε * z) := by
  refine ⟨fun h1 ↦ by rw [h.1 h1, mul_zero], fun h1 ↦ ?_⟩
  rcases h.2 h1 with h2 | h2 <;> rcases hε with h3 | h3 <;> simp [h2, h3]

/-- The symbols at the block: `σ` on the spokes, and `sc b`, `τ b` alternately on the rim `b`,
starting with `sc b` on the boundary edge. -/
def symB (sc τ : Bool → Fin 3) (σ : Fin 3) : PEdge (k + m) → Fin 3
  | .inl (b, i) => if i.val < k then sc b else if (i.val - k) % 2 = 0 then τ b else sc b
  | .inr _ => σ

/-- The edge has an end in the block. -/
def touch : PEdge (k + m) → Prop
  | .inl (_, i) => k ≤ i.val + 1
  | .inr i => k ≤ i.val

theorem lab_ge (π : Equiv.Perm (Fin (k + m))) (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val)
    (x : Bool × Fin (k + m)) : k ≤ (lab π x).val ↔ k ≤ x.2.val := by
  obtain ⟨b, i⟩ := x
  cases b
  · exact Iff.rfl
  · have := hπ (π.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

theorem touch_at (π : Equiv.Perm (Fin (k + m))) (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val)
    (hk : 0 < k) (x : Bool × Fin (k + m)) (hx : k ≤ x.2.val) :
    touch (.inl x) ∧ touch (inE x) ∧ touch (spE π x) := by
  refine ⟨?_, ?_, (lab_ge π hπ x).mpr hx⟩
  · change k ≤ x.2.val + 1
    omega
  · change k ≤ ((finRotate _).symm x.2).val + 1
    rw [prv_val]
    split_ifs <;> omega

theorem symB_at (sc τ : Bool → Fin 3) (σ : Fin 3) (hk : 0 < k) (x : Bool × Fin (k + m))
    (hx : k ≤ x.2.val) :
    (symB sc τ σ (.inl x) = τ x.1 ∧ symB sc τ σ (inE x) = sc x.1) ∨
      (symB sc τ σ (.inl x) = sc x.1 ∧ symB sc τ σ (inE x) = τ x.1) := by
  obtain ⟨b, i⟩ := x
  dsimp only at hx ⊢
  have hp := prv_val i
  have h0 : ¬ i.val = 0 := by omega
  have h1 : ¬ i.val < k := by omega
  simp only [symB, inE]
  generalize (finRotate _).symm i = j at *
  simp only [h0, ↓reduceIte] at hp
  simp only [h1, ↓reduceIte]
  by_cases h2 : (i.val - k) % 2 = 0
  · left
    refine ⟨by simp only [h2, ↓reduceIte], ?_⟩
    split_ifs with h3 h4
    · rfl
    · omega
    · rfl
  · right
    refine ⟨by simp only [h2, ↓reduceIte], ?_⟩
    split_ifs with h3 h4
    · omega
    · rfl
    · omega

theorem symB_last (sc τ : Bool → Fin 3) (σ : Fin 3) (hm : m % 2 = 0) (hm0 : 0 < m) (b : Bool)
    (l : Fin (k + m)) (hl : l.val + 1 = k + m) : symB sc τ σ (.inl (b, l)) = sc b := by
  have h1 : ¬ l.val < k := by omega
  have h2 : ¬ (l.val - k) % 2 = 0 := by omega
  simp only [symB, h1, h2, ↓reduceIte]

theorem symB_before (sc τ : Bool → Fin 3) (σ : Fin 3) (b : Bool)
    (d : Fin (k + m)) (hd : d.val + 1 = k) : symB sc τ σ (.inl (b, d)) = sc b := by
  have h1 : d.val < k := by omega
  simp only [symB, h1, ↓reduceIte]

theorem two_of_three : ∀ X p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
    ((if p ≠ X then 1 else 0) + (if q ≠ X then 1 else 0) + (if r ≠ X then 1 else 0)) = 2 := by
  decide

/-- A direction at the block without prescribed boundary values. -/
theorem exists_dir (hD : DirectionStatement.{0, 0}) (π : Equiv.Perm (Fin (k + m)))
    (hπ : ∀ i, k ≤ (π i).val ↔ k ≤ i.val) (hk : 0 < k) (sc τ : Bool → Fin 3) (σ : Fin 3)
    (h1 : ∀ b, τ b ≠ sc b) (h2 : ∀ b, τ b ≠ σ) (h3 : ∀ b, sc b ≠ σ) (X : Fin 3) :
    ∃ w : PEdge (k + m) → ℤ, (∀ x : Bool × Fin (k + m), k ≤ x.2.val →
        divergence (permGraph π) w x = 0) ∧
      (∀ e, touch e → Sg X (symB sc τ σ e) (w e)) ∧
      ∀ e, w e ≠ 0 → touch e ∧ symB sc τ σ e ≠ X := by
  classical
  obtain ⟨w, hw, -, hz⟩ := hD _ _ (permGraph π)
    (Finset.univ.filter fun e : PEdge (k + m) ↦ touch e ∧ symB sc τ σ e ≠ X)
  refine ⟨w, fun x hx ↦ hz x ?_, fun e he ↦ ⟨fun h ↦ hw.1 e ?_, fun h ↦ hw.2 e ?_⟩, fun e he ↦ ?_⟩
  · obtain ⟨t1, t2, t3⟩ := touch_at π hπ hk x hx
    rw [deg_perm]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, t1, t2, t3]
    rcases symB_at sc τ σ hk x hx with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · rw [two_of_three X _ _ (symB sc τ σ (spE π x)) (h1 _) (h2 _) (h3 _)]
    · rw [two_of_three X _ _ (symB sc τ σ (spE π x)) (h1 _).symm (h3 _) (h2 _)]
  · simp [h]
  · simp [he, h]
  · by_contra h
    exact he (hw.1 e (by simpa using h))

end JPair
end FrankPermutation
end GraphPuzzles
