module

public import GraphPuzzles.SignedFlowSix.Statements
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

/-!
# The flow number of a ring of pieces

Proposition 3.6 (ii), (iii): a ring of `k` pieces has a nowhere-zero 5-flow if `k` is even, and
flow number 6 if `k` is odd.
-/

namespace GraphPuzzles
namespace SignedFlowSix
namespace RingNum

/-- Link values that are odd, at most `5`, and of different absolute value on consecutive links
give a nowhere-zero 6-flow, and a nowhere-zero 5-flow if they are at most `3`. -/
theorem hasNZFlow_of_links (hR : RingFlowStatement) (hF : IntegerFlowStatement)
    {k : ℕ} (d : Fin k → ℕ) (x : Fin k → ℤ) (N : ℕ) (hN : N = 6 ∨ N = 5 ∧ ∀ i, |x i| ≤ 3)
    (hodd : ∀ i, Odd (x i)) (h5 : ∀ i, |x i| ≤ 5)
    (hne : ∀ i, |x i| ≠ |x (finRotate k i)|) : (pieceRing d).HasNZFlow N := by
  have hne' : ∀ i, |x ((finRotate k).symm i)| ≠ |x i| := fun i ↦ by
    have := hne ((finRotate k).symm i)
    rwa [Equiv.apply_symm_apply] at this
  choose ψ hψ hb using fun i ↦
    hF (d i) (x ((finRotate k).symm i)) (x i) (hodd _) (hodd _) (hne' i) (h5 _) (h5 _)
  have key : ∀ (z : ℤ), 1 ≤ |z| → |z| ≤ (N : ℤ) - 1 →
      (∃ w : ℤ, (z : ℝ) = w) ∧ 1 ≤ |(z : ℝ)| ∧ |(z : ℝ)| ≤ (N : ℝ) - 1 := by
    intro z h1 h2
    exact ⟨⟨z, rfl⟩, by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine ⟨by omega, _, (hR k fun i ↦ piece (d i)).2 (fun i ↦ (x i : ℝ)) ψ hψ, ?_⟩
  rintro (⟨i, e⟩ | i)
  · obtain ⟨z, hz, h1, h2⟩ := hb i e
    change (∃ w : ℤ, ψ i e 0 = w) ∧ 1 ≤ |ψ i e 0| ∧ |ψ i e 0| ≤ (N : ℝ) - 1
    rw [hz]
    refine key z h1 ?_
    rcases hN with rfl | ⟨rfl, h3⟩
    · split_ifs at h2 <;> push_cast <;> omega
    · rw [ite_eq_left ⟨h3 _, h3 _⟩] at h2
      push_cast; omega
  · change (∃ w : ℤ, (x i : ℝ) = w) ∧ 1 ≤ |(x i : ℝ)| ∧ |(x i : ℝ)| ≤ (N : ℝ) - 1
    refine key (x i) ?_ ?_
    · obtain ⟨a, ha⟩ := hodd i
      exact Int.one_le_abs (by omega)
    · rcases hN with rfl | ⟨rfl, h3⟩
      · have := h5 i
        push_cast; omega
      · have := h3 i
        push_cast; omega

/-- The value of the link number `n` in a ring of `m + 1` pieces. -/
def linkValue (m n : ℕ) : ℤ := if n = m ∧ Even m then 5 else if Even n then 1 else 3

theorem linkValue_cases (m n : ℕ) :
    linkValue m n = 1 ∨ linkValue m n = 3 ∨ linkValue m n = 5 := by
  unfold linkValue
  split_ifs <;> simp

theorem linkValue_ne (m n : ℕ) (hm : 1 ≤ m) (hn : n ≤ m) :
    linkValue m n ≠ linkValue m (if n = m then 0 else n + 1) := by
  unfold linkValue
  simp only [Nat.even_iff]
  split_ifs <;> omega

/-- The existence parts of Proposition 3.6 (ii), (iii). -/
theorem exists_flow (hR : RingFlowStatement) (hF : IntegerFlowStatement)
    {k : ℕ} (d : Fin k → ℕ) (hk : 2 ≤ k) :
    (pieceRing d).HasNZFlow 6 ∧ (Even k → (pieceRing d).HasNZFlow 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hc := linkValue_cases m
  have hodd : ∀ i : Fin (m + 1), Odd (linkValue m i) := fun i ↦ by
    rcases hc i with h | h | h <;> rw [h] <;> decide
  have h5 : ∀ i : Fin (m + 1), |linkValue m i| ≤ 5 := fun i ↦ by
    rcases hc i with h | h | h <;> rw [h] <;> decide
  have hne : ∀ i : Fin (m + 1), |linkValue m i| ≠ |linkValue m (finRotate (m + 1) i)| := by
    intro i
    have h := linkValue_ne m i (by omega) (by omega)
    have hv : ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) =
        (if (i : ℕ) = m then (0 : ℕ) else (i : ℕ) + 1 : ℕ) := by
      rw [coe_finRotate]
      simp only [Fin.ext_iff, Fin.val_last]
    rw [hv]
    generalize (if (i : ℕ) = m then 0 else (i : ℕ) + 1) = n at h ⊢
    rw [abs_of_pos (by have := hc i; omega), abs_of_pos (by have := hc n; omega)]
    exact h
  refine ⟨hasNZFlow_of_links hR hF d (fun i ↦ linkValue m i) 6 (.inl rfl) hodd h5 hne,
    fun he ↦ hasNZFlow_of_links hR hF d (fun i ↦ linkValue m i) 5 (.inr ⟨rfl, ?_⟩) hodd h5 hne⟩
  intro i
  have hm : ¬ Even m := by
    rw [Nat.even_iff] at he ⊢
    omega
  change |linkValue m i| ≤ 3
  unfold linkValue
  rw [ite_eq_right fun h ↦ hm h.2]
  split_ifs <;> decide

/-- A predicate on the links that changes from each link to the next forces an even number of
links. -/
theorem even_of_alternating {m : ℕ} (B : Fin (m + 1) → Prop)
    (h : ∀ i, B (i + 1) ↔ ¬ B i) : Even (m + 1) := by
  have key : ∀ n : ℕ, B (Fin.ofNat (m + 1) n) ↔ (B 0 ↔ Even n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : Fin.ofNat (m + 1) (n + 1) = Fin.ofNat (m + 1) n + 1 := by
        apply Fin.ext
        simp [Fin.val_add]
      rw [hs, h, ih, Nat.even_add_one]
      tauto
  have h0 := key (m + 1)
  have hz : Fin.ofNat (m + 1) (m + 1) = 0 := by
    apply Fin.ext
    simp
  rw [hz] at h0
  tauto

/-- A ring with a nowhere-zero `N`-flow for some `N ≤ 5` has an even number of pieces. -/
theorem even_of_hasNZFlow (hR : RingFlowStatement) (hO : IntegerObstructionStatement)
    {k : ℕ} (d : Fin k → ℕ) (hk : 2 ≤ k) (N : ℕ) (hN : N ≤ 5)
    (h : (pieceRing d).HasNZFlow N) : Even k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, φ, hφ, hb⟩ := h
  have hb' : ∀ e, ∃ z : ℤ, φ e 0 = z ∧ 1 ≤ |z| ∧ |z| ≤ 4 := by
    intro e
    obtain ⟨⟨z, hz⟩, h1, h2⟩ := hb e
    have hN' : (N : ℝ) ≤ 5 := by exact_mod_cast hN
    rw [hz] at h1 h2
    have h3 : |(z : ℝ)| ≤ 4 := by linarith
    exact ⟨z, hz, by exact_mod_cast h1, by exact_mod_cast h3⟩
  choose x hx h1 h4 using fun i : Fin (m + 1) ↦ hb' (.inr i)
  refine even_of_alternating (fun i ↦ 3 ≤ |x i|) fun i ↦ ?_
  have hf := (hR (m + 1) fun i ↦ piece (d i)).1 φ hφ (i + 1)
  have hs : (finRotate (m + 1)).symm (i + 1) = i := by
    rw [Equiv.symm_apply_eq, finRotate_apply]
  rw [hs, hx i, hx (i + 1)] at hf
  have := hO (d (i + 1)) (x i) (x (i + 1)) _ hf (fun e ↦ hb' (.inl ⟨i + 1, e⟩))
    (h1 _) (h4 _) (h1 _) (h4 _)
  change 3 ≤ |x (i + 1)| ↔ ¬ 3 ≤ |x i|
  omega

/-- Proposition 3.6 (ii), (iii). -/
theorem ringFlowNumber : RingFlowStatement → IntegerObstructionStatement →
    IntegerFlowStatement → RingFlowNumberStatement := by
  intro hR hO hF k d hk
  refine ⟨(exists_flow hR hF d hk).2, fun ho ↦ ⟨(exists_flow hR hF d hk).1, ?_⟩⟩
  intro N hN
  by_contra hlt
  exact Nat.not_even_iff_odd.2 ho
    (even_of_hasNZFlow hR hO d hk N (by omega) hN)

end RingNum
end SignedFlowSix
end GraphPuzzles
