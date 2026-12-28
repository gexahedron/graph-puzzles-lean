module

public import GraphPuzzles.FiveFlowOddness.FrameBasic

@[expose] public section

/-!
# The alternate vertices on the orbits of a permutation

For a base point on every orbit, take the vertices at even positions whose successor is not the
base point. Then the edges leaving these vertices form a matching which misses exactly the
predecessor of the base point, if anything.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Frame

open LoopMultigraph SixFlow

universe u v

/-- The alternate points of a permutation with a base point `c a` on the orbit of each `a`. -/
theorem exists_alternate {V : Type u} [Finite V] (s : Equiv.Perm V) (c : V → V)
    (hc : ∀ a, s.SameCycle (c a) a) (hconst : ∀ a, c (s a) = c a) :
    ∃ A : Set V, (∀ a ∈ A, s a ∉ A) ∧ (∀ a ∈ A, s a ≠ a) ∧
      ∀ a, s a ∉ A → a ∉ A → s a = s⁻¹ (c a) := by
  classical
  have hex : ∀ a, ∃ n : ℕ, (s ^ n) (c a) = a := fun a ↦ (hc a).exists_nat_pow_eq
  let p : V → ℕ := fun a ↦ Nat.find (hex a)
  have hp : ∀ a, (s ^ p a) (c a) = a := fun a ↦ Nat.find_spec (hex a)
  have hstep : ∀ a, s a ≠ c a → p (s a) = p a + 1 := by
    intro a ha
    refine (Nat.find_eq_iff _).2 ⟨?_, ?_⟩
    · rw [hconst, pow_succ', Equiv.Perm.mul_apply, hp]
    · intro m hm hm'
      rw [hconst] at hm'
      cases m with
      | zero => exact ha hm'.symm
      | succ m =>
        rw [pow_succ', Equiv.Perm.mul_apply] at hm'
        exact Nat.find_min (hex a) (show m < p a by omega) (s.injective hm')
  have hbase : ∀ a, a = c a → p a = 0 := fun a ha ↦ (Nat.find_eq_zero _).2 ha.symm
  refine ⟨{a | Even (p a) ∧ s a ≠ c a}, ?_, ?_, ?_⟩
  · rintro a ⟨h1, h2⟩ ⟨h3, -⟩
    rw [hstep a h2] at h3
    exact (Nat.not_even_iff_odd.2 h1.add_one) h3
  · rintro a ⟨-, h2⟩ h3
    obtain ⟨n, hn⟩ := hex a
    have hfix : ∀ n : ℕ, (s ^ n) a = a := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h3]
    exact h2 (h3.trans ((s ^ n).injective ((hfix n).trans hn.symm)))
  · intro a h1 h2
    rw [Equiv.Perm.eq_inv_iff_eq]
    by_contra h3
    have h4 : ¬ Even (p (s a)) := fun h ↦ h1 ⟨h, by rwa [hconst]⟩
    by_cases h5 : s a = c a
    · exact h4 (by rw [hbase (s a) (by rw [hconst, h5])]; exact Even.zero)
    · refine h2 ⟨?_, h5⟩
      rw [hstep a h5, Nat.even_add_one, not_not] at h4
      exact h4

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {F : Finset E} {t h : E → V} {s : Equiv.Perm V}

omit [DecidableEq E] in
/-- For any choice of base points there is a frame that misses at most the predecessors of the
base points. -/
theorem exists_frame (D : Dir G F t h s) (hF : ∀ w, G.degreeIn F w = 0 ∨ G.degreeIn F w = 2)
    (c : V → V) (hc : ∀ a, s.SameCycle (c a) a) (hconst : ∀ a b, s.SameCycle a b → c a = c b) :
    ∃ N, IsFrame G F N ∧ ∀ a, G.degreeIn N a = 0 → a = s⁻¹ (c a) := by
  classical
  have hs : ∀ a, s.SameCycle (s a) a := fun a ↦ ⟨-1, by simp⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_alternate s c hc fun a ↦ hconst _ _ (hs a)
  let N := F.filter fun e ↦ t e ∈ A
  have hmem : ∀ e, e ∈ N ↔ e ∈ F ∧ t e ∈ A := fun e ↦ Finset.mem_filter
  have hdeg := degreeIn_eq_tail_head (G := G) D.ends N
  have hedge : ∀ a ∈ A, ∃ e ∈ N, t e = a ∧ h e = s a := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := D.tex a ((hF a).resolve_left fun h0 ↦ hA2 a ha (D.fix a h0))
    exact ⟨e, (hmem e).2 ⟨he, ha⟩, rfl, (D.succ e he).symm⟩
  have hmiss : ∀ a, G.degreeIn N a = 0 → a = s⁻¹ (c a) := by
    intro a ha
    rw [hdeg] at ha
    have h1 : (N.filter fun e ↦ t e = a) = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : (N.filter fun e ↦ h e = a) = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [Finset.filter_eq_empty_iff] at h1 h2
    have happ : s (s⁻¹ a) = a := s.apply_symm_apply a
    have h3 := hA3 (s⁻¹ a) (fun h ↦ by
        rw [happ] at h
        obtain ⟨e, he, h4, -⟩ := hedge a h
        exact h1 he h4)
      (fun h ↦ by
        obtain ⟨e, he, -, h4⟩ := hedge _ h
        exact h2 he (by rw [h4, happ]))
    rw [happ] at h3
    rwa [hconst (s⁻¹ a) a ⟨1, by simp⟩] at h3
  refine ⟨N, ⟨Finset.filter_subset _ _, fun w ↦ ?_, fun a b ha hb hab ↦ ?_⟩, hmiss⟩
  · rw [hdeg]
    have h1 : (N.filter fun e ↦ t e = w).card ≤ 1 := by
      refine Finset.card_le_one.2 fun e he e' he' ↦ ?_
      simp only [Finset.mem_filter, hmem] at he he'
      exact D.tinj e he.1.1 e' he'.1.1 (he.2.trans he'.2.symm)
    have h2 : (N.filter fun e ↦ h e = w).card ≤ 1 := by
      refine Finset.card_le_one.2 fun e he e' he' ↦ ?_
      simp only [Finset.mem_filter, hmem] at he he'
      refine D.tinj e he.1.1 e' he'.1.1 (s.injective ?_)
      rw [D.succ e he.1.1, D.succ e' he'.1.1, he.2, he'.2]
    by_contra h3
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (N.filter fun e ↦ t e = w).card by omega)
    obtain ⟨e', he'⟩ := Finset.card_pos.1 (show 0 < (N.filter fun e ↦ h e = w).card by omega)
    simp only [Finset.mem_filter, hmem] at he he'
    refine hA1 _ he'.1.2 ?_
    rw [D.succ e' he'.1.1, he'.2, ← he.2]
    exact he.1.2
  · rw [hmiss a ha, hmiss b hb, hconst a b (D.sameCycle hab)]

end Frame
end FiveFlowOddness
end GraphPuzzles
