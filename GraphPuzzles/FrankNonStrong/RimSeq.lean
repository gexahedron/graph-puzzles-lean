module

public import GraphPuzzles.FrankNonStrong.RimBasic
public import GraphPuzzles.FiveFlowOddness.FactBasic

@[expose] public section

/-!
# A rim from a cyclic sequence of vertices
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

theorem mod_succ_cases {n i : ℕ} (hn : 0 < n) :
    (i % n + 1 < n ∧ (i + 1) % n = i % n + 1) ∨ (i % n = n - 1 ∧ (i + 1) % n = 0) := by
  have h1 := Nat.mod_lt i hn
  by_cases h : i % n + 1 < n
  · refine .inl ⟨h, ?_⟩
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
  · have h2 : i % n + 1 = n := by omega
    refine .inr ⟨by omega, ?_⟩
    rw [← Nat.mod_add_mod, h2, Nat.mod_self]

/-- An edge set whose edges are the steps of a cyclic sequence through all vertices but `a` is a
rim omitting `a`. -/
theorem rim_of_seq (hG : IsSnark G) {n : ℕ} (hn : n + 1 = Fintype.card V) (hodd : Odd n)
    (h5 : 5 ≤ n) {a : V} {F : Finset E} {s : ℕ → V}
    (himg : (Finset.range n).image s = Finset.univ.erase a)
    (hstep : ∀ i, i + 1 < n → ∃ e ∈ F, G.Joins e (s i) (s (i + 1)))
    (hclose : ∃ e ∈ F, G.Joins e (s (n - 1)) (s 0))
    (hedge : ∀ e ∈ F, (∃ i, i + 1 < n ∧ G.Joins e (s i) (s (i + 1))) ∨
      G.Joins e (s (n - 1)) (s 0)) : Ctx G a F (fun i ↦ s (i % n)) n := by
  have hs := hG.simple
  have h0 : 0 < n := by omega
  have hc : (Finset.univ.erase a).card = n := by rw [erase_card]; omega
  have hinj : ∀ i < n, ∀ j < n, s i = s j → i = j := by
    have h1 : Set.InjOn s (Finset.range n) := by
      rw [← Finset.card_image_iff, himg, hc, Finset.card_range]
    exact fun i hi j hj hij ↦ h1 (by simpa using hi) (by simpa using hj) hij
  have hne : ∀ i < n, s i ≠ a := fun i hi ↦ by
    have h1 : s i ∈ Finset.univ.erase a := himg ▸ Finset.mem_image_of_mem _ (by simpa using hi)
    exact Finset.ne_of_mem_erase h1
  have hsurj : ∀ x, x ≠ a → ∃ i < n, s i = x := fun x hx ↦ by
    have h1 : x ∈ Finset.univ.erase a := by simp [hx]
    rw [← himg] at h1
    simpa using h1
  -- the steps of the periodic sequence
  have hst : ∀ i, ∃ e ∈ F, G.Joins e (s (i % n)) (s ((i + 1) % n)) := by
    intro i
    rcases mod_succ_cases (i := i) h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact hstep _ h1
    · rw [h1, h2]; exact hclose
  have hed : ∀ e ∈ F, ∃ i < n, G.Joins e (s i) (s ((i + 1) % n)) := by
    intro e he
    rcases hedge e he with ⟨i, hi, h⟩ | h
    · exact ⟨i, by omega, by rwa [Nat.mod_eq_of_lt hi]⟩
    · exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel h0, Nat.mod_self]⟩
  have hzero : ∀ e ∈ F, ¬ AtVertex G e a := by
    intro e he hea
    obtain ⟨i, hi, h⟩ := hed e he
    rcases (at_joins h).1 hea with h1 | h1
    · exact hne i hi h1.symm
    · exact hne _ (Nat.mod_lt _ h0) h1.symm
  have htwo : ∀ v, v ≠ a → G.degreeIn F v = 2 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := hsurj v hv
    obtain ⟨f, hf, hfj⟩ := hst i
    obtain ⟨g, hg, hgj⟩ := hst (i + (n - 1))
    rw [Nat.mod_eq_of_lt hi] at hfj
    rw [show i + (n - 1) + 1 = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at hgj
    have hi1 : ∀ k < n, (k + 1) % n = i → k = (i + (n - 1)) % n := by
      intro k hk h
      have h2 : k + 1 ≡ i + (n - 1) + 1 [MOD n] := by
        unfold Nat.ModEq
        rw [h, show i + (n - 1) + 1 = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have h3 := Nat.ModEq.add_right_cancel' 1 h2
      unfold Nat.ModEq at h3
      rwa [Nat.mod_eq_of_lt hk] at h3
    have hfg : f ≠ g := by
      rintro rfl
      have h1 := joins_right hs hfj (joins_symm hgj)
      have h2 := hinj _ (Nat.mod_lt _ h0) _ (Nat.mod_lt _ h0) h1
      have h3 := Nat.ModEq.add_left_cancel' i (h2 : i + 1 ≡ i + (n - 1) [MOD n])
      unfold Nat.ModEq at h3
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      omega
    rw [degIn_eq hs, Finset.card_eq_two]
    refine ⟨f, g, hfg, ?_⟩
    ext e
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hev⟩
      obtain ⟨k, hk, h⟩ := hed e he
      rcases (at_joins h).1 hev with h1 | h1
      · have := hinj _ hi _ hk h1
        subst this
        exact .inl (joins_inj hs h hfj)
      · have h2 := hinj _ hi _ (Nat.mod_lt _ h0) h1
        have h3 := hi1 k hk h2.symm
        rw [← h2, h3] at h
        exact .inr (joins_inj hs h hgj)
    · rintro (rfl | rfl)
      · exact ⟨hf, at_iff.2 ⟨_, hfj⟩⟩
      · exact ⟨hg, at_iff.2 ⟨_, joins_symm hgj⟩⟩
  have hcon : ∀ i, FConn G F (s (0 % n)) (s (i % n)) := by
    intro i
    induction i with
    | zero => exact .refl
    | succ i ih =>
      obtain ⟨e, he, h⟩ := hst i
      exact ih.tail ⟨e, he, h⟩
  have hca : comp G F a = {a} := by
    ext x
    rw [Iso.mem_comp, Finset.mem_singleton]
    constructor
    · intro h
      rcases Relation.ReflTransGen.cases_head h with h | ⟨y, ⟨e, he, h⟩, -⟩
      · exact h.symm
      · exact absurd (at_iff.2 ⟨_, h⟩) (hzero e he)
    · rintro rfl
      exact .refl
  have hcx : ∀ x, x ≠ a → comp G F x = Finset.univ.erase a := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := hsurj x hx
    ext y
    rw [Iso.mem_comp, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, Finset.mem_univ y⟩
      rintro rfl
      have h1 : s i ∈ comp G F y := Iso.mem_comp.2 (Iso.FConn.symm h)
      rw [hca, Finset.mem_singleton] at h1
      exact hx h1
    · rintro ⟨hy, -⟩
      obtain ⟨j, hj, rfl⟩ := hsurj y hy
      have h1 := hcon i
      have h2 := hcon j
      rw [Nat.mod_eq_of_lt hi] at h1
      rw [Nat.mod_eq_of_lt hj] at h2
      exact (Iso.FConn.symm h1).trans h2
  refine ⟨hG, ⟨?_, htwo, ?_⟩, ⟨?_, ?_, hst⟩, hn, hodd, h5, ?_⟩
  · rw [degIn_eq hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e he ↦ hzero e he
  · ext K
    rw [Fact.mem_comps, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x = a
      · subst hx; exact .inl hca
      · exact .inr (hcx x hx)
    · rintro (rfl | rfl)
      · exact ⟨a, hca⟩
      · exact ⟨s 0, hcx _ (hne 0 h0)⟩
  · rw [hc, ← himg]
    refine Finset.image_congr fun i hi ↦ ?_
    have hi' : i < n := by simpa using hi
    simp only [Nat.mod_eq_of_lt hi']
  · intro i
    simp only [hc, Nat.add_mod_right]
  · intro i j
    exact ⟨fun h ↦ hinj _ (Nat.mod_lt _ h0) _ (Nat.mod_lt _ h0) h, fun h ↦ congrArg s h⟩

/-- The ranks of the anchors are determined by the reading. -/
theorem ranks_unique {w : V} {n : ℕ} {r : ℕ → V} {β γ β' γ' : ℕ} (h : AnchorRanks G w n r β γ)
    (h' : AnchorRanks G w n r β' γ') : β = β' ∧ γ = γ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  have a1 := (h4' β (by omega)).1 ((h4 β (by omega)).2 (.inr (.inl rfl)))
  have a2 := (h4' γ (by omega)).1 ((h4 γ (by omega)).2 (.inr (.inr rfl)))
  omega

end Rim
end FrankNonStrong
end GraphPuzzles
