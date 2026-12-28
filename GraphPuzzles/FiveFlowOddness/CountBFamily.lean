module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Families of subsets of a set of at most five elements, and linear forms in opposite pairs

`family_trichotomy`: let `P` be a family of subsets of `D`, `|D| ≤ 5`, closed under complement and
intersection. For nonzero values `y` on `D` with total zero, the condition "every member of `P` has
sum zero" never holds, or always holds, or says that one fixed pair of elements is opposite.

`IsLin`: functions of the values on the cut that are a constant plus a sum of coefficients of the
opposite pairs of cut edges.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace CountB

open LoopMultigraph SixFlow

universe u v

section Family

variable {E : Type v} [DecidableEq E]

theorem family_trichotomy (D : Finset E) (hD : D.card ≤ 5) (P : Finset E → Prop)
    (hsub : ∀ A, P A → A ⊆ D) (hcompl : ∀ A, P A → P (D \ A))
    (hinter : ∀ A B, P A → P B → P (A ∩ B)) :
    (∀ y : E → ZMod 5, (∀ e ∈ D, y e ≠ 0) → ∑ e ∈ D, y e = 0 → ¬ ∀ A, P A → ∑ e ∈ A, y e = 0) ∨
    (∀ y : E → ZMod 5, (∀ e ∈ D, y e ≠ 0) → ∑ e ∈ D, y e = 0 → ∀ A, P A → ∑ e ∈ A, y e = 0) ∨
    ∃ p ∈ D, ∃ q ∈ D, p ≠ q ∧ ∀ y : E → ZMod 5, (∀ e ∈ D, y e ≠ 0) → ∑ e ∈ D, y e = 0 →
      ((∀ A, P A → ∑ e ∈ A, y e = 0) ↔ y p + y q = 0) := by
  by_cases h1 : ∃ A, P A ∧ A.card = 1
  · left
    obtain ⟨A, hA, hc⟩ := h1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    intro y hy _ H
    exact hy a (hsub _ hA (Finset.mem_singleton_self a)) (by simpa using H _ hA)
  right
  have h1' : ∀ A, P A → A.card ≠ 1 := fun A hA hc ↦ h1 ⟨A, hA, hc⟩
  by_cases h2 : ∃ A, P A ∧ A.card = 2
  · right
    obtain ⟨A, hA, hc⟩ := h2
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
    have hAD := hsub _ hA
    refine ⟨p, hAD (by simp), q, hAD (by simp), hpq, fun y _ hs ↦ ⟨fun H ↦ ?_, fun H ↦ ?_⟩⟩
    · rw [← Finset.sum_pair hpq]
      exact H _ hA
    have hpair : ∑ e ∈ ({p, q} : Finset E), y e = 0 := by rw [Finset.sum_pair hpq, H]
    have hR : ∑ e ∈ D \ {p, q}, y e = 0 := by
      have := Finset.sum_sdiff (f := y) hAD
      rwa [hpair, add_zero, hs] at this
    have hRc : (D \ {p, q}).card ≤ 3 := by
      rw [Finset.card_sdiff_of_subset hAD, hc]
      omega
    -- members disjoint from the pair
    have key : ∀ B, P B → B ⊆ D \ {p, q} → ∑ e ∈ B, y e = 0 := by
      intro B hB hBR
      have hC : P ((D \ {p, q}) \ B) := by
        have := hinter _ _ (hcompl _ hA) (hcompl _ hB)
        convert this using 1
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hcard := Finset.card_sdiff_add_card_eq_card hBR
      have hb := h1' _ hB
      have hc' := h1' _ hC
      have : B.card = 0 ∨ ((D \ {p, q}) \ B).card = 0 := by omega
      rcases this with h | h
      · rw [Finset.card_eq_zero.1 h, Finset.sum_empty]
      · rw [Finset.Subset.antisymm hBR (Finset.sdiff_eq_empty_iff_subset.1
          (Finset.card_eq_zero.1 h)), hR]
    intro B hB
    have hout : ∑ e ∈ B \ {p, q}, y e = 0 := by
      refine key _ ?_ (Finset.sdiff_subset_sdiff (hsub _ hB) subset_rfl)
      have := hinter _ _ hB (hcompl _ hA)
      convert this using 1
      ext e
      have := @hsub _ hB e
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hin : ∑ e ∈ B ∩ {p, q}, y e = 0 := by
      have hI := h1' _ (hinter _ _ hB hA)
      have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := {p, q}))
      have : (B ∩ {p, q}).card = 0 ∨ ({p, q} : Finset E).card ≤ (B ∩ {p, q}).card := by omega
      rcases this with h | h
      · rw [Finset.card_eq_zero.1 h, Finset.sum_empty]
      · rw [Finset.eq_of_subset_of_card_le Finset.inter_subset_right h, hpair]
    rw [← Finset.sum_inter_add_sum_sdiff B {p, q}, hin, hout, add_zero]
  · left
    intro y _ hs B hB
    have h2' : ∀ A, P A → A.card ≠ 2 := fun A hA hc ↦ h2 ⟨A, hA, hc⟩
    have hcard := Finset.card_sdiff_add_card_eq_card (hsub _ hB)
    have b1 := h1' _ hB
    have b2 := h2' _ hB
    have c1 := h1' _ (hcompl _ hB)
    have c2 := h2' _ (hcompl _ hB)
    have : B.card = 0 ∨ (D \ B).card = 0 := by omega
    rcases this with h | h
    · rw [Finset.card_eq_zero.1 h, Finset.sum_empty]
    · rw [Finset.Subset.antisymm (hsub _ hB) (Finset.sdiff_eq_empty_iff_subset.1
        (Finset.card_eq_zero.1 h)), hs]

end Family

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- On port tuples, `f` is a constant plus a sum of coefficients of the opposite pairs. -/
def IsLin (G : LoopMultigraph V E) (X : Finset V) (f : (E → ZMod 5) → ℤ) : Prop :=
  ∃ (C : ℤ) (b : E → E → ℤ), ∀ x, IsPortTuple G X x →
    f x = C + ∑ p ∈ (ports G X).offDiag.filter
      (fun p ↦ outVal G X x p.1 + outVal G X x p.2 = 0), b p.1 p.2

variable {G : LoopMultigraph V E} {X : Finset V}

omit [DecidableEq E] in
theorem IsLin.congr {f g : (E → ZMod 5) → ℤ} (hf : IsLin G X f)
    (h : ∀ x, IsPortTuple G X x → g x = f x) : IsLin G X g := by
  obtain ⟨C, b, H⟩ := hf
  exact ⟨C, b, fun x hx ↦ by rw [h x hx, H x hx]⟩

omit [DecidableEq E] in
theorem isLin_const (C : ℤ) : IsLin G X fun _ ↦ C :=
  ⟨C, fun _ _ ↦ 0, fun x _ ↦ by simp⟩

omit [DecidableEq E] in
theorem IsLin.sub {f g : (E → ZMod 5) → ℤ} (hf : IsLin G X f) (hg : IsLin G X g) :
    IsLin G X fun x ↦ f x - g x := by
  obtain ⟨C, b, H⟩ := hf
  obtain ⟨C', b', H'⟩ := hg
  refine ⟨C - C', fun p q ↦ b p q - b' p q, fun x hx ↦ ?_⟩
  beta_reduce
  rw [H x hx, H' x hx, Finset.sum_sub_distrib]
  ring

/-- A multiple of the indicator that one fixed pair is opposite. -/
theorem isLin_pair {p q : E} (hp : p ∈ ports G X) (hq : q ∈ ports G X) (hpq : p ≠ q) (c : ℤ) :
    IsLin G X fun x ↦ if outVal G X x p + outVal G X x q = 0 then c else 0 := by
  refine ⟨0, fun a b ↦ if (a, b) = (p, q) then c else 0, fun x _ ↦ ?_⟩
  rw [zero_add]
  simp only [Prod.mk.eta]
  rw [Finset.sum_ite_eq']
  simp [hp, hq, hpq]

end CountB
end FiveFlowOddness
end GraphPuzzles
