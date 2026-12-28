module

public import GraphPuzzles.FiveFlowOddness.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The arithmetic of four cut edges

Two counts with linear forms and disjoint supports on the nonzero zero-sum 4-tuples over `ZMod 5`
are separated by one pairing of the four indices.
-/

namespace GraphPuzzles
namespace FiveFlowOddness
namespace Arith4

universe v

/-- The linear form in terms of the three pairings of four indices. -/
def Form (C b₁ b₂ b₃ : ℤ) (q₁ q₂ q₃ : Prop) [Decidable q₁] [Decidable q₂] [Decidable q₃] : ℤ :=
  C + (if q₁ then b₁ else 0) + (if q₂ then b₂ else 0) + (if q₃ then b₃ else 0)

section

variable {E : Type v} [DecidableEq E]

theorem isTuple_iff {p₀ p₁ p₂ p₃ : E} (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (y : E → ZMod 5) :
    IsTuple {p₀, p₁, p₂, p₃} y ↔ (y p₀ ≠ 0 ∧ y p₁ ≠ 0 ∧ y p₂ ≠ 0 ∧ y p₃ ≠ 0) ∧
      y p₀ + (y p₁ + (y p₂ + y p₃)) = 0 := by
  simp [IsTuple, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃]

/-- A linear form on four indices has one coefficient for each pairing. -/
theorem exists_form {p₀ p₁ p₂ p₃ : E} (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) {n : (E → ZMod 5) → ℤ}
    (hn : HasLinearForm {p₀, p₁, p₂, p₃} n) :
    ∃ C b₁ b₂ b₃ : ℤ, ∀ y, IsTuple {p₀, p₁, p₂, p₃} y →
      n y = Form C b₁ b₂ b₃ (y p₀ + y p₁ = 0) (y p₀ + y p₂ = 0) (y p₀ + y p₃ = 0) := by
  obtain ⟨C, b, hb⟩ := hn
  refine ⟨C, b p₀ p₁ + b p₁ p₀ + b p₂ p₃ + b p₃ p₂, b p₀ p₂ + b p₂ p₀ + b p₁ p₃ + b p₃ p₁,
    b p₀ p₃ + b p₃ p₀ + b p₁ p₂ + b p₂ p₁, fun y hy ↦ ?_⟩
  have hs := ((isTuple_iff h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ y).1 hy).2
  have e₁ : y p₂ + y p₃ = 0 ↔ y p₀ + y p₁ = 0 :=
    ⟨fun h ↦ by linear_combination hs - h, fun h ↦ by linear_combination hs - h⟩
  have e₂ : y p₁ + y p₃ = 0 ↔ y p₀ + y p₂ = 0 :=
    ⟨fun h ↦ by linear_combination hs - h, fun h ↦ by linear_combination hs - h⟩
  have e₃ : y p₁ + y p₂ = 0 ↔ y p₀ + y p₃ = 0 :=
    ⟨fun h ↦ by linear_combination hs - h, fun h ↦ by linear_combination hs - h⟩
  have ho : ({p₀, p₁, p₂, p₃} : Finset E).offDiag =
      (({p₀, p₁, p₂, p₃} : Finset E) ×ˢ {p₀, p₁, p₂, p₃}).filter fun p ↦ p.1 ≠ p.2 := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, and_assoc]
  rw [hb y hy, ho, Finset.sum_filter, Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃, h₀₁.symm, h₀₂.symm, h₀₃.symm, h₁₂.symm, h₁₃.symm, h₂₃.symm,
    or_self, not_false_eq_true, ne_eq, not_true_eq_false, ite_true, ite_false,
    add_comm (y p₁) (y p₀), add_comm (y p₂) (y p₀), add_comm (y p₃) (y p₀),
    add_comm (y p₂) (y p₁), add_comm (y p₃) (y p₁), add_comm (y p₃) (y p₂), e₁, e₂, e₃, Form]
  split_ifs <;> ring

/-- Prescribed values at four distinct indices. -/
theorem exists_tuple {p₀ p₁ p₂ p₃ : E} (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₀₃ : p₀ ≠ p₃)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) (s₀ s₁ s₂ s₃ : ZMod 5)
    (hs : (s₀ ≠ 0 ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0) ∧ s₀ + (s₁ + (s₂ + s₃)) = 0) :
    ∃ y, IsTuple {p₀, p₁, p₂, p₃} y ∧ y p₀ = s₀ ∧ y p₁ = s₁ ∧ y p₂ = s₂ ∧ y p₃ = s₃ := by
  let y : E → ZMod 5 := fun e ↦ if e = p₀ then s₀ else if e = p₁ then s₁ else
    if e = p₂ then s₂ else s₃
  have y₀ : y p₀ = s₀ := by simp [y]
  have y₁ : y p₁ = s₁ := by simp [y, h₀₁.symm]
  have y₂ : y p₂ = s₂ := by simp [y, h₀₂.symm, h₁₂.symm]
  have y₃ : y p₃ = s₃ := by simp [y, h₀₃.symm, h₁₃.symm, h₂₃.symm]
  refine ⟨y, (isTuple_iff h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ y).2 ?_, y₀, y₁, y₂, y₃⟩
  rw [y₀, y₁, y₂, y₃]
  exact hs

end

/-- Nonnegative counts with disjoint supports. -/
def Ok (m n : ℤ) : Prop := (0 ≤ m ∧ 0 ≤ n) ∧ (m = 0 ∨ n = 0)

/-- If the first constant vanishes and its first coefficient is positive, then the first pairing
separates the two counts. -/
theorem key {C a₁ a₂ a₃ c b₁ b₂ b₃ : ℤ} (hC : C = 0) (h₁ : Ok (C + a₁) (c + b₁))
    (h₂ : Ok (C + a₂) (c + b₂)) (h₃ : Ok (C + a₃) (c + b₃))
    (h₁₂ : Ok (C + a₁ + a₂) (c + b₁ + b₂)) (h₁₃ : Ok (C + a₁ + a₃) (c + b₁ + b₃))
    (hB : 0 < c ∨ 0 < b₁ ∨ 0 < b₂ ∨ 0 < b₃) (h₀ : 0 ≤ c) (ha : 0 < a₁) :
    a₂ = 0 ∧ a₃ = 0 ∧ c + b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by
  unfold Ok at *
  have e₁ : c + b₁ = 0 := by omega
  have e₂ : b₂ = 0 := by omega
  have e₃ : b₃ = 0 := by omega
  have hc : 0 < c := by omega
  refine ⟨?_, ?_, e₁, e₂, e₃⟩ <;> omega

/-- A positive value of a form needs a positive constant or coefficient. -/
theorem pos_of_form {C b₁ b₂ b₃ : ℤ} {q₁ q₂ q₃ : Prop} [Decidable q₁] [Decidable q₂]
    [Decidable q₃] (h : 0 < Form C b₁ b₂ b₃ q₁ q₂ q₃) : 0 < C ∨ 0 < b₁ ∨ 0 < b₂ ∨ 0 < b₃ := by
  unfold Form at h
  split_ifs at h <;> omega

section

variable {E : Type v} [DecidableEq E]

omit [DecidableEq E] in
/-- The case in which the constant of the first count vanishes. -/
theorem separate {p₀ p₁ p₂ p₃ : E} {P : Finset E} {nA nB : (E → ZMod 5) → ℤ}
    {C a₁ a₂ a₃ c b₁ b₂ b₃ : ℤ}
    (hA : ∀ y, IsTuple P y →
      nA y = Form C a₁ a₂ a₃ (y p₀ + y p₁ = 0) (y p₀ + y p₂ = 0) (y p₀ + y p₃ = 0))
    (hB : ∀ y, IsTuple P y →
      nB y = Form c b₁ b₂ b₃ (y p₀ + y p₁ = 0) (y p₀ + y p₂ = 0) (y p₀ + y p₃ = 0))
    (hC : C = 0) (h₀ : 0 ≤ c) (h₁ : Ok (C + a₁) (c + b₁))
    (h₂ : Ok (C + a₂) (c + b₂)) (h₃ : Ok (C + a₃) (c + b₃))
    (h₁₂ : Ok (C + a₁ + a₂) (c + b₁ + b₂)) (h₁₃ : Ok (C + a₁ + a₃) (c + b₁ + b₃))
    (h₂₃ : Ok (C + a₂ + a₃) (c + b₂ + b₃))
    (pA : ∃ y, IsTuple P y ∧ 0 < nA y) (pB : ∃ y, IsTuple P y ∧ 0 < nB y) :
    ∃ b, (b = p₁ ∨ b = p₂ ∨ b = p₃) ∧ Hits P nA p₀ b p₀ b ∧ Avoids P nB p₀ b p₀ b := by
  obtain ⟨y, hy, hpy⟩ := pA
  obtain ⟨z, hz, hpz⟩ := pB
  rw [hA y hy] at hpy
  rw [hB z hz] at hpz
  have qB := pos_of_form hpz
  rcases pos_of_form hpy with h | h | h | h
  · omega
  · obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := key hC h₁ h₂ h₃ h₁₂ h₁₃ qB h₀ h
    refine ⟨p₁, by simp, fun w hw hp ↦ ?_, fun w hw hp ↦ ?_⟩
    · rw [hA w hw] at hp
      by_contra hq
      simp_all [Form]
    · rw [hB w hw] at hp
      rw [and_self]
      intro hq
      simp_all [Form]
  · obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := key hC h₂ h₁ h₃ (by simpa only [add_right_comm] using h₁₂)
      h₂₃ (by tauto) h₀ h
    refine ⟨p₂, by simp, fun w hw hp ↦ ?_, fun w hw hp ↦ ?_⟩
    · rw [hA w hw] at hp
      by_contra hq
      simp_all [Form]
    · rw [hB w hw] at hp
      rw [and_self]
      intro hq
      simp_all [Form]
  · obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := key hC h₃ h₁ h₂ (by simpa only [add_right_comm] using h₁₃)
      (by simpa only [add_right_comm] using h₂₃) (by tauto) h₀ h
    refine ⟨p₃, by simp, fun w hw hp ↦ ?_, fun w hw hp ↦ ?_⟩
    · rw [hA w hw] at hp
      by_contra hq
      simp_all [Form]
    · rw [hB w hw] at hp
      rw [and_self]
      intro hq
      simp_all [Form]

end

theorem Ok.symm {m n : ℤ} (h : Ok m n) : Ok n m := ⟨h.1.symm, h.2.symm⟩

/-- Four cut edges: two counts with disjoint supports are separated by one pairing. -/
theorem arith4Statement : Arith4Statement.{v} := by
  intro E _ P hP nA nB fA fB hnn hdis pA pB
  obtain ⟨p₀, p₁, p₂, p₃, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_four.1 hP
  obtain ⟨C, a₁, a₂, a₃, hA⟩ := exists_form h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ fA
  obtain ⟨c, b₁, b₂, b₃, hB⟩ := exists_form h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ fB
  have test (s₀ s₁ s₂ s₃ : ZMod 5)
      (hs : (s₀ ≠ 0 ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0) ∧ s₀ + (s₁ + (s₂ + s₃)) = 0) :
      Ok (Form C a₁ a₂ a₃ (s₀ + s₁ = 0) (s₀ + s₂ = 0) (s₀ + s₃ = 0))
        (Form c b₁ b₂ b₃ (s₀ + s₁ = 0) (s₀ + s₂ = 0) (s₀ + s₃ = 0)) := by
    obtain ⟨y, hy, rfl, rfl, rfl, rfl⟩ := exists_tuple h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ s₀ s₁ s₂ s₃ hs
    rw [← hA y hy, ← hB y hy]
    exact ⟨hnn y hy, hdis y hy⟩
  have t₀ : Ok C c := by
    simpa [Form, show (1 : ZMod 5) + 1 ≠ 0 by decide, show (1 : ZMod 5) + 2 ≠ 0 by decide]
      using test 1 1 1 2 (by decide)
  have f₁₂ : (1 : ZMod 5) + 2 ≠ 0 := by decide
  have f₁₃ : (1 : ZMod 5) + 3 ≠ 0 := by decide
  have f₁₁ : (1 : ZMod 5) + 1 ≠ 0 := by decide
  have f₁₄ : (1 : ZMod 5) + 4 = 0 := by decide
  have t₁ : Ok (C + a₁) (c + b₁) := by
    simpa [Form, f₁₂, f₁₃, f₁₄] using test 1 4 2 3 (by decide)
  have t₂ : Ok (C + a₂) (c + b₂) := by
    simpa [Form, f₁₂, f₁₃, f₁₄] using test 1 2 4 3 (by decide)
  have t₃ : Ok (C + a₃) (c + b₃) := by
    simpa [Form, f₁₂, f₁₃, f₁₄] using test 1 2 3 4 (by decide)
  have t₁₂ : Ok (C + a₁ + a₂) (c + b₁ + b₂) := by
    simpa [Form, f₁₁, f₁₄] using test 1 4 4 1 (by decide)
  have t₁₃ : Ok (C + a₁ + a₃) (c + b₁ + b₃) := by
    simpa [Form, f₁₁, f₁₄] using test 1 4 1 4 (by decide)
  have t₂₃ : Ok (C + a₂ + a₃) (c + b₂ + b₃) := by
    simpa [Form, f₁₁, f₁₄] using test 1 1 4 4 (by decide)
  have mem {b : E} (hb : b = p₁ ∨ b = p₂ ∨ b = p₃) :
      b ∈ ({p₀, p₁, p₂, p₃} : Finset E) ∧ p₀ ≠ b := by
    rcases hb with rfl | rfl | rfl <;> simp [h₀₁, h₀₂, h₀₃]
  rcases t₀.2 with hC | hc
  · obtain ⟨b, hb, h⟩ := separate hA hB hC t₀.1.2 t₁ t₂ t₃ t₁₂ t₁₃ t₂₃ pA pB
    exact ⟨p₀, b, by simp, (mem hb).1, (mem hb).2, Or.inl h⟩
  · obtain ⟨b, hb, h⟩ := separate hB hA hc t₀.1.1 t₁.symm t₂.symm t₃.symm t₁₂.symm t₁₃.symm
      t₂₃.symm pB pA
    exact ⟨p₀, b, by simp, (mem hb).1, (mem hb).2, Or.inr h⟩

end Arith4
end FiveFlowOddness
end GraphPuzzles
