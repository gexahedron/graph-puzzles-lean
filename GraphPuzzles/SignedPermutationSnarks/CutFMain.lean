module

public import GraphPuzzles.SignedPermutationSnarks.StatementsInduction
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# The cut form of the model display (Lemma 2.1) and flow-admissibility (Section 2.3)

* `cutFormStatement`: switching at the positions preceded by an odd number of negative edges
  of their rim gives the cut form, and the closing edges get the signs of the rims.
* `modelAdmissibleStatement`: a flow-admissible signature in cut form has no ratio class with
  exactly one label (both rims positive) and not exactly one break (rims of opposite signs).
  In each excluded case a switching leaves exactly one negative edge.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace CutF

open LoopMultigraph SignedFlowSix RemovableCircuits

variable {n : ℕ}

theorem finRotate_val (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ m => rw [finRotate_apply, Fin.val_add]; simp

/-! ### The cut form -/

/-- The parity of the number of `true` values among `f 0, …, f (k - 1)`. -/
def par (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => xor (par f k) (f k)

theorem par_iff (f : ℕ → Bool) (k : ℕ) :
    par f k = true ↔ Odd (∑ j ∈ Finset.range k, if f j = true then 1 else 0) := by
  induction k with
  | zero => simp [par]
  | succ k ih =>
    rw [Finset.sum_range_succ, par]
    cases h : f k
    · simpa using ih
    · simp only [Bool.xor_true, Bool.not_eq_true', ↓reduceIte, Nat.odd_add_one, ← ih,
        Bool.not_eq_true]

/-- The signs along the rim `b`, continued by `false`. -/
def rimFun (neg : (Bool × Fin n) ⊕ Fin n → Bool) (b : Bool) (k : ℕ) : Bool :=
  if h : k < n then neg (.inl (b, ⟨k, h⟩)) else false

theorem rimFun_val (neg : (Bool × Fin n) ⊕ Fin n → Bool) (b : Bool) (i : Fin n) :
    rimFun neg b i.val = neg (.inl (b, i)) := by
  simp [rimFun]

theorem par_rim (neg : (Bool × Fin n) ⊕ Fin n → Bool) (b : Bool) :
    par (rimFun neg b) n = true ↔ RimNeg neg b := by
  rw [par_iff, RimNeg, Finset.card_filter,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ if rimFun neg b j = true then 1 else 0) n]
  simp only [rimFun_val]

theorem cutFormStatement : CutFormStatement := by
  intro n π neg hn
  let X : Bool × Fin n → Bool := fun v ↦ par (rimFun neg v.1) v.2.val
  have key : ∀ (b : Bool) (i : Fin n), ((model π neg).switch X).neg (.inl (b, i)) =
      xor (neg (.inl (b, i)))
        (xor (par (rimFun neg b) i.val) (par (rimFun neg b) ((i.val + 1) % n))) := by
    intro b i
    rw [← finRotate_val]
    rfl
  refine ⟨X, ?_, ?_⟩
  · intro b i hi
    rw [key, Nat.mod_eq_of_lt hi, par, rimFun_val]
    cases neg (.inl (b, i)) <;> cases par (rimFun neg b) i.val <;> rfl
  · intro b
    have hlast : ∀ i : Fin n, i.val + 1 = n →
        ((model π neg).switch X).neg (.inl (b, i)) = par (rimFun neg b) n := by
      intro i hi
      have h2 : par (rimFun neg b) n = par (rimFun neg b) (i.val + 1) := by rw [hi]
      rw [par, rimFun_val] at h2
      rw [key, h2, hi, Nat.mod_self, par]
      cases neg (.inl (b, i)) <;> cases par (rimFun neg b) i.val <;> rfl
    rw [← par_rim]
    unfold closingSign
    constructor
    · intro h
      split_ifs at h with h1
      · obtain ⟨i, hi, h1⟩ := h1
        rw [← hlast i hi]; exact h1
      · exact absurd h (by decide)
    · intro h
      have h1 : ∃ i : Fin n, i.val + 1 = n ∧
          ((model π neg).switch X).neg (.inl (b, i)) = true :=
        ⟨⟨n - 1, by omega⟩, by simp only; omega, by rw [hlast _ (by simp only; omega)]; exact h⟩
      simp only [h1, ↓reduceIte]

/-! ### Flow-admissible signatures -/

/-- A flow-admissible signed graph has no switching with exactly one negative edge. -/
theorem no_single (hIso : IsoFlowStatement) (hOne : OneNegativeStatement) (S : SG)
    (hS : S.FlowAdmissible) (X : S.V → Bool) (e₀ : S.E)
    (h : ∀ e, xor (S.neg e) (xor (X (S.graph.endAt e 0)) (X (S.graph.endAt e 1))) = true ↔
      e = e₀) : False := by
  have hsw : SwitchIso S (S.switch X) :=
    ⟨X, ⟨Equiv.refl _, Equiv.refl _, fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩
  obtain ⟨k, hk⟩ := hS
  exact hOne (S.switch X) ⟨e₀, h⟩ ⟨k, ((hIso _ _ hsw).2.1 k).mp hk⟩

theorem closing_pos {neg : (Bool × Fin n) ⊕ Fin n → Bool} {b : Bool} (hc : InCutForm neg)
    (h : closingSign neg b = 1) (i : Fin n) : neg (.inl (b, i)) = false := by
  by_cases hi : i.val + 1 < n
  · exact hc b i hi
  · unfold closingSign at h
    split_ifs at h with h1
    · exact absurd h (by decide)
    · by_contra h2
      exact h1 ⟨i, by omega, by simpa using h2⟩

theorem closing_neg {neg : (Bool × Fin n) ⊕ Fin n → Bool} {b : Bool} (hc : InCutForm neg)
    (h : closingSign neg b = -1) (i : Fin n) :
    neg (.inl (b, i)) = decide (i.val + 1 = n) := by
  by_cases hi : i.val + 1 < n
  · rw [hc b i hi]; symm; simp; omega
  · unfold closingSign at h
    split_ifs at h with h1
    · obtain ⟨j, hj, h1⟩ := h1
      have : i = j := Fin.ext (by omega)
      subst this
      simp [h1, hj]
    · exact absurd h (by decide)

theorem ratio_iff (π : Equiv.Perm (Fin n)) (neg : (Bool × Fin n) ⊕ Fin n → Bool)
    (i j : Fin n) :
    (modelStrip π neg).ρ i = (modelStrip π neg).ρ j ↔ neg (.inr i) = neg (.inr j) := by
  simp only [modelStrip]
  cases neg (.inr i) <;> cases neg (.inr j) <;> decide

/-- Exactly one break: the breaks of a strip whose second row is `g 0, …, g (n - 1)`. -/
theorem single_break (T : Strip (Fin n)) (hlen : T.len = n) (g : Fin n → Fin n)
    (hg : ∀ k : Fin n, T.β[k.val]? = some (g k)) (h : T.breaks = 1) :
    ∃ k₀ : Fin n, ∀ k : Fin n,
      (if k.val + 1 = n then T.ρ (g k) = T.ρ (g (finRotate n k))
        else T.ρ (g k) ≠ T.ρ (g (finRotate n k))) ↔ k = k₀ := by
  classical
  have hb : ∀ k : Fin n, T.IsBreakAt k.val ↔
      (if k.val + 1 = n then T.ρ (g k) = T.ρ (g (finRotate n k))
        else T.ρ (g k) ≠ T.ρ (g (finRotate n k))) := by
    intro k
    unfold Strip.IsBreakAt
    rw [hlen, ← finRotate_val, hg, hg]
    constructor
    · rintro ⟨i, i', h1, h2, h3⟩
      cases h1; cases h2; exact h3
    · intro h3
      exact ⟨_, _, rfl, rfl, h3⟩
  unfold Strip.breaks at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hm : ∀ k, (k < n ∧ T.IsBreakAt k) ↔ k = a := by
    intro k
    have := Finset.ext_iff.mp ha k
    simpa [hlen] using this
  refine ⟨⟨a, ((hm a).mpr rfl).1⟩, fun k ↦ ?_⟩
  rw [← hb, Fin.ext_iff, ← hm]
  exact ⟨fun h ↦ ⟨k.isLt, h⟩, fun h ↦ h.2⟩

/-- The sign of a rim edge after the switching at the ends of the negative spokes. -/
theorem break_sign (a b : Bool) (p : Prop) [Decidable p] :
    xor (decide p) (xor a b) = true ↔ if p then a = b else a ≠ b := by
  by_cases h : p <;> cases a <;> cases b <;> simp [h]

theorem modelAdmissibleStatement (hIso : IsoFlowStatement) (hOne : OneNegativeStatement) :
    ModelAdmissibleStatement := by
  intro n π neg _ hc hadm
  have key := no_single hIso hOne (model π neg) hadm
  refine ⟨fun hA hB τ h ↦ ?_, fun hA hB h ↦ ?_, fun hA hB h ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hm : ∀ i, (modelStrip π neg).ρ i = τ ↔ i = a := by
      intro i
      have := Finset.ext_iff.mp ha i
      simpa [Strip.ratioClass, Strip.labels, modelStrip] using this
    have hrim : ∀ b i, neg (.inl (b, i)) = false := by
      intro b i
      cases b
      · exact closing_pos hc hA i
      · exact closing_pos hc hB i
    rcases Int.units_eq_one_or τ with rfl | rfl
    · refine key (fun _ ↦ false) (.inr a) ?_
      rintro (⟨b, i⟩ | i)
      · simp [model, hrim]
      · have h2 : xor (neg (.inr i)) (xor false false) = true ↔ i = a := by
          rw [← hm i]
          simp only [modelStrip]
          cases neg (.inr i) <;> decide
        exact h2.trans Sum.inr_injective.eq_iff.symm
    · refine key (fun v ↦ v.1) (.inr a) ?_
      rintro (⟨b, i⟩ | i)
      · simp [model, permGraph, hrim]
      · have h2 : xor (neg (.inr i)) (xor false true) = true ↔ i = a := by
          rw [← hm i]
          simp only [modelStrip]
          cases neg (.inr i) <;> decide
        exact h2.trans Sum.inr_injective.eq_iff.symm
  · obtain ⟨k₀, hk⟩ := single_break (modelStrip π neg) (by simp [Strip.len, modelStrip])
      π.symm (by intro k; simp [modelStrip]) h
    refine key (fun v ↦ v.1 && neg (.inr (π.symm v.2))) (.inl (true, k₀)) ?_
    rintro (⟨b, i⟩ | i)
    · cases b
      · simp [model, permGraph, closing_pos hc hA]
      · have h1 := hk i
        simp only [ne_eq, ratio_iff] at h1
        have h2 := break_sign (neg (.inr (π.symm i))) (neg (.inr (π.symm (finRotate n i))))
          (i.val + 1 = n)
        rw [← closing_neg hc hB i] at h2
        simpa [model, permGraph] using h2.trans h1
    · simp [model, permGraph]
  · obtain ⟨k₀, hk⟩ := single_break (modelStrip π neg).swap
      (by simp [Strip.len, Strip.swap, modelStrip])
      id (by intro k; simp [Strip.swap, modelStrip]) h
    refine key (fun v ↦ !v.1 && neg (.inr v.2)) (.inl (false, k₀)) ?_
    rintro (⟨b, i⟩ | i)
    · cases b
      · have h1 := hk i
        simp only [ne_eq, Strip.swap, ratio_iff, id] at h1
        have h2 := break_sign (neg (.inr i)) (neg (.inr (finRotate n i))) (i.val + 1 = n)
        rw [← closing_neg hc hA i] at h2
        simpa [model, permGraph] using h2.trans h1
      · simp [model, permGraph, closing_pos hc hB]
    · simp [model, permGraph]

end CutF
end SignedPermutationSnarks
end GraphPuzzles
