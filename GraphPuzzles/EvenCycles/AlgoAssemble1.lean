module

public import GraphPuzzles.EvenCycles.AlgoRec3

@[expose] public section

/-!
# Theorem 1.3, assembly I: monotonicity of the step specifications

The case steps of the recursion of §7 (`AlgoRec3.Steps`) are verified separately, each
with its own constants `C, k` in the local bound `C (μ + nm + 1)ᵏ`. `StepsOK S C k` needs one
common pair. Since `μ + nm + 1 ≥ 1`, a bound `C (μ + nm + 1)ᵏ` implies every bound
`C' (μ + nm + 1)^k'` with `C ≤ C'`, `k ≤ k'`; so every specification is monotone in its
constants:

* `StepAt.mono`, `StepOK.mono` — one step (`AlgoRec1`), via `StepAt.transfer` with `e = 0`;
* `Assemble.Not3ECOK` — the shape of the field `not3EC` of `StepsOK`, and `Not3ECOK.mono`;
* `CycleSpec.mono` — the specification of Lemma 7.1 (`AlgoRec3.CycleSpec`);
* `StepsOK.mono` — the whole record.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles Timed

/-- The local bound is monotone in its constants (the base is at least `1`). -/
theorem bound_mono {X C k C' k' : ℕ} (hX : 1 ≤ X) (hC : C ≤ C') (hk : k ≤ k') :
    C * X ^ k ≤ C' * X ^ k' :=
  Nat.mul_le_mul hC (Nat.pow_le_pow_right hX hk)

section Generic

variable {ι ω : Type} {μ nm : ι → ℕ} {Valid : ι → Prop} {Good : ι → ω → Prop}

/-- **Monotonicity of the specification of one step at one instance.** -/
theorem StepAt.mono {step : (ι → Timed ω) → ι → Timed ω} {C k C' k' : ℕ} {x : ι}
    (h : StepAt μ nm Valid Good step C k x) (hC : C ≤ C') (hk : k ≤ k') :
    StepAt μ nm Valid Good step C' k' x :=
  h.transfer 0 (fun _ => rfl) (fun _ => (Nat.zero_add _).symm)
    (by rw [Nat.zero_add]; exact bound_mono (by omega) hC hk)

/-- **Monotonicity of the specification of a step.** -/
theorem StepOK.mono {case : ι → Prop} {step : (ι → Timed ω) → ι → Timed ω} {C k C' k' : ℕ}
    (h : StepOK μ nm Valid Good case step C k) (hC : C ≤ C') (hk : k ≤ k') :
    StepOK μ nm Valid Good case step C' k' :=
  fun x hx hc => (h x hx hc).mono hC hk

end Generic

/-- **Monotonicity of the specification of Lemma 7.1.** -/
theorem CycleSpec.mono {cyc : Inst → Timed (List ℕ)} {C k C' k' : ℕ} (h : CycleSpec cyc C k)
    (hC : C ≤ C') (hk : k ≤ k') : CycleSpec cyc C' k' := by
  intro I hF hcub h3 hs hn
  obtain ⟨h1, h2⟩ := h I hF hcub h3 hs hn
  exact ⟨h1, h2.trans (bound_mono (by omega) hC hk)⟩

namespace Assemble

/-- **The specification of the `3`-edge-connectivity test** (the field `not3EC` of
`StepsOK`): on a valid cubic instance the test answers whether the frame is not
`3`-edge-connected, at cost `≤ C (μ + nm + 1)ᵏ`. -/
def Not3ECOK (t : Inst → Timed Bool) (C k : ℕ) : Prop :=
  ∀ I, ValidI I → (frameI I).Cubic →
    ((t I).val = true ↔ ¬ (frameI I).ThreeEC) ∧ (t I).cost ≤ C * (μI I + nmI I + 1) ^ k

/-- **Monotonicity of the specification of the test.** -/
theorem Not3ECOK.mono {t : Inst → Timed Bool} {C k C' k' : ℕ} (h : Not3ECOK t C k)
    (hC : C ≤ C') (hk : k ≤ k') : Not3ECOK t C' k' := by
  intro I hI hcub
  obtain ⟨h1, h2⟩ := h I hI hcub
  exact ⟨h1, h2.trans (bound_mono (by omega) hC hk)⟩

/-- The field `not3EC` of `StepsOK S C k` is `Not3ECOK S.not3EC C k`. -/
theorem not3ECOK_of_stepsOK {S : Steps} {C k : ℕ} (h : StepsOK S C k) : Not3ECOK S.not3EC C k :=
  h.not3EC

end Assemble

/-- **Monotonicity of the specifications of all steps.** -/
theorem StepsOK.mono {S : Steps} {C k C' k' : ℕ} (h : StepsOK S C k) (hC : C ≤ C')
    (hk : k ≤ k') : StepsOK S C' k' where
  supp := h.supp.mono hC hk
  cut := h.cut.mono hC hk
  allMk := h.allMk.mono hC hk
  red := h.red.mono hC hk
  theta := h.theta.mono hC hk
  cap := h.cap.mono hC hk
  not3EC := (Assemble.not3ECOK_of_stepsOK h).mono hC hk

end GraphPuzzles.EvenCycles.Algo
