module

public import GraphPuzzles.EvenCycles.AlgoCost

@[expose] public section

/-!
# Theorem 1.3, the recursion skeleton

The algorithm of Theorem 1.3 (paper, §7, proof of `thm:algo`) is recursive. Here it is
written in *open recursion*: a step `step : (ι → Timed ω) → ι → Timed ω` receives the
recursive solver `rec` as its first argument and calls it on the sub-instances it produces;
`solveG step dflt f` ties the knot with explicit fuel `f` and charges one step per call.

`StepOK` is the specification of a step under a case condition: for every valid instance `x`
in the case there is a list `subs` of valid sub-instances, each of smaller measure `μ`, with
measures adding up to at most `μ x`, at most `μ x` of them, and with names (`nm`, an upper
bound of all numbers occurring in the instance) at most `4` larger, such that for *every*
`rec` that solves the sub-instances, the step solves `x` at a local cost
`≤ C (μ x + nm x + 1)ᵏ` plus the costs of the calls `rec y`, `y ∈ subs`.
Because `rec` is arbitrary, the cost clause forces the step to call `rec` only on `subs`
(each at most as often as it occurs there).

`solveG_spec`: if a step satisfies `StepOK` unconditionally, then with fuel `> μ x` the
solver solves `x`, and its cost is at most `(C Aᵏ + 1) (μ x + 1)²` for any
`A ≥ nm x + 5 μ x + 1`. This is the counting argument at the end of §7: the depth is at most
`μ x`, and the number of calls is at most `(μ x + 1)²` (the measures of the sub-instances of a
call are smaller and add up to at most the measure of the call). The names grow by at most
`4` per level, so all numbers occurring in all calls are at most `nm x + 4 μ x`: they stay
polynomially bounded, as the cost model requires of indices.
-/

namespace GraphPuzzles.EvenCycles.Algo

open Timed

section Generic

variable {ι ω : Type} (μ nm : ι → ℕ) (Valid : ι → Prop) (Good : ι → ω → Prop)

/-- **Specification of one recursive step at the instance `x`.** -/
def StepAt (step : (ι → Timed ω) → ι → Timed ω) (C k : ℕ) (x : ι) : Prop :=
  ∃ subs : List ι,
    (∀ y ∈ subs, Valid y ∧ μ y < μ x ∧ nm y ≤ nm x + 4) ∧
    (subs.map μ).sum ≤ μ x ∧ subs.length ≤ μ x ∧
    ∀ rec : ι → Timed ω, (∀ y ∈ subs, Good y (rec y).val) →
      Good x (step rec x).val ∧
      (step rec x).cost ≤ C * (μ x + nm x + 1) ^ k + (subs.map fun y => (rec y).cost).sum

/-- **Specification of one recursive step** under a case condition `case`. -/
def StepOK (case : ι → Prop) (step : (ι → Timed ω) → ι → Timed ω) (C k : ℕ) : Prop :=
  ∀ x, Valid x → case x → StepAt μ nm Valid Good step C k x

variable {μ nm Valid Good} in
/-- A program that runs `step` after `e` extra steps (and returns its value) meets the
specification of `step` with a larger local bound. -/
theorem StepAt.transfer {step step' : (ι → Timed ω) → ι → Timed ω} {C k C' k' : ℕ} {x : ι}
    (h : StepAt μ nm Valid Good step C k x) (e : ℕ)
    (hv : ∀ rec, (step' rec x).val = (step rec x).val)
    (hc : ∀ rec, (step' rec x).cost = e + (step rec x).cost)
    (hb : e + C * (μ x + nm x + 1) ^ k ≤ C' * (μ x + nm x + 1) ^ k') :
    StepAt μ nm Valid Good step' C' k' x := by
  obtain ⟨subs, h1, h2, h3, h4⟩ := h
  refine ⟨subs, h1, h2, h3, fun rec hrec => ?_⟩
  obtain ⟨hg, hcost⟩ := h4 rec hrec
  refine ⟨by rw [hv]; exact hg, ?_⟩
  rw [hc]
  omega

/-- **The recursive solver**: fuel `f`, one step charged per call. -/
def solveG (step : (ι → Timed ω) → ι → Timed ω) (dflt : ω) : ℕ → ι → Timed ω
  | 0, _ => pure dflt
  | f + 1, x => tick 1 *> step (solveG step dflt f) x

theorem solveG_succ (step : (ι → Timed ω) → ι → Timed ω) (dflt : ω) (f : ℕ) (x : ι) :
    (solveG step dflt (f + 1) x).val = (step (solveG step dflt f) x).val ∧
      (solveG step dflt (f + 1) x).cost = 1 + (step (solveG step dflt f) x).cost := ⟨rfl, rfl⟩

/-- The counting inequality: `∑ (zᵢ + 1)² + 1 ≤ (a + 1)²` when every `zᵢ < a`,
`∑ zᵢ ≤ a` and there are at most `a` terms. -/
theorem sum_sq_succ_le (L : List ℕ) (a : ℕ) (h1 : ∀ z ∈ L, z + 1 ≤ a) (h2 : L.sum ≤ a)
    (h3 : L.length ≤ a) : (L.map fun z => (z + 1) ^ 2).sum + 1 ≤ (a + 1) ^ 2 := by
  have key : ∀ L : List ℕ, (∀ z ∈ L, z + 1 ≤ a) →
      (L.map fun z => (z + 1) ^ 2).sum ≤ (a + 1) * L.sum + L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons z L ih =>
      have hz := hL z (by simp)
      have ih' := ih (fun w hw => hL w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have : (z + 1) ^ 2 ≤ (a + 1) * z + 1 := by nlinarith
      nlinarith
  have := key L h1
  nlinarith

theorem sum_map_le_of_le {α : Type} (L : List α) (f g : α → ℕ) (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum_map_mul {α : Type} (L : List α) (Q : ℕ) (g : α → ℕ) :
    (L.map fun a => Q * g a).sum = Q * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.sum_cons, ih, Nat.mul_add]

/-- **Correctness and cost of the recursive solver.** -/
theorem solveG_spec {step : (ι → Timed ω) → ι → Timed ω} {C k : ℕ}
    (hstep : StepOK μ nm Valid Good (fun _ => True) step C k) (dflt : ω) :
    ∀ f x, Valid x → μ x < f → ∀ A, nm x + 5 * μ x + 1 ≤ A →
      Good x (solveG step dflt f x).val ∧
        (solveG step dflt f x).cost ≤ (C * A ^ k + 1) * (μ x + 1) ^ 2 := by
  intro f
  induction f with
  | zero => intro x _ h; omega
  | succ f ih =>
    intro x hx hf A hA
    obtain ⟨subs, hsub, hsum, hlen, hrec⟩ := hstep x hx trivial
    have hsubs : ∀ y ∈ subs, Good y (solveG step dflt f y).val ∧
        (solveG step dflt f y).cost ≤ (C * A ^ k + 1) * (μ y + 1) ^ 2 := by
      intro y hy
      obtain ⟨hyv, hyμ, hynm⟩ := hsub y hy
      exact ih y hyv (by omega) A (by omega)
    obtain ⟨hgood, hcost⟩ := hrec (solveG step dflt f) fun y hy => (hsubs y hy).1
    refine ⟨hgood, ?_⟩
    rw [(solveG_succ step dflt f x).2]
    have hloc : C * (μ x + nm x + 1) ^ k ≤ C * A ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hcalls : (subs.map fun y => (solveG step dflt f y).cost).sum ≤
        (C * A ^ k + 1) * ((subs.map μ).map fun z => (z + 1) ^ 2).sum := by
      rw [List.map_map, ← sum_map_mul]
      exact sum_map_le_of_le _ _ _ fun y hy => (hsubs y hy).2
    have hcount := sum_sq_succ_le (subs.map μ) (μ x)
      (by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact (hsub y hy).2.1)
      hsum (by simpa using hlen)
    have hQ : (C * A ^ k + 1) * (((subs.map μ).map fun z => (z + 1) ^ 2).sum + 1) ≤
        (C * A ^ k + 1) * (μ x + 1) ^ 2 := Nat.mul_le_mul_left _ hcount
    nlinarith

end Generic

end GraphPuzzles.EvenCycles.Algo
