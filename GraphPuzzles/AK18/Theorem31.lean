module

public import GraphPuzzles.AK18.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Theorem 3.1 of Agol–Krushkal modulo 5, in abstract form

Let `a κ`, `b κ` be the values at `Q = 0` and `Q = 4` (in `ZMod 5`) of the flow polynomials of
the configured graphs of a diagram, and `m κ` the exponents `|E| - n₂`.  The Yamada-type state
sums over a list `L` of crossings are, at `q = -1` and `q = 1`,

* `A(c :: L, κ) = A(L, κ[c ↦ P]) + A(L, κ[c ↦ X]) + A(L, κ[c ↦ Q])`,
* `B(c :: L, κ) = B(L, κ[c ↦ P]) - B(L, κ[c ↦ X]) + B(L, κ[c ↦ Q])`

(up to the global normalisations `(-1)^{|V| - |E|}` of AK18 (3.2), which play no role modulo
squares).  From the golden identity modulo 5 for the planar states, deletion–contraction
`F(X) = F(I) + F(P)` and Tutte's relation `F(I) ≡ 2F(Q) + F(P)` at `Q = 4`, AK18 §3 give
`A(L, κ) = (-1)^{|L|} 3^m B(L, κ)²` (Theorem 3.1 at `q = e^{2πi/5}`, reduced modulo `5`).
With (4.5) (`A` of all crossings is `± F_G(0)`) and (4.7) (`B` vanishes for snarks) this gives
`5 ∣ F_G(0)`.
-/

namespace GraphPuzzles.AK18

open Function

variable {C : Type*} [DecidableEq C]

/-- The state sum at `q = -1`. -/
def stA (a : (C → Cfg) → ZMod 5) : List C → (C → Cfg) → ZMod 5
  | [], κ => a κ
  | c :: L, κ => stA a L (update κ c .P) + stA a L (update κ c .X) + stA a L (update κ c .Q)

/-- The state sum at `q = 1`. -/
def stB (b : (C → Cfg) → ZMod 5) : List C → (C → Cfg) → ZMod 5
  | [], κ => b κ
  | c :: L, κ => stB b L (update κ c .P) - stB b L (update κ c .X) + stB b L (update κ c .Q)

/-- The state sum at `q = 1` with the `X`-states eliminated: `B = B(Q) - B(I)`. -/
def stB' (b : (C → Cfg) → ZMod 5) : List C → (C → Cfg) → ZMod 5
  | [], κ => b κ
  | c :: L, κ => stB' b L (update κ c .Q) - stB' b L (update κ c .I)

/-- Set the crossings of `L` to the configuration `t`. -/
def setAll (t : Cfg) : List C → (C → Cfg) → (C → Cfg)
  | [], κ => κ
  | c :: L, κ => setAll t L (update κ c t)

theorem setAll_apply (t : Cfg) : ∀ (L : List C) (κ : C → Cfg) (c : C),
    setAll t L κ c = if c ∈ L then t else κ c
  | [], κ, c => by simp [setAll]
  | d :: L, κ, c => by
    rw [setAll, setAll_apply t L]
    by_cases hc : c ∈ L
    · simp [hc]
    · by_cases hcd : c = d
      · subst hcd; simp
      · simp [hc, hcd]

theorem setAll_update (t s : Cfg) {c : C} : ∀ (L : List C), c ∉ L → ∀ κ,
    setAll t L (update κ c s) = update (setAll t L κ) c s := by
  intro L hc κ
  funext d
  rw [setAll_apply]
  by_cases hdc : d = c
  · subst hdc; simp [hc]
  · rw [update_of_ne hdc, update_of_ne hdc, setAll_apply]

section Linear

variable (a b : (C → Cfg) → ZMod 5)

theorem stA_X (hX : ∀ κ c, a (update κ c .X) = a (update κ c .I) + a (update κ c .P)) :
    ∀ (L : List C) (κ : C → Cfg) (c : C), c ∉ L →
      stA a L (update κ c .X) = stA a L (update κ c .I) + stA a L (update κ c .P)
  | [], κ, c, _ => hX κ c
  | d :: L, κ, c, hc => by
    have hcd : c ≠ d := fun h ↦ hc (h ▸ List.mem_cons_self)
    have hcL : c ∉ L := fun h ↦ hc (List.mem_cons_of_mem _ h)
    simp only [stA]
    rw [update_comm hcd, update_comm hcd, update_comm hcd, update_comm hcd, update_comm hcd,
      update_comm hcd, update_comm hcd, update_comm hcd, update_comm hcd,
      stA_X hX L _ c hcL, stA_X hX L _ c hcL, stA_X hX L _ c hcL]
    ring

theorem stA_U (h45 : ∀ κ c, a (update κ c .P) + a (update κ c .X) + a (update κ c .Q) +
      a (update κ c .U) = 0) :
    ∀ (L : List C) (κ : C → Cfg) (c : C), c ∉ L →
      stA a L (update κ c .P) + stA a L (update κ c .X) + stA a L (update κ c .Q) +
        stA a L (update κ c .U) = 0
  | [], κ, c, _ => h45 κ c
  | d :: L, κ, c, hc => by
    have hcd : c ≠ d := fun h ↦ hc (h ▸ List.mem_cons_self)
    have hcL : c ∉ L := fun h ↦ hc (List.mem_cons_of_mem _ h)
    simp only [stA]
    simp only [update_comm hcd _ _ κ]
    have h1 := stA_U h45 L (update κ d .P) c hcL
    have h2 := stA_U h45 L (update κ d .X) c hcL
    have h3 := stA_U h45 L (update κ d .Q) c hcL
    linear_combination h1 + h2 + h3

/-- (4.5) iterated: `A(L, κ) = (-1)^{|L|} a(κ[L ↦ U])`. -/
theorem stA_eq_U (h45 : ∀ κ c, a (update κ c .P) + a (update κ c .X) + a (update κ c .Q) +
      a (update κ c .U) = 0) :
    ∀ (L : List C), L.Nodup → ∀ κ, stA a L κ = (-1) ^ L.length * a (setAll .U L κ)
  | [], _, κ => by simp [stA, setAll]
  | c :: L, hL, κ => by
    rw [List.nodup_cons] at hL
    have h := stA_U a h45 L κ c hL.1
    rw [stA_eq_U h45 L hL.2 (update κ c .U)] at h
    rw [stA, setAll, List.length_cons, pow_succ]
    linear_combination h

theorem stB_X (hX : ∀ κ c, b (update κ c .X) = b (update κ c .I) + b (update κ c .P)) :
    ∀ (L : List C) (κ : C → Cfg) (c : C), c ∉ L →
      stB b L (update κ c .X) = stB b L (update κ c .I) + stB b L (update κ c .P)
  | [], κ, c, _ => hX κ c
  | d :: L, κ, c, hc => by
    have hcd : c ≠ d := fun h ↦ hc (h ▸ List.mem_cons_self)
    have hcL : c ∉ L := fun h ↦ hc (List.mem_cons_of_mem _ h)
    simp only [stB]
    simp only [update_comm hcd _ _ κ]
    rw [stB_X hX L _ c hcL, stB_X hX L _ c hcL, stB_X hX L _ c hcL]
    ring

theorem stB_eq_stB' (hX : ∀ κ c, b (update κ c .X) = b (update κ c .I) + b (update κ c .P)) :
    ∀ (L : List C), L.Nodup → ∀ κ, stB b L κ = stB' b L κ
  | [], _, κ => rfl
  | c :: L, hL, κ => by
    rw [List.nodup_cons] at hL
    rw [stB, stB', stB_X b hX L κ c hL.1, stB_eq_stB' hX L hL.2, stB_eq_stB' hX L hL.2,
      stB_eq_stB' hX L hL.2]
    ring

theorem stB'_tutte (ht : ∀ κ c, Good κ → κ c = .I →
      b κ = 2 * b (update κ c .Q) + b (update κ c .P)) :
    ∀ (L : List C) (κ : C → Cfg) (c : C), c ∉ L → Good κ →
      stB' b L (update κ c .I) = 2 * stB' b L (update κ c .Q) + stB' b L (update κ c .P)
  | [], κ, c, _, hκ => by
    have := ht (update κ c .I) c (hκ.update c .I (by simp)) (by simp)
    simpa [stB'] using this
  | d :: L, κ, c, hc, hκ => by
    have hcd : c ≠ d := fun h ↦ hc (h ▸ List.mem_cons_self)
    have hcL : c ∉ L := fun h ↦ hc (List.mem_cons_of_mem _ h)
    simp only [stB']
    simp only [update_comm hcd _ _ κ]
    rw [stB'_tutte ht L _ c hcL (hκ.update d .Q (by simp)),
      stB'_tutte ht L _ c hcL (hκ.update d .I (by simp))]
    ring

end Linear

/-- **Theorem 3.1 of AK18 at `q = e^{2πi/5}`, modulo 5**:
`A(L, κ) = (-1)^{|L|} 3^{m(κ[L ↦ P])} B(L, κ)²` for good `κ`. -/
theorem stA_eq (a b : (C → Cfg) → ZMod 5) (m : (C → Cfg) → ℕ)
    (hgold : ∀ κ, Good κ → a κ = 3 ^ m κ * b κ ^ 2)
    (hXa : ∀ κ c, a (update κ c .X) = a (update κ c .I) + a (update κ c .P))
    (ht : ∀ κ c, Good κ → κ c = .I → b κ = 2 * b (update κ c .Q) + b (update κ c .P))
    (hmI : ∀ κ c, m (update κ c .I) = m (update κ c .P) + 3)
    (hmQ : ∀ κ c, m (update κ c .Q) = m (update κ c .P)) :
    ∀ (L : List C), L.Nodup → ∀ κ, Good κ →
      stA a L κ = (-1) ^ L.length * 3 ^ m (setAll .P L κ) * stB' b L κ ^ 2
  | [], _, κ, hκ => by simp [stA, stB', setAll, hgold κ hκ]
  | c :: L, hL, κ, hκ => by
    rw [List.nodup_cons] at hL
    have hP := hκ.update c .P (by simp)
    have hQ := hκ.update c .Q (by simp)
    have hI := hκ.update c .I (by simp)
    rw [stA, stA_X a hXa L κ c hL.1, stA_eq a b m hgold hXa ht hmI hmQ L hL.2 _ hP,
      stA_eq a b m hgold hXa ht hmI hmQ L hL.2 _ hQ, stA_eq a b m hgold hXa ht hmI hmQ L hL.2 _ hI,
      setAll_update .P .I L hL.1, setAll_update .P .Q L hL.1, hmI, hmQ,
      stB'_tutte b ht L κ c hL.1 hκ, stB', stB'_tutte b ht L κ c hL.1 hκ, setAll,
      setAll_update .P .P L hL.1, List.length_cons, pow_succ, pow_add]
    set x := stB' b L (update κ c .P)
    set y := stB' b L (update κ c .Q)
    set M : ZMod 5 := 3 ^ m (update (setAll .P L κ) c .P)
    set s : ZMod 5 := (-1) ^ L.length
    have h5 : (5 : ZMod 5) = 0 := rfl
    linear_combination (s * M * (6 * x ^ 2 + 22 * x * y + 22 * y ^ 2)) * h5

/-- **AK18 Theorem 1.2, abstract form.** If the `B`-state sum over all crossings vanishes, then so
does the value at `Q = 0` of the all-`U` configuration. -/
theorem a_U_eq_zero (a b : (C → Cfg) → ZMod 5) (m : (C → Cfg) → ℕ)
    (hgold : ∀ κ, Good κ → a κ = 3 ^ m κ * b κ ^ 2)
    (hXa : ∀ κ c, a (update κ c .X) = a (update κ c .I) + a (update κ c .P))
    (hXb : ∀ κ c, b (update κ c .X) = b (update κ c .I) + b (update κ c .P))
    (ht : ∀ κ c, Good κ → κ c = .I → b κ = 2 * b (update κ c .Q) + b (update κ c .P))
    (hmI : ∀ κ c, m (update κ c .I) = m (update κ c .P) + 3)
    (hmQ : ∀ κ c, m (update κ c .Q) = m (update κ c .P))
    (h45 : ∀ κ c, a (update κ c .P) + a (update κ c .X) + a (update κ c .Q) +
      a (update κ c .U) = 0)
    (L : List C) (hL : L.Nodup) (hall : ∀ c, c ∈ L)
    (hB : stB b L (fun _ ↦ .P) = 0) : a (fun _ ↦ .U) = 0 := by
  have hgood : Good (fun _ : C ↦ Cfg.P) := fun _ ↦ Or.inl rfl
  have h1 := stA_eq a b m hgold hXa ht hmI hmQ L hL _ hgood
  rw [← stB_eq_stB' b hXb L hL, hB, stA_eq_U a h45 L hL] at h1
  have hU : setAll .U L (fun _ ↦ Cfg.P) = fun _ ↦ .U := by
    funext c; simp [setAll_apply, hall c]
  rw [hU] at h1
  have hs : ((-1 : ZMod 5) ^ L.length) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  have := congrArg (fun z ↦ (-1 : ZMod 5) ^ L.length * z) h1
  simp only [zero_pow (two_ne_zero), mul_zero] at this
  rw [← mul_assoc, ← pow_two, hs, one_mul] at this
  exact this

end GraphPuzzles.AK18
