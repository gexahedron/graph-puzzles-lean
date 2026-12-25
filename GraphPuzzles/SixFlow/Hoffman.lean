module

public import GraphPuzzles.SixFlow.Basic

@[expose] public section

/-!
# Hoffman's integral feasible-flow theorem

Let `l ≤ u` be integer bounds on the edges and `d` an integer demand of total zero. If for every
vertex set `Y` the demand of `Y` is at most the capacity of the cut leaving `Y` (the upper bounds
of the edges leaving `Y` minus the lower bounds of the edges entering `Y`), then there is an
integer function `φ` with `l ≤ φ ≤ u` whose divergence is `d`.

This is the integral form of Hoffman's circulation theorem (A. J. Hoffman, *Some recent
applications of the theory of linear inequalities to extremal combinatorial analysis*, 1960).
The proof below avoids augmenting paths: by induction on `∑ (u - l)` we tighten one bound of
an edge with `l e < u e`; if both tightenings violated the cut condition, two tight sets would
contradict the submodularity of the cut capacity.

It is used for Tutte's lifting theorem and for the path and closed-trail arguments in the proof
of Seymour's 6-flow theorem.
-/

namespace GraphPuzzles.SixFlow

open scoped BigOperators
open GraphPuzzles.LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section Hoffman

variable (G : LoopMultigraph V E)

/-- The contribution of one edge to the capacity of the cut leaving `Y`. -/
def capTerm (l u : E → ℤ) (Y : Finset V) (f : E) : ℤ :=
  (if G.endAt f 0 ∈ Y ∧ G.endAt f 1 ∉ Y then u f else 0) -
    (if G.endAt f 0 ∉ Y ∧ G.endAt f 1 ∈ Y then l f else 0)

/-- The capacity of the cut leaving `Y`: upper bounds of the leaving edges minus lower bounds of
the entering edges. -/
def cap (l u : E → ℤ) (Y : Finset V) : ℤ := ∑ f, capTerm G l u Y f

/-- The cut condition of Hoffman's theorem. -/
def CutCondition (l u : E → ℤ) (d : V → ℤ) : Prop :=
  ∀ Y : Finset V, ∑ v ∈ Y, d v ≤ cap G l u Y

variable {G}

omit [DecidableEq E] in
/-- Edge-wise submodularity of the cut capacity. -/
theorem capTerm_submod (l u : E → ℤ) (hlu : ∀ e, l e ≤ u e) (Y₁ Y₂ : Finset V) (f : E) :
    capTerm G l u (Y₁ ∩ Y₂) f + capTerm G l u (Y₁ ∪ Y₂) f ≤
      capTerm G l u Y₁ f + capTerm G l u Y₂ f := by
  have h := hlu f
  unfold capTerm
  by_cases a1 : G.endAt f 0 ∈ Y₁ <;> by_cases a2 : G.endAt f 0 ∈ Y₂ <;>
    by_cases b1 : G.endAt f 1 ∈ Y₁ <;> by_cases b2 : G.endAt f 1 ∈ Y₂ <;>
    simp [Finset.mem_inter, Finset.mem_union, a1, a2, b1, b2] <;> linarith

omit [DecidableEq E] in
/-- The strict gain of submodularity at an edge leaving `Y₁` and entering `Y₂`. -/
theorem capTerm_submod_strict (l u : E → ℤ) (Y₁ Y₂ : Finset V) (e : E)
    (h₁ : G.endAt e 0 ∈ Y₁ ∧ G.endAt e 1 ∉ Y₁) (h₂ : G.endAt e 0 ∉ Y₂ ∧ G.endAt e 1 ∈ Y₂) :
    capTerm G l u (Y₁ ∩ Y₂) e + capTerm G l u (Y₁ ∪ Y₂) e + (u e - l e) =
      capTerm G l u Y₁ e + capTerm G l u Y₂ e := by
  unfold capTerm
  simp [Finset.mem_inter, Finset.mem_union, h₁.1, h₁.2, h₂.1, h₂.2]
  ring

omit [DecidableEq E] in
theorem cap_submod_strict (l u : E → ℤ) (hlu : ∀ e, l e ≤ u e) (Y₁ Y₂ : Finset V) (e : E)
    (h₁ : G.endAt e 0 ∈ Y₁ ∧ G.endAt e 1 ∉ Y₁) (h₂ : G.endAt e 0 ∉ Y₂ ∧ G.endAt e 1 ∈ Y₂) :
    cap G l u (Y₁ ∩ Y₂) + cap G l u (Y₁ ∪ Y₂) + (u e - l e) ≤ cap G l u Y₁ + cap G l u Y₂ := by
  unfold cap
  have hg : ∀ f ∈ (Finset.univ : Finset E), 0 ≤
      (capTerm G l u Y₁ f + capTerm G l u Y₂ f) -
        (capTerm G l u (Y₁ ∩ Y₂) f + capTerm G l u (Y₁ ∪ Y₂) f) := by
    intro f _
    linarith [capTerm_submod (G := G) l u hlu Y₁ Y₂ f]
  have hs := Finset.single_le_sum hg (Finset.mem_univ e)
  have he := capTerm_submod_strict (G := G) l u Y₁ Y₂ e h₁ h₂
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  linarith

/-- Lowering the upper bound of `e` by one lowers each capacity by the indicator that `e`
leaves the set. -/
theorem cap_update_u (l u : E → ℤ) (e : E) (Y : Finset V) :
    cap G l (Function.update u e (u e - 1)) Y =
      cap G l u Y - if G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∉ Y then 1 else 0 := by
  unfold cap
  have : ∀ f, capTerm G l (Function.update u e (u e - 1)) Y f =
      capTerm G l u Y f - if f = e then (if G.endAt e 0 ∈ Y ∧ G.endAt e 1 ∉ Y then 1 else 0)
        else 0 := by
    intro f
    unfold capTerm
    by_cases hf : f = e
    · subst hf
      split_ifs <;> simp_all
    · simp [hf]
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

/-- Raising the lower bound of `e` by one lowers each capacity by the indicator that `e` enters
the set. -/
theorem cap_update_l (l u : E → ℤ) (e : E) (Y : Finset V) :
    cap G (Function.update l e (l e + 1)) u Y =
      cap G l u Y - if G.endAt e 0 ∉ Y ∧ G.endAt e 1 ∈ Y then 1 else 0 := by
  unfold cap
  have : ∀ f, capTerm G (Function.update l e (l e + 1)) u Y f =
      capTerm G l u Y f - if f = e then (if G.endAt e 0 ∉ Y ∧ G.endAt e 1 ∈ Y then 1 else 0)
        else 0 := by
    intro f
    unfold capTerm
    by_cases hf : f = e
    · subst hf
      split_ifs <;> simp_all; ring
    · simp [hf]
  simp_rw [this]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

omit [DecidableEq E] in
/-- When the bounds agree, the capacity of a singleton is the divergence of the bounds. -/
theorem cap_singleton_eq_div (l : E → ℤ) (v : V) : cap G l l {v} = div G l v := by
  have h := sum_div_eq_cross (G := G) l {v}
  rw [Finset.sum_singleton] at h
  rw [h, cap, ← Finset.sum_sub_distrib]
  rfl

theorem hoffman_aux (N : ℕ) : ∀ (l u : E → ℤ), (∑ e, (u e - l e).toNat) = N →
    (∀ e, l e ≤ u e) → ∀ d : V → ℤ, ∑ v, d v = 0 → CutCondition G l u d →
    ∃ φ : E → ℤ, (∀ e, l e ≤ φ e ∧ φ e ≤ u e) ∧ ∀ v, div G φ v = d v := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro l u hN hlu d hsum hcut
  by_cases hall : ∀ e, l e = u e
  · -- The bounds agree: the only candidate is `l`.
    have hul : u = l := funext fun e ↦ (hall e).symm
    subst hul
    refine ⟨u, fun e ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
    have hle : ∀ v, d v ≤ div G u v := by
      intro v
      have := hcut {v}
      rw [Finset.sum_singleton, cap_singleton_eq_div] at this
      exact this
    have htot : ∑ v, (div G u v - d v) = 0 := by
      rw [Finset.sum_sub_distrib, sum_univ_div, hsum, sub_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ sub_nonneg.mpr (hle v))).mp htot
    intro v
    linarith [hz v (Finset.mem_univ v)]
  · rw [not_forall] at hall
    obtain ⟨e, he⟩ := hall
    have hlt : l e < u e := lt_of_le_of_ne (hlu e) he
    have hsplit : ∀ (g : E → ℕ), (∑ f, g f) = g e + ∑ f ∈ Finset.univ.erase e, g f := by
      intro g
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ e)]
    -- Measures of the two tightenings.
    have hmeas_u : (∑ f, (Function.update u e (u e - 1) f - l f).toNat) < N := by
      rw [← hN, hsplit, hsplit (fun f ↦ (u f - l f).toNat)]
      have : ∑ f ∈ Finset.univ.erase e, (Function.update u e (u e - 1) f - l f).toNat =
          ∑ f ∈ Finset.univ.erase e, (u f - l f).toNat :=
        Finset.sum_congr rfl fun f hf ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)]
      rw [this, Function.update_self]
      have : (u e - 1 - l e).toNat < (u e - l e).toNat := by omega
      omega
    have hmeas_l : (∑ f, (u f - Function.update l e (l e + 1) f).toNat) < N := by
      rw [← hN, hsplit, hsplit (fun f ↦ (u f - l f).toNat)]
      have : ∑ f ∈ Finset.univ.erase e, (u f - Function.update l e (l e + 1) f).toNat =
          ∑ f ∈ Finset.univ.erase e, (u f - l f).toNat :=
        Finset.sum_congr rfl fun f hf ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)]
      rw [this, Function.update_self]
      have : (u e - (l e + 1)).toNat < (u e - l e).toNat := by omega
      omega
    by_cases hc1 : CutCondition G l (Function.update u e (u e - 1)) d
    · obtain ⟨φ, hφ, hdiv⟩ := ih _ hmeas_u l _ rfl (by
        intro f
        by_cases hf : f = e
        · subst hf; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hf]; exact hlu f) d hsum hc1
      refine ⟨φ, fun f ↦ ⟨(hφ f).1, ?_⟩, hdiv⟩
      have := (hφ f).2
      by_cases hf : f = e
      · subst hf; rw [Function.update_self] at this; omega
      · rwa [Function.update_of_ne hf] at this
    by_cases hc2 : CutCondition G (Function.update l e (l e + 1)) u d
    · obtain ⟨φ, hφ, hdiv⟩ := ih _ hmeas_l _ u rfl (by
        intro f
        by_cases hf : f = e
        · subst hf; rw [Function.update_self]; omega
        · rw [Function.update_of_ne hf]; exact hlu f) d hsum hc2
      refine ⟨φ, fun f ↦ ⟨?_, (hφ f).2⟩, hdiv⟩
      have := (hφ f).1
      by_cases hf : f = e
      · subst hf; rw [Function.update_self] at this; omega
      · rwa [Function.update_of_ne hf] at this
    exfalso
    simp only [CutCondition, not_forall, not_le] at hc1 hc2
    obtain ⟨Y₁, hY₁⟩ := hc1
    obtain ⟨Y₂, hY₂⟩ := hc2
    rw [cap_update_u] at hY₁
    rw [cap_update_l] at hY₂
    have h₁ := hcut Y₁
    have h₂ := hcut Y₂
    have hx₁ : G.endAt e 0 ∈ Y₁ ∧ G.endAt e 1 ∉ Y₁ := by
      by_contra hn
      rw [ite_eq_right hn] at hY₁
      linarith
    have hx₂ : G.endAt e 0 ∉ Y₂ ∧ G.endAt e 1 ∈ Y₂ := by
      by_contra hn
      rw [ite_eq_right hn] at hY₂
      linarith
    rw [ite_eq_left hx₁] at hY₁
    rw [ite_eq_left hx₂] at hY₂
    have hsub := cap_submod_strict (G := G) l u hlu Y₁ Y₂ e hx₁ hx₂
    have hmod : ∑ v ∈ Y₁ ∩ Y₂, d v + ∑ v ∈ Y₁ ∪ Y₂, d v = ∑ v ∈ Y₁, d v + ∑ v ∈ Y₂, d v := by
      rw [add_comm, Finset.sum_union_inter]
    have h3 := hcut (Y₁ ∩ Y₂)
    have h4 := hcut (Y₁ ∪ Y₂)
    linarith

/-- **Hoffman's theorem** (integral form). -/
theorem hoffman (l u : E → ℤ) (hlu : ∀ e, l e ≤ u e) (d : V → ℤ) (hsum : ∑ v, d v = 0)
    (hcut : CutCondition G l u d) :
    ∃ φ : E → ℤ, (∀ e, l e ≤ φ e ∧ φ e ≤ u e) ∧ ∀ v, div G φ v = d v :=
  hoffman_aux _ l u rfl hlu d hsum hcut

end Hoffman

end GraphPuzzles.SixFlow
