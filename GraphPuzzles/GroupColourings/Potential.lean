module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Potentials on forests and on the cycles of a permutation

An edge set is described by an end map `ends : E → Fin 2 → W`; loops and parallel edges are
allowed.  An edge set is *even* if every vertex has even degree in it, and *acyclic* if it has
no non-empty even subset.  We prove:

* on an acyclic edge set, every family of prescribed differences is the coboundary of a
  potential, over any abelian group (`exists_potential_of_acyclic`);
* the general criterion: prescribed differences come from a potential as soon as they are
  compatible with every even subset (`exists_potential_of_even`), in particular over `ℤ₂`;
* along the cycles of a permutation, increments with zero sum on every cycle are increments
  of a function (`exists_potential_perm`).

These are the elementary facts used in GP V.3 when the paper "goes around a circuit" or
"moves away from a root along a forest".
-/

namespace GraphPuzzles.GroupColourings

open scoped BigOperators

set_option linter.unusedSectionVars false

section Parity

variable {E W : Type*} [Fintype E] [DecidableEq E] [DecidableEq W]

/-- The parity of the degree of `w` in the edge set `Z`; both ends of a loop count. -/
def pdeg (ends : E → Fin 2 → W) (Z : Finset E) (w : W) : ZMod 2 :=
  ∑ e ∈ Z, ∑ i : Fin 2, if ends e i = w then 1 else 0

/-- An even edge set: every vertex has even degree. -/
def IsEvenFor (ends : E → Fin 2 → W) (Z : Finset E) : Prop := ∀ w, pdeg ends Z w = 0

/-- An acyclic edge set: no non-empty subset is even. -/
def IsAcyclicFor (ends : E → Fin 2 → W) (U : Finset E) : Prop :=
  ∀ Z ⊆ U, Z.Nonempty → ¬ IsEvenFor ends Z

theorem pdeg_insert (ends : E → Fin 2 → W) {Z : Finset E} {e : E} (he : e ∉ Z) (w : W) :
    pdeg ends (insert e Z) w =
      pdeg ends Z w + ((if ends e 0 = w then 1 else 0) + (if ends e 1 = w then 1 else 0)) := by
  rw [pdeg, Finset.sum_insert he, Fin.sum_univ_two, add_comm]; rfl

theorem IsAcyclicFor.mono {ends : E → Fin 2 → W} {U U' : Finset E} (h : IsAcyclicFor ends U)
    (hU : U' ⊆ U) : IsAcyclicFor ends U' :=
  fun Z hZ hne ↦ h Z (hZ.trans hU) hne

private theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have : a = -b := eq_neg_of_add_eq_zero_left h
  rw [this, ZMod.neg_eq_self_mod_two]

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem ind_merge {a b : W} (hab : a ≠ b) (x w : W) :
    (if (if x = b then a else x) = w then (1 : ZMod 2) else 0) =
      if w = b then 0 else if w = a then (if x = a then 1 else 0) + (if x = b then 1 else 0)
        else if x = w then 1 else 0 := by
  by_cases hxb : x = b <;> by_cases hwb : w = b <;> by_cases hwa : w = a <;>
    by_cases hxa : x = a <;> grind

/-- Contracting one edge `e` of an acyclic set (merging its second end into its first) leaves
the rest acyclic. -/
theorem isAcyclicFor_contract {ends : E → Fin 2 → W} {U : Finset E} {e : E} (he : e ∉ U)
    (hac : IsAcyclicFor ends (insert e U)) :
    IsAcyclicFor (fun f i ↦ if ends f i = ends e 1 then ends e 0 else ends f i) U := by
  set a := ends e 0
  set b := ends e 1
  have hab : a ≠ b := by
    intro hab
    apply hac {e} (by simp) (by simp)
    intro w
    simp only [pdeg, Finset.sum_singleton, Fin.sum_univ_two]
    change (if a = w then (1 : ZMod 2) else 0) + (if b = w then 1 else 0) = 0
    rw [← hab]
    split_ifs <;> decide
  intro Z hZ hne heven
  have heZ : e ∉ Z := fun h ↦ he (hZ h)
  -- degrees after contraction
  have hind := ind_merge hab
  have hdeg : ∀ w, pdeg (fun f i ↦ if ends f i = b then a else ends f i) Z w =
      if w = b then 0 else if w = a then pdeg ends Z a + pdeg ends Z b else pdeg ends Z w := by
    intro w
    simp only [pdeg, hind]
    split_ifs
    · simp
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_add_distrib]
    · rfl
  rcases zmod2_cases (pdeg ends Z a) with ha0 | ha1
  · apply hac Z (hZ.trans (Finset.subset_insert _ _)) hne
    intro w
    have hw := heven w
    rw [hdeg] at hw
    by_cases hwb : w = b
    · have hwa' := heven a
      rw [hdeg, ite_eq_right hab, ite_eq_left rfl, ha0, zero_add] at hwa'
      rw [hwb]; exact hwa'
    · by_cases hwa : w = a
      · rw [hwa]; exact ha0
      · rw [ite_eq_right hwb, ite_eq_right hwa] at hw; exact hw
  · apply hac (insert e Z) (Finset.insert_subset_insert _ hZ) (Finset.insert_nonempty _ _)
    intro w
    rw [pdeg_insert ends heZ]
    have hb1 : pdeg ends Z b = 1 := by
      have hwa' := heven a
      rw [hdeg, ite_eq_right hab, ite_eq_left rfl, ha1] at hwa'
      exact (zmod2_eq_of_add_eq_zero hwa').symm
    by_cases hwb : w = b
    · subst hwb
      simp only [hb1]
      change (1 : ZMod 2) + ((if a = b then 1 else 0) + (if b = b then 1 else 0)) = 0
      rw [ite_eq_right hab, ite_eq_left rfl]; decide
    · by_cases hwa : w = a
      · subst hwa
        simp only [ha1]
        change (1 : ZMod 2) + ((if a = a then 1 else 0) + (if b = a then 1 else 0)) = 0
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hab)]; decide
      · have hw := heven w
        rw [hdeg, ite_eq_right hwb, ite_eq_right hwa] at hw
        change pdeg ends Z w + ((if a = w then 1 else 0) + (if b = w then 1 else 0)) = 0
        rw [hw, ite_eq_right (Ne.symm hwa), ite_eq_right (Ne.symm hwb)]; decide

/-- **Potentials on forests.** On an acyclic edge set, any prescribed differences are the
coboundary of a potential. -/
theorem exists_potential_of_acyclic {A : Type*} [AddCommGroup A] :
    ∀ (U : Finset E) (ends : E → Fin 2 → W), IsAcyclicFor ends U → ∀ δ : E → A,
      ∃ γ : W → A, ∀ e ∈ U, γ (ends e 1) - γ (ends e 0) = δ e := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro ends _ δ; exact ⟨0, by simp⟩
  | @insert e U he ih =>
    intro ends hac δ
    have hab : ends e 0 ≠ ends e 1 := by
      intro hab
      apply hac {e} (by simp) (by simp)
      intro w
      simp only [pdeg, Finset.sum_singleton, Fin.sum_univ_two]
      rw [← hab]
      split_ifs <;> decide
    let mg : W → W := fun w ↦ if w = ends e 1 then ends e 0 else w
    let δ' : E → A := fun f ↦ δ f -
      ((if ends f 1 = ends e 1 then δ e else 0) - (if ends f 0 = ends e 1 then δ e else 0))
    obtain ⟨γ', hγ'⟩ := ih (fun f i ↦ mg (ends f i)) (isAcyclicFor_contract he hac) δ'
    refine ⟨fun w ↦ γ' (mg w) + (if w = ends e 1 then δ e else 0), ?_⟩
    intro f hf
    rw [Finset.mem_insert] at hf
    rcases hf with hfe | hfU
    · rw [hfe]
      simp only [mg, ite_eq_left rfl, ite_eq_right hab, add_zero]
      abel
    · have := hγ' f hfU
      simp only [δ'] at this
      simp only
      rw [show γ' (mg (ends f 1)) + (if ends f 1 = ends e 1 then δ e else 0) -
          (γ' (mg (ends f 0)) + (if ends f 0 = ends e 1 then δ e else 0)) =
          (γ' (mg (ends f 1)) - γ' (mg (ends f 0))) +
            ((if ends f 1 = ends e 1 then δ e else 0) -
              (if ends f 0 = ends e 1 then δ e else 0)) by abel,
        this]
      abel

/-- **The cycle-space criterion.** Prescribed differences on `S` are a coboundary as soon as,
for every even `Z ⊆ S`, the coboundary of every potential has the same sum over `Z` as the
prescribed differences. -/
theorem exists_potential_of_even [Fintype W] {A : Type*} [AddCommGroup A]
    (ends : E → Fin 2 → W) (S : Finset E) (δ : E → A)
    (h : ∀ Z ⊆ S, IsEvenFor ends Z → ∀ γ : W → A,
      ∑ e ∈ Z, (γ (ends e 1) - γ (ends e 0)) = ∑ e ∈ Z, δ e) :
    ∃ γ : W → A, ∀ e ∈ S, γ (ends e 1) - γ (ends e 0) = δ e := by
  classical
  obtain ⟨U, hUmem, hUmax⟩ := Finset.exists_max_image
    (S.powerset.filter (IsAcyclicFor ends)) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S,
      fun Z hZ hne ↦ absurd (Finset.subset_empty.mp hZ ▸ hne) (by simp)⟩⟩
  obtain ⟨hUS, hUac⟩ := Finset.mem_filter.mp hUmem
  rw [Finset.mem_powerset] at hUS
  obtain ⟨γ, hγ⟩ := exists_potential_of_acyclic U ends hUac δ
  refine ⟨γ, fun e heS ↦ ?_⟩
  by_cases heU : e ∈ U
  · exact hγ e heU
  · have hnot : ¬ IsAcyclicFor ends (insert e U) := by
      intro hac
      have := hUmax (insert e U) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset heS hUS), hac⟩)
      rw [Finset.card_insert_of_notMem heU] at this
      omega
    simp only [IsAcyclicFor, not_forall, not_not] at hnot
    obtain ⟨Z, hZ, hne, hev⟩ := hnot
    have heZ : e ∈ Z := by
      by_contra heZ
      exact hUac Z (fun x hx ↦ (Finset.mem_insert.mp (hZ hx)).resolve_left
        (fun h ↦ heZ (h ▸ hx))) hne hev
    have hsum := h Z (hZ.trans (Finset.insert_subset heS hUS)) hev γ
    rw [← Finset.add_sum_erase Z _ heZ, ← Finset.add_sum_erase Z _ heZ] at hsum
    have hrest : ∑ x ∈ Z.erase e, (γ (ends x 1) - γ (ends x 0)) = ∑ x ∈ Z.erase e, δ x := by
      apply Finset.sum_congr rfl
      intro x hx
      apply hγ
      have := hZ (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_insert.mp this with h' | h'
      · exact absurd h' (Finset.ne_of_mem_erase hx)
      · exact h'
    rw [hrest] at hsum
    exact add_right_cancel hsum

/-- Over `ℤ₂` the coboundary of a potential sums to zero over every even set. -/
theorem sum_coboundary_even_zmod2 [Fintype W] (ends : E → Fin 2 → W) {Z : Finset E}
    (hZ : IsEvenFor ends Z) (γ : W → ZMod 2) :
    ∑ e ∈ Z, (γ (ends e 1) - γ (ends e 0)) = 0 := by
  have key : ∑ e ∈ Z, (γ (ends e 1) - γ (ends e 0)) = ∑ w, pdeg ends Z w * γ w := by
    simp only [pdeg, Finset.sum_mul, Fin.sum_univ_two]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
  rw [key]
  exact Finset.sum_eq_zero fun w _ ↦ by rw [hZ w, zero_mul]

/-- **The cycle-space criterion over `ℤ₂`.** -/
theorem exists_potential_zmod2 [Fintype W] (ends : E → Fin 2 → W) (S : Finset E)
    (δ : E → ZMod 2) (h : ∀ Z ⊆ S, IsEvenFor ends Z → ∑ e ∈ Z, δ e = 0) :
    ∃ γ : W → ZMod 2, ∀ e ∈ S, γ (ends e 1) - γ (ends e 0) = δ e :=
  exists_potential_of_even ends S δ fun Z hZ hev γ ↦ by
    rw [sum_coboundary_even_zmod2 ends hev γ, h Z hZ hev]

end Parity

section Perm

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem sum_ite_eq_self (Z : Finset X) (w : X) :
    ∑ x ∈ Z, (if x = w then (1 : ZMod 2) else 0) = if w ∈ Z then 1 else 0 := by
  rw [Finset.sum_ite_eq']

theorem mem_of_sameCycle_of_closed {p : Equiv.Perm X} {Z : Finset X}
    (hZ : ∀ x, x ∈ Z → p x ∈ Z) {x y : X} (hxy : p.SameCycle x y) (hx : x ∈ Z) : y ∈ Z := by
  obtain ⟨i, -, rfl⟩ := hxy.exists_pow_eq'
  clear hxy
  induction i with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hZ _ ih

/-- **Integration along cycles.** If `δ` has zero sum over every cycle of `p`, then `δ` is the
increment `H x - H (p⁻¹ x)` of some `H`. Here the cycles are the fibres of `cyc`. -/
theorem exists_potential_perm {W : Type*} [Fintype W] [DecidableEq W] {A : Type*} [AddCommGroup A]
    (p : Equiv.Perm X) (cyc : X → W) (hcyc : ∀ x y, cyc x = cyc y → p.SameCycle x y)
    (δ : X → A) (hδ : ∀ C, ∑ x ∈ Finset.univ.filter (fun x ↦ cyc x = C), δ x = 0) :
    ∃ H : X → A, ∀ x, H x - H (p.symm x) = δ x := by
  classical
  obtain ⟨γ, hγ⟩ := exists_potential_of_even (E := X) (W := X) (fun x ↦ ![p.symm x, x])
    Finset.univ δ (fun Z _ hev γ ↦ by
      -- an even set is closed under `p`
      have hcl : ∀ w, w ∈ Z ↔ p w ∈ Z := by
        intro w
        have h : (if p w ∈ Z then (1 : ZMod 2) else 0) + (if w ∈ Z then 1 else 0) = 0 := by
          have e1 : ∑ x ∈ Z, (if p.symm x = w then (1 : ZMod 2) else 0) =
              if p w ∈ Z then 1 else 0 := by
            rw [← sum_ite_eq_self Z (p w)]
            apply Finset.sum_congr rfl
            intro x _
            simp only [Equiv.symm_apply_eq]
          have h0 := hev w
          rw [pdeg, Finset.sum_congr rfl (fun x _ ↦ (Fin.sum_univ_two _ : _ = (if p.symm x = w
            then (1 : ZMod 2) else 0) + (if x = w then 1 else 0))), Finset.sum_add_distrib,
            sum_ite_eq_self, e1] at h0
          exact h0
        by_cases h1 : w ∈ Z <;> by_cases h2 : p w ∈ Z <;> simp_all
      have hfw : ∀ x, x ∈ Z → p x ∈ Z := fun x hx ↦ (hcl x).mp hx
      have hbw : ∀ x, x ∈ Z → p.symm x ∈ Z := fun x hx ↦ (hcl _).mpr (by simpa using hx)
      have hsat : ∀ x y, x ∈ Z → cyc x = cyc y → y ∈ Z :=
        fun x y hx hxy ↦ mem_of_sameCycle_of_closed hfw (hcyc x y hxy) hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have htel : ∑ x ∈ Z, γ (p.symm x) = ∑ x ∈ Z, γ x := by
        apply Finset.sum_nbij' (fun x ↦ p.symm x) (fun x ↦ p x)
        · intro x hx; exact hbw x hx
        · intro x hx; exact hfw x hx
        · intro x _; simp
        · intro x _; simp
        · intro x _; rfl
      rw [Finset.sum_sub_distrib, htel, sub_self]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Z) (t := Z.image cyc) (g := cyc)
        (fun x hx ↦ Finset.mem_image_of_mem cyc hx)]
      symm
      apply Finset.sum_eq_zero
      intro C hC
      rw [← hδ C]
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩; exact h
      · intro h
        obtain ⟨y, hy, hyC⟩ := Finset.mem_image.mp hC
        exact ⟨hsat y x hy (hyC.trans h.symm), h⟩)
  refine ⟨γ, fun x ↦ ?_⟩
  simpa using hγ x (Finset.mem_univ x)

end Perm

end GraphPuzzles.GroupColourings
