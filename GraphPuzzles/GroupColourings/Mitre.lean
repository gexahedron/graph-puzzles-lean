module

public import GraphPuzzles.GroupColourings.Config
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Lemma mitre (GP V.3, Lemma 4.1)

For `x ∈ ℤ₃² \ {0}` the five blocks of `C(ℤ₃ × ℤ₃)` that miss `x` form a mitre, and every
homomorphism `φ : 𝓜ₓ → C(A)` satisfies `3 φ(-x) = 0`.

The mitre is the configuration of three blocks through a common point together with two
disjoint blocks meeting each of the three (Máčajová–Škoviera, Section 5).
-/

namespace GraphPuzzles.GroupColourings

open scoped BigOperators

/-- The mitre configuration on seven points: three blocks through `0`, and two disjoint blocks
`{1,3,5}` and `{2,4,6}`, each meeting each of the first three blocks once. -/
def mitre : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {2, 4, 6}}

/-- The descriptive properties of the mitre. -/
theorem mitre_description :
    mitre.card = 5 ∧ (∀ b ∈ mitre, b.card = 3) ∧
    ({0, 1, 2} : Finset (Fin 7)) ∈ mitre ∧ ({0, 3, 4} : Finset (Fin 7)) ∈ mitre ∧
    ({0, 5, 6} : Finset (Fin 7)) ∈ mitre ∧
    Disjoint ({1, 3, 5} : Finset (Fin 7)) {2, 4, 6} ∧
    (∀ b ∈ ({{0, 1, 2}, {0, 3, 4}, {0, 5, 6}} : Finset (Finset (Fin 7))),
      (b ∩ {1, 3, 5}).card = 1 ∧ (b ∩ {2, 4, 6}).card = 1) := by
  decide +kernel

/-- Explicit isomorphisms `𝓜ₓ → mitre`, one table per point `x`; rows are indexed by the first
coordinate. -/
def mitreTable (x : Pt) : Fin 3 → Fin 3 → Fin 7 :=
  match x.1.val, x.2.val with
  | 0, 1 => ![![0, 0, 0], ![1, 3, 5], ![4, 2, 6]]
  | 0, 2 => ![![0, 0, 0], ![1, 3, 5], ![6, 4, 2]]
  | 1, 0 => ![![0, 1, 4], ![0, 3, 2], ![0, 5, 6]]
  | 1, 1 => ![![0, 1, 4], ![2, 0, 3], ![5, 6, 0]]
  | 1, 2 => ![![0, 1, 4], ![3, 2, 0], ![6, 0, 5]]
  | 2, 0 => ![![0, 1, 4], ![0, 5, 6], ![0, 3, 2]]
  | 2, 1 => ![![0, 1, 4], ![5, 6, 0], ![2, 0, 3]]
  | 2, 2 => ![![0, 1, 4], ![6, 0, 5], ![3, 2, 0]]
  | _, _ => fun _ _ ↦ 0

/-- The isomorphism `𝓜ₓ → mitre` read off `mitreTable`. -/
def mitreIso (x : Pt) (p : Pt) : Fin 7 := mitreTable x p.1 p.2

private theorem mitreIso_check : ∀ x : Pt, x ≠ 0 →
    (∀ a ∈ pointsOf (Mx x), ∀ b ∈ pointsOf (Mx x), mitreIso x a = mitreIso x b → a = b) ∧
    (Mx x).image (Finset.image (mitreIso x)) = mitre := by
  decide +kernel

/-- **Lemma mitre, first part.** `𝓜ₓ` is isomorphic to the mitre. -/
theorem Mx_isIso_mitre {x : Pt} (hx : x ≠ 0) : IsIso (Mx x) mitre :=
  isIso_of_injOn _ _ _ (mitreIso_check x hx).1 (mitreIso_check x hx).2

/-- Summing block sums with coefficients regroups by points. -/
theorem sum_blocks_smul {A : Type*} [AddCommGroup A] (S : Finset (Finset Pt))
    (c : Finset Pt → ℤ) (φ : Pt → A) :
    ∑ b ∈ S, c b • ∑ y ∈ b, φ y = ∑ y, (∑ b ∈ S.filter (fun b ↦ y ∈ b), c b) • φ y := by
  simp_rw [Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun y ↦ S.filter fun b ↦ y ∈ b)]
  intro b y
  simp only [Finset.mem_filter, Finset.mem_univ]
  tauto

/-- The coefficients of the paper's signed sum: `+1` on the three blocks through `-x`,
`-1` on the two blocks parallel to `{0, x, -x}`. -/
def mitreCoeff (x : Pt) (b : Finset Pt) : ℤ := if -x ∈ b then 1 else -1

private theorem mitreCoeff_check : ∀ x : Pt, x ≠ 0 → ∀ y : Pt,
    ∑ b ∈ (Mx x).filter (fun b ↦ y ∈ b), mitreCoeff x b = if y = -x then 3 else 0 := by
  decide +kernel

private theorem neg_mem_Mx : ∀ x : Pt, x ≠ 0 → ∃ b ∈ Mx x, -x ∈ b := by
  decide +kernel

/-- **Lemma mitre, second part.** Every homomorphism `𝓜ₓ → C(A)` satisfies `3 φ(-x) = 0`. -/
theorem three_nsmul_eq_zero_of_isHomToC {A : Type*} [AddCommGroup A] {x : Pt} (hx : x ≠ 0)
    {φ : Pt → A} (hφ : IsHomToC A (Mx x) φ) : 3 • φ (-x) = 0 := by
  have hsum := sum_blocks_smul (Mx x) (mitreCoeff x) φ
  have hzero : ∑ b ∈ Mx x, mitreCoeff x b • ∑ y ∈ b, φ y = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by rw [(hφ b hb).2.2, smul_zero]
  rw [hzero] at hsum
  simp_rw [mitreCoeff_check x hx] at hsum
  rw [eq_comm, Finset.sum_eq_single (-x) (fun y _ hy ↦ by simp [hy]) (by simp)] at hsum
  simp only [ite_true] at hsum
  have h3 : ((3 : ℤ) • φ (-x)) = 3 • φ (-x) := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, natCast_zsmul]
  rw [← h3]
  exact hsum

theorem ne_zero_of_isHomToC {A : Type*} [AddCommGroup A] {x : Pt} (hx : x ≠ 0)
    {φ : Pt → A} (hφ : IsHomToC A (Mx x) φ) : φ (-x) ≠ 0 := by
  obtain ⟨b, hb, hxb⟩ := neg_mem_Mx x hx
  exact (hφ b hb).2.1 _ hxb

/-- **Lemma mitre, "in particular".** `φ(-x)` has order `3`, so `A` contains an element of
order `3`. -/
theorem addOrderOf_eq_three_of_isHomToC {A : Type*} [AddCommGroup A] {x : Pt} (hx : x ≠ 0)
    {φ : Pt → A} (hφ : IsHomToC A (Mx x) φ) : addOrderOf (φ (-x)) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact addOrderOf_eq_prime (three_nsmul_eq_zero_of_isHomToC hx hφ) (ne_zero_of_isHomToC hx hφ)

/-- A group without elements of order `3` receives no homomorphism from `𝓜ₓ`. -/
theorem not_isHomToC_Mx {A : Type*} [AddCommGroup A] (hA : ∀ a : A, addOrderOf a ≠ 3)
    {x : Pt} (hx : x ≠ 0) (φ : Pt → A) : ¬ IsHomToC A (Mx x) φ :=
  fun hφ ↦ hA _ (addOrderOf_eq_three_of_isHomToC hx hφ)

/-- **Remark after Lemma mitre.** `ℤ` is torsion-free, so no `𝓜ₓ` maps to `C(ℤ)`. -/
theorem not_isHomToC_Mx_int {x : Pt} (hx : x ≠ 0) (φ : Pt → ℤ) : ¬ IsHomToC ℤ (Mx x) φ := by
  intro hφ
  have h3 := three_nsmul_eq_zero_of_isHomToC hx hφ
  have h0 := ne_zero_of_isHomToC hx hφ
  simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h3
  exact h0 h3

end GraphPuzzles.GroupColourings
