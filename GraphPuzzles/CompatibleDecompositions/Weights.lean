module

public import GraphPuzzles.CompatibleDecompositions.LocalTools

@[expose] public section

/-!
# Palettes over `F`, potentials, types and enlarged weights (Section 3)

A functional on `D_F` is given by its values `c a = χ(e_{a+1})` on the basis `e_1, e_2, e_3`
of the palettes containing the colour `4`.  Its *potentials* are `φ_a = c a` for `a < 3` and
`φ_4 = 0`, so that `χ(ab) = φ_a + φ_b` (`ev_pc`).  The functional is *zero*, *weak* (type
`3+1`) or *strong* (the remaining types), with enlarged weight `wt c ∈ {0, 1, 3}`.

**Lemma 3.2** (`lem:strong-surj`) is `strong_span`: at a strong position every vector of `D`
is a combination of the complements `p⋆` of the palettes `p` with `χ(p) ≠ 0`.
-/

set_option linter.unusedSectionVars false

namespace GraphPuzzles
namespace CompatibleDecompositions

open Finset

variable {F : Type*} [Field F]

/-- Coordinates of a palette in the basis `e_1, e_2, e_3`: its first three entries. -/
def pc (p : Palette) : Fin 3 → F := fun a ↦ if a.castSucc ∈ p.1 then 1 else 0

/-- The potentials `φ_1, φ_2, φ_3` and `φ_4 = 0` of a functional. -/
def pot (c : Fin 3 → F) : Fin 4 → F := fun a ↦ if h : (a : ℕ) < 3 then c ⟨a, h⟩ else 0

@[simp] theorem pot_castSucc (c : Fin 3 → F) (a : Fin 3) : pot c a.castSucc = c a := by
  simp [pot]

@[simp] theorem pot_last (c : Fin 3 → F) : pot c (Fin.last 3) = 0 := by simp [pot]

theorem ev_pc (c : Fin 3 → F) (p : Palette) : ev c (pc p) = ∑ a ∈ p.1, pot c a := by
  have : ∑ a ∈ p.1, pot c a = ∑ a : Fin 4, if a ∈ p.1 then pot c a else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [this, Fin.sum_univ_castSucc]
  simp only [ev, pc, mul_ite, mul_one, mul_zero, pot_castSucc, pot_last, ite_self, add_zero]

/-- In characteristic `2`, a palette `{a, b}` is annihilated iff `φ_a = φ_b`. -/
theorem ev_pc_eq_zero_iff [CharP F 2] (c : Fin 3 → F) {p : Palette} {a b : Fin 4} (hab : a ≠ b)
    (hp : p.1 = {a, b}) : ev c (pc p) = 0 ↔ pot c a = pot c b := by
  rw [ev_pc, hp, Finset.sum_pair hab, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

theorem palette_eq_pair (p : Palette) : ∃ a b : Fin 4, a ≠ b ∧ p.1 = {a, b} := by
  revert p; decide

theorem pot_eq_zero_iff (c : Fin 3 → F) : (∀ a, pot c a = 0) ↔ c = 0 := by
  constructor
  · intro h; funext a; have := h a.castSucc; rwa [pot_castSucc] at this
  · rintro rfl a; simp [pot]

/-- A *weak* functional: type `3+1`; the colour `d` is the one with a different potential. -/
def IsWeak (c : Fin 3 → F) : Prop :=
  ∃ d : Fin 4, (∀ a b, a ≠ d → b ≠ d → pot c a = pot c b) ∧ ∀ a, a ≠ d → pot c a ≠ pot c d

/-- A *strong* functional: neither zero nor weak. -/
def IsStrong (c : Fin 3 → F) : Prop := c ≠ 0 ∧ ¬ IsWeak c

open Classical in
/-- The enlarged weight `w̃`: `0`, `1` or `3` for zero, weak and strong functionals. -/
noncomputable def wt (c : Fin 3 → F) : ℕ := if c = 0 then 0 else if IsWeak c then 1 else 3

theorem wt_le (c : Fin 3 → F) : wt c ≤ 3 := by
  unfold wt; split_ifs <;> omega

theorem wt_zero : wt (0 : Fin 3 → F) = 0 := by simp [wt]

theorem wt_of_weak {c : Fin 3 → F} (h : IsWeak c) : wt c = 1 := by
  have : c ≠ 0 := by
    rintro rfl
    obtain ⟨d, -, h2⟩ := h
    obtain ⟨a, ha⟩ : ∃ a : Fin 4, a ≠ d := ⟨d + 1, by omega⟩
    exact h2 a ha (by simp [pot])
  simp [wt, this, h]

theorem wt_of_strong {c : Fin 3 → F} (h : IsStrong c) : wt c = 3 := by
  simp [wt, h.1, h.2]

theorem trichotomy (c : Fin 3 → F) : c = 0 ∨ IsWeak c ∨ IsStrong c := by
  by_cases h0 : c = 0
  · exact Or.inl h0
  · by_cases hw : IsWeak c
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr ⟨h0, hw⟩)

theorem wt_pos {c : Fin 3 → F} (h : c ≠ 0) : 1 ≤ wt c := by
  unfold wt; split_ifs <;> first | omega | exact absurd ‹c = 0› h

theorem palette_pair_cases (p q : Palette) (hpq : p ≠ q) (hq : q ≠ p.compl) :
    ∃ x y z : Fin 4, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p.1 = {x, y} ∧ q.1 = {x, z} := by
  revert p q; decide

theorem fourth_colour (x y z : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ d, d ≠ x ∧ d ≠ y ∧ d ≠ z ∧ ∀ a, a = x ∨ a = y ∨ a = z ∨ a = d := by
  revert x y z; decide

/-- At a strong position, three colours never have equal potentials. -/
theorem IsStrong.no_triple {c : Fin 3 → F} (h : IsStrong c) {x y z : Fin 4} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (h1 : pot c x = pot c y) (h2 : pot c x = pot c z) : False := by
  obtain ⟨d, hdx, hdy, hdz, hall⟩ := fourth_colour x y z hxy hxz hyz
  by_cases hd : pot c d = pot c x
  · apply h.1
    rw [← pot_eq_zero_iff]
    have hconst : ∀ a, pot c a = pot c x := by
      intro a
      rcases hall a with rfl | rfl | rfl | rfl
      · rfl
      · exact h1.symm
      · exact h2.symm
      · exact hd
    intro a
    rw [hconst a, ← hconst (Fin.last 3), pot_last]
  · apply h.2
    refine ⟨d, fun a b ha hb ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' : pot c a = pot c x := by
        rcases hall a with rfl | rfl | rfl | rfl
        · rfl
        · exact h1.symm
        · exact h2.symm
        · exact absurd rfl ha
      have hb' : pot c b = pot c x := by
        rcases hall b with rfl | rfl | rfl | rfl
        · rfl
        · exact h1.symm
        · exact h2.symm
        · exact absurd rfl hb
      rw [ha', hb']
    · have ha' : pot c a = pot c x := by
        rcases hall a with rfl | rfl | rfl | rfl
        · rfl
        · exact h1.symm
        · exact h2.symm
        · exact absurd rfl ha
      rw [ha']; exact fun h' ↦ hd h'.symm

/-- At a strong position the annihilated palettes form at most one complementary pair. -/
theorem IsStrong.zero_pair [CharP F 2] {c : Fin 3 → F} (h : IsStrong c) :
    ∃ q : Palette, ∀ p, ev c (pc p) = 0 → p = q ∨ p = q.compl := by
  by_cases hZ : ∃ q : Palette, ev c (pc q) = 0
  · obtain ⟨q, hq⟩ := hZ
    refine ⟨q, fun p hp ↦ ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨x, y, z, hxy, hxz, hyz, hqx, hpx⟩ :=
      palette_pair_cases q p (Ne.symm hne.1) hne.2
    rw [ev_pc_eq_zero_iff c hxy hqx] at hq
    rw [ev_pc_eq_zero_iff c hxz hpx] at hp
    exact h.no_triple hxy hxz hyz hq hp
  · push Not at hZ
    exact ⟨⟨{0, 3}, by decide⟩, fun p hp ↦ absurd hp (hZ p)⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
/-- The combinatorial core of Lemma 3.2: without a complementary pair `q, q⋆`, the remaining
four palettes form a `4`-cycle of `K₄`, whose edges span `D`. -/
theorem four_cycle_span (q : Palette) (a : Fin 3) :
    ∃ R : Finset Palette, (∀ r ∈ R, r ≠ q ∧ r ≠ q.compl) ∧
      ∀ b : Fin 3, (R.filter fun r ↦ b.castSucc ∈ r.compl.1).card % 2 = if b = a then 1 else 0 := by
  revert q a; decide

theorem sum_pc_eq [CharP F 2] (R : Finset Palette) (a : Fin 3)
    (hR : ∀ b : Fin 3, (R.filter fun r ↦ b.castSucc ∈ r.compl.1).card % 2 =
      if b = a then 1 else 0) :
    ∑ r ∈ R, (pc r.compl : Fin 3 → F) = Pi.single a 1 := by
  funext b
  rw [Finset.sum_apply]
  simp only [pc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    CharP.natCast_eq_natCast_mod F 2, hR b]
  by_cases hb : b = a
  · subst hb; simp
  · simp [hb]

/-- **Lemma 3.2** (`lem:strong-surj`), coordinate form. -/
theorem strong_span [CharP F 2] {c : Fin 3 → F} (h : IsStrong c) (v : Fin 3 → F) :
    ∃ l : Palette → F, (∀ p, ev c (pc p) = 0 → l p = 0) ∧ v = ∑ p, l p • pc p.compl := by
  classical
  obtain ⟨q, hq⟩ := h.zero_pair
  choose R hR1 hR2 using four_cycle_span q
  refine ⟨fun p ↦ ∑ a, if p ∈ R a then v a else 0, fun p hp ↦ ?_, ?_⟩
  · apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right]
    intro hpR
    rcases hq p hp with rfl | rfl
    · exact (hR1 a p hpR).1 rfl
    · exact (hR1 a _ hpR).2 rfl
  · have hv : v = ∑ a, v a • (Pi.single a 1 : Fin 3 → F) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    calc v = ∑ a, v a • ∑ r ∈ R a, (pc r.compl : Fin 3 → F) := by
          conv_lhs => rw [hv]
          apply Finset.sum_congr rfl; intro a _
          rw [sum_pc_eq (R a) a (hR2 a)]
      _ = ∑ a, ∑ p, (if p ∈ R a then v a else 0) • (pc p.compl : Fin 3 → F) := by
          apply Finset.sum_congr rfl; intro a _
          simp_rw [ite_smul, zero_smul]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.smul_sum]
      _ = ∑ p, (∑ a, if p ∈ R a then v a else 0) • (pc p.compl : Fin 3 → F) := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_smul]

end CompatibleDecompositions
end GraphPuzzles
