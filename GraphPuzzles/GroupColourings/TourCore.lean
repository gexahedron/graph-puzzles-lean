module

public import GraphPuzzles.GroupColourings.Dihedral
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Quotient

@[expose] public section

/-!
# Lemma q-exists (GP V.3, Lemma 3.1), in abstract form

The ordinary vertices form a finite set `X`.  The edges of `R` give a fixed-point-free
involution `r` of `X`, the circuits of `F` are the fibres of `cyc : X → W`, and
`ε : X → {1, -1}` takes each value equally often on every circuit.  The numbers
`d : W → ℕ` satisfy the componentwise parity condition: every set of circuits closed under
the edges of `R` contains an even number of circuits `C` with `d C` odd.

We construct `q : X → {1, -1}`, constant on the edges of `R`, such that
`b_C(q) = ∑_{cyc x = C} ε x q x` vanishes when `d C = 0` and is non-zero when `d C = 1`.

The proof follows the paper.  A *sign pairing* `π` pairs the ordinary vertices of each circuit
into transitions of opposite sign; the closed alternating trails are the orbits of
`⟨r, π⟩`.  Choosing the pairing with the largest number of pairs of points on a common trail,
the swap argument of the paper shows that all ordinary vertices of a circuit lie on one trail
(`exists_good_pairing`).  The marked transitions are chosen at the circuits with `d C` odd;
the paper marks one transition at each circuit with `d C = 1` and one more at a circuit with
`d C` odd and at least `3` when needed, and marking every circuit with `d C` odd is the same
argument.  The values of `q` are obtained from a potential over `ℤ₂` on the graph whose
vertices are the edges of `R` and whose edges are the transitions.
-/

namespace GraphPuzzles.GroupColourings

open Equiv Equiv.Perm
open scoped BigOperators

set_option linter.unusedSectionVars false

/-- Signs: `0 ↦ 1` and `1 ↦ -1`. -/
def sgn (a : ZMod 2) : ZMod 3 := if a = 0 then 1 else -1

theorem sgn_add : ∀ a b : ZMod 2, sgn (a + b) = sgn a * sgn b := by decide

theorem sgn_cases : ∀ a : ZMod 2, sgn a = 1 ∨ sgn a = -1 := by decide

theorem sgn_zero : sgn 0 = 1 := rfl

theorem sgn_one : sgn 1 = -1 := by decide

theorem sign_ne_neg : ∀ e : ZMod 3, (e = 1 ∨ e = -1) → e ≠ -e := by decide

theorem sign_flip : ∀ a b : ZMod 3, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → b ≠ a → -b = a := by
  decide

section Tour

variable {X W : Type*} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W]

/-- A pairing of the ordinary vertices of every circuit into pairs of opposite sign. -/
def IsSignPairing (cyc : X → W) (ε : X → ZMod 3) (π : Perm X) : Prop :=
  (∀ x, π (π x) = x) ∧ (∀ x, cyc (π x) = cyc x) ∧ (∀ x, ε (π x) = -ε x)

/-- A sign pairing exists when both signs occur equally often on every circuit. -/
theorem exists_signPairing (cyc : X → W) (ε : X → ZMod 3) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (hbal : ∀ C, (Finset.univ.filter fun x ↦ cyc x = C ∧ ε x = 1).card =
      (Finset.univ.filter fun x ↦ cyc x = C ∧ ε x = -1).card) :
    ∃ π : Perm X, IsSignPairing cyc ε π := by
  classical
  have hcard : ∀ C, Fintype.card {a : {x // ε x = 1} // cyc a.1 = C} =
      Fintype.card {b : {x // ε x = -1} // cyc b.1 = C} := by
    intro C
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ ε x = 1)
        (fun x ↦ cyc x = C)),
      Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ ε x = -1)
        (fun x ↦ cyc x = C)), Fintype.card_subtype, Fintype.card_subtype]
    have := hbal C
    simp only [and_comm] at this ⊢
    exact this
  let β : {x // ε x = 1} ≃ {x // ε x = -1} :=
    Equiv.ofFiberEquiv (f := fun a ↦ cyc a.1) (g := fun b ↦ cyc b.1)
      (fun C ↦ Fintype.equivOfCardEq (hcard C))
  have hβ : ∀ a, cyc (β a).1 = cyc a.1 := fun a ↦
    Equiv.ofFiberEquiv_map (f := fun a : {x // ε x = 1} ↦ cyc a.1)
      (g := fun b : {x // ε x = -1} ↦ cyc b.1) _ a
  have hm1 : (-1 : ZMod 3) ≠ 1 := by decide
  let f : X → X := fun x ↦
    if h : ε x = 1 then (β ⟨x, h⟩).1 else if h' : ε x = -1 then (β.symm ⟨x, h'⟩).1 else x
  have hfP : ∀ a : {x // ε x = 1}, f a.1 = (β a).1 := by
    intro a; simp [f, a.2]
  have hfN : ∀ b : {x // ε x = -1}, f b.1 = (β.symm b).1 := by
    intro b
    have : ε b.1 ≠ 1 := by rw [b.2]; exact hm1
    simp only [f]
    rw [dite_eq_right this, dite_eq_left b.2]
  have hinv : Function.Involutive f := by
    intro x
    rcases hε x with h | h
    · rw [hfP ⟨x, h⟩, hfN (β ⟨x, h⟩)]; simp
    · rw [hfN ⟨x, h⟩, hfP (β.symm ⟨x, h⟩)]; simp
  refine ⟨hinv.toPerm f, fun x ↦ hinv x, fun x ↦ ?_, fun x ↦ ?_⟩
  · change cyc (f x) = cyc x
    rcases hε x with h | h
    · rw [hfP ⟨x, h⟩]; exact hβ _
    · rw [hfN ⟨x, h⟩]
      have := hβ (β.symm ⟨x, h⟩)
      simp only [Equiv.apply_symm_apply] at this
      exact this.symm
  · change ε (f x) = -ε x
    rcases hε x with h | h
    · rw [hfP ⟨x, h⟩, (β ⟨x, h⟩).2, h]
    · rw [hfN ⟨x, h⟩, (β.symm ⟨x, h⟩).2, h, neg_neg]

/-- The number of ordered pairs of points on a common alternating closed trail. -/
noncomputable def trailCount (r π : Perm X) : ℕ := by
  classical exact (Finset.univ.filter fun p : X × X ↦ TrailRel r π p.1 p.2).card

variable (cyc : X → W) (ε : X → ZMod 3) (hε : ∀ x, ε x = 1 ∨ ε x = -1)
  {r : Perm X} (hr : ∀ x, r (r x) = x) (hr0 : ∀ x, r x ≠ x)

include hε hr hr0 in
/-- **The swap.** If two ordinary vertices of one circuit lie on different trails, exchanging
two transitions of these trails at that circuit merges the trails and strictly increases the
number of pairs of points on a common trail. -/
theorem exists_better_pairing {π : Perm X} (hπ : IsSignPairing cyc ε π) {u v : X}
    (huv : cyc u = cyc v) (hn : ¬ TrailRel r π u v) :
    ∃ π', IsSignPairing cyc ε π' ∧ trailCount r π < trailCount r π' := by
  classical
  obtain ⟨hπ1, hπ2, hπ3⟩ := hπ
  have hπ0 : ∀ x, π x ≠ x := fun x h ↦ sign_ne_neg (ε x) (hε x) (by rw [← hπ3, h])
  obtain ⟨a', hca', hεa', hna'⟩ :
      ∃ a', cyc a' = cyc u ∧ ε a' = ε u ∧ ¬ TrailRel r π u a' := by
    by_cases he : ε v = ε u
    · exact ⟨v, huv.symm, he, hn⟩
    · refine ⟨π v, by rw [hπ2]; exact huv.symm, ?_, ?_⟩
      · rw [hπ3]
        exact sign_flip (ε u) (ε v) (hε u) (hε v) he
      · intro h
        exact hn (TrailRel.trans' hr hπ1 h (TrailRel.symm' hr hπ1 (trailRel_π hr hπ1 v)))
  set b := π u with hb
  set b' := π a' with hb'
  set σ := swap b b' with hσ
  have hcb : cyc b = cyc u := hπ2 u
  have hcb' : cyc b' = cyc u := by rw [hb', hπ2, hca']
  have hεb : ε b = ε b' := by rw [hb, hb', hπ3, hπ3, hεa']
  have hσc : ∀ z, cyc (σ z) = cyc z := by
    intro z; rw [hσ, swap_apply_def]
    split_ifs with h1 h2
    · rw [hcb', h1, hcb]
    · rw [hcb, h2, hcb']
    · rfl
  have hσε : ∀ z, ε (σ z) = ε z := by
    intro z; rw [hσ, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hεb]
    · rw [h2, hεb]
    · rfl
  set π' := σ * π * σ with hπ'
  have hvalid : IsSignPairing cyc ε π' := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp [hπ', mul_apply, hσ, hπ1]
    · simp only [hπ', mul_apply]; rw [hσc, hπ2, hσc]
    · simp only [hπ', mul_apply]; rw [hσε, hπ3, hσε]
  set s := π * r with hs
  set σ₁ := swap u a' * s with hσ₁
  have hs' : π' * r = swap b b' * σ₁ := by
    have hsw : swap u a' * π = π * swap b b' := by
      have := swap_apply_apply π b b'
      rw [hb, hb', hπ1, hπ1] at this
      rw [this]; simp only [mul_assoc, inv_mul_cancel, mul_one]; rfl
    rw [hπ', hσ₁, hs, ← hσ, mul_assoc, mul_assoc, ← mul_assoc π, ← hsw]
    simp only [mul_assoc]
  have hnot_s : ¬ s.SameCycle u a' := fun h ↦ hna' (Or.inl h)
  have htrub : TrailRel r π u b := trailRel_π hr hπ1 u
  have htrb'a : TrailRel r π b' a' := TrailRel.symm' hr hπ1 (trailRel_π hr hπ1 a')
  have hnot_σ₁ : ¬ σ₁.SameCycle b b' := by
    have h1 : ¬ s.SameCycle u b := by
      intro h
      have hrb : s.SameCycle (r u) b := ⟨1, by simp [hs, hb, hr]⟩
      exact not_sameCycle_apply_self hr hπ1 hr0 hπ0 u (h.trans hrb.symm)
    have h2 : ¬ s.SameCycle a' b := by
      intro h
      exact hna' (TrailRel.symm' hr hπ1 (TrailRel.trans' hr hπ1 (Or.inl h)
        (TrailRel.symm' hr hπ1 htrub)))
    rw [hσ₁, sameCycle_swap_mul_iff_of_outside s u a' h1 h2]
    intro h
    exact hna' (TrailRel.trans' hr hπ1 htrub (TrailRel.trans' hr hπ1 (Or.inl h) htrb'a))
  have hmono : ∀ x y, s.SameCycle x y → (π' * r).SameCycle x y := by
    intro x y h
    rw [hs']
    exact SameCycle.swap_mul σ₁ hnot_σ₁ (SameCycle.swap_mul s hnot_s h)
  have hsub : (Finset.univ.filter fun p : X × X ↦ TrailRel r π p.1 p.2) ⊆
      (Finset.univ.filter fun p : X × X ↦ TrailRel r π' p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with h | h
    · exact Or.inl (hmono _ _ h)
    · exact Or.inr (hmono _ _ h)
  have hnew : TrailRel r π' u a' := by
    left
    rw [hs']
    exact SameCycle.swap_mul σ₁ hnot_σ₁ (sameCycle_swap_mul_left_right s hnot_s)
  refine ⟨π', hvalid, ?_⟩
  unfold trailCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsub]
  exact ⟨(u, a'), by simpa using hnew, by simpa using hna'⟩

include hε hr hr0 in
/-- **Merging the trails.** Some sign pairing puts all ordinary vertices of each circuit on a
single alternating closed trail. -/
theorem exists_good_pairing
    (hbal : ∀ C, (Finset.univ.filter fun x ↦ cyc x = C ∧ ε x = 1).card =
      (Finset.univ.filter fun x ↦ cyc x = C ∧ ε x = -1).card) :
    ∃ π, IsSignPairing cyc ε π ∧ ∀ u v, cyc u = cyc v → TrailRel r π u v := by
  classical
  obtain ⟨π₀, h₀⟩ := exists_signPairing cyc ε hε hbal
  obtain ⟨π, hπmem, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (IsSignPairing cyc ε)) (trailCount r) ⟨π₀, by simpa using h₀⟩
  have hπ := (Finset.mem_filter.mp hπmem).2
  refine ⟨π, hπ, fun u v huv ↦ ?_⟩
  by_contra hn
  obtain ⟨π', hπ', hlt⟩ := exists_better_pairing cyc ε hε hr hr0 hπ huv hn
  have := hmax π' (by simpa using hπ')
  omega


/-- The partition of the ordinary vertices into the ends of the edges of `R`. -/
def rSetoid (r : Perm X) (hr : ∀ x, r (r x) = x) : Setoid X where
  r x y := y = x ∨ y = r x
  iseqv := by
    refine ⟨fun x ↦ Or.inl rfl, fun {x y} h ↦ ?_, fun {x y z} h₁ h₂ ↦ ?_⟩
    · rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hr x).symm
    · rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (hr x)

private theorem ind_or {a b : X} (hab : a ≠ b) (x : X) :
    (if x = a ∨ x = b then (1 : ZMod 2) else 0) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  by_cases h1 : x = a
  · subst h1; simp [hab]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem sum_ind_or (Z : Finset X) {a b : X} (hab : a ≠ b) :
    ∑ x ∈ Z, (if x = a ∨ x = b then (1 : ZMod 2) else 0) =
      (if a ∈ Z then 1 else 0) + (if b ∈ Z then 1 else 0) := by
  rw [Finset.sum_congr rfl (fun x _ ↦ ind_or hab x), Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']

include hε hr hr0 in
/-- **Lemma q-exists (Lemma 3.1).** -/
theorem q_exists (d : W → ℕ)
    (hbal : ∀ C, (Finset.univ.filter fun x ↦ cyc x = C ∧ ε x = 1).card =
      (Finset.univ.filter fun x ↦ cyc x = C ∧ ε x = -1).card)
    (hpar : ∀ Z : Finset W, (∀ x, cyc x ∈ Z → cyc (r x) ∈ Z) →
      Even (Z.filter fun C ↦ Odd (d C)).card) :
    ∃ q : X → ZMod 3, (∀ x, q x = 1 ∨ q x = -1) ∧ (∀ x, q (r x) = q x) ∧
      ∀ C, (d C = 0 → ∑ x ∈ Finset.univ.filter (fun x ↦ cyc x = C), ε x * q x = 0) ∧
        (d C = 1 → ∑ x ∈ Finset.univ.filter (fun x ↦ cyc x = C), ε x * q x ≠ 0) := by
  classical
  obtain ⟨π, ⟨hπ1, hπ2, hπ3⟩, hgood⟩ := exists_good_pairing cyc ε hε hr hr0 hbal
  have hm1 : (-1 : ZMod 3) ≠ 1 := by decide
  -- circuits with `d C` odd carry a vertex of sign `1`
  have hodd : ∀ C, Odd (d C) → ∃ x, cyc x = C ∧ ε x = 1 := by
    intro C hC
    have hne : ∃ x, cyc x = C := by
      by_contra hno
      push Not at hno
      have := hpar {C} (fun x hx ↦ absurd (Finset.mem_singleton.mp hx) (hno x))
      rw [Finset.filter_singleton, ite_eq_left hC, Finset.card_singleton] at this
      exact Nat.not_even_one this
    obtain ⟨x, hx⟩ := hne
    by_contra hno
    push Not at hno
    have h1 : (Finset.univ.filter fun y ↦ cyc y = C ∧ ε y = 1) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      exact hno y
    have h2 := hbal C
    rw [h1, Finset.card_empty, eq_comm, Finset.card_eq_zero] at h2
    have hx' : x ∈ Finset.univ.filter (fun y ↦ cyc y = C ∧ ε y = -1) := by
      simp [hx, (hε x).resolve_left (hno x hx)]
    rw [h2] at hx'
    simp at hx'
  choose vC hvC using hodd
  set Mk : Finset X := Finset.univ.filter fun x ↦ ∃ C, ∃ h : Odd (d C), vC C h = x with hMk
  have hMk_mem : ∀ x, x ∈ Mk ↔ ∃ h : Odd (d (cyc x)), vC (cyc x) h = x := by
    intro x
    simp only [hMk, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨C, h, rfl⟩
      rw [(hvC C h).1]; exact ⟨h, rfl⟩
    · rintro ⟨h, hx⟩; exact ⟨_, h, hx⟩
  have hMk_ε : ∀ x ∈ Mk, ε x = 1 := by
    intro x hx
    obtain ⟨h, hx⟩ := (hMk_mem x).mp hx
    rw [← hx]; exact (hvC _ h).2
  -- the graph of transitions
  let P := Quotient (rSetoid r hr)
  let mk : X → P := Quotient.mk (rSetoid r hr)
  have hmk : ∀ x y, mk x = mk y ↔ x = y ∨ x = r y := by
    intro x y
    change Quotient.mk _ x = Quotient.mk _ y ↔ _
    rw [Quotient.eq]
    change y = x ∨ y = r x ↔ _
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hr x).symm
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hr y).symm
  have hmk_r : ∀ x, mk (r x) = mk x := fun x ↦ (hmk _ _).mpr (Or.inr rfl)
  let ends : X → Fin 2 → P := fun x ↦ ![mk x, mk (π x)]
  set S : Finset X := Finset.univ.filter fun x ↦ ε x = 1 with hS
  let lab : X → ZMod 2 := fun x ↦ if x ∈ Mk then 1 else 0
  obtain ⟨g, hg⟩ := exists_potential_zmod2 ends S lab (by
    intro Z hZS hev
    have hZε : ∀ x ∈ Z, ε x = 1 := fun x hx ↦ (Finset.mem_filter.mp (hZS hx)).2
    let t : X → X := fun y ↦ if ε y = 1 then y else π y
    have ht_ind : ∀ y, (if t y ∈ Z then (1 : ZMod 2) else 0) =
        (if y ∈ Z then 1 else 0) + (if π y ∈ Z then 1 else 0) := by
      intro y
      by_cases hy : ε y = 1
      · have : π y ∉ Z := fun h ↦ hm1 (by have := hZε _ h; rw [hπ3, hy] at this; exact this)
        simp [t, hy, this]
      · have : y ∉ Z := fun h ↦ hy (hZε _ h)
        simp [t, hy, this]
    have hpdeg : ∀ y, pdeg ends Z (mk y) =
        (if t y ∈ Z then 1 else 0) + (if t (r y) ∈ Z then 1 else 0) := by
      intro y
      have hyr : y ≠ r y := fun h ↦ hr0 y h.symm
      have hπyr : π y ≠ π (r y) := fun h ↦ hyr (π.injective h)
      have e0 : ∀ x, (if mk x = mk y then (1 : ZMod 2) else 0) =
          if x = y ∨ x = r y then 1 else 0 := by
        intro x; simp only [hmk]
      have e1 : ∀ x, (if mk (π x) = mk y then (1 : ZMod 2) else 0) =
          if x = π y ∨ x = π (r y) then 1 else 0 := by
        intro x
        have : (π x = y ∨ π x = r y) ↔ (x = π y ∨ x = π (r y)) := by
          constructor
          · rintro (h | h)
            · left; rw [← h, hπ1]
            · right; rw [← h, hπ1]
          · rintro (h | h)
            · left; rw [h, hπ1]
            · right; rw [h, hπ1]
        simp only [hmk, this]
      rw [pdeg, Finset.sum_congr rfl (fun x _ ↦ (Fin.sum_univ_two _ : _ =
        (if mk x = mk y then (1 : ZMod 2) else 0) + (if mk (π x) = mk y then 1 else 0))),
        Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ ↦ e0 x),
        Finset.sum_congr rfl (fun x _ ↦ e1 x), sum_ind_or Z hyr, sum_ind_or Z hπyr,
        ht_ind, ht_ind]
      abel
    have hT_r : ∀ y, t y ∈ Z ↔ t (r y) ∈ Z := by
      intro y
      have h := hev (mk y)
      rw [hpdeg] at h
      by_cases h1 : t y ∈ Z <;> by_cases h2 : t (r y) ∈ Z <;> simp_all
    have hT_π : ∀ y, t (π y) = t y := by
      intro y
      by_cases hy : ε y = 1
      · have : ε (π y) ≠ 1 := by rw [hπ3, hy]; exact hm1
        simp [t, hy, this, hπ1]
      · have : ε (π y) = 1 := by
          rw [hπ3, (hε y).resolve_left hy, neg_neg]
        simp [t, hy, this]
    set T : Finset X := Finset.univ.filter fun y ↦ t y ∈ Z with hT
    have hTmem : ∀ y, y ∈ T ↔ t y ∈ Z := by intro y; simp [hT]
    have hT_s : ∀ y, y ∈ T → (π * r) y ∈ T := by
      intro y hy
      rw [hTmem, mul_apply, hT_π, ← hT_r]
      exact (hTmem y).mp hy
    have hT_cyc : ∀ y y', y ∈ T → cyc y = cyc y' → y' ∈ T := by
      intro y y' hy hyy'
      rcases hgood y y' hyy' with h | h
      · exact mem_of_sameCycle_of_closed hT_s h hy
      · have := mem_of_sameCycle_of_closed hT_s h hy
        rw [hTmem, hT_r, hr] at this
        exact (hTmem y').mpr (by rw [hT_r]; exact (hT_r _).mpr (by rw [hr]; exact this))
    set Zc := T.image cyc with hZc
    have hZc_cl : ∀ x, cyc x ∈ Zc → cyc (r x) ∈ Zc := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      have hxT := hT_cyc y x hy hyx
      refine Finset.mem_image.mpr ⟨r x, ?_, rfl⟩
      rw [hTmem, ← hT_r]; exact (hTmem x).mp hxT
    have heven := hpar Zc hZc_cl
    have hcard : (Z.filter fun x ↦ x ∈ Mk).card = (Zc.filter fun C ↦ Odd (d C)).card := by
      symm
      apply Finset.card_bij (fun C hC ↦ vC C (Finset.mem_filter.mp hC).2)
      · intro C hC
        obtain ⟨hCZ, hCo⟩ := Finset.mem_filter.mp hC
        obtain ⟨y, hy, hyC⟩ := Finset.mem_image.mp hCZ
        have hv := hvC C hCo
        have hvT : vC C hCo ∈ T := hT_cyc y _ hy (by rw [hyC, hv.1])
        rw [hTmem] at hvT
        simp only [t, hv.2, ite_true] at hvT
        refine Finset.mem_filter.mpr ⟨hvT, (hMk_mem _).mpr ?_⟩
        rw [hv.1]; exact ⟨hCo, rfl⟩
      · intro C₁ h₁ C₂ h₂ heq
        have := congrArg cyc heq
        rwa [(hvC _ _).1, (hvC _ _).1] at this
      · intro x hx
        obtain ⟨hxZ, hxM⟩ := Finset.mem_filter.mp hx
        obtain ⟨ho, hvx⟩ := (hMk_mem x).mp hxM
        refine ⟨cyc x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, ?_, rfl⟩, ho⟩, hvx⟩
        rw [hTmem]; simp only [t, hZε x hxZ, ite_true]; exact hxZ
    simp only [lab]
    rw [Finset.sum_boole, hcard]
    exact (ZMod.natCast_eq_zero_iff_even).mpr heven)
  -- the values of `q`
  let q : X → ZMod 3 := fun x ↦ sgn (g (mk x))
  have hqπ : ∀ x, ε x = 1 → q (π x) = q x * sgn (lab x) := by
    intro x hx
    have h := hg x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    simp only [ends, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    simp only [q]
    rw [← sgn_add, ← h]
    congr 1; abel
  refine ⟨q, fun x ↦ sgn_cases _, fun x ↦ by simp only [q, hmk_r], fun C ↦ ?_⟩
  -- the sums `b_C`
  have hb : ∑ x ∈ Finset.univ.filter (fun x ↦ cyc x = C), ε x * q x =
      ∑ x ∈ (Finset.univ.filter (fun x ↦ cyc x = C ∧ ε x = 1)).filter (· ∈ Mk), -q x := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ ε x = 1)]
    have hneg : ∑ x ∈ (Finset.univ.filter (fun x ↦ cyc x = C)).filter (fun x ↦ ¬ ε x = 1),
        ε x * q x = ∑ x ∈ (Finset.univ.filter (fun x ↦ cyc x = C)).filter (fun x ↦ ε x = 1),
          -q (π x) := by
      symm
      apply Finset.sum_nbij' (fun x ↦ π x) (fun x ↦ π x)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨by rw [hπ2]; exact hx.1, ?_⟩
        rw [hπ3, hx.2]; exact hm1
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        refine ⟨by rw [hπ2]; exact hx.1, ?_⟩
        rw [hπ3, (hε x).resolve_left hx.2, neg_neg]
      · intro x _; exact hπ1 x
      · intro x _; exact hπ1 x
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [hπ3, hx.2]; ring
    rw [hneg, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_filter]
    rw [Finset.filter_filter]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hqπ x hx.2, hx.2]
    by_cases hxM : x ∈ Mk
    · simp only [lab, ite_eq_left hxM, sgn_one]
      have : (2 : ZMod 3) = -1 := by decide
      ring_nf; rw [this]; ring
    · simp only [lab, ite_eq_right hxM, sgn_zero]; ring
  rw [hb]
  constructor
  · intro hd
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨ho, -⟩ := (hMk_mem x).mp hx.2
    rw [hx.1.1, hd] at ho
    exact absurd ho (by decide)
  · intro hd
    have ho : Odd (d C) := by rw [hd]; decide
    have hset : (Finset.univ.filter (fun x ↦ cyc x = C ∧ ε x = 1)).filter (· ∈ Mk) =
        {vC C ho} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxC, -⟩, hxM⟩
        obtain ⟨h, hvx⟩ := (hMk_mem x).mp hxM
        subst hxC
        exact hvx.symm
      · rintro rfl
        refine ⟨hvC C ho, (hMk_mem _).mpr ?_⟩
        rw [(hvC C ho).1]; exact ⟨ho, rfl⟩
    rw [hset, Finset.sum_singleton, neg_ne_zero]
    rcases sgn_cases (g (mk (vC C ho))) with h | h <;> simp only [q, h] <;> decide

end Tour

end GraphPuzzles.GroupColourings
