module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# The gaps of a mark system and the labelling of its terminals

* `exists_gap`: the successor `nm` on the marks and the lengths `g` of the gaps.
* `gapPair`, `gapDiff`: the pairing of the terminals by the gaps and its differences.
* `exists_label`: a labelling of the terminals by `Fin h × Fin 4`, whose groups are the letters.
* `card_gaps`: the number of gaps joining two letters is the multiplicity of the pairing
  between the two groups.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Parity

variable {W : Type} [Fintype W] [DecidableEq W] (S : MarkSystem W)

/-- The marks. -/
abbrev Mk : Type := {w : W // S.even w = true}

/-- The mark `w'` follows the mark `w` after a gap of `k` edges. -/
def IsGap (w w' : Mk S) (k : ℕ) : Prop :=
  0 < k ∧ (S.next ^ k) w.1 = w'.1 ∧ ∀ j, 0 < j → j < k → S.even ((S.next ^ j) w.1) = false

theorem isGap_unique {S : MarkSystem W} {w w₁ w₂ : Mk S} {k₁ k₂ : ℕ} (h₁ : IsGap S w w₁ k₁)
    (h₂ : IsGap S w w₂ k₂) : w₁ = w₂ ∧ k₁ = k₂ := by
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with h | h | h
    · have := h₂.2.2 k₁ h₁.1 h
      rw [h₁.2.1, w₁.2] at this
      cases this
    · exact h
    · have := h₁.2.2 k₂ h₂.1 h
      rw [h₂.2.1, w₂.2] at this
      cases this
  subst hk
  exact ⟨Subtype.ext (h₁.2.1.symm.trans h₂.2.1), rfl⟩

theorem isGap_le {S : MarkSystem W} {w₁ w₂ w : Mk S} {k₁ k₂ : ℕ} (h₁ : IsGap S w₁ w k₁)
    (h₂ : IsGap S w₂ w k₂) : k₂ ≤ k₁ := by
  by_contra h
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by omega⟩
  have h3 := h₂.2.1.trans h₁.2.1.symm
  rw [pow_add, Equiv.Perm.mul_apply, (S.next ^ k₁).injective.eq_iff] at h3
  have := h₂.2.2 d (by omega) (by have := h₁.1; omega)
  rw [h3, w₁.2] at this
  cases this

/-- The successor on the marks and the lengths of the gaps. -/
theorem exists_gap (hm : S.Marked) :
    ∃ (nm : Equiv.Perm (Mk S)) (g : Mk S → ℕ), ∀ w, IsGap S w (nm w) (g w) := by
  have h1 : ∀ w : Mk S, ∃ (w' : Mk S) (k : ℕ), IsGap S w w' k := by
    intro w
    refine ⟨⟨_, Nat.find_spec (hm (S.next w.1))⟩, Nat.find (hm (S.next w.1)) + 1,
      by omega, ?_, ?_⟩
    · rw [pow_succ, Equiv.Perm.mul_apply]
    · intro j h0 hj
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min (hm (S.next w.1)) (show j < _ by omega)
      rw [pow_succ, Equiv.Perm.mul_apply]
      simpa using this
  choose f g hg using h1
  have hinj : Function.Injective f := by
    intro w₁ w₂ e
    have h1 := hg w₁
    have h2 := hg w₂
    rw [e] at h1
    have hk := le_antisymm (isGap_le h2 h1) (isGap_le h1 h2)
    rw [hk] at h1
    exact Subtype.ext ((S.next ^ g w₂).injective (h1.2.1.trans h2.2.1.symm))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), g, hg⟩

variable {S}

/-- The pairing of the terminals by the gaps. -/
def gapFun (nm : Equiv.Perm (Mk S)) (x : S.Term) : S.Term :=
  if x.2 = true then (nm x.1, false) else (nm.symm x.1, true)

theorem gapFun_invol (nm : Equiv.Perm (Mk S)) : Function.Involutive (gapFun nm) := by
  rintro ⟨w, b⟩
  cases b <;> simp [gapFun]

/-- The pairing of the terminals by the gaps, as a permutation. -/
def gapPair (nm : Equiv.Perm (Mk S)) : Equiv.Perm S.Term := (gapFun_invol nm).toPerm

@[simp] theorem gapPair_true (nm : Equiv.Perm (Mk S)) (w : Mk S) :
    gapPair nm (w, true) = (nm w, false) := rfl

@[simp] theorem gapPair_false (nm : Equiv.Perm (Mk S)) (w : Mk S) :
    gapPair nm (w, false) = (nm.symm w, true) := rfl

theorem gapPair_gapPair (nm : Equiv.Perm (Mk S)) (x : S.Term) :
    gapPair nm (gapPair nm x) = x := gapFun_invol nm x

/-- The differences prescribed by the gaps. -/
def gapDiff (nm : Equiv.Perm (Mk S)) (g : Mk S → ℕ) (x : S.Term) : ℕ :=
  if x.2 = true then g x.1 + 1 else g (nm.symm x.1) + 1

theorem gapDiff_gapPair (nm : Equiv.Perm (Mk S)) (g : Mk S → ℕ) (x : S.Term) :
    gapDiff nm g (gapPair nm x) = gapDiff nm g x := by
  obtain ⟨w, b⟩ := x
  cases b <;> simp [gapDiff]

theorem gapEq_iff {nm : Equiv.Perm (Mk S)} {g : Mk S → ℕ} (hg : ∀ w, IsGap S w (nm w) (g w))
    (t : S.Term → Fin 4) :
    S.GapEq t ↔ ∀ x, ((t x).val + (t (gapPair nm x)).val + gapDiff nm g x) % 2 = 0 := by
  constructor
  · have key : S.GapEq t → ∀ w, ((t (w, true)).val + (t (nm w, false)).val + g w) % 2 = 1 :=
      fun h w ↦ h w (nm w) (g w) (hg w).1 (hg w).2.1 (hg w).2.2
    rintro h ⟨w, b⟩
    cases b with
    | true =>
      have := key h w
      simp only [gapPair_true, gapDiff, ↓reduceIte]
      omega
    | false =>
      have := key h (nm.symm w)
      rw [Equiv.apply_symm_apply] at this
      simp only [gapPair_false, gapDiff, Bool.false_eq_true, ↓reduceIte]
      omega
  · intro h w w' k h0 h1 h2
    obtain ⟨rfl, rfl⟩ := isGap_unique (hg w) ⟨h0, h1, h2⟩
    have := h (w, true)
    simp only [gapPair_true, gapDiff, ↓reduceIte] at this
    omega

/-! ### The labelling -/

/-- A finite type of `2h` elements with a fixed-point-free involution is `Fin h × Bool`, the
involution exchanging the two values of `Bool`. -/
theorem exists_pairs {M : Type*} [Finite M] {h : ℕ} (p : M → M) (hp : ∀ x, p (p x) = x)
    (hne : ∀ x, p x ≠ x) (hc : Nat.card M = 2 * h) :
    ∃ e : M ≃ Fin h × Bool, ∀ x, e (p x) = ((e x).1, !(e x).2) := by
  let r := Finite.equivFin M
  let R := {x : M // r x < r (p x)}
  let f : R × Bool → M := fun y ↦ if y.2 = true then p y.1.1 else y.1.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, hx⟩, b⟩ ⟨⟨y, hy⟩, c⟩ e
      cases b <;> cases c <;>
        simp only [f, Bool.false_eq_true, ↓reduceIte] at e
      · subst e; rfl
      · subst e
        rw [hp] at hx
        exact absurd hx hy.asymm
      · subst e
        rw [hp] at hy
        exact absurd hy hx.asymm
      · have : x = y := by rw [← hp x, e, hp]
        subst this; rfl
    · intro x
      rcases lt_trichotomy (r x) (r (p x)) with h | h | h
      · exact ⟨(⟨x, h⟩, false), rfl⟩
      · exact absurd (r.injective h).symm (hne x)
      · exact ⟨(⟨p x, by rwa [hp]⟩, true), hp x⟩
  have hR : Nat.card R = h := by
    have := Nat.card_eq_of_bijective f hf
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
    omega
  let ρ : R ≃ Fin h := Finite.equivFinOfCardEq hR
  refine ⟨(Equiv.ofBijective f hf).symm.trans (ρ.prodCongr (Equiv.refl _)), fun x ↦ ?_⟩
  obtain ⟨⟨y, b⟩, rfl⟩ := hf.2 x
  have h1 : p (f (y, b)) = f (y, !b) := by
    cases b <;> simp [f, hp]
  have h2 : ∀ z, (Equiv.ofBijective f hf).symm (f z) = z :=
    fun z ↦ Equiv.ofBijective_symm_apply_apply f hf z
  rw [h1]
  simp only [Equiv.trans_apply, h2, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]

/-- The other mark of the same letter. -/
def pm (w : Mk S) : Mk S := ⟨S.partner w.1, (S.even_partner w.1).trans w.2⟩

/-- A labelling of the terminals: two terminals are in the same group iff their marks have the
same letter. -/
theorem exists_label {h : ℕ} (hc : S.numMarks = 2 * h) :
    ∃ E : S.Term ≃ Fin h × Fin 4, ∀ x y, (E x).1 = (E y).1 ↔ (x.1 = y.1 ∨ x.1 = pm y.1) := by
  obtain ⟨e, he⟩ := exists_pairs (M := Mk S) (h := h) pm
    (fun w ↦ Subtype.ext (S.partner_partner w.1))
    (fun w e ↦ S.partner_ne w.1 (congrArg Subtype.val e)) hc
  let q : Bool × Bool ≃ Fin 4 := Fintype.equivOfCardEq (by simp)
  refine ⟨(e.prodCongr (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.refl _).prodCongr q)), fun x y ↦ ?_⟩
  change (e x.1).1 = (e y.1).1 ↔ _
  rw [← e.injective.eq_iff, ← e.injective.eq_iff (b := pm y.1), he, Prod.ext_iff, Prod.ext_iff]
  cases (e x.1).2 <;> cases (e y.1).2 <;> simp

/-! ### The number of gaps between two letters -/

theorem card_gaps {h : ℕ} {nm : Equiv.Perm (Mk S)} {g : Mk S → ℕ}
    (hg : ∀ w, IsGap S w (nm w) (g w)) (E : S.Term ≃ Fin h × Fin 4)
    (hE : ∀ x y, (E x).1 = (E y).1 ↔ (x.1 = y.1 ∨ x.1 = pm y.1)) (a b : Mk S)
    (hab : (E (a, true)).1 ≠ (E (b, true)).1) :
    Nat.card {i : Fin 4 //
        (E (gapPair nm (E.symm ((E (a, true)).1, i)))).1 = (E (b, true)).1} =
      Nat.card {w : W // S.even w = true ∧ ∃ w', S.NextMark w w' ∧
        (((w = a.1 ∨ w = S.partner a.1) ∧ (w' = b.1 ∨ w' = S.partner b.1)) ∨
          ((w = b.1 ∨ w = S.partner b.1) ∧ (w' = a.1 ∨ w' = S.partner a.1)))} := by
  have hM : ∀ (w c : Mk S) (s : Bool),
      (E (w, s)).1 = (E (c, true)).1 ↔ (w.1 = c.1 ∨ w.1 = S.partner c.1) := by
    intro w c s
    rw [hE, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  let src : S.Term → Mk S := fun x ↦ if x.2 = true then x.1 else nm.symm x.1
  let f : Fin 4 → W := fun i ↦ (src (E.symm ((E (a, true)).1, i))).1
  -- the property of the source of a gap at a terminal of the first letter
  have hnext : ∀ w : Mk S, S.NextMark w.1 (nm w).1 := fun w ↦
    ⟨g w, (hg w).1, (hg w).2.1, (nm w).2, (hg w).2.2⟩
  have hf : ∀ i : {i : Fin 4 //
      (E (gapPair nm (E.symm ((E (a, true)).1, i)))).1 = (E (b, true)).1},
      S.even (f i.1) = true ∧ ∃ w', S.NextMark (f i.1) w' ∧
        (((f i.1 = a.1 ∨ f i.1 = S.partner a.1) ∧ (w' = b.1 ∨ w' = S.partner b.1)) ∨
          ((f i.1 = b.1 ∨ f i.1 = S.partner b.1) ∧ (w' = a.1 ∨ w' = S.partner a.1))) := by
    rintro ⟨i, hi⟩
    have h1 : (E (E.symm ((E (a, true)).1, i))).1 = (E (a, true)).1 := by
      rw [Equiv.apply_symm_apply]
    refine ⟨(src _).2, (nm (src (E.symm ((E (a, true)).1, i)))).1, hnext _, ?_⟩
    simp only [f]
    generalize E.symm ((E (a, true)).1, i) = x at hi h1 ⊢
    obtain ⟨w, s⟩ := x
    cases s with
    | true => exact Or.inl ⟨(hM _ _ _).1 h1, (hM _ _ _).1 hi⟩
    | false =>
      refine Or.inr ⟨(hM _ _ _).1 hi, ?_⟩
      have := (hM _ _ _).1 h1
      simpa only [src, Bool.false_eq_true, ↓reduceIte, Equiv.apply_symm_apply] using this
  refine Nat.card_eq_of_bijective (fun i ↦ ⟨f i.1, hf i⟩) ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ e
    have e0 := congrArg Subtype.val e
    have e1 : src (E.symm ((E (a, true)).1, i)) = src (E.symm ((E (a, true)).1, j)) :=
      Subtype.ext e0
    clear e0 e
    have h1 : (E (E.symm ((E (a, true)).1, i))).1 = (E (a, true)).1 := by
      rw [Equiv.apply_symm_apply]
    have h2 : (E (E.symm ((E (a, true)).1, j))).1 = (E (a, true)).1 := by
      rw [Equiv.apply_symm_apply]
    have key : E.symm ((E (a, true)).1, i) = E.symm ((E (a, true)).1, j) := by
      generalize E.symm ((E (a, true)).1, i) = x at hi h1 e1 ⊢
      generalize E.symm ((E (a, true)).1, j) = y at hj h2 e1 ⊢
      obtain ⟨w, s⟩ := x
      obtain ⟨w', s'⟩ := y
      cases s <;> cases s' <;>
        simp only [src, Bool.false_eq_true, ↓reduceIte] at e1
      · rw [nm.symm.injective e1]
      · subst e1
        exact absurd (h2.symm.trans hi) hab
      · subst e1
        exact absurd (h1.symm.trans hj) hab
      · rw [e1]
    exact Subtype.ext (congrArg Prod.snd (E.symm.injective key))
  · rintro ⟨w, hw, w', hn, h1⟩
    obtain ⟨k, k0, hk, hw', hj⟩ := hn
    obtain ⟨e2, -⟩ := isGap_unique (hg ⟨w, hw⟩) (w₂ := ⟨w', hw'⟩) ⟨k0, hk, hj⟩
    -- the terminal of the gap at the first letter
    have fin : ∀ x : S.Term, (E x).1 = (E (a, true)).1 →
        (E (gapPair nm x)).1 = (E (b, true)).1 → (src x).1 = w →
        ∃ i : {i : Fin 4 //
          (E (gapPair nm (E.symm ((E (a, true)).1, i)))).1 = (E (b, true)).1}, f i.1 = w := by
      intro x hx hx' hs
      have h3 : E.symm ((E (a, true)).1, (E x).2) = x := by
        rw [← hx]
        exact E.symm_apply_apply x
      refine ⟨⟨(E x).2, by rw [h3]; exact hx'⟩, ?_⟩
      simp only [f, h3]
      exact hs
    obtain ⟨i, hi⟩ : ∃ i : {i : Fin 4 //
        (E (gapPair nm (E.symm ((E (a, true)).1, i)))).1 = (E (b, true)).1}, f i.1 = w := by
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine fin (⟨w, hw⟩, true) ((hM _ _ _).2 h1) ?_ rfl
        rw [gapPair_true, e2]
        exact (hM _ _ _).2 h2
      · refine fin (⟨w', hw'⟩, false) ((hM _ _ _).2 h2) ?_ ?_
        · rw [gapPair_false, ← e2, Equiv.symm_apply_apply]
          exact (hM _ _ _).2 h1
        · simp only [src, Bool.false_eq_true, ↓reduceIte, ← e2, Equiv.symm_apply_apply]
    exact ⟨i, Subtype.ext hi⟩

end Parity
end BergeFulkersonPermutation
end GraphPuzzles
