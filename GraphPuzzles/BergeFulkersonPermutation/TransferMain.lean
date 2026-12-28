module

public import GraphPuzzles.BergeFulkersonPermutation.TransferPairing

@[expose] public section

/-!
# The boundary expansion

`transferStatement : TransferStatement`. A choice `σ` is "straight" or "crossed" at every odd
pair `{w, partner w}`. Modulo two an assignment is valid iff the number of choices compatible
with it is odd; for a fixed choice the assignments are counted by `pairing`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Transfer

variable {W : Type} [Fintype W] [DecidableEq W] (S : MarkSystem W)

/-- The choices at the odd pairs. -/
def Choice : Type :=
  {σ : W → Bool // (∀ w, σ (S.partner w) = σ w) ∧ ∀ w, S.even w = true → σ w = false}

instance : Finite (Choice S) := by unfold Choice; infer_instance

/-- The values of an assignment at the edge ends. -/
def ends (c : W → Fin 4) (x : W × Bool) : Fin 4 := if x.2 = true then c x.1 else c (S.next.symm x.1)

/-- The other end of the edge. -/
def eps (x : W × Bool) : W × Bool :=
  if x.2 = true then (S.next x.1, false) else (S.next.symm x.1, true)

/-- The exchange of the ends at the odd pairs. -/
def swp (σ : W → Bool) (x : W × Bool) : W × Bool :=
  if S.even x.1 = true then x else (S.partner x.1, xor x.2 (σ x.1))

/-- The assignment is compatible with the choice. -/
def Good (c : W → Fin 4) (σ : W → Bool) : Prop := ∀ x, ends S c (swp S σ x) = ends S c x

theorem eps_eps (x : W × Bool) : eps S (eps S x) = x := by
  obtain ⟨w, _ | _⟩ := x <;> simp [eps]

theorem eps_ne (x : W × Bool) : eps S x ≠ x := by
  obtain ⟨w, _ | _⟩ := x <;> simp [eps]

theorem swp_swp (σ : Choice S) (x : W × Bool) : swp S σ.1 (swp S σ.1 x) = x := by
  obtain ⟨w, s⟩ := x
  by_cases h : S.even w = true <;>
    simp [swp, h, S.even_partner, S.partner_partner, σ.2.1]

theorem swp_fix (σ : W → Bool) (x : W × Bool) :
    swp S σ x = x ↔ ∃ t : S.Term, (t.1.1, t.2) = x := by
  obtain ⟨w, s⟩ := x
  constructor
  · intro h
    by_cases hw : S.even w = true
    · exact ⟨(⟨w, hw⟩, s), rfl⟩
    · simp only [swp, hw, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      exact absurd h.1 (S.partner_ne w)
  · rintro ⟨t, ht⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    simp [swp, t.1.2]

/-- Compatibility at one vertex. -/
def GoodAt (c : W → Fin 4) (w : W) (s : Bool) : Prop :=
  if s = true then c (S.next.symm (S.partner w)) = c w ∧ c (S.partner w) = c (S.next.symm w)
  else c (S.partner w) = c w ∧ c (S.next.symm (S.partner w)) = c (S.next.symm w)

theorem good_iff (c : W → Fin 4) (σ : W → Bool) :
    Good S c σ ↔ ∀ w, S.even w = false → GoodAt S c w (σ w) := by
  constructor
  · intro h w hw
    have h1 := h (w, true)
    have h2 := h (w, false)
    cases hs : σ w <;> simp_all [GoodAt, swp, ends]
  · rintro h ⟨w, s⟩
    cases hw : S.even w
    · have := h w hw
      cases hs : σ w <;> cases s <;> simp_all [GoodAt, swp, ends]
    · simp [swp, hw]

/-- The indicator at an odd pair, on colours. -/
theorem pair_iff : ∀ a b c d : Fin 4, (a ≠ b ∧ ({a, b} : Finset (Fin 4)) = {c, d}) ↔
    a ≠ b ∧ ((c = b ∧ d = a) ∨ (d = b ∧ c = a)) := by decide

theorem valid_iff (c : W → Fin 4) : S.Valid c ↔ ∀ w, S.even w = false →
    c (S.next.symm w) ≠ c w ∧ ∃ s, GoodAt S c w s := by
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ ?_
  rw [pair_iff]
  simp [GoodAt, or_comm]

/-- Compatibility at one end of a pair is compatibility at the other. -/
theorem goodAt_partner {c : W → Fin 4} {w : W} {s : Bool} (h : GoodAt S c w s) :
    GoodAt S c (S.partner w) s := by
  cases s <;> simp_all [GoodAt, S.partner_partner]

/-- Modulo two the number of compatible choices is the indicator of validity. -/
theorem card_good (c : W → Fin 4) [Decidable (S.Valid c)] :
    Nat.card {σ : Choice S // Good S c σ.1} % 2 = if S.Valid c then 1 else 0 := by
  classical
  split_ifs with hv
  · rw [valid_iff] at hv
    have huniq : ∀ w, S.even w = false → ∀ s s', GoodAt S c w s → GoodAt S c w s' → s = s' := by
      intro w hw s s' h h'
      have hne := (hv w hw).1
      cases s <;> cases s' <;> simp only [GoodAt, Bool.false_eq_true, ↓reduceIte] at h h' ⊢
      · exact (hne (h.2.symm.trans h'.1)).elim
      · exact (hne (h'.2.symm.trans h.1)).elim
    let τ : W → Bool := fun w ↦ if h : S.even w = false then (hv w h).2.choose else false
    have hτ : ∀ w, S.even w = false → GoodAt S c w (τ w) := by
      intro w h
      simp only [τ, h, ↓reduceDIte]
      exact (hv w h).2.choose_spec
    have hc : Nat.card {σ : Choice S // Good S c σ.1} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      constructor
      · constructor
        intro σ σ'
        apply Subtype.ext
        apply Subtype.ext
        funext w
        cases hw : S.even w
        · exact huniq w hw _ _ ((good_iff S c _).mp σ.2 w hw) ((good_iff S c _).mp σ'.2 w hw)
        · rw [σ.1.2.2 w hw, σ'.1.2.2 w hw]
      · refine ⟨⟨⟨τ, fun w ↦ ?_, fun w hw ↦ by simp [τ, hw]⟩, (good_iff S c _).mpr hτ⟩⟩
        cases hw : S.even w
        · have hp : S.even (S.partner w) = false := by rw [S.even_partner, hw]
          exact huniq _ hp _ _ (hτ _ hp) (goodAt_partner S (hτ w hw))
        · simp [τ, hw, S.even_partner]
    rw [hc]
  · by_cases hne : Nonempty {σ : Choice S // Good S c σ.1}
    · obtain ⟨σ₀⟩ := hne
      have h0 := (good_iff S c _).mp σ₀.2
      have : ∃ w, S.even w = false ∧ c (S.next.symm w) = c w := by
        by_contra hcon
        push Not at hcon
        exact hv ((valid_iff S c).mpr fun w hw ↦ ⟨hcon w hw, _, h0 w hw⟩)
      obtain ⟨w₀, hw₀, heq⟩ := this
      have hall : ∀ s, GoodAt S c w₀ s := by
        have := h0 w₀ hw₀
        intro s
        cases hs : σ₀.1.1 w₀ <;> cases s <;> simp_all [GoodAt]
      let P : W → Prop := fun w ↦ w = w₀ ∨ w = S.partner w₀
      have hP : ∀ w, P (S.partner w) ↔ P w := by
        intro w
        have h1 : S.partner w = w₀ ↔ w = S.partner w₀ :=
          ⟨fun h ↦ by rw [← h, S.partner_partner], fun h ↦ by rw [h, S.partner_partner]⟩
        have h2 : S.partner w = S.partner w₀ ↔ w = w₀ :=
          ⟨fun h ↦ by rw [← S.partner_partner w, h, S.partner_partner], fun h ↦ by rw [h]⟩
        simp only [P, h1, h2, or_comm]
      have hPe : ∀ w, P w → S.even w = false := by
        rintro w (rfl | rfl)
        · exact hw₀
        · rw [S.even_partner, hw₀]
      have hPg : ∀ w, P w → ∀ s, GoodAt S c w s := by
        rintro w (rfl | rfl) s
        · exact hall s
        · exact goodAt_partner S (hall s)
      refine card_even_of_involution (fun σ ↦
        ⟨⟨fun w ↦ if P w then !σ.1.1 w else σ.1.1 w, ?_, ?_⟩, ?_⟩) ?_ ?_
      · intro w; simp only [hP, σ.1.2.1]
      · intro w hw
        have : ¬ P w := fun h ↦ by simp [hPe w h] at hw
        simp only [this, ↓reduceIte, σ.1.2.2 w hw]
      · rw [good_iff]
        intro w hw
        by_cases h : P w
        · exact hPg w h _
        · simp only [h, ↓reduceIte]
          exact (good_iff S c _).mp σ.2 w hw
      · intro σ
        apply Subtype.ext
        apply Subtype.ext
        funext w
        by_cases h : P w <;> simp [h]
      · intro σ h
        have := congrFun (congrArg (fun τ ↦ τ.1.1) h) w₀
        simp [P] at this
    · rw [not_nonempty_iff] at hne
      simp

/-- For a fixed choice the assignments are the invariant functions on the edge ends. -/
theorem card_choice (σ : W → Bool) (A : Set (S.Term → Fin 4)) :
    Nat.card {c : W → Fin 4 // Good S c σ ∧ S.term c ∈ A} =
      Nat.card {f : W × Bool → Fin 4 // (∀ x, f (eps S x) = f x) ∧ (∀ x, f (swp S σ x) = f x) ∧
        (fun t : S.Term ↦ f (t.1.1, t.2)) ∈ A} := by
  have hends : ∀ f : W × Bool → Fin 4, (∀ x, f (eps S x) = f x) →
      ends S (fun w ↦ f (w, true)) = f := by
    intro f hf
    funext x
    obtain ⟨w, _ | _⟩ := x
    · simpa [eps, ends] using hf (w, false)
    · simp [ends]
  refine Nat.card_congr
    { toFun := fun c ↦ ⟨ends S c.1, ?_, c.2.1, c.2.2⟩
      invFun := fun f ↦ ⟨fun w ↦ f.1 (w, true), ?_, ?_⟩
      left_inv := fun c ↦ Subtype.ext <| funext fun w ↦ by simp [ends]
      right_inv := fun f ↦ Subtype.ext (hends f.1 f.2.1) }
  · rintro ⟨w, _ | _⟩ <;> simp [eps, ends]
  · unfold Good
    rw [hends f.1 f.2.1]
    exact f.2.2.1
  · change (fun t : S.Term ↦ ends S (fun w ↦ f.1 (w, true)) (t.1.1, t.2)) ∈ A
    rw [hends f.1 f.2.1]
    exact f.2.2.2

/-- The expansion modulo two. -/
theorem card_expand [Fintype (Choice S)] (A : Set (S.Term → Fin 4)) :
    (Nat.card {c : W → Fin 4 // S.Valid c ∧ S.term c ∈ A} : ZMod 2) =
      ∑ σ : Choice S, (Nat.card {c : W → Fin 4 // Good S c σ.1 ∧ S.term c ∈ A} : ZMod 2) := by
  classical
  have hcard : ∀ {α : Type} [Fintype α] (p : α → Prop),
      (Nat.card {x // p x} : ZMod 2) = ∑ x, if p x then 1 else 0 := by
    intro α _ p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  simp only [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hA : S.term c ∈ A
  · simp only [hA, and_true]
    rw [← hcard, ← ZMod.natCast_mod, card_good]
    split_ifs <;> simp
  · simp [hA]

/-- **The boundary expansion.** -/
theorem transferStatement : TransferStatement := by
  classical
  intro W _ _ S S₁ S₂ h
  have := Fintype.ofFinite (Choice S)
  refine (ZMod.natCast_eq_natCast_iff' _ _ 2).mp ?_
  rw [card_expand, card_expand]
  refine Finset.sum_congr rfl fun σ _ ↦ (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr ?_
  rw [card_choice, card_choice]
  rcases pairing (eps S) (swp S σ.1) (eps_eps S) (eps_ne S) (swp_swp S σ)
    (fun t : S.Term ↦ (t.1.1, t.2))
    (fun t t' ht ↦ Prod.ext (Subtype.ext (Prod.mk.inj ht).1) (Prod.mk.inj ht).2)
    (swp_fix S σ.1) with h0 | ⟨J, hJ, hJ', hc⟩
  · rw [h0, h0]
  · rw [hc, hc]
    exact h J hJ hJ'

end Transfer
end BergeFulkersonPermutation
end GraphPuzzles
