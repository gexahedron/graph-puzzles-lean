module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-!
# Lane Quad: mark systems given by lists of marks

`Slots` describes the marks of a mark system by a finite type of slots in their cyclic order, with
their letters; the conditions of the parity test become finite conditions on the letters.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Quad

variable {W : Type} [Fintype W] [DecidableEq W] {S : MarkSystem W}

theorem nextMark_unique {w a b : W} (ha : S.NextMark w a) (hb : S.NextMark w b) : a = b := by
  obtain ⟨k, k0, rfl, ka, kn⟩ := ha
  obtain ⟨j, j0, rfl, ja, jn⟩ := hb
  rcases lt_trichotomy k j with h | rfl | h
  · rw [jn k k0 h] at ka; exact absurd ka (by decide)
  · rfl
  · rw [kn j j0 h] at ja; exact absurd ja (by decide)

/-- The marks are listed by `mk`, the mark of the slot `x` is followed by the one of `σ x`, and the
letter `l` marks the vertices `a l` and `b l`. -/
structure Slots (S : MarkSystem W) {ι κ : Type} (mk : ι → W) (σ : ι → ι) (lt : ι → κ)
    (a b : κ → W) : Prop where
  inj : Function.Injective mk
  even : ∀ w, S.even w = true ↔ ∃ x, mk x = w
  next : ∀ x, S.NextMark (mk x) (mk (σ x))
  letter : ∀ x, mk x = a (lt x) ∨ mk x = b (lt x)
  part : ∀ l, S.partner (a l) = b l
  ainj : ∀ l l', a l = a l' → l = l'
  ab : ∀ l l', a l ≠ b l'

variable {ι κ : Type} {mk : ι → W} {σ : ι → ι} {lt : ι → κ} {a b : κ → W}

theorem Slots.same (H : Slots S mk σ lt a b) (x y : ι) :
    (mk y = mk x ∨ mk y = S.partner (mk x)) ↔ lt y = lt x := by
  have hb : ∀ l, S.partner (b l) = a l := fun l ↦ by rw [← H.part, S.partner_partner]
  have binj : ∀ l l', b l = b l' → l = l' := fun l l' h ↦ by
    apply H.ainj; rw [← hb, h, hb]
  constructor
  · rcases H.letter x with hx | hx <;> rcases H.letter y with hy | hy <;> rw [hx, hy] <;>
      simp only [H.part, hb]
    · rintro (h | h)
      · exact H.ainj _ _ h
      · exact absurd h (H.ab _ _)
    · rintro (h | h)
      · exact absurd h.symm (H.ab _ _)
      · exact binj _ _ h
    · rintro (h | h)
      · exact absurd h (H.ab _ _)
      · exact H.ainj _ _ h
    · rintro (h | h)
      · exact binj _ _ h
      · exact absurd h.symm (H.ab _ _)
  · intro h
    rcases H.letter x with hx | hx <;> rcases H.letter y with hy | hy <;> rw [hx, hy, h] <;>
      simp only [H.part, hb, true_or, or_true]

theorem Slots.numMarks [Fintype ι] (H : Slots S mk σ lt a b) : S.numMarks = Fintype.card ι := by
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x ↦ (⟨mk x, (H.even _).2 ⟨x, rfl⟩⟩ : {w : W // S.even w = true})) ⟨?_, ?_⟩)).symm
  · intro x y h; exact H.inj (congrArg Subtype.val h)
  · rintro ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := (H.even w).1 hw
    exact ⟨x, rfl⟩

theorem Slots.loopless (H : Slots S mk σ lt a b) (h : ∀ x, lt (σ x) ≠ lt x) : S.Loopless := by
  intro w w' hw hn
  obtain ⟨x, rfl⟩ := (H.even w).1 hw
  obtain rfl := nextMark_unique hn (H.next x)
  have := mt (H.same x (σ x)).1 (h x)
  exact not_or.1 this

/-- The number of steps between the letters `c` and `d`. -/
def steps [Fintype ι] [DecidableEq κ] (σ : ι → ι) (lt : ι → κ) (c d : κ) : ℕ :=
  (Finset.univ.filter fun z ↦
    (lt z = c ∧ lt (σ z) = d) ∨ (lt z = d ∧ lt (σ z) = c)).card

theorem Slots.oddPair [Fintype ι] [DecidableEq κ] (H : Slots S mk σ lt a b)
    (h : ∃ x y : ι, lt y ≠ lt x ∧ steps σ lt (lt x) (lt y) % 2 = 1) : S.OddPair := by
  obtain ⟨x, y, hxy, ho⟩ := h
  have hne := not_or.1 (mt (H.same x y).1 hxy)
  refine ⟨mk x, mk y, (H.even _).2 ⟨x, rfl⟩, (H.even _).2 ⟨y, rfl⟩, hne.1, hne.2, ?_⟩
  rw [← ho, steps, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  have hz : ∀ z, ((lt z = lt x ∧ lt (σ z) = lt y) ∨ (lt z = lt y ∧ lt (σ z) = lt x)) →
      ((mk z = mk x ∨ mk z = S.partner (mk x)) ∧
        (mk (σ z) = mk y ∨ mk (σ z) = S.partner (mk y))) ∨
      ((mk z = mk y ∨ mk z = S.partner (mk y)) ∧
        (mk (σ z) = mk x ∨ mk (σ z) = S.partner (mk x))) := by
    intro z h
    simp only [H.same]
    exact h
  refine (Nat.card_congr (Equiv.ofBijective (fun z ↦ ⟨mk z.1, (H.even _).2 ⟨z.1, rfl⟩,
    mk (σ z.1), H.next z.1, hz z.1 z.2⟩) ⟨?_, ?_⟩)).symm
  · intro z z' h; exact Subtype.ext (H.inj (congrArg Subtype.val h))
  · rintro ⟨w, hw, w', hn, h⟩
    obtain ⟨z, rfl⟩ := (H.even w).1 hw
    obtain rfl := nextMark_unique hn (H.next z)
    simp only [H.same] at h
    exact ⟨⟨z, h⟩, rfl⟩

/-! ### Charts of circuits -/

theorem next_pow {c : ℕ → W} {L : ℕ} (hc : ∀ i < L, S.next (c i) = c ((i + 1) % L)) (k : ℕ) {i : ℕ}
    (hi : i < L) : (S.next ^ k) (c i) = c ((i + k) % L) := by
  induction k with
  | zero => rw [pow_zero, Nat.add_zero, Nat.mod_eq_of_lt hi]; rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, hc _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod]
    rfl

/-- On a circuit listed by `c`, with the marks at the places `f 0 < f 1 < ⋯`, consecutive marks
follow each other. -/
theorem chart_next {c : ℕ → W} {L N : ℕ} (hc : ∀ i < L, S.next (c i) = c ((i + 1) % L))
    (f : Fin (N + 1) → ℕ) (hf : StrictMono f) (hL : ∀ x, f x < L)
    (he : ∀ i < L, S.even (c i) = true ↔ ∃ x, f x = i) (x : Fin (N + 1)) :
    S.NextMark (c (f x)) (c (f (x + 1))) := by
  have hx := hL x
  have hno : ∀ i, i < L → (∀ y, f y ≠ i) → S.even (c i) = false := by
    intro i hi h
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨y, hy⟩ := (he i hi).1 h'
    exact h y hy
  rcases Nat.lt_or_ge (x.val + 1) (N + 1) with h | h
  · have e : (x + 1).val = x.val + 1 := Fin.val_add_one_of_lt (by
      rw [Fin.lt_def, Fin.val_last]; omega)
    have h1 : f x < f (x + 1) := hf (by rw [Fin.lt_def]; omega)
    have h2 := hL (x + 1)
    refine ⟨f (x + 1) - f x, by omega, ?_, (he _ h2).2 ⟨_, rfl⟩, ?_⟩
    · rw [next_pow hc _ hx, Nat.mod_eq_of_lt (by omega)]
      congr 1; omega
    · intro j j0 jk
      rw [next_pow hc _ hx, Nat.mod_eq_of_lt (by omega)]
      refine hno _ (by omega) fun y hy ↦ ?_
      have h3 : x < y := hf.lt_iff_lt.1 (by omega)
      have h4 : y < x + 1 := hf.lt_iff_lt.1 (by omega)
      rw [Fin.lt_def] at h3 h4
      omega
  · have e : x + 1 = 0 := by
      have : x = Fin.last N := Fin.ext (by rw [Fin.val_last]; omega)
      rw [this, Fin.last_add_one]
    rw [e]
    have h2 := hL 0
    have h5 : ∀ y, f 0 ≤ f y := fun y ↦ hf.monotone (Fin.zero_le y)
    have h6 : ∀ y, f y ≤ f x := fun y ↦ hf.monotone (by rw [Fin.le_def]; omega)
    refine ⟨L - f x + f 0, by omega, ?_, (he _ h2).2 ⟨_, rfl⟩, ?_⟩
    · rw [next_pow hc _ hx, show f x + (L - f x + f 0) = f 0 + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt h2]
    · intro j j0 jk
      rw [next_pow hc _ hx]
      refine hno _ (Nat.mod_lt _ (by omega)) fun y hy ↦ ?_
      have h7 := h5 y
      have h8 := h6 y
      rcases Nat.lt_or_ge (f x + j) L with h9 | h9
      · rw [Nat.mod_eq_of_lt h9] at hy; omega
      · rw [Nat.mod_eq_sub_mod h9, Nat.mod_eq_of_lt (by omega)] at hy; omega

/-- A circuit with a mark is marked. -/
theorem chart_marked {c : ℕ → W} {L : ℕ} (hc : ∀ i < L, S.next (c i) = c ((i + 1) % L)) {i j : ℕ}
    (hi : i < L) (hj : j < L) (he : S.even (c j) = true) :
    ∃ k : ℕ, S.even ((S.next ^ k) (c i)) = true := by
  refine ⟨L - i + j, ?_⟩
  rw [next_pow hc _ hi, show i + (L - i + j) = j + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj, he]

/-- Sorting distinct numbers. -/
theorem exists_sort {N : ℕ} (E : Fin N → ℕ) (hE : Function.Injective E) :
    ∃ o : Fin N → Fin N, StrictMono fun k ↦ E (o k) := by
  have hc : (Finset.univ.image E).card = N := by
    rw [Finset.card_image_of_injective _ hE, Finset.card_univ, Fintype.card_fin]
  have h : ∀ k, ∃ i, E i = (Finset.univ.image E).orderEmbOfFin hc k := by
    intro k
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem (Finset.univ.image E) hc k)
    exact ⟨i, hi⟩
  choose o ho using h
  refine ⟨o, fun k k' hk ↦ ?_⟩
  simp only [ho]
  exact (Finset.orderEmbOfFin _ hc).strictMono hk

/-! ### The two words -/

/-- The successor of the slots of two words. -/
def rot (N M : ℕ) : Fin (N + 1) ⊕ Fin (M + 1) → Fin (N + 1) ⊕ Fin (M + 1)
  | .inl x => .inl (x + 1)
  | .inr x => .inr (x + 1)

/-- The letters of the words `2 1` and `o₀ o₁ o₂ o₃ 0 3`. -/
def twoWords (o : Fin 4 → Fin 4) : Fin 2 ⊕ Fin 6 → Fin 4 :=
  Sum.elim ![2, 1] ![o 0, o 1, o 2, o 3, 0, 3]

/-- The condition on two consecutive letters `x`, `y` in the exterior: distinct, and not `3` before
`0`. -/
def Before (x y : Fin 4) : Prop := x ≠ y ∧ ¬ (x = 3 ∧ y = 0)

instance (x y : Fin 4) : Decidable (Before x y) := by unfold Before; infer_instance

theorem twoWords_check : ∀ o0 o1 o2 o3 : Fin 4, Before o0 o1 → Before o0 o2 → Before o0 o3 →
    Before o1 o2 → Before o1 o3 → Before o2 o3 →
    (∀ x, twoWords ![o0, o1, o2, o3] (rot 1 5 x) ≠ twoWords ![o0, o1, o2, o3] x) ∧
    ∃ x y, twoWords ![o0, o1, o2, o3] y ≠ twoWords ![o0, o1, o2, o3] x ∧
      steps (rot 1 5) (twoWords ![o0, o1, o2, o3]) (twoWords ![o0, o1, o2, o3] x)
        (twoWords ![o0, o1, o2, o3] y) % 2 = 1 := by
  decide +kernel

end Quad
end BergeFulkersonPermutation
end GraphPuzzles
