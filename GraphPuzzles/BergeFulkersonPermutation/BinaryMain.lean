module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# The count of binary assignments

`binaryStatement`: when the prescribed terminal words are binary, the number of valid assignments
has the parity of the number of prescribed words satisfying the gap equations.

Exchanging the colours `2` and `3` is an involution on the assignments counted, whose fixed
points are the binary assignments. A binary assignment is valid iff the two edges at every
unmarked vertex differ, and it is determined by its terminal word because every circuit is marked.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Binary

variable {W : Type} [Fintype W] [DecidableEq W] (S : MarkSystem W)

/-- Exchange of the colours `2` and `3`. -/
def sw : Equiv.Perm (Fin 4) := Equiv.swap 2 3

theorem sw_sw (a : Fin 4) : sw (sw a) = a := Equiv.swap_apply_self 2 3 a

theorem sw_eq_iff (a : Fin 4) : sw a = a ↔ a.val < 2 := by
  revert a; decide

/-- The two edges at every unmarked vertex differ. -/
def Alt (c : W → Fin 4) : Prop :=
  ∀ w, S.even w = false → c (S.next.symm w) ≠ c w

theorem pair_eq : ∀ a b a' b' : Fin 4, a.val < 2 → b.val < 2 → a'.val < 2 → b'.val < 2 →
    a ≠ b → a' ≠ b' → ({a, b} : Finset (Fin 4)) = {a', b'} := by
  decide

/-- A binary assignment is valid iff it alternates at the unmarked vertices. -/
theorem valid_iff_alt {c : W → Fin 4} (hc : ∀ w, (c w).val < 2) : S.Valid c ↔ Alt S c := by
  constructor
  · exact fun h w hw ↦ (h w hw).1
  · intro h w hw
    exact ⟨h w hw, pair_eq _ _ _ _ (hc _) (hc _) (hc _) (hc _) (h w hw)
      (h _ ((S.even_partner w).trans hw))⟩

theorem valid_sw {c : W → Fin 4} (h : S.Valid c) : S.Valid fun w ↦ sw (c w) := by
  intro w hw
  obtain ⟨h1, h2⟩ := h w hw
  refine ⟨fun e ↦ h1 (sw.injective e), ?_⟩
  have := congrArg (Finset.image sw) h2
  simpa only [Finset.image_insert, Finset.image_singleton] using this

theorem term_sw (c : W → Fin 4) (hb : ∀ x, (S.term c x).val < 2) :
    S.term (fun w ↦ sw (c w)) = S.term c := by
  funext x
  refine Eq.trans ?_ ((sw_eq_iff _).2 (hb x))
  simp only [MarkSystem.term]
  split_ifs <;> rfl

/-- In a binary alternating assignment the colours alternate along a gap. -/
theorem alt_pow {c : W → Fin 4} (hc : ∀ w, (c w).val < 2) (h : Alt S c) (w : W) (k : ℕ)
    (hk : ∀ j, 0 < j → j ≤ k → S.even ((S.next ^ j) w) = false) :
    ((c w).val + (c ((S.next ^ k) w)).val + k) % 2 = 0 := by
  induction k with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply]; omega
  | succ k ih =>
    have h1 := ih fun j h0 h1 ↦ hk j h0 (by omega)
    have h2 := h _ (hk (k + 1) (by omega) le_rfl)
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at h2
    rw [pow_succ', Equiv.Perm.mul_apply]
    have h3 := hc ((S.next ^ k) w)
    have h4 := hc (S.next ((S.next ^ k) w))
    have h5 := fun e ↦ h2 (Fin.ext e)
    omega

theorem gapEq_term {c : W → Fin 4} (hc : ∀ w, (c w).val < 2) (h : Alt S c) :
    S.GapEq (S.term c) := by
  intro w w' k hk hw hj
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := alt_pow S hc h w.1 k fun j h0 h1 ↦ hj j h0 (by omega)
  have h2 : S.next.symm w'.1 = (S.next ^ k) w.1 := by
    rw [← hw, pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  simp only [MarkSystem.term, ↓reduceIte, Bool.false_eq_true, h2]
  omega

/-- A binary alternating assignment is determined by its terminal word. -/
theorem eq_of_term_eq (hm : S.Marked) {c d : W → Fin 4} (hc : ∀ w, (c w).val < 2)
    (hd : ∀ w, (d w).val < 2) (h : Alt S c) (h' : Alt S d) (e : S.term c = S.term d) :
    c = d := by
  have key : ∀ (k : ℕ) (w : W), S.even ((S.next ^ k) (S.next w)) = true → c w = d w := by
    have base : ∀ w, S.even (S.next w) = true → c w = d w := by
      intro w hw
      have := congrFun e (⟨S.next w, hw⟩, false)
      simpa only [MarkSystem.term, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply]
        using this
    intro k
    induction k with
    | zero => exact fun w hw ↦ base w hw
    | succ k ih =>
      intro w hw
      cases hn : S.even (S.next w) with
      | true => exact base w hn
      | false =>
        have h1 := h _ hn
        have h2 := h' _ hn
        rw [pow_succ, Equiv.Perm.mul_apply] at hw
        have h3 := ih _ hw
        rw [Equiv.symm_apply_apply] at h1 h2
        have h4 := fun e ↦ h1 (Fin.ext e)
        have h5 := fun e ↦ h2 (Fin.ext e)
        have := hc w
        have := hd w
        have := hc (S.next w)
        have := hd (S.next w)
        have := congrArg Fin.val h3
        apply Fin.ext
        omega
  funext w
  obtain ⟨k, hk⟩ := hm (S.next w)
  exact key k w hk

/-- A binary word satisfying the gap equations is the terminal word of a binary alternating
assignment. -/
theorem exists_of_gapEq (hm : S.Marked) {t : S.Term → Fin 4} (ht : ∀ x, (t x).val < 2)
    (hg : S.GapEq t) : ∃ c : W → Fin 4, (∀ w, (c w).val < 2) ∧ Alt S c ∧ S.term c = t := by
  -- the first mark after the edge `w → next w`
  have first : ∀ w, ∃ (k : ℕ) (m : {w : W // S.even w = true}), (S.next ^ (k + 1)) w = m.1 ∧
      ∀ j, 0 < j → j < k + 1 → S.even ((S.next ^ j) w) = false := by
    intro w
    refine ⟨Nat.find (hm (S.next w)), ⟨_, Nat.find_spec (hm (S.next w))⟩, ?_, ?_⟩
    · rw [pow_succ, Equiv.Perm.mul_apply]
    · intro j h0 hj
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min (hm (S.next w)) (show j < _ by omega)
      rw [pow_succ, Equiv.Perm.mul_apply]
      simpa using this
  choose K M hM hK using first
  have uniq : ∀ w k (m : {w : W // S.even w = true}), (S.next ^ (k + 1)) w = m.1 →
      (∀ j, 0 < j → j < k + 1 → S.even ((S.next ^ j) w) = false) → K w = k ∧ M w = m := by
    intro w k m h1 h2
    have hk : K w = k := by
      rcases lt_trichotomy (K w) k with h | h | h
      · have := h2 (K w + 1) (by omega) (by omega)
        rw [hM, (M w).2] at this
        cases this
      · exact h
      · have := hK w (k + 1) (by omega) (by omega)
        rw [h1, m.2] at this
        cases this
    refine ⟨hk, Subtype.ext ?_⟩
    rw [← hM, hk, h1]
  refine ⟨fun w ↦ ⟨((t (M w, false)).val + K w) % 2, by omega⟩, fun w ↦ Nat.mod_lt _ (by omega),
    ?_, ?_⟩
  · intro w hw e
    obtain ⟨h1, h2⟩ := uniq (S.next.symm w) (K w + 1) (M w)
      (by rw [pow_succ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, hM]) (by
        intro j h0 hj
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
        rcases Nat.eq_zero_or_pos j with rfl | h
        · exact hw
        · exact hK w j h (by omega))
    have := congrArg Fin.val e
    simp only [h1, h2] at this
    omega
  · funext ⟨w, b⟩
    apply Fin.ext
    cases b with
    | true =>
      have h1 := hg w (M w.1) (K w.1 + 1) (by omega) (hM w.1) (hK w.1)
      have := ht (w, true)
      simp only [MarkSystem.term, ↓reduceIte]
      omega
    | false =>
      obtain ⟨h1, h2⟩ := uniq (S.next.symm w.1) 0 w
        (by rw [zero_add, pow_one, Equiv.apply_symm_apply]) (fun j _ _ ↦ by omega)
      have := ht (w, false)
      simp only [MarkSystem.term, Bool.false_eq_true, ↓reduceIte, h1, h2]
      omega

theorem binaryStatement : BinaryStatement := by
  classical
  intro W _ _ S S₂ hm hb
  let f : {c : W → Fin 4 // S.Valid c ∧ S.term c ∈ S₂} →
      {c : W → Fin 4 // S.Valid c ∧ S.term c ∈ S₂} := fun c ↦
    ⟨fun w ↦ sw (c.1 w), valid_sw S c.2.1, by rw [term_sw S c.1 (hb _ c.2.2)]; exact c.2.2⟩
  have hf : Function.Involutive f := fun c ↦ Subtype.ext (funext fun w ↦ sw_sw _)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Equiv.Perm.card_fixedPoints_modEq (f := hf.toPerm) (p := 2) (n := 1)
    (by ext1 c; exact hf c)
  have hbin : ∀ c : {c : W → Fin 4 // S.Valid c ∧ S.term c ∈ S₂}, f c = c ↔
      ∀ w, (c.1 w).val < 2 := by
    intro c
    rw [Subtype.ext_iff, funext_iff]
    exact forall_congr' fun w ↦ sw_eq_iff _
  let g : Function.fixedPoints hf.toPerm → {t : S.Term → Fin 4 // t ∈ S₂ ∧ S.GapEq t} :=
    fun c ↦ ⟨S.term c.1.1, c.1.2.2, gapEq_term S ((hbin c.1).1 c.2)
      ((valid_iff_alt S ((hbin c.1).1 c.2)).1 c.1.2.1)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro c d e
      have hc := (hbin c.1).1 c.2
      have hd := (hbin d.1).1 d.2
      exact Subtype.ext (Subtype.ext (eq_of_term_eq S hm hc hd
        ((valid_iff_alt S hc).1 c.1.2.1) ((valid_iff_alt S hd).1 d.1.2.1)
        (congrArg Subtype.val e)))
    · rintro ⟨t, ht, hgap⟩
      obtain ⟨c, hc, ha, rfl⟩ := exists_of_gapEq S hm (hb t ht) hgap
      exact ⟨⟨⟨c, (valid_iff_alt S hc).2 ha, ht⟩, (hbin _).2 hc⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact h1

end Binary
end BergeFulkersonPermutation
end GraphPuzzles
