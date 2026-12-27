module

public import GraphPuzzles.RemovableCircuits.RootedDefs

@[expose] public section

/-!
# Compression of segments: one circuit

One of the two alternating Hamilton circuits, read from the site `v` (position `0`) in the
direction of the chosen segment, which ends at the position `pw` of the site `w`; the
complementary segment occupies the later positions.  The compressed circuit has the retained
sites in the same order.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Compress

/-- A numbering of an alternating Hamilton circuit with links `p` by `0, …, N`: the circuit
enters the site `x` at the slot `inn x` and leaves it at the other slot. -/
structure COrd {S : Type} (p : S × Bool → S × Bool) (N : ℕ) where
  site : ℕ → S
  pos : S → ℕ
  inn : S → Bool
  pos_le : ∀ x, pos x ≤ N
  site_pos : ∀ x, site (pos x) = x
  pos_site : ∀ i, i ≤ N → pos (site i) = i
  step : ∀ i, i < N → p (site i, !inn (site i)) = (site (i + 1), inn (site (i + 1)))
  back : ∀ i, i < N → p (site (i + 1), inn (site (i + 1))) = (site i, !inn (site i))
  last : p (site N, !inn (site N)) = (site 0, inn (site 0))
  first : p (site 0, inn (site 0)) = (site N, !inn (site N))

namespace COrd

variable {S : Type} {p : S × Bool → S × Bool} {N : ℕ} (O : COrd p N)

theorem pos_inj {x y : S} (h : O.pos x = O.pos y) : x = y := by
  rw [← O.site_pos x, h, O.site_pos]

theorem site_eq {x : S} {i : ℕ} (h : O.pos x = i) : O.site i = x := by
  rw [← h, O.site_pos]

/-- Every slot is the entering or the leaving slot of its site. -/
theorem slot_cases (x : S × Bool) : x = (x.1, O.inn x.1) ∨ x = (x.1, !O.inn x.1) := by
  obtain ⟨s, b⟩ := x
  cases b <;> cases O.inn s <;> simp

include O in
theorem invol (x : S × Bool) : p (p x) = x := by
  rcases O.slot_cases x with h | h
  · rw [h]
    rcases Nat.eq_zero_or_pos (O.pos x.1) with h0 | h0
    · have e := O.site_eq h0
      have := O.first
      rw [e] at this
      rw [this, O.last, e]
    · obtain ⟨i, hi⟩ : ∃ i, O.pos x.1 = i + 1 := ⟨O.pos x.1 - 1, by omega⟩
      have e := O.site_eq hi
      have hl := O.pos_le x.1
      have := O.back i (by omega)
      rw [e] at this
      rw [this, O.step i (by omega), e]
  · rw [h]
    have e := O.site_pos x.1
    rcases Nat.lt_or_ge (O.pos x.1) N with h0 | h0
    · have := O.step _ h0
      rw [e] at this
      rw [this, O.back _ h0, e]
    · have hN : O.pos x.1 = N := le_antisymm (O.pos_le _) h0
      rw [hN] at e
      have := O.last
      rw [e] at this
      rw [this, O.first, e]

/-- Along the complementary segment: from the slot leaving `w` forwards. -/
theorem fwd (c : S × Bool → Bool) (pw j : ℕ) (hj : pw ≤ j) (hN : j ≤ N)
    (hH : ∀ i, pw < i → i ≤ j → c (O.site i, !O.inn (O.site i)) = c (O.site i, O.inn (O.site i)))
    (hL : ∀ i, pw ≤ i → i < j → c (O.site (i + 1), O.inn (O.site (i + 1))) =
      c (O.site i, !O.inn (O.site i))) :
    c (O.site j, !O.inn (O.site j)) = c (O.site pw, !O.inn (O.site pw)) := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [hH (j + 1) (by omega) le_rfl, hL j hj (by omega)]
    exact ih (by omega) (fun i h1 h2 ↦ hH i h1 (by omega)) (fun i h1 h2 ↦ hL i h1 (by omega))

/-- Along the complementary segment: from the slot entering `v` backwards. -/
theorem bwd (c : S × Bool → Bool) (d j : ℕ) (hd : j + d = N)
    (hH : ∀ i, j < i → i ≤ N → c (O.site i, !O.inn (O.site i)) = c (O.site i, O.inn (O.site i)))
    (hL : ∀ i, j ≤ i → i < N → c (O.site (i + 1), O.inn (O.site (i + 1))) =
      c (O.site i, !O.inn (O.site i)))
    (hZ : c (O.site 0, O.inn (O.site 0)) = c (O.site N, !O.inn (O.site N))) :
    c (O.site j, !O.inn (O.site j)) = c (O.site 0, O.inn (O.site 0)) := by
  induction d generalizing j with
  | zero => obtain rfl : j = N := by omega
            exact hZ.symm
  | succ d ih =>
    rw [← hL j le_rfl (by omega), ← hH (j + 1) (by omega) (by omega)]
    exact ih (j + 1) (by omega) (fun i h1 h2 ↦ hH i (by omega) h2)
      (fun i h1 h2 ↦ hL i (by omega) h2)

end COrd

/-- The compression of one circuit: `φ` sends the new root to `v` and the other sites of the
compressed graph to the retained sites, preserving the order; `ε` compares the slots. -/
structure Track {S S' : Type} {p : S × Bool → S × Bool} {p' : S' × Bool → S' × Bool} {N n : ℕ}
    (O : COrd p N) (O' : COrd p' n) (φ : S' → S) (ε : S' → Bool) (pw : ℕ) : Prop where
  pw_le : pw ≤ N
  zero : O.pos (φ (O'.site 0)) = 0
  lt : ∀ k, O.pos (φ k) < pw
  mono : ∀ k l, O'.pos k < O'.pos l → O.pos (φ k) < O.pos (φ l)
  inn : ∀ k, O'.pos k ≠ 0 → O.inn (φ k) = xor (O'.inn k) (ε k)

namespace Track

variable {S S' : Type} {p : S × Bool → S × Bool} {p' : S' × Bool → S' × Bool} {N n : ℕ}
  {O : COrd p N} {O' : COrd p' n} {φ : S' → S} {ε : S' → Bool} {pw : ℕ}

/-- The last retained site (or `v`) at a position at most `i`. -/
def fl (O : COrd p N) (O' : COrd p' n) (φ : S' → S) (i : ℕ) : S' :=
  O'.site (Nat.findGreatest (fun j ↦ O.pos (φ (O'.site j)) ≤ i) n)

section
variable (T : Track O O' φ ε pw)
include T

theorem mono_le {k l : S'} (h : O.pos (φ k) ≤ O.pos (φ l)) : O'.pos k ≤ O'.pos l := by
  by_contra hc
  have := T.mono l k (by omega)
  omega

theorem inj {k l : S'} (h : φ k = φ l) : k = l :=
  O'.pos_inj (le_antisymm (T.mono_le (by rw [h])) (T.mono_le (by rw [h])))

theorem pos_pos {k : S'} (h : O'.pos k ≠ 0) : 0 < O.pos (φ k) := by
  have := T.mono (O'.site 0) k (by rw [O'.pos_site 0 (Nat.zero_le _)]; omega)
  omega

theorem fl_le (i : ℕ) : O.pos (φ (fl O O' φ i)) ≤ i := by
  have := Nat.findGreatest_spec (P := fun j ↦ O.pos (φ (O'.site j)) ≤ i) (Nat.zero_le n)
    (by rw [T.zero]; omega)
  exact this

omit T in
theorem fl_max (i : ℕ) (k : S') (h : O.pos (φ k) ≤ i) : O'.pos k ≤ O'.pos (fl O O' φ i) := by
  unfold fl
  rw [O'.pos_site _ (Nat.findGreatest_le _)]
  exact Nat.le_findGreatest (O'.pos_le k) (by rw [O'.site_pos]; exact h)

theorem fl_ret (k : S') : fl O O' φ (O.pos (φ k)) = k :=
  O'.pos_inj (le_antisymm (T.mono_le (T.fl_le _)) (fl_max _ _ le_rfl))

theorem fl_skip (i : ℕ) (h : ∀ k, O.pos (φ k) ≠ i + 1) : fl O O' φ (i + 1) = fl O O' φ i := by
  refine O'.pos_inj (le_antisymm (fl_max _ _ ?_) (fl_max _ _ ?_))
  · have := T.fl_le (i + 1)
    have := h (fl O O' φ (i + 1))
    omega
  · have := T.fl_le i
    omega

/-- The retained site before a retained site. -/
theorem fl_pred (i : ℕ) (k : S') (h : O.pos (φ k) = i + 1) :
    O'.pos k = O'.pos (fl O O' φ i) + 1 := by
  have h1 : O'.pos (fl O O' φ i) < O'.pos k := by
    by_contra hc
    have := T.fl_le i
    rcases Nat.lt_or_ge (O'.pos k) (O'.pos (fl O O' φ i)) with h2 | h2
    · have := T.mono _ _ h2
      omega
    · have := O'.pos_inj (le_antisymm h2 (by omega))
      rw [← this] at h
      omega
  by_contra hc
  have hk := O'.pos_le k
  have e := O'.pos_site (O'.pos (fl O O' φ i) + 1) (by omega)
  have h2 := T.mono (O'.site (O'.pos (fl O O' φ i) + 1)) k (by omega)
  have h3 := fl_max (O := O) (O' := O') (φ := φ) i (O'.site (O'.pos (fl O O' φ i) + 1)) (by omega)
  omega

theorem fl_end : O'.pos (fl O O' φ (pw - 1)) = n := by
  refine le_antisymm (O'.pos_le _) ?_
  have := fl_max (O := O) (O' := O') (φ := φ) (pw - 1) (O'.site n) (by have := T.lt (O'.site n); omega)
  rwa [O'.pos_site n le_rfl] at this

theorem link_pred (i : ℕ) (k : S') (h : O.pos (φ k) = i + 1) :
    p' (fl O O' φ i, !O'.inn (fl O O' φ i)) = (k, O'.inn k) ∧
    p' (k, O'.inn k) = (fl O O' φ i, !O'.inn (fl O O' φ i)) := by
  have h1 := T.fl_pred i k h
  have h2 := O'.pos_le k
  have a := O'.step (O'.pos (fl O O' φ i)) (by omega)
  have b := O'.back (O'.pos (fl O O' φ i)) (by omega)
  rw [← h1, O'.site_pos, O'.site_pos] at a b
  exact ⟨a, b⟩

theorem link_end :
    p' (fl O O' φ (pw - 1), !O'.inn (fl O O' φ (pw - 1))) = (O'.site 0, O'.inn (O'.site 0)) := by
  have := O'.last
  rwa [O'.site_eq T.fl_end] at this

/-- Expansion of a link of the compressed circuit, for any reflexive and transitive relation:
from the slot leaving `φ (fl i)` to the slot leaving the site at position `i`. -/
theorem reach (E : S × Bool → S × Bool → Prop) (hr : ∀ x, E x x)
    (ht : ∀ x y z, E x y → E y z → E x z) (k : S')
    (hL : ∀ i, i + 1 < pw → fl O O' φ i = k →
      E (O.site i, !O.inn (O.site i)) (O.site (i + 1), O.inn (O.site (i + 1))))
    (hH : ∀ i, i + 1 < pw → fl O O' φ i = k → (∀ l, φ l ≠ O.site (i + 1)) →
      E (O.site (i + 1), O.inn (O.site (i + 1))) (O.site (i + 1), !O.inn (O.site (i + 1))))
    (i : ℕ) (hi : i < pw) (hk : fl O O' φ i = k) :
    E (φ k, !O.inn (φ k)) (O.site i, !O.inn (O.site i)) := by
  induction i with
  | zero =>
    have := T.fl_le 0
    rw [hk] at this
    rw [O.site_eq (Nat.le_zero.mp this)]
    exact hr _
  | succ i ih =>
    by_cases h : ∃ l, O.pos (φ l) = i + 1
    · obtain ⟨l, hl⟩ := h
      have := T.fl_ret l
      rw [hl, hk] at this
      subst this
      rw [O.site_eq hl]
      exact hr _
    · push Not at h
      have e := T.fl_skip i h
      rw [hk] at e
      have hN := T.pw_le
      refine ht _ _ _ (ih (by omega) e.symm) (ht _ _ _ (hL i hi e.symm) (hH i hi e.symm ?_))
      intro l hl
      exact h l (by rw [hl, O.pos_site _ (by omega)])

end

/-- The bit of a link of the chosen segment. -/
def bit (O : COrd p N) (O' : COrd p' n) (φ : S' → S) (pw : ℕ) (d' : S' × Bool → Bool) (i : ℕ) :
    Bool :=
  decide (i < pw) && d' (fl O O' φ i, !O'.inn (fl O O' φ i))

/-- The expansion of a set of links of the compressed circuit. -/
def ex (O : COrd p N) (O' : COrd p' n) (φ : S' → S) (pw : ℕ) (d' : S' × Bool → Bool)
    (x : S × Bool) : Bool :=
  if x.2 = O.inn x.1 then decide (O.pos x.1 ≠ 0) && bit O O' φ pw d' (O.pos x.1 - 1)
  else bit O O' φ pw d' (O.pos x.1)

variable (d' : S' × Bool → Bool)

theorem ex_out (x : S) : ex O O' φ pw d' (x, !O.inn x) = bit O O' φ pw d' (O.pos x) := by
  simp [ex]

theorem ex_in (x : S) (i : ℕ) (h : O.pos x = i + 1) :
    ex O O' φ pw d' (x, O.inn x) = bit O O' φ pw d' i := by
  simp [ex, h]

theorem ex_in_zero (x : S) (h : O.pos x = 0) : ex O O' φ pw d' (x, O.inn x) = false := by
  simp [ex, h]

theorem bit_ge (i : ℕ) (h : pw ≤ i) : bit O O' φ pw d' i = false := by
  simp [bit, h]

/-- The slot of `J` at a slot of a retained site. -/
def emb (φ : S' → S) (ε : S' → Bool) (y : S' × Bool) : S × Bool := (φ y.1, xor y.2 (ε y.1))

theorem emb_flip (y : S' × Bool) : emb φ ε (flipSlot y) = flipSlot (emb φ ε y) := by
  simp [emb, flipSlot]

variable (T : Track O O' φ ε pw)
include T

theorem emb_in (k : S') (h : O'.pos k ≠ 0) : emb φ ε (k, O'.inn k) = (φ k, O.inn (φ k)) := by
  simp [emb, T.inn k h]

theorem emb_out (k : S') (h : O'.pos k ≠ 0) : emb φ ε (k, !O'.inn k) = (φ k, !O.inn (φ k)) := by
  simp [emb, T.inn k h]

theorem ex_symm (x : S × Bool) : ex O O' φ pw d' (p x) = ex O O' φ pw d' x := by
  have hN := T.pw_le
  have key : ∀ s, ex O O' φ pw d' (p (s, !O.inn s)) = ex O O' φ pw d' (s, !O.inn s) := by
    intro s
    rw [ex_out]
    have e := O.site_pos s
    rcases Nat.lt_or_ge (O.pos s) N with h0 | h0
    · have := O.step _ h0
      rw [e] at this
      rw [this, ex_in d' _ _ (O.pos_site _ h0)]
    · have hs : O.pos s = N := le_antisymm (O.pos_le _) h0
      have := O.last
      rw [O.site_eq hs] at this
      rw [this, ex_in_zero d' _ (O.pos_site 0 (Nat.zero_le _)), bit_ge d' _ (by omega)]
  rcases O.slot_cases x with h | h
  · have hi := O.invol x
    rcases O.slot_cases (p x) with h' | h'
    · -- impossible: the partner of an entering slot is a leaving slot
      exfalso
      rcases Nat.eq_zero_or_pos (O.pos x.1) with h0 | h0
      · have f := O.first
        rw [O.site_eq h0, ← h] at f
        rw [f] at h'
        simp at h'
      · have hl := O.pos_le x.1
        have f := O.back (O.pos x.1 - 1) (by omega)
        rw [Nat.sub_add_cancel h0, O.site_pos, ← h] at f
        rw [f] at h'
        simp at h'
    · have := key (p x).1
      rw [← h', hi] at this
      exact this.symm
  · have := key x.1
    rwa [← h] at this

theorem ex_emb (hs : ∀ y, d' (p' y) = d' y) (y : S' × Bool) (h : O'.pos y.1 ≠ 0) :
    ex O O' φ pw d' (emb φ ε y) = d' y := by
  have hlt := T.lt y.1
  have hp := T.pos_pos h
  rcases O'.slot_cases y with e | e
  · rw [e, T.emb_in _ h]
    obtain ⟨i, hi⟩ : ∃ i, O.pos (φ y.1) = i + 1 := ⟨O.pos (φ y.1) - 1, by omega⟩
    rw [ex_in d' _ i hi, ← hs (y.1, O'.inn y.1), (T.link_pred i _ hi).2]
    have : i < pw := by omega
    simp [bit, this]
  · rw [e, T.emb_out _ h, ex_out]
    simp [bit, hlt, T.fl_ret]

theorem ex_private (x : S) (h0 : 0 < O.pos x) (h1 : O.pos x < pw) (h : ∀ k, φ k ≠ x) (b : Bool) :
    ex O O' φ pw d' (x, !b) = ex O O' φ pw d' (x, b) := by
  have key : ex O O' φ pw d' (x, !O.inn x) = ex O O' φ pw d' (x, O.inn x) := by
    obtain ⟨i, hi⟩ : ∃ i, O.pos x = i + 1 := ⟨O.pos x - 1, by omega⟩
    rw [ex_out, ex_in d' _ i hi, hi]
    have h2 : i + 1 < pw := by omega
    have h3 : i < pw := by omega
    rw [bit, bit, T.fl_skip i (fun k hk ↦ h k (O.pos_inj (by omega)))]
    simp [h2, h3]
  cases b <;> cases hb : O.inn x <;> rw [hb] at key <;> simp_all

theorem ex_outside (hs : ∀ y, d' (p' y) = d' y) (hroot : ∀ b, d' (O'.site 0, b) = false) (x : S)
    (h : O.pos x = 0 ∨ pw ≤ O.pos x) (b : Bool) : ex O O' φ pw d' (x, b) = false := by
  have h0 := T.lt (O'.site 0)
  have key1 : ex O O' φ pw d' (x, !O.inn x) = false := by
    rw [ex_out]
    rcases h with h | h
    · have := T.fl_ret (O'.site 0)
      rw [T.zero] at this
      rw [h, bit, this, hroot, Bool.and_false]
    · exact bit_ge d' _ h
  have key2 : ex O O' φ pw d' (x, O.inn x) = false := by
    rcases h with h | h
    · exact ex_in_zero d' _ h
    · rw [ex_in d' _ (O.pos x - 1) (by omega)]
      rcases Nat.lt_or_ge pw (O.pos x) with h2 | h2
      · exact bit_ge d' _ (by omega)
      · obtain h3 : O.pos x = pw := by omega
        rw [h3, bit, ← hs, T.link_end, hroot, Bool.and_false]
  cases b <;> cases hb : O.inn x <;> rw [hb] at key1 key2 <;> simp_all

end Track

end Compress
end RemovableCircuits
end GraphPuzzles
