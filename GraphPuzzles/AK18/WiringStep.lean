module

public import GraphPuzzles.AK18.Wiring
public import GraphPuzzles.AK18.Ops

@[expose] public section

/-!
# The hub construction: bookkeeping

After `c` crossings, the partial map has

* a **hub**: one vertex cycle through the far darts `(next c p, 1)`, ordered by `prv`;
* **parked** edges, not yet born, whose darts are fixed points;
* **done** darts, at their final vertex of the configured graph and not fixed.

An edge is *born* after `c` crossings if it leaves a current segment (`next c p`) or belongs to
an earlier crossing.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function

set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace Wiring

variable {m N : ℕ} (W : Wiring m N)

/-- The hub dart at position `p` after `c` crossings. -/
def hubD (c : ℕ) (p : Fin m) : HalfEdge (WE m N) := (W.next c p, 1)

/-- The edges of the crossings before `c`. -/
def oldE (c : ℕ) : WE m N → Prop
  | Sum.inl _ => False
  | Sum.inr (Sum.inl (c', _)) => c'.val < c
  | Sum.inr (Sum.inr c') => c'.val < c

/-- Born edges. -/
def bornE (c : ℕ) (x : WE m N) : Prop := (∃ q, W.next c q = x) ∨ oldE c x

/-- Done darts. -/
def Done (c : ℕ) (d : HalfEdge (WE m N)) : Prop := W.bornE c d.1 ∧ ∀ q, d ≠ W.hubD c q

theorem hit_iff (c : Fin N) (q : Fin m) : W.hit c q ↔ q = W.low c ∨ q = W.up c := by
  unfold hit; constructor <;> rintro (h | h) <;> simp [h]

theorem born_succ (c : Fin N) {x : WE m N} (h : W.bornE c.val x) : W.bornE (c.val + 1) x := by
  rcases h with ⟨q, rfl⟩ | h
  · by_cases hq : W.hit c q
    · right
      rcases (W.hit_iff c q).mp hq with rfl | rfl
      · rw [W.next_low]; show c.val < c.val + 1; omega
      · rw [W.next_up]; show c.val < c.val + 1; omega
    · exact Or.inl ⟨q, W.next_skip c hq⟩
  · right
    rcases x with _ | ⟨c', k⟩ | c'
    · exact h
    · show c'.val < c.val + 1; exact Nat.lt_succ_of_lt h
    · show c'.val < c.val + 1; exact Nat.lt_succ_of_lt h

theorem born_of_succ (c : Fin N) {x : WE m N} (h : W.bornE (c.val + 1) x)
    (h1 : x ≠ pe (Fin m) c 1) (h2 : x ≠ pe (Fin m) c 2) (h3 : x ≠ ec (Fin m) c)
    (h4 : x ≠ W.next (c.val + 1) (W.low c)) (h5 : x ≠ W.next (c.val + 1) (W.up c)) :
    W.bornE c.val x := by
  rcases h with ⟨q, rfl⟩ | h
  · by_cases hq : W.hit c q
    · rcases (W.hit_iff c q).mp hq with rfl | rfl
      · exact absurd rfl h4
      · exact absurd rfl h5
    · exact Or.inl ⟨q, (W.next_skip c hq).symm⟩
  · rcases x with _ | ⟨c', k⟩ | c'
    · exact absurd h id
    · change c'.val < c.val + 1 at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · exact Or.inr h'
      · have hc : c' = c := Fin.ext h'
        subst hc
        fin_cases k
        · exact Or.inl ⟨W.low c', W.next_low c'⟩
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact Or.inl ⟨W.up c', W.next_up c'⟩
    · change c'.val < c.val + 1 at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
      · exact Or.inr h'
      · exact absurd (by rw [Fin.ext h']) h3

theorem not_born_pe12 (c : Fin N) (k : Fin 4) (hk : k = 1 ∨ k = 2) :
    ¬ W.bornE c.val (pe (Fin m) c k) := by
  rintro (⟨q, hq⟩ | h)
  · exact W.next_ne_pe12 _ q c k hk hq
  · exact lt_irrefl _ (show c.val < c.val from h)

theorem not_born_ec (c : Fin N) : ¬ W.bornE c.val (ec (Fin m) c) := by
  rintro (⟨q, hq⟩ | h)
  · exact W.next_ne_ec _ q c hq
  · exact lt_irrefl _ (show c.val < c.val from h)

theorem not_old_next_succ (c : Fin N) (p : Fin m) : ¬ oldE c.val (W.next (c.val + 1) p) := by
  intro h
  rcases hx : W.next (c.val + 1) p with _ | ⟨c', k⟩ | c'
  · rw [hx] at h; exact h
  · rw [hx] at h
    have := W.next_pe_ge _ p c' k hx
    exact absurd (show c'.val < c.val from h) (by omega)
  · exact W.next_ne_ec _ p c' hx

theorem next_succ_ne_pe (c : Fin N) (p : Fin m) (k : Fin 4) :
    W.next (c.val + 1) p ≠ pe (Fin m) c k := by
  intro hx
  have := W.next_pe_ge _ p c k hx
  omega

theorem not_born_next_succ (c : Fin N) (p : Fin m) (hp : W.hit c p) :
    ¬ W.bornE c.val (W.next (c.val + 1) p) := by
  rintro (⟨q, hq⟩ | h)
  · by_cases hq' : W.hit c q
    · rcases (W.hit_iff c q).mp hq' with rfl | rfl
      · rw [W.next_low] at hq; exact W.next_succ_ne_pe c p 0 hq.symm
      · rw [W.next_up] at hq; exact W.next_succ_ne_pe c p 3 hq.symm
    · rw [← W.next_skip c hq'] at hq
      have := W.next_injective _ hq
      subst this
      exact hq' hp
  · exact W.not_old_next_succ c p h

theorem born_succ_next (c : Fin N) (p : Fin m) : W.bornE (c.val + 1) (W.next (c.val + 1) p) :=
  Or.inl ⟨p, rfl⟩

theorem born_succ_pe (c : Fin N) (k : Fin 4) : W.bornE (c.val + 1) (pe (Fin m) c k) :=
  Or.inr (show c.val < c.val + 1 by omega)

theorem born_succ_ec (c : Fin N) : W.bornE (c.val + 1) (ec (Fin m) c) :=
  Or.inr (show c.val < c.val + 1 by omega)

/-! ### Positions near a crossing -/

theorem nxt_prv (p : Fin m) : nxt (prv p) = p := by
  have hp := p.isLt
  unfold prv nxt
  by_cases h1 : p.val = 0
  · rw [dite_eq_left h1, dite_eq_right (by simp; omega)]; ext; simp [h1]
  · rw [dite_eq_right h1, dite_eq_left (by simp; omega)]; ext; simp; omega

theorem nxt_low (c : Fin N) : nxt (W.low c) = W.up c := by
  unfold nxt up; rw [dite_eq_left (W.low_lt c)]

variable {W}

theorem nxt_up_ne_up (c : Fin N) : nxt (W.up c) ≠ W.up c := by
  intro h
  have h' := congrArg Fin.val h
  have := W.low_lt c
  unfold nxt up at h'
  split_ifs at h'; simp at h'

theorem nxt_up_ne_low (c : Fin N) (hm : 3 ≤ m) : nxt (W.up c) ≠ W.low c := by
  intro h
  have h' := congrArg Fin.val h
  have := W.low_lt c
  unfold nxt up at h'
  split_ifs at h' with h1
  · simp at h'; omega
  · simp at h' h1; omega

theorem prv_low_ne_low (c : Fin N) : prv (W.low c) ≠ W.low c := by
  intro h
  have h' := congrArg Fin.val h
  have := W.low_lt c
  unfold prv at h'
  split_ifs at h' with h1
  · simp at h'; omega
  · simp at h'; omega

theorem prv_low_ne_up (c : Fin N) (hm : 3 ≤ m) : prv (W.low c) ≠ W.up c := by
  intro h
  have h' := congrArg Fin.val h
  have := W.low_lt c
  unfold prv up at h'
  split_ifs at h' with h1
  · simp at h'; omega
  · simp at h'

end Wiring

end GraphPuzzles.AK18
