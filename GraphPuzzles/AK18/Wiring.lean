module

public import GraphPuzzles.AK18.Diagram

@[expose] public section

/-!
# Wiring diagrams

A wiring diagram on `m` strand positions is a sequence of `N` crossings, crossing `c` exchanging
the adjacent positions `low c` and `up c = low c + 1`.  The strands start at star vertices
(`star : Fin m → S`) and end at caps (`capOf : Fin m → T`).

As a diagram in the sense of `Diagram.lean`:

* the strand between two events at a position is a vertex of `K` (a *segment*): the output
  `(c, 0)` (position `low c`) or `(c, 1)` (position `up c`) of crossing `c`, or the star if no
  crossing has met the position yet (`segV`);
* the edges of `K` are the final positions: the edge `p` joins the last segment at `p` to the cap
  `capOf p`;
* the ports of crossing `c`, in counter-clockwise order, are the incoming segment at `low c`
  (port `0`), the outputs `(c, 0)`, `(c, 1)` (ports `1`, `2`) and the incoming segment at `up c`
  (port `3`).  So the uncrossed state `U` (ports `0–2`, `1–3`) lets the strands cross.

The edge leaving the segment at position `p` after `c` crossings is `next c p`: the port `0` or
`3` of the first later crossing at `p`, or the final edge `p`.
-/

namespace GraphPuzzles.AK18

open GraphPuzzles LoopMultigraph FlowPolynomial Function

set_option linter.unusedSectionVars false

/-- A wiring diagram. -/
structure Wiring (m N : ℕ) where
  low : Fin N → Fin m
  low_lt : ∀ c, (low c).val + 1 < m

namespace Wiring

variable {m N : ℕ} (W : Wiring m N)

/-- The upper position of a crossing. -/
def up (c : Fin N) : Fin m := ⟨(W.low c).val + 1, W.low_lt c⟩

theorem low_ne_up (c : Fin N) : W.low c ≠ W.up c := by
  intro h; have := congrArg Fin.val h; simp [up] at this

/-- The crossing `c` meets the position `p`. -/
def hit (c : Fin N) (p : Fin m) : Prop := W.low c = p ∨ W.up c = p

instance (c : Fin N) (p : Fin m) : Decidable (W.hit c p) := by unfold hit; infer_instance

/-- The first crossing from time `c` on meeting `p`. -/
def firstHit (c : ℕ) (p : Fin m) : Option (Fin N) :=
  if h : c < N then (if W.hit ⟨c, h⟩ p then some ⟨c, h⟩ else firstHit (c + 1) p) else none
termination_by N - c

/-- The last crossing before time `c` meeting `p`. -/
def lastHit : ℕ → Fin m → Option (Fin N)
  | 0, _ => none
  | c + 1, p => if h : c < N then (if W.hit ⟨c, h⟩ p then some ⟨c, h⟩ else lastHit c p)
      else lastHit c p

theorem firstHit_of_lt {c : ℕ} (h : c < N) (p : Fin m) :
    W.firstHit c p = if W.hit ⟨c, h⟩ p then some ⟨c, h⟩ else W.firstHit (c + 1) p := by
  rw [firstHit, dite_eq_left h]

theorem firstHit_of_ge {c : ℕ} (h : N ≤ c) (p : Fin m) : W.firstHit c p = none := by
  rw [firstHit, dite_eq_right (by omega)]

theorem firstHit_self (c : Fin N) {p : Fin m} (h : W.hit c p) : W.firstHit c.val p = some c := by
  rw [W.firstHit_of_lt c.isLt, ite_eq_left h]

theorem firstHit_skip (c : Fin N) {p : Fin m} (h : ¬ W.hit c p) :
    W.firstHit c.val p = W.firstHit (c.val + 1) p := by
  rw [W.firstHit_of_lt c.isLt, ite_eq_right h]

theorem lastHit_succ_hit (c : Fin N) {p : Fin m} (h : W.hit c p) :
    W.lastHit (c.val + 1) p = some c := by
  rw [lastHit, dite_eq_left c.isLt, ite_eq_left h]

theorem lastHit_succ_skip (c : Fin N) {p : Fin m} (h : ¬ W.hit c p) :
    W.lastHit (c.val + 1) p = W.lastHit c.val p := by
  rw [lastHit, dite_eq_left c.isLt, ite_eq_right h]

theorem firstHit_spec : ∀ (k c : ℕ), N - c = k → ∀ (p : Fin m) (c' : Fin N),
    W.firstHit c p = some c' → W.hit c' p ∧ c ≤ c'.val ∧ W.lastHit c'.val p = W.lastHit c p := by
  intro k
  induction k with
  | zero =>
    intro c hk p c' h
    rw [W.firstHit_of_ge (by omega)] at h
    exact absurd h (by simp)
  | succ k ih =>
    intro c hk p c' h
    have hc : c < N := by omega
    rw [W.firstHit_of_lt hc] at h
    split_ifs at h with hh
    · cases h
      exact ⟨hh, le_rfl, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih (c + 1) (by omega) p c' h
      refine ⟨h1, by omega, ?_⟩
      rw [h3]
      exact W.lastHit_succ_skip ⟨c, hc⟩ hh

theorem firstHit_none : ∀ (k c : ℕ), N - c = k → c ≤ N → ∀ (p : Fin m),
    W.firstHit c p = none → W.lastHit N p = W.lastHit c p := by
  intro k
  induction k with
  | zero =>
    intro c hk hc p _
    rw [show c = N by omega]
  | succ k ih =>
    intro c hk hcN p h
    have hc : c < N := by omega
    rw [W.firstHit_of_lt hc] at h
    split_ifs at h with hh
    rw [ih (c + 1) (by omega) (by omega) p h]
    exact W.lastHit_succ_skip ⟨c, hc⟩ hh

/-- The edges of the configured graphs: final positions, ports, gadget edges. -/
abbrev WE (m N : ℕ) := Fin m ⊕ ((Fin N × Fin 4) ⊕ Fin N)

/-- The edge leaving the segment at position `p` after `c` crossings. -/
def next (c : ℕ) (p : Fin m) : WE m N :=
  match W.firstHit c p with
  | some c' => Sum.inr (Sum.inl (c', if W.low c' = p then 0 else 3))
  | none => Sum.inl p

theorem next_injective (c : ℕ) : Injective (W.next c) := by
  intro p p' h
  unfold next at h
  rcases h1 : W.firstHit c p with _ | c₁ <;> rcases h2 : W.firstHit c p' with _ | c₂ <;>
    rw [h1, h2] at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact h
  · obtain ⟨rfl, hk⟩ := Prod.mk.inj h
    have s1 := (W.firstHit_spec _ c rfl p c₁ h1).1
    have s2 := (W.firstHit_spec _ c rfl p' c₁ h2).1
    unfold hit at s1 s2
    split_ifs at hk with k1 k2 k2
    · exact k1.symm.trans k2
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact (s1.resolve_left k1).symm.trans (s2.resolve_left k2)

theorem next_low (c : Fin N) : W.next c.val (W.low c) = Sum.inr (Sum.inl (c, 0)) := by
  unfold next
  rw [W.firstHit_self c (Or.inl rfl)]
  simp

theorem next_up (c : Fin N) : W.next c.val (W.up c) = Sum.inr (Sum.inl (c, 3)) := by
  unfold next
  rw [W.firstHit_self c (Or.inr rfl)]
  simp [W.low_ne_up c]

theorem next_skip (c : Fin N) {p : Fin m} (h : ¬ W.hit c p) :
    W.next (c.val + 1) p = W.next c.val p := by
  unfold next
  rw [W.firstHit_skip c h]

theorem next_ne_pe12 (c : ℕ) (p : Fin m) (c' : Fin N) (k : Fin 4) (hk : k = 1 ∨ k = 2) :
    W.next c p ≠ Sum.inr (Sum.inl (c', k)) := by
  unfold next
  rcases W.firstHit c p with _ | c₁
  · simp
  · simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, not_and]
    intro _
    split_ifs <;> rcases hk with rfl | rfl <;> decide

theorem next_ne_ec (c : ℕ) (p : Fin m) (c' : Fin N) : W.next c p ≠ Sum.inr (Sum.inr c') := by
  unfold next
  rcases W.firstHit c p with _ | c₁ <;> simp

theorem next_pe_ge (c : ℕ) (p : Fin m) (c' : Fin N) (k : Fin 4)
    (h : W.next c p = Sum.inr (Sum.inl (c', k))) : c ≤ c'.val := by
  unfold next at h
  rcases h1 : W.firstHit c p with _ | c₁ <;> rw [h1] at h
  · simp at h
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact (W.firstHit_spec _ c rfl p c₁ h1).2.1

/-! ### Vertices, `K` and the ports -/

/-- The vertices: stars, segments, caps. -/
abbrev WV (S T : Type*) (N : ℕ) := S ⊕ ((Fin N × Fin 2) ⊕ T)

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  (star : Fin m → S) (capOf : Fin m → T)

/-- The segment at position `p` after `c` crossings. -/
def segV (c : ℕ) (p : Fin m) : WV S T N :=
  match W.lastHit c p with
  | some c' => Sum.inr (Sum.inl (c', if W.low c' = p then 0 else 1))
  | none => Sum.inl (star p)

/-- The graph `K`: the final edge `p` joins the last segment at `p` to its cap. -/
def wK : LoopMultigraph (WV S T N) (Fin m) :=
  ⟨fun p ↦ ![W.segV star N p, Sum.inr (Sum.inr (capOf p))]⟩

/-- The ports. -/
def wPort (ck : Fin N × Fin 4) : WV S T N :=
  ![W.segV star ck.1.val (W.low ck.1), Sum.inr (Sum.inl (ck.1, 0)), Sum.inr (Sum.inl (ck.1, 1)),
    W.segV star ck.1.val (W.up ck.1)] ck.2

theorem segV_low (c : Fin N) : W.segV (T := T) star (c.val + 1) (W.low c) = Sum.inr (Sum.inl (c, 0)) := by
  unfold segV
  rw [W.lastHit_succ_hit c (Or.inl rfl)]
  simp

theorem segV_up (c : Fin N) : W.segV (T := T) star (c.val + 1) (W.up c) = Sum.inr (Sum.inl (c, 1)) := by
  unfold segV
  rw [W.lastHit_succ_hit c (Or.inr rfl)]
  simp [W.low_ne_up c]

theorem segV_skip (c : Fin N) {p : Fin m} (h : ¬ W.hit c p) :
    W.segV (T := T) star (c.val + 1) p = W.segV star c.val p := by
  unfold segV
  rw [W.lastHit_succ_skip c h]

/-- The vertex of the near dart of `next c p` is the segment at `p`. -/
theorem vertex_next_zero (κ : Fin N → Cfg) (c : ℕ) (hc : c ≤ N) (p : Fin m) :
    (cfg (W.wK star capOf) (W.wPort star) κ).vertex (W.next c p, 0) =
      Sum.inl (W.segV star c p) := by
  unfold next
  rcases h1 : W.firstHit c p with _ | c₁
  · simp only [vertex, cfg_inl]
    have := W.firstHit_none _ c rfl hc p h1
    simp only [wK, Matrix.cons_val_zero, segV, this]
  · obtain ⟨hh, -, hl⟩ := W.firstHit_spec _ c rfl p c₁ h1
    dsimp only
    split_ifs with hk
    · simp only [vertex, cfg_pe0, wPort, Matrix.cons_val_zero, hk]
      unfold segV; rw [hl]
    · have hu : W.up c₁ = p := hh.resolve_left hk
      simp only [vertex, cfg_pe0, wPort]
      simp only [Matrix.cons_val, hu]
      unfold segV; rw [hl]

/-! ### Cyclic predecessor and successor of a position -/

/-- The cyclic predecessor. -/
def prv (p : Fin m) : Fin m :=
  if h : p.val = 0 then ⟨m - 1, by omega⟩ else ⟨p.val - 1, by omega⟩

/-- The cyclic successor. -/
def nxt (p : Fin m) : Fin m :=
  if h : p.val + 1 < m then ⟨p.val + 1, h⟩ else ⟨0, by omega⟩

theorem prv_nxt (p : Fin m) : prv (nxt p) = p := by
  have hp := p.isLt
  unfold prv nxt
  by_cases h1 : p.val + 1 < m
  · rw [dite_eq_left h1, dite_eq_right (by simp)]; ext; simp
  · rw [dite_eq_right h1, dite_eq_left rfl]; ext; simp only; omega

theorem prv_up (c : Fin N) : prv (W.up c) = W.low c := by
  unfold prv up; ext; simp

end Wiring

end GraphPuzzles.AK18
