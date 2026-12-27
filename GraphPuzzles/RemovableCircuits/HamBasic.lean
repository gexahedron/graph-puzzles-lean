module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.HamEnum

@[expose] public section

/-!
# Phases and suppressed rim neighbours

For odd `n` the rim edges of one colour, after the suppression of the ends of the deleted spoke,
form a perfect matching of the other vertices: `rimS π s c` is an involution without fixed points
on these vertices.  The index of the circuit of the chain is constant along it.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Ham

open LoopMultigraph

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n}

/-- The next vertex of the rim. -/
def fwd (x : Bool × Fin n) : Bool × Fin n := (x.1, finRotate n x.2)

/-- The previous vertex of the rim. -/
def bwd (x : Bool × Fin n) : Bool × Fin n := (x.1, (finRotate n).symm x.2)

@[simp] theorem fwd_bwd (x : Bool × Fin n) : fwd (bwd x) = x :=
  Prod.ext rfl ((finRotate n).apply_symm_apply _)

@[simp] theorem bwd_fwd (x : Bool × Fin n) : bwd (fwd x) = x :=
  Prod.ext rfl ((finRotate n).symm_apply_apply _)

theorem offset_lt (r i : Fin n) : offset r i < n := Nat.mod_lt _ (by have := i.isLt; omega)

theorem offset_eq_zero {r i : Fin n} : offset r i = 0 ↔ i = r := by
  have hi := i.isLt
  have hr := r.isLt
  unfold offset
  rw [Fin.ext_iff]
  constructor
  · intro h
    rcases Nat.lt_or_ge (i.val + (n - r.val)) n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h
    rw [h, show r.val + (n - r.val) = n by omega, Nat.mod_self]

theorem offset_rotate (r i : Fin n) : offset r (finRotate n i) = (offset r i + 1) % n := by
  unfold offset
  rw [finRotate_val, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- The offset of a vertex from the end of `s` on its rim. -/
def off (π : Equiv.Perm (Fin n)) (s : Fin n) (x : Bool × Fin n) : ℕ := offset (rootPos π s x.1) x.2

theorem off_lt (x : Bool × Fin n) : off π s x < n := offset_lt _ _

theorem isRoot_iff {x : Bool × Fin n} : IsRoot π s x ↔ off π s x = 0 := offset_eq_zero.symm

theorem off_fwd (x : Bool × Fin n) : off π s (fwd x) = (off π s x + 1) % n := offset_rotate _ _

theorem phase_eq (x : Bool × Fin n) : phase π s x = decide (off π s x % 2 = 1) := rfl

theorem off_fwd_cases (x : Bool × Fin n) :
    (off π s x + 1 < n ∧ off π s (fwd x) = off π s x + 1) ∨
      (off π s x + 1 = n ∧ off π s (fwd x) = 0) := by
  have h := off_lt (π := π) (s := s) x
  rw [off_fwd]
  rcases Nat.lt_or_ge (off π s x + 1) n with h1 | h1
  · exact .inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · have h2 : off π s x + 1 = n := by omega
    exact .inr ⟨h2, by rw [h2, Nat.mod_self]⟩

theorem phase_fwd {x : Bool × Fin n} (h : ¬ IsRoot π s (fwd x)) :
    phase π s (fwd x) = !phase π s x := by
  rw [isRoot_iff] at h
  rw [phase_eq, phase_eq]
  rcases off_fwd_cases (π := π) (s := s) x with ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [h1]
    rcases Nat.mod_two_eq_zero_or_one (off π s x) with h2 | h2
    · simp [h2, Nat.add_mod]
    · simp [h2, Nat.add_mod]
  · exact absurd h1 h

theorem phase_of_root {x : Bool × Fin n} (h : IsRoot π s x) : phase π s x = false := by
  rw [isRoot_iff] at h
  simp [phase_eq, h]

theorem phase_of_fwd_root (hn : n % 2 = 1) {x : Bool × Fin n} (h : IsRoot π s (fwd x)) :
    phase π s x = false := by
  rw [isRoot_iff] at h
  rw [phase_eq]
  rcases off_fwd_cases (π := π) (s := s) x with ⟨_, h1⟩ | ⟨h2, h1⟩
  · omega
  · simp; omega

theorem not_root_fwd (hn : 3 ≤ n) {x : Bool × Fin n} (h : IsRoot π s x) :
    ¬ IsRoot π s (fwd x) := by
  rw [isRoot_iff] at *
  rcases off_fwd_cases (π := π) (s := s) x with ⟨_, h1⟩ | ⟨h2, h1⟩ <;> omega

theorem not_root_bwd (hn : 3 ≤ n) {x : Bool × Fin n} (h : IsRoot π s x) :
    ¬ IsRoot π s (bwd x) := fun h1 ↦ not_root_fwd hn h1 (by simpa using h)

theorem phase_fwd_root (hn : 3 ≤ n) {x : Bool × Fin n} (h : IsRoot π s x) :
    phase π s (fwd x) = true := by
  rw [phase_fwd (not_root_fwd hn h), phase_of_root h]; rfl

theorem phase_bwd {x : Bool × Fin n} (h : ¬ IsRoot π s x) :
    phase π s (bwd x) = !phase π s x := by
  have := phase_fwd (π := π) (s := s) (x := bwd x) (by simpa using h)
  rw [fwd_bwd] at this
  simp [this]

theorem phase_bwd_root (hn : n % 2 = 1) {x : Bool × Fin n} (h : IsRoot π s x) :
    phase π s (bwd x) = false := phase_of_fwd_root hn (by simpa using h)

theorem fwd_ne (hn : 3 ≤ n) (x : Bool × Fin n) : fwd x ≠ x := by
  intro h
  have := congrArg (fun y ↦ y.2.val) h
  simp only [fwd, finRotate_val] at this
  have hx := x.2.isLt
  rcases Nat.lt_or_ge (x.2.val + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · rw [show x.2.val + 1 = n by omega, Nat.mod_self] at this; omega

theorem fwd_fwd_ne (hn : 3 ≤ n) (x : Bool × Fin n) : fwd (fwd x) ≠ x := by
  intro h
  have := congrArg (fun y ↦ y.2.val) h
  simp only [fwd, finRotate_val, Nat.mod_add_mod] at this
  have hx := x.2.isLt
  rcases Nat.lt_or_ge (x.2.val + 1 + 1) n with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at this; omega

/-! ### The neighbour along a colour -/

theorem rimNext_eq (c : Bool) (x : Bool × Fin n) :
    rimNext π s c x = if phase π s x = c then fwd x else bwd x := by
  unfold rimNext
  split_ifs <;> simp [fwd, bwd, rot]

theorem rot_two (i : Fin n) : rot n 2 i = finRotate n (finRotate n i) := rfl

theorem rot_neg_two (i : Fin n) : rot n (-2) i = (finRotate n).symm ((finRotate n).symm i) := rfl

theorem rimS_eq (c : Bool) (x : Bool × Fin n) :
    rimS π s c x = if phase π s x = c then (if IsRoot π s (fwd x) then fwd (fwd x) else fwd x)
      else (if IsRoot π s (bwd x) then bwd (bwd x) else bwd x) := by
  unfold rimS
  rw [rimNext_eq]
  by_cases h : phase π s x = c <;> simp only [h, ite_true, ite_false] <;>
    split_ifs <;> rfl

/-- The five shapes of a step along the colour `c`. -/
theorem rimS_cases (hn : n % 2 = 1) (h3 : 3 ≤ n) (c : Bool) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) :
    (phase π s x = c ∧ ¬ IsRoot π s (fwd x) ∧ rimS π s c x = fwd x) ∨
    (phase π s (bwd x) = c ∧ ¬ IsRoot π s (bwd x) ∧ rimS π s c x = bwd x) ∨
    (c = false ∧ ∃ r, IsRoot π s r ∧ x = bwd r ∧ rimS π s c x = fwd r) ∨
    (c = false ∧ ∃ r, IsRoot π s r ∧ x = fwd r ∧ rimS π s c x = bwd r) := by
  rw [rimS_eq]
  by_cases h : phase π s x = c
  · rw [ite_eq_left h]
    by_cases h1 : IsRoot π s (fwd x)
    · rw [ite_eq_left h1]
      exact .inr (.inr (.inl ⟨by rw [← h, phase_of_fwd_root hn h1], _, h1, by simp, rfl⟩))
    · rw [ite_eq_right h1]; exact .inl ⟨h, h1, rfl⟩
  · rw [ite_eq_right h]
    by_cases h1 : IsRoot π s (bwd x)
    · rw [ite_eq_left h1]
      refine .inr (.inr (.inr ⟨?_, _, h1, by simp, rfl⟩))
      have := phase_fwd_root h3 h1
      rw [fwd_bwd] at this
      cases c <;> simp_all
    · rw [ite_eq_right h1]
      refine .inr (.inl ⟨?_, h1, rfl⟩)
      rw [phase_bwd hx]
      cases c <;> cases h2 : phase π s x <;> simp_all

theorem rimS_not_root (hn : n % 2 = 1) (h3 : 3 ≤ n) (c : Bool) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) : ¬ IsRoot π s (rimS π s c x) := by
  rcases rimS_cases hn h3 c hx with ⟨_, h, e⟩ | ⟨_, h, e⟩ | ⟨_, r, hr, _, e⟩ | ⟨_, r, hr, _, e⟩ <;>
    rw [e]
  · exact h
  · exact h
  · exact not_root_fwd h3 hr
  · exact not_root_bwd h3 hr

theorem rimS_rimS (hn : n % 2 = 1) (h3 : 3 ≤ n) (c : Bool) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) : rimS π s c (rimS π s c x) = x := by
  rcases rimS_cases hn h3 c hx with ⟨hp, h, e⟩ | ⟨hp, h, e⟩ | ⟨hc, r, hr, hxr, e⟩ |
    ⟨hc, r, hr, hxr, e⟩ <;> rw [e, rimS_eq]
  · rw [phase_fwd h, hp, ite_eq_right (by cases c <;> simp), bwd_fwd, ite_eq_right hx]
  · rw [ite_eq_left hp, fwd_bwd, ite_eq_right hx]
  · rw [phase_fwd_root h3 hr, hc, ite_eq_right (by simp), bwd_fwd, ite_eq_left hr, hxr]
  · rw [phase_bwd_root hn hr, hc, ite_eq_left rfl, fwd_bwd, ite_eq_left hr, hxr]

theorem rimS_ne (hn : n % 2 = 1) (h3 : 3 ≤ n) (c : Bool) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) : rimS π s c x ≠ x := by
  rcases rimS_cases hn h3 c hx with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, r, _, hxr, e⟩ |
    ⟨_, r, _, hxr, e⟩ <;> rw [e]
  · exact fwd_ne h3 x
  · intro h; exact fwd_ne h3 (bwd x) (by rw [fwd_bwd]; exact h.symm)
  · rw [hxr]; intro h; exact fwd_fwd_ne h3 (bwd r) (by rw [fwd_bwd]; exact h)
  · rw [hxr]; intro h; exact fwd_fwd_ne h3 (bwd r) (by rw [fwd_bwd]; exact h.symm)

/-! ### The spoke at a vertex -/

@[simp] theorem across_across (x : Bool × Fin n) : across π (across π x) = x := by
  obtain ⟨b, i⟩ := x; cases b <;> simp [across]

@[simp] theorem lab_across (x : Bool × Fin n) : lab π (across π x) = lab π x := by
  obtain ⟨b, i⟩ := x; cases b <;> simp [across, lab]

theorem across_ne (x : Bool × Fin n) : across π x ≠ x := by
  obtain ⟨b, i⟩ := x; cases b <;> simp [across]

theorem isRoot_iff_lab {x : Bool × Fin n} : IsRoot π s x ↔ lab π x = s := by
  obtain ⟨b, i⟩ := x
  cases b
  · simp [IsRoot, lab, rootPos]
  · simp [IsRoot, lab, rootPos, Equiv.symm_apply_eq]

theorem isRoot_across {x : Bool × Fin n} : IsRoot π s (across π x) ↔ IsRoot π s x := by
  rw [isRoot_iff_lab, isRoot_iff_lab, lab_across]

/-! ### The chain along a colour -/

/-- The two rim neighbours of an end of `s` have the same level. -/
theorem lev_root {t : ℕ} {lev : Fin n → ℕ} (h : IsChain π s t lev) {r : Bool × Fin n}
    (hr : IsRoot π s r) : lev (lab π (fwd r)) = lev (lab π (bwd r)) := by
  obtain ⟨b, i⟩ := r
  have h1 := h.first
  have h2 := h.last
  cases b
  · have : i = s := hr
    subst this
    simp only [rot, zpow_one, zpow_neg, Equiv.Perm.inv_def] at h1
    exact h1.1.trans h1.2.symm
  · have : i = π s := hr
    subst this
    simp only [rot, zpow_one, zpow_neg, Equiv.Perm.inv_def] at h2
    exact h2.1.trans h2.2.symm

/-- The index of the circuit of the colour `c` is constant along `rimS π s c`. -/
theorem circ_rimS (hn : n % 2 = 1) (h3 : 3 ≤ n) {t : ℕ} {lev : Fin n → ℕ}
    (h : IsChain π s t lev) (c : Bool) {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    circ c (lev (lab π (rimS π s c x))) = circ c (lev (lab π x)) := by
  rcases rimS_cases hn h3 c hx with ⟨hp, h1, e⟩ | ⟨hp, h1, e⟩ | ⟨_, r, hr, hxr, e⟩ |
    ⟨_, r, hr, hxr, e⟩
  · have e1 : rimNext π s c x = fwd x := by rw [rimNext_eq, ite_eq_left hp]
    rw [e, ← e1]
    exact h.rim c x hx (by rw [e1]; exact h1)
  · have e1 : rimNext π s c x = bwd x := by
      rw [rimNext_eq, ite_eq_right]
      rw [phase_bwd hx] at hp
      rw [← hp]; simp
    rw [e, ← e1]
    exact h.rim c x hx (by rw [e1]; exact h1)
  · rw [e, hxr, lev_root h hr]
  · rw [e, hxr, lev_root h hr]

end Ham
end RemovableCircuits
end GraphPuzzles
