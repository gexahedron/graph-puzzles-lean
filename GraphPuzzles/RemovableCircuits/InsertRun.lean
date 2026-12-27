module

public import GraphPuzzles.RemovableCircuits.InsertRim

@[expose] public section

/-!
# Runs, links and their expansions

`Run` is deterministic and links are symmetric.  `On D c z` says that the vertex `z` lies on the
expansion of a link of colour `c` whose ends satisfy `D c`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Insert

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ} {i : ℕ} {c : Bool}

theorem run_det {z y y' : Bool × Fin n} (h : Run π s lev i c z y) (h' : Run π s lev i c z y') :
    y = y' := by
  induction h with
  | stop h1 =>
    cases h' with
    | stop _ => rfl
    | hop h2 _ => exact absurd h1 h2
  | hop h1 _ ih =>
    cases h' with
    | stop h2 => exact absurd h2 h1
    | hop _ h3 => exact ih h3

theorem run_stop {z y : Bool × Fin n} (hz : lev (lab π z) = i) :
    Run π s lev i c z y ↔ y = z :=
  ⟨fun h ↦ (run_det (.stop hz) h).symm, fun h ↦ by rw [h]; exact .stop hz⟩

theorem run_hop {z y : Bool × Fin n} (hz : lev (lab π z) ≠ i) :
    Run π s lev i c z y ↔ Run π s lev i c (rimS π s c (across π z)) y := by
  refine ⟨fun h ↦ ?_, .hop hz⟩
  cases h with
  | stop h1 => exact absurd h1 hz
  | hop _ h3 => exact h3

theorem run_level {z y : Bool × Fin n} (h : Run π s lev i c z y) : lev (lab π y) = i := by
  induction h with
  | stop h => exact h
  | hop _ _ ih => exact ih

theorem run_nonroot (hn : 5 ≤ n) {z y : Bool × Fin n} (h : Run π s lev i c z y)
    (hz : ¬ IsRoot π s z) : ¬ IsRoot π s y := by
  induction h with
  | stop _ => exact hz
  | hop _ _ ih => exact ih (rimS_nonroot π s hn _ _)

theorem run_rev (hodd : n % 2 = 1) (hn : 5 ≤ n) {z y : Bool × Fin n}
    (h : Run π s lev i c z y) : ¬ IsRoot π s z → ∀ x, Run π s lev i c (rimS π s c z) x →
    Run π s lev i c (rimS π s c y) x := by
  induction h with
  | stop _ => exact fun _ x hx ↦ hx
  | @hop z y h1 _ ih =>
    intro hz x hx
    refine ih (rimS_nonroot π s hn _ _) x ?_
    rw [rimS_invol π s hodd hn _ (across_nonroot π s hz), run_hop (by rwa [lab_across]),
      across_invol]
    exact hx

theorem link_symm (hodd : n % 2 = 1) (hn : 5 ≤ n) {x y : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (hi : lev (lab π x) = i) (h : Link π s lev i c x y) : Link π s lev i c y x := by
  refine run_rev hodd hn h (rimS_nonroot π s hn _ _) x ?_
  rw [rimS_invol π s hodd hn _ hx]
  exact .stop hi

/-- A direct link. -/
theorem link_direct (hn : 5 ≤ n) {x : Bool × Fin n} (h : ¬ IsRoot π s (rimNext π s c x))
    (hi : lev (lab π (rimNext π s c x)) = i) : Link π s lev i c x (rimNext π s c x) := by
  have : 5 ≤ n := hn
  have h1 : rimS π s c x = rimNext π s c x := by simp [rimS, h]
  unfold Link
  rw [h1]
  exact .stop hi

/-! ## Levels along a run -/

variable {t : ℕ}

theorem lab_nxt_false : ∀ x : Bool × Fin n, x.1 = false → lab π (nxt x) = finRotate n x.2 := by
  rintro ⟨b, j⟩ rfl; rfl

theorem root_levels (hc : IsChain π s t lev) {x : Bool × Fin n} (hx : IsRoot π s x) :
    (x.1 = false ∧ lev (lab π (nxt x)) = 1 ∧ lev (lab π (prv x)) = 1) ∨
      (x.1 = true ∧ lev (lab π (nxt x)) = t - 1 ∧ lev (lab π (prv x)) = t - 1) := by
  rcases x with ⟨b, j⟩
  have h1 := hc.first
  have h2 := hc.last
  simp only [rot, zpow_neg, zpow_one] at h1 h2
  cases b
  · have : j = s := hx
    subst this
    exact .inl ⟨rfl, h1⟩
  · have : j = π s := hx
    subst this
    exact .inr ⟨rfl, h2⟩

theorem root_level_eq (hc : IsChain π s t lev) {x : Bool × Fin n} (hx : IsRoot π s x) :
    lev (lab π (nxt x)) = lev (lab π (prv x)) := by
  rcases root_levels hc hx with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]

theorem rimS_circ (hc : IsChain π s t lev) (c : Bool) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) : circ c (lev (lab π (rimS π s c x))) = circ c (lev (lab π x)) := by
  by_cases hr : IsRoot π s (rimNext π s c x)
  · by_cases h : phase π s x = c
    · rw [rimNext_pos π s h] at hr
      rw [rimS_pos π s h, ite_eq_left hr, root_level_eq hc hr, prv_nxt]
    · rw [rimNext_neg π s h] at hr
      rw [rimS_neg π s h, ite_eq_left hr, ← root_level_eq hc hr, nxt_prv]
  · have h1 : rimS π s c x = rimNext π s c x := by simp [rimS, hr]
    rw [h1]
    exact hc.rim c x hx hr

theorem run_circ (hn : 5 ≤ n) (hc : IsChain π s t lev) {z y : Bool × Fin n}
    (h : Run π s lev i c z y) (hz : ¬ IsRoot π s z) :
    circ c (lev (lab π z)) = circ c i := by
  induction h with
  | stop h => rw [h]
  | @hop z y _ _ ih =>
    rw [← ih (rimS_nonroot π s hn _ _), rimS_circ hc c (across_nonroot π s hz), lab_across]

/-! ## Expansions -/

/-- The vertex `z` lies on the expansion of a link of colour `c` with ends in `D c`. -/
def On (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ)
    (D : Bool → Bool × Fin n → Prop) (c : Bool) (z : Bool × Fin n) : Prop :=
  (∃ y, Run π s lev i c z y ∧ D c y) ∨ ∃ y, Run π s lev i c (rimS π s c z) y ∧ D c y

variable {D : Bool → Bool × Fin n → Prop}

theorem on_rimS (hodd : n % 2 = 1) (hn : 5 ≤ n) {z : Bool × Fin n} (hz : ¬ IsRoot π s z) :
    On π s lev i D c (rimS π s c z) ↔ On π s lev i D c z := by
  unfold On
  rw [rimS_invol π s hodd hn c hz, or_comm]

theorem on_across {z : Bool × Fin n} (hi : lev (lab π z) ≠ i) :
    On π s lev i D c (across π z) ↔ On π s lev i D c z := by
  have h1 := fun y ↦ run_hop (s := s) (c := c) (y := y) hi
  have h2 := fun y ↦ run_hop (s := s) (c := c) (z := across π z) (y := y) (by rwa [lab_across])
  simp only [across_invol] at h2
  unfold On
  simp only [h1, h2]
  rw [or_comm]

theorem on_level {z : Bool × Fin n} (hi : lev (lab π z) = i)
    (hD : ∀ y, Link π s lev i c z y → D c y → D c z) :
    On π s lev i D c z ↔ D c z := by
  unfold On
  simp only [run_stop hi, exists_eq_left]
  exact ⟨fun h ↦ h.elim id fun ⟨y, h1, h2⟩ ↦ hD y h1 h2, .inl⟩

theorem on_circ (hn : 5 ≤ n) (hc : IsChain π s t lev) {z : Bool × Fin n}
    (hz : ¬ IsRoot π s z) (h : On π s lev i D c z) : circ c (lev (lab π z)) = circ c i := by
  rcases h with ⟨y, h, _⟩ | ⟨y, h, _⟩
  · exact run_circ hn hc h hz
  · rw [← run_circ hn hc h (rimS_nonroot π s hn _ _), rimS_circ hc c hz]

end Insert
end RemovableCircuits
end GraphPuzzles
