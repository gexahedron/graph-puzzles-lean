module

public import GraphPuzzles.RemovableCircuits.MarksBasic

@[expose] public section

/-!
# Marks: links of the compression

Links are symmetric and deterministic; a link is marked if and only if the rim edges at its two
ends leave the level.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Marks

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ} {i : ℕ}

theorem run_det {c : Bool} {z y y' : Bool × Fin n} (h : Run π s lev i c z y)
    (h' : Run π s lev i c z y') : y = y' := by
  induction h with
  | stop h => cases h' with
    | stop _ => rfl
    | hop h1 _ => exact absurd h h1
  | hop h1 _ ih => cases h' with
    | stop h => exact absurd h h1
    | hop _ h2 => exact ih h2

theorem run_symm (hn : n % 2 = 1) (h3 : 3 ≤ n) {c : Bool} {z y : Bool × Fin n}
    (h : Run π s lev i c z y) : ¬ IsRoot π s z → ∀ w, Run π s lev i c (rimS π s c z) w →
      Run π s lev i c (rimS π s c y) w := by
  induction h with
  | stop _ => intro _ w hw; exact hw
  | @hop z y h1 _ ih =>
    intro hz w hw
    have ha : ¬ IsRoot π s (across π z) := by rwa [across_root]
    have hf := rimS_facts π s hn h3 (c := c) ha
    refine ih hf.1 w ?_
    rw [hf.2]
    exact Run.hop (by rwa [lab_across]) (by rwa [across_across])

theorem link_symm (hn : n % 2 = 1) (h3 : 3 ≤ n) {c : Bool} {x y : Bool × Fin n}
    (hx : ¬ IsRoot π s x) (hl : lev (lab π x) = i) (h : Link π s lev i c x y) :
    Link π s lev i c y x := by
  have hf := rimS_facts π s hn h3 (c := c) hx
  refine run_symm hn h3 h hf.1 x ?_
  rw [hf.2]
  exact Run.stop hl

/-- The rim edge of colour `c` at `x` does not lead to a vertex of level `i`. -/
def Bdry (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) (c : Bool)
    (x : Bool × Fin n) : Prop :=
  IsRoot π s (rimNext π s c x) ∨ lev (lab π (rimNext π s c x)) ≠ i

theorem link_unmarked {c : Bool} {x y : Bool × Fin n} (hb : ¬ Bdry π s lev i c x)
    (h : Link π s lev i c x y) : y = rimNext π s c x := by
  unfold Bdry at hb
  push Not at hb
  unfold Link at h
  rw [rimS_eq, ite_eq_right hb.1] at h
  exact run_det h (Run.stop hb.2)

theorem bdry_of_link {c : Bool} {x y : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (hl : lev (lab π x) = i) (h : Link π s lev i c x y) (hy : Bdry π s lev i c y) :
    Bdry π s lev i c x := by
  by_contra hb
  have e := link_unmarked hb h
  unfold Bdry at hb hy
  push Not at hb
  rw [e, rimNext_invol π s hx hb.1] at hy
  rcases hy with hy | hy
  · exact hx hy
  · exact hy hl

theorem bdry_iff (hn : n % 2 = 1) (h3 : 3 ≤ n) {c : Bool} {x y : Bool × Fin n}
    (hx : ¬ IsRoot π s x) (hl : lev (lab π x) = i) (hy : ¬ IsRoot π s y)
    (hl' : lev (lab π y) = i) (h : Link π s lev i c x y) :
    Bdry π s lev i c x ↔ Bdry π s lev i c y :=
  ⟨bdry_of_link hy hl' (link_symm hn h3 hx hl h), bdry_of_link hx hl h⟩

/-! ### The enumeration -/

variable {k : ℕ}

/-- The other end of the light link of parity `b` at the position `m`. -/
def stp (b : ℕ) (m : Fin (2 * k)) : Fin (2 * k) :=
  if m.val % 2 = b then finRotate (2 * k) m else (finRotate (2 * k)).symm m

/-- The index of the light link of parity `b` at the position `m`. -/
def lnk (b : ℕ) (m : Fin (2 * k)) : Fin (2 * k) :=
  if m.val % 2 = b then m else (finRotate (2 * k)).symm m

theorem stp_zero (m : Fin (2 * k)) : stp 0 m = Chords.stepEven m := rfl

theorem stp_one (m : Fin (2 * k)) : stp 1 m = Chords.stepOdd m := by
  unfold stp Chords.stepOdd
  rcases Nat.mod_two_eq_zero_or_one m.val with h | h <;> simp [h]

theorem rotate_parity (m : Fin (2 * k)) :
    (finRotate (2 * k) m).val % 2 = (m.val + 1) % 2 := by
  rw [Chord.rotate_val]; split <;> omega

theorem symm_parity (m : Fin (2 * k)) :
    ((finRotate (2 * k)).symm m).val % 2 = (m.val + 1) % 2 := by
  have := m.2
  rw [Chord.rotate_symm_val]; split <;> omega

theorem lnk_parity {b : ℕ} (hb : b < 2) (m : Fin (2 * k)) : (lnk b m).val % 2 = b := by
  unfold lnk
  split
  · assumption
  · rw [symm_parity]; omega

variable {pos : Fin (2 * k) → Bool × Fin n}

theorem pos_level (he : IsEnum π s lev i pos) (m : Fin (2 * k)) :
    ¬ IsRoot π s (pos m) ∧ lev (lab π (pos m)) = i := (he.range (pos m)).2 ⟨m, rfl⟩

theorem link_of_parity (he : IsEnum π s lev i pos) {b : ℕ} {m : Fin (2 * k)}
    (h : m.val % 2 = b) :
    Link π s lev i (linkColour i b) (pos m) (pos (finRotate (2 * k) m)) := by
  have := he.link m
  rwa [linkColour_mod, h] at this

theorem link_stp (hn : n % 2 = 1) (h3 : 3 ≤ n) (he : IsEnum π s lev i pos) {b : ℕ} (hb : b < 2)
    (m : Fin (2 * k)) : Link π s lev i (linkColour i b) (pos m) (pos (stp b m)) := by
  unfold stp
  split
  · next h => exact link_of_parity he h
  · next h =>
    have hp : ((finRotate (2 * k)).symm m).val % 2 = b := by rw [symm_parity]; omega
    have := link_of_parity he hp
    rw [Equiv.apply_symm_apply] at this
    exact link_symm hn h3 (pos_level he _).1 (pos_level he _).2 this

theorem marked_parity {b : ℕ} {m : Fin (2 * k)} (h : m.val % 2 = b) :
    LinkMarked π s lev i pos m ↔ Bdry π s lev i (linkColour i b) (pos m) := by
  unfold LinkMarked Bdry
  rw [linkColour_mod, h]

theorem marked_lnk (hn : n % 2 = 1) (h3 : 3 ≤ n) (he : IsEnum π s lev i pos) {b : ℕ}
    (hb : b < 2) (m : Fin (2 * k)) :
    LinkMarked π s lev i pos (lnk b m) ↔ Bdry π s lev i (linkColour i b) (pos m) := by
  rw [marked_parity (lnk_parity hb m)]
  unfold lnk
  split
  · exact Iff.rfl
  · next h =>
    have hp : ((finRotate (2 * k)).symm m).val % 2 = b := by rw [symm_parity]; omega
    have := link_of_parity he hp
    rw [Equiv.apply_symm_apply] at this
    exact bdry_iff hn h3 (pos_level he _).1 (pos_level he _).2 (pos_level he _).1
      (pos_level he _).2 this

/-! ### Numbers of marked links -/

/-- If each rim has two vertices whose rim edges of the given kind leave the level, then two links
of this kind are marked. -/
theorem two_marked (hn : n % 2 = 1) (h3 : 3 ≤ n) (he : IsEnum π s lev i pos) {b : ℕ}
    (hb : b < 2)
    (h : ∀ r : Bool, ∃ x y : Bool × Fin n, x ≠ y ∧ x.1 = r ∧ y.1 = r ∧
      (¬ IsRoot π s x ∧ lev (lab π x) = i) ∧ (¬ IsRoot π s y ∧ lev (lab π y) = i) ∧
      Bdry π s lev i (linkColour i b) x ∧ Bdry π s lev i (linkColour i b) y) :
    ∃ p p' : Fin (2 * k), p ≠ p' ∧ p.val % 2 = b ∧ p'.val % 2 = b ∧
      LinkMarked π s lev i pos p ∧ LinkMarked π s lev i pos p' := by
  by_contra hne
  have uniq : ∀ p p' : Fin (2 * k), p.val % 2 = b → p'.val % 2 = b →
      LinkMarked π s lev i pos p → LinkMarked π s lev i pos p' → p = p' := by
    intro p p' h1 h2 h3 h4
    by_contra h5
    exact hne ⟨p, p', h5, h1, h2, h3, h4⟩
  -- each rim carries both ends of the only marked link
  have key : ∀ r : Bool, ∃ p : Fin (2 * k), p.val % 2 = b ∧ LinkMarked π s lev i pos p ∧
      (pos p).1 = r := by
    intro r
    obtain ⟨x, y, hxy, hx, hy, hx', hy', bx, by'⟩ := h r
    obtain ⟨m, rfl⟩ := (he.range x).1 hx'
    obtain ⟨m', rfl⟩ := (he.range y).1 hy'
    have h1 := (marked_lnk hn h3 he hb m).2 bx
    have h2 := (marked_lnk hn h3 he hb m').2 by'
    have e := uniq _ _ (lnk_parity hb m) (lnk_parity hb m') h1 h2
    unfold lnk at e h1 h2
    split_ifs at e h1 h2 with c1 c2 c2
    · exact absurd (congrArg pos e) hxy
    · exact ⟨m, c1, h1, hx⟩
    · exact ⟨m', c2, h2, hy⟩
    · exact absurd (congrArg pos ((finRotate (2 * k)).symm.injective e)) hxy
  obtain ⟨p, p1, p2, p3⟩ := key false
  obtain ⟨q, q1, q2, q3⟩ := key true
  rw [uniq p q p1 q1 p2 q2, q3] at p3
  exact absurd p3 (by simp)

/-- If the rim edges of the given kind leave the level only to one end `r` of the deleted spoke,
then exactly one link of this kind is marked. -/
theorem one_marked (hn : n % 2 = 1) (h3 : 3 ≤ n) (he : IsEnum π s lev i pos) {b : ℕ}
    (hb : b < 2) {r x₀ : Bool × Fin n} (hr : IsRoot π s r)
    (hx : ¬ IsRoot π s x₀ ∧ lev (lab π x₀) = i) (hx₀ : rimNext π s (linkColour i b) x₀ = r)
    (h : ∀ x, ¬ IsRoot π s x → lev (lab π x) = i → Bdry π s lev i (linkColour i b) x →
      rimNext π s (linkColour i b) x = r) :
    ∃ p : Fin (2 * k), p.val % 2 = b ∧ LinkMarked π s lev i pos p ∧
      ∀ p' : Fin (2 * k), p'.val % 2 = b → LinkMarked π s lev i pos p' → p' = p := by
  obtain ⟨m, rfl⟩ := (he.range x₀).1 hx
  have hp := lnk_parity hb m
  have hm := (marked_lnk hn h3 he hb m).2 (Or.inl (by rwa [hx₀]))
  refine ⟨lnk b m, hp, hm, ?_⟩
  generalize lnk b m = p at hp hm
  intro p' hp' hm'
  have e := h _ (pos_level he p).1 (pos_level he p).2 ((marked_parity hp).1 hm)
  have e' := h _ (pos_level he p').1 (pos_level he p').2 ((marked_parity hp').1 hm')
  rcases rimS_common π s (by rwa [e]) (e'.trans e.symm) with h1 | h1
  · exact he.inj h1
  · exfalso
    have l1 := link_of_parity he hp
    have l2 : Link π s lev i (linkColour i b) (pos p) (pos p') := by
      unfold Link
      rw [← h1]
      exact Run.stop (pos_level he p').2
    have := congrArg Fin.val (he.inj (run_det l1 l2))
    have h2 := rotate_parity p
    omega

end Marks
end RemovableCircuits
end GraphPuzzles
