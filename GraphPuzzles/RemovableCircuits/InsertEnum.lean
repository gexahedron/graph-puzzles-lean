module

public import GraphPuzzles.RemovableCircuits.InsertOuter
public import GraphPuzzles.RemovableCircuits.InsertDiag

@[expose] public section

/-!
# The links of an enumeration and their rim edges

The first and the last rim edge of a link, the vertices to which they lead, and the set of
vertices on the expansions of a set `O` of links.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Insert

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ} {i t k : ℕ}
  {pos : Fin (2 * k) → Bool × Fin n}

/-- The colour of the link of index `m`. -/
abbrev col (i : ℕ) (m : Fin (2 * k)) : Bool := linkColour i m.val

theorem col_next (i : ℕ) (m : Fin (2 * k)) : col i (finRotate _ m) = !col i m := by
  have h := rot_par m
  unfold col linkColour
  have h1 : decide ((finRotate _ m).val % 2 = 1) = !decide (m.val % 2 = 1) := by
    rw [← decide_not, decide_eq_decide]; omega
  rw [h1]
  cases decide (i % 2 = 0) <;> cases decide (m.val % 2 = 1) <;> rfl

theorem col_ne (i : ℕ) (m : Fin (2 * k)) : col i (finRotate _ m) ≠ col i m := by
  rw [col_next]; cases col i m <;> decide

theorem pos_spec (hE : IsEnum π s lev i pos) (m : Fin (2 * k)) :
    ¬ IsRoot π s (pos m) ∧ lev (lab π (pos m)) = i := (hE.range _).2 ⟨m, rfl⟩

theorem link_fst (hE : IsEnum π s lev i pos) {m : Fin (2 * k)} {y : Bool × Fin n}
    (h : Link π s lev i (col i m) (pos m) y) : y = pos (finRotate _ m) := run_det h (hE.link m)

theorem link_snd (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos) {m : Fin (2 * k)}
    {y : Bool × Fin n} (h : Link π s lev i (col i m) (pos (finRotate _ m)) y) : y = pos m :=
  run_det h (link_symm hodd hn (pos_spec hE m).1 (pos_spec hE m).2 (hE.link m))

/-- The ends of the link `m`. -/
def IsEnd (pos : Fin (2 * k) → Bool × Fin n) (m : Fin (2 * k)) (z : Bool × Fin n) : Prop :=
  z = pos m ∨ z = pos (finRotate _ m)

theorem end_spec (hE : IsEnum π s lev i pos) {m : Fin (2 * k)} {z : Bool × Fin n}
    (h : IsEnd pos m z) : ¬ IsRoot π s z ∧ lev (lab π z) = i := by
  rcases h with rfl | rfl <;> exact pos_spec hE _

theorem end_link (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos) {m : Fin (2 * k)}
    {z y : Bool × Fin n} (hz : IsEnd pos m z) (h : Link π s lev i (col i m) z y) :
    IsEnd pos m y := by
  rcases hz with rfl | rfl
  · exact .inr (link_fst hE h)
  · exact .inl (link_snd hodd hn hE h)

/-- A vertex is an end of at most one link of each colour. -/
theorem end_unique (hE : IsEnum π s lev i pos) {m m' : Fin (2 * k)} {z : Bool × Fin n}
    (hz : IsEnd pos m z) (hz' : IsEnd pos m' z) (hc : col i m = col i m') : m = m' := by
  rcases hz with rfl | rfl <;> rcases hz' with h | h
  · exact hE.inj h
  · have := hE.inj h
    subst this
    exact absurd hc (col_ne i m')
  · have := hE.inj h
    subst this
    exact absurd hc.symm (col_ne i m)
  · exact (finRotate _).injective (hE.inj h)

/-! ## First rim edges -/

theorem rimNext_invol {c : Bool} {x : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (h : ¬ IsRoot π s (rimNext π s c x)) : rimNext π s c (rimNext π s c x) = x := by
  by_cases hp : phase π s x = c
  · rw [rimNext_pos π s hp] at h ⊢
    have h3 := phase_nxt π s h
    rw [rimNext_neg π s (by rw [h3, hp]; cases c <;> decide), prv_nxt]
  · have h3 := phase_prv π s hx
    rw [rimNext_neg π s hp, rimNext_pos π s (by
      rw [h3]; revert hp; cases phase π s x <;> cases c <;> decide), nxt_prv]

/-- The first rim edge of colour `c` at `z` leaves the vertices of level `i`. -/
def Mk (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (i : ℕ) (c : Bool)
    (z : Bool × Fin n) : Prop :=
  IsRoot π s (rimNext π s c z) ∨ lev (lab π (rimNext π s c z)) ≠ i

/-- An unmarked link is a single rim edge. -/
theorem unmarked (hn : 5 ≤ n) {m : Fin (2 * k)} {z : Bool × Fin n}
    (h : ¬ Mk π s lev i (col i m) z) :
    Link π s lev i (col i m) z (rimNext π s (col i m) z) := by
  unfold Mk at h
  rw [not_or, not_not] at h
  exact link_direct hn h.1 h.2

theorem mk_iff (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos) (m : Fin (2 * k)) :
    Mk π s lev i (col i m) (pos m) ↔ Mk π s lev i (col i m) (pos (finRotate _ m)) := by
  rw [← not_iff_not]
  have aux : ∀ z z' : Bool × Fin n, ¬ IsRoot π s z → lev (lab π z) = i →
      rimNext π s (col i m) z = z' → ¬ Mk π s lev i (col i m) z →
      ¬ Mk π s lev i (col i m) z' := by
    intro z z' hz hi h hm
    unfold Mk at hm ⊢
    rw [not_or, not_not] at hm ⊢
    rw [← h, rimNext_invol hz hm.1]
    exact ⟨hz, hi⟩
  constructor
  · intro h
    exact aux _ _ (pos_spec hE m).1 (pos_spec hE m).2
      (link_fst hE (unmarked hn h)) h
  · intro h
    exact aux _ _ (pos_spec hE _).1 (pos_spec hE _).2
      (link_snd hodd hn hE (unmarked hn h)) h

/-- Different links have different end rim edges. -/
theorem re_unique (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos)
    {m m' : Fin (2 * k)} {z z' : Bool × Fin n} (hz : IsEnd pos m z) (hz' : IsEnd pos m' z')
    (h : re π s (col i m) z = re π s (col i m') z') : m = m' := by
  obtain ⟨hc, h1⟩ := re_eq π s (end_spec hE hz).1 (end_spec hE hz').1 h
  rcases h1 with rfl | h1
  · exact end_unique hE hz hz' hc
  · have h2 : ¬ Mk π s lev i (col i m) z := by
      unfold Mk
      rw [← h1, not_or, not_not]
      exact end_spec hE hz'
    have h3 := end_link hodd hn hE hz (unmarked hn h2)
    rw [← h1] at h3
    exact end_unique hE h3 hz' hc

/-- The two end rim edges of a marked link are different. -/
theorem re_marked (hE : IsEnum π s lev i pos) {m : Fin (2 * k)}
    (h : Mk π s lev i (col i m) (pos m)) :
    re π s (col i m) (pos m) ≠ re π s (col i m) (pos (finRotate _ m)) := by
  intro h'
  obtain ⟨-, h1⟩ := re_eq π s (pos_spec hE _).1 (pos_spec hE _).1 h'
  rcases h1 with h1 | h1
  · have := hE.inj h1
    exact col_ne i m (by rw [this])
  · unfold Mk at h
    rw [← h1] at h
    exact h.elim (pos_spec hE _).1 fun h ↦ h (pos_spec hE _).2

/-- The first rim edge of a marked link leads to the outer part of its colour. -/
theorem outer_colour (hodd : n % 2 = 1) (hc : IsChain π s t lev) {m : Fin (2 * k)}
    {z : Bool × Fin n} (hz : ¬ IsRoot π s z ∧ lev (lab π z) = i)
    (h : Mk π s lev i (col i m) z) {f : Bool × Fin n → Bool} {α β : Bool}
    (hα : f (false, s) = α) (hβ : f (true, π s) = β)
    (hlo : ∀ w, ¬ IsRoot π s w → lev (lab π w) < i → f w = α)
    (hhi : ∀ w, ¬ IsRoot π s w → i < lev (lab π w) → f w = β) :
    f (rimNext π s (col i m) z) = if m.val % 2 = 0 then α else β := by
  have ht := hc.odd
  have ht3 := hc.three
  have hcol : col i m = (decide (i % 2 = 0) != decide (m.val % 2 = 1)) := rfl
  by_cases hr : IsRoot π s (rimNext π s (col i m) z)
  · have h1 : col i m = false ∧ (z = nxt (rimNext π s (col i m) z) ∨
        z = prv (rimNext π s (col i m) z)) := by
      by_cases hp : phase π s z = col i m
      · rw [rimNext_pos π s hp] at hr ⊢
        exact ⟨hp.symm.trans (phase_of_nxt_root π s hodd hr), .inr (prv_nxt z).symm⟩
      · rw [rimNext_neg π s hp] at hr ⊢
        have h3 := phase_prv π s hz.1
        rw [phase_root π s hr] at h3
        refine ⟨?_, .inl (nxt_prv z).symm⟩
        revert hp h3
        cases phase π s z <;> cases col i m <;> decide
    obtain ⟨h1, h2⟩ := h1
    rw [h1] at hcol
    generalize rimNext π s (col i m) z = w at hr h2
    rcases root_levels hc hr with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · have h6 : i = 1 := by
        rw [← hz.2]; rcases h2 with h2 | h2 <;> rw [h2] <;> assumption
      have h7 : w = (false, s) := root_ext π s hr rfl h3
      subst h6
      have h8 : m.val % 2 = 0 := by
        by_contra h9
        have : m.val % 2 = 1 := by omega
        simp [this] at hcol
      rw [h7, hα, ite_eq_left h8]
    · have h6 : i = t - 1 := by
        rw [← hz.2]; rcases h2 with h2 | h2 <;> rw [h2] <;> assumption
      have h7 : w = (true, π s) := root_ext π s hr rfl h3
      have h8 : ¬ m.val % 2 = 0 := by
        intro h9
        have h10 : i % 2 = 0 := by omega
        have h11 : ¬ m.val % 2 = 1 := by omega
        simp [h10, h9] at hcol
      rw [h7, hβ, ite_eq_right h8]
  · have h1 := h.resolve_left hr
    have h2 := hc.rim (col i m) z hz.1 hr
    rw [hz.2] at h2
    generalize rimNext π s (col i m) z = w at hr h1 h2
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one m.val with hm | hm
    · have hcol' : col i m = true := by rw [hcol]; simp [hi, hm]
      rw [hcol', circ_true, circ_true] at h2
      rw [ite_eq_left hm]
      exact hlo w hr (by split_ifs at h2 <;> omega)
    · have hcol' : col i m = false := by rw [hcol]; simp [hi, hm]
      rw [hcol', circ_false, circ_false] at h2
      rw [ite_eq_right (by omega)]
      exact hhi w hr (by split_ifs at h2 <;> omega)
    · have hcol' : col i m = false := by rw [hcol]; simp [hi, hm]
      rw [hcol', circ_false, circ_false] at h2
      rw [ite_eq_left hm]
      exact hlo w hr (by split_ifs at h2 <;> omega)
    · have hcol' : col i m = true := by rw [hcol]; simp [hi, hm]
      rw [hcol', circ_true, circ_true] at h2
      rw [ite_eq_right (by omega)]
      exact hhi w hr (by split_ifs at h2 <;> omega)

/-! ## The expansion of a set of links -/

/-- The vertex `z` is an end of a link of colour `c` in the set `O`. -/
def DD (pos : Fin (2 * k) → Bool × Fin n) (i : ℕ) (O : Fin (2 * k) → Bool) (c : Bool)
    (z : Bool × Fin n) : Prop := ∃ m, O m = true ∧ col i m = c ∧ IsEnd pos m z

variable {O : Fin (2 * k) → Bool}

theorem on_iff (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos) {c : Bool}
    {z : Bool × Fin n} (hz : ¬ IsRoot π s z ∧ lev (lab π z) = i) :
    On π s lev i (DD pos i O) c z ↔ DD pos i O c z := by
  refine on_level hz.2 ?_
  rintro y hy ⟨m, h1, rfl, h2⟩
  exact ⟨m, h1, rfl, end_link hodd hn hE h2 (link_symm hodd hn hz.1 hz.2 hy)⟩

theorem on_end (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos) {m : Fin (2 * k)}
    {z : Bool × Fin n} (hz : IsEnd pos m z) :
    On π s lev i (DD pos i O) (col i m) z ↔ O m = true := by
  rw [on_iff hodd hn hE (end_spec hE hz)]
  constructor
  · rintro ⟨m', h1, h2, h3⟩
    rwa [← end_unique hE h3 hz h2]
  · exact fun h ↦ ⟨m, h, rfl, hz⟩

/-- At a vertex of level `i` exactly one colour is used when one of its two links is in `O`. -/
theorem on_xor (hodd : n % 2 = 1) (hn : 5 ≤ n) (hE : IsEnum π s lev i pos) {m : Fin (2 * k)}
    (h1 : ¬ (O m = true ∧ O (finRotate _ m) = true)) :
    (On π s lev i (DD pos i O) false (pos (finRotate _ m)) ↔
      On π s lev i (DD pos i O) true (pos (finRotate _ m))) ↔
        ¬ (O m = true ∨ O (finRotate _ m) = true) := by
  have h2 := on_end (O := O) hodd hn hE (m := m) (.inr rfl)
  have h3 := on_end (O := O) hodd hn hE (m := finRotate _ m) (.inl rfl)
  rw [col_next] at h3
  cases h : col i m
  · rw [h] at h2 h3
    rw [Bool.not_false] at h3
    rw [h2, h3]; tauto
  · rw [h] at h2 h3
    rw [Bool.not_true] at h3
    rw [h2, h3]; tauto

end Insert
end RemovableCircuits
end GraphPuzzles
