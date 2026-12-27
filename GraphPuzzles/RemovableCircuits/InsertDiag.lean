module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.ChordMain

@[expose] public section

/-!
# The insertion of a chord, read on the old diagram

A success of the diagram with the new chord avoids the new chord.  It is described by the set `O`
of the old links that it uses, and its residual condition by colourings of the old points and the
two new points.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Insert

open MarkedPair

/-! ## Reading a set of links along the light circuit -/

section Pos

variable {K : ℕ} {c : Chords K} {r : Fin K} (D : (c.toMarkedPair r).Links)

/-- The link from the point `y` to the next one belongs to the set. -/
def on (y : Fin (2 * K)) : Bool := if y.1 % 2 = 0 then D.inP (c.symm y) else D.inQ (c.symm y)

theorem rot_par (y : Fin (2 * K)) : (finRotate (2 * K) y).1 % 2 = 0 ↔ ¬ y.1 % 2 = 0 := by
  have := y.2
  rw [Chord.rotate_val]
  split <;> omega

theorem p_symm {y : Fin (2 * K)} (h : y.1 % 2 = 0) :
    (c.toMarkedPair r).p (c.symm y) = c.symm (finRotate (2 * K) y) := by
  simp [Chords.toMarkedPair, Chords.stepEven, h]

theorem q_symm {y : Fin (2 * K)} (h : ¬ y.1 % 2 = 0) :
    (c.toMarkedPair r).q (c.symm y) = c.symm (finRotate (2 * K) y) := by
  simp only [Chords.toMarkedPair, Chords.stepOdd, Equiv.apply_symm_apply, ite_eq_right h]

theorem in_next (y : Fin (2 * K)) :
    (if y.1 % 2 = 0 then D.inP (c.symm (finRotate (2 * K) y))
      else D.inQ (c.symm (finRotate (2 * K) y))) = on D y := by
  unfold on
  split
  · rw [← p_symm (r := r) ‹_›, D.symP]
  · rw [← q_symm (r := r) ‹_›, D.symQ]

/-- The links used at a point are those before and after it. -/
theorem used_next (y : Fin (2 * K)) :
    D.used (c.symm (finRotate (2 * K) y)) = true ↔
      on D y = true ∨ on D (finRotate (2 * K) y) = true := by
  have h1 := in_next D y
  have h2 := rot_par y
  have h3 : on D (finRotate (2 * K) y) = if (finRotate (2 * K) y).1 % 2 = 0 then _ else _ := rfl
  rw [← h1, h3]
  unfold Links.used
  by_cases h : y.1 % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by tauto)]; simp
  · rw [ite_eq_right h, ite_eq_left (by tauto)]; simp [or_comm]

theorem not_both (hD : D.IsAltCircuit) (y : Fin (2 * K)) :
    ¬ (on D y = true ∧ on D (finRotate (2 * K) y) = true) := by
  have h1 := in_next D y
  have h2 := rot_par y
  have h3 : on D (finRotate (2 * K) y) = if (finRotate (2 * K) y).1 % 2 = 0 then _ else _ := rfl
  have h4 := hD.one (c.symm (finRotate (2 * K) y))
  rw [← h1, h3]
  by_cases h : y.1 % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by tauto)]; exact h4
  · rw [ite_eq_right h, ite_eq_left (by tauto)]; tauto

/-- The residual condition along the light circuit. -/
theorem residual_pos (hD : D.Residual2EC) (G : Fin K × Bool → Bool)
    (e₀ : Option (Fin K ⊕ Fin (2 * K)))
    (hh : ∀ a, some (Sum.inl a) ≠ e₀ → G (a, true) = G (a, false))
    (hl : ∀ y, some (Sum.inr y) ≠ e₀ → on D y = false →
      G (c.symm (finRotate (2 * K) y)) = G (c.symm y)) : ∀ x y, G x = G y := by
  have hP : ∀ x₀ : Option (Fin K × Bool),
      (∀ y : Fin (2 * K), y.1 % 2 = 0 → some (c.symm y) ≠ x₀ → some (Sum.inr y) ≠ e₀) →
      D.RespP G x₀ := by
    intro x₀ h0 x hx hpx hin
    obtain ⟨y, rfl⟩ := c.symm.surjective x
    by_cases h : y.1 % 2 = 0
    · rw [p_symm h]
      exact hl y (h0 y h hx) (by rw [on, ite_eq_left h]; exact hin)
    · obtain ⟨z, rfl⟩ := (finRotate (2 * K)).surjective y
      have hz : z.1 % 2 = 0 := by have := rot_par z; tauto
      have h5 : (c.toMarkedPair r).p (c.symm (finRotate (2 * K) z)) = c.symm z := by
        have h6 := Chord.even_invol z
        simp only [Chords.toMarkedPair, Equiv.apply_symm_apply]
        nth_rw 2 [← h6]
        congr 2
        simp [Chords.stepEven, hz]
      rw [h5] at hpx ⊢
      refine (hl z (h0 z hz hpx) ?_).symm
      rw [← in_next, ite_eq_left hz]; exact hin
  have hQ : ∀ x₀ : Option (Fin K × Bool),
      (∀ y : Fin (2 * K), ¬ y.1 % 2 = 0 → some (c.symm y) ≠ x₀ → some (Sum.inr y) ≠ e₀) →
      D.RespQ G x₀ := by
    intro x₀ h0 x hx hpx hin
    obtain ⟨y, rfl⟩ := c.symm.surjective x
    by_cases h : ¬ y.1 % 2 = 0
    · rw [q_symm h]
      exact hl y (h0 y h hx) (by rw [on, ite_eq_right h]; exact hin)
    · obtain ⟨z, rfl⟩ := (finRotate (2 * K)).surjective y
      have hz : ¬ z.1 % 2 = 0 := by have := rot_par z; tauto
      have h5 : (c.toMarkedPair r).q (c.symm (finRotate (2 * K) z)) = c.symm z := by
        have h6 := Chord.odd_invol z
        simp only [Chords.toMarkedPair, Equiv.apply_symm_apply]
        nth_rw 2 [← h6]
        congr 2
        rw [Chords.stepOdd, ite_eq_right hz]
      rw [h5] at hpx ⊢
      refine (hl z (h0 z hz hpx) ?_).symm
      rw [← in_next, ite_eq_right hz]; exact hin
  rcases e₀ with _ | a | y₀
  · exact hD.conn G (fun a _ ↦ hh a (by simp)) (hP none (by simp)) (hQ none (by simp))
  · exact hD.heavy a G (fun b hb ↦ hh b (by simpa using hb)) (hP none (by simp))
      (hQ none (by simp))
  · by_cases h : y₀.1 % 2 = 0
    · refine hD.linkP (c.symm y₀) G (fun b _ ↦ hh b (by simp)) (hP _ ?_) (hQ none ?_)
      · intro y _ h1 h2
        simp only [Option.some.injEq, Sum.inr.injEq] at h2
        exact h1 (by rw [h2])
      · intro y h1 _ h2
        simp only [Option.some.injEq, Sum.inr.injEq] at h2
        exact h1 (by rw [h2]; exact h)
    · refine hD.linkQ (c.symm y₀) G (fun b _ ↦ hh b (by simp)) (hP none ?_) (hQ _ ?_)
      · intro y h1 _ h2
        simp only [Option.some.injEq, Sum.inr.injEq] at h2
        exact h (by rw [← h2]; exact h1)
      · intro y _ h1 h2
        simp only [Option.some.injEq, Sum.inr.injEq] at h2
        exact h1 (by rw [h2])

end Pos

/-! ## The old points and links -/

/-- The edges of the diagram with the new chord: the old chords, the new chord, the old links
other than `p` and `q`, and the halves of `p` (`w = false`) and `q` (`w = true`). -/
inductive Ed (k : ℕ) where
  | chord (a : Fin k)
  | root
  | link (m : Fin (2 * k))
  | half (w b : Bool)

/-- The set `O` of old links comes from a success avoiding the new chord. -/
structure OldSuccess {k : ℕ} (c : Chords k) (p q : Fin (2 * k)) (O : Fin (2 * k) → Bool) :
    Prop where
  nonempty : ∃ m, O m = true
  offP : O p = false
  offQ : O q = false
  one : ∀ m, ¬ (O m = true ∧ O (finRotate _ m) = true)
  closed : ∀ a b m m', c (a, b) = finRotate _ m → c (a, !b) = finRotate _ m' →
    (O m = true ∨ O (finRotate _ m) = true) → (O m' = true ∨ O (finRotate _ m') = true)
  residual : ∀ (F : Fin (2 * k) → Bool) (α β : Bool) (e₀ : Option (Ed k)),
    (∀ a, e₀ ≠ some (.chord a) → F (c (a, true)) = F (c (a, false))) →
    (e₀ ≠ some .root → β = α) →
    (∀ m, m ≠ p → m ≠ q → O m = false → e₀ ≠ some (.link m) → F (finRotate _ m) = F m) →
    (e₀ ≠ some (.half false false) → α = F p) →
    (e₀ ≠ some (.half false true) → F (finRotate _ p) = α) →
    (e₀ ≠ some (.half true false) → β = F q) →
    (e₀ ≠ some (.half true true) → F (finRotate _ q) = β) →
    β = α ∧ ∀ m, F m = α

section Ins

variable {k : ℕ} {c : Chords k} {p q : Fin (2 * k)} {c' : Chords (k + 1)}

/-- The new position of an old point. -/
def ip (p q m : Fin (2 * k)) : Fin (2 * (k + 1)) :=
  ⟨insPos p.1 q.1 m.1, by have := m.2; unfold insPos; split <;> split <;> omega⟩

theorem ip_next {m : Fin (2 * k)} (hp : m ≠ p) (hq : m ≠ q) :
    finRotate _ (ip p q m) = ip p q (finRotate _ m) := by
  have h1 : m.1 ≠ p.1 := fun h ↦ hp (Fin.ext h)
  have h2 : m.1 ≠ q.1 := fun h ↦ hq (Fin.ext h)
  have h3 := m.2
  have h4 := p.2
  have h5 := q.2
  apply Fin.ext
  rw [Chord.rotate_val]
  simp only [ip, insPos, Chord.rotate_val]
  split_ifs <;> omega

theorem ip_old (hI : IsInsertion c p q c') (a : Fin k) (b : Bool) :
    c' (Fin.castSucc a, b) = ip p q (c (a, b)) := Fin.ext (hI.1 a b)

theorem ip_p (hpq : p ≠ q) (hI : IsInsertion c p q c') :
    finRotate _ (ip p q p) = c' (Fin.last k, false) ∧
      finRotate _ (c' (Fin.last k, false)) = ip p q (finRotate _ p) := by
  have h2 : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h)
  have h4 := p.2
  have h5 := q.2
  constructor <;> apply Fin.ext <;> rw [Chord.rotate_val] <;>
    simp only [hI.2.1, ip, insPos, Chord.rotate_val, Fin.lt_def] <;> split_ifs <;> omega

theorem ip_q (hpq : p ≠ q) (hI : IsInsertion c p q c') :
    finRotate _ (ip p q q) = c' (Fin.last k, true) ∧
      finRotate _ (c' (Fin.last k, true)) = ip p q (finRotate _ q) := by
  have h2 : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h)
  have h4 := p.2
  have h5 := q.2
  constructor <;> apply Fin.ext <;> rw [Chord.rotate_val] <;>
    simp only [hI.2.2, ip, insPos, Chord.rotate_val, Fin.lt_def] <;> split_ifs <;> omega

theorem oldSuccess (hpq : p ≠ q) (hI : IsInsertion c p q c')
    (h : (c'.toMarkedPair (Fin.last k)).Success) : ∃ O, OldSuccess c p q O := by
  obtain ⟨D, hD, hroot, hres⟩ := h
  obtain ⟨hp1, hp2⟩ := ip_p hpq hI
  obtain ⟨hq1, hq2⟩ := ip_q hpq hI
  have hr : ∀ b, D.used (Fin.last k, b) = false := hroot
  have up := used_next D (ip p q p)
  have uq := used_next D (ip p q q)
  rw [hp1, Equiv.symm_apply_apply, hr] at up
  rw [hq1, Equiv.symm_apply_apply, hr] at uq
  simp only [Bool.false_eq_true, false_iff, not_or, Bool.not_eq_true] at up uq
  let O : Fin (2 * k) → Bool := fun m ↦ on D (ip p q m)
  have used_old : ∀ m, D.used (c'.symm (ip p q (finRotate _ m))) = true ↔
      O m = true ∨ O (finRotate _ m) = true := by
    intro m
    by_cases h1 : m = p
    · subst h1
      rw [← hp2, used_next, hp2]
      simp only [up.2, O, up.1]
    · by_cases h2 : m = q
      · subst h2
        rw [← hq2, used_next, hq2]
        simp only [uq.2, O, uq.1]
      · rw [← ip_next h1 h2, used_next, ip_next h1 h2]
  refine ⟨O, ?_, up.1, uq.1, ?_, ?_, ?_⟩
  · obtain ⟨⟨a, b⟩, hx⟩ := hD.nonempty
    revert hx
    refine Fin.lastCases ?_ (fun a ↦ ?_) a
    · intro hx; rw [hr] at hx; exact absurd hx (by decide)
    · intro hx
      obtain ⟨m, hm⟩ := (finRotate (2 * k)).surjective (c (a, b))
      rw [← c'.symm_apply_apply (Fin.castSucc a, b), ip_old hI, ← hm, used_old] at hx
      exact hx.elim (fun h ↦ ⟨_, h⟩) fun h ↦ ⟨_, h⟩
  · rintro m ⟨h1, h2⟩
    by_cases h3 : m = p
    · subst h3; exact absurd (h1.symm.trans up.1) (by decide)
    · by_cases h4 : m = q
      · subst h4; exact absurd (h1.symm.trans uq.1) (by decide)
      · refine not_both D hD (ip p q m) ⟨h1, ?_⟩
        rw [ip_next h3 h4]; exact h2
  · intro a b m m' hm hm' h1
    rw [← used_old, ← hm, ← ip_old hI, Equiv.symm_apply_apply] at h1
    rw [← used_old, ← hm', ← ip_old hI, Equiv.symm_apply_apply]
    exact hD.closed _ h1
  · intro F α β e₀ e1 e2 e3 e4 e5 e6 e7
    let G : Fin (k + 1) × Bool → Bool := fun x ↦
      Fin.lastCases (motive := fun _ ↦ Bool) (if x.2 then β else α) (fun a ↦ F (c (a, x.2))) x.1
    have g0 : G (Fin.last k, false) = α := by simp [G]
    have g1 : G (Fin.last k, true) = β := by simp [G]
    have g2 : ∀ a b, G (Fin.castSucc a, b) = F (c (a, b)) := fun a b ↦ by simp [G]
    have g3 : ∀ m, G (c'.symm (ip p q m)) = F m := by
      intro m
      obtain ⟨⟨a, b⟩, rfl⟩ := c.surjective m
      rw [← ip_old hI, Equiv.symm_apply_apply, g2]
    have key := residual_pos D hres G (e₀.map fun e ↦ match e with
      | .chord a => .inl (Fin.castSucc a)
      | .root => .inl (Fin.last k)
      | .link m => .inr (ip p q m)
      | .half false false => .inr (ip p q p)
      | .half false true => .inr (c' (Fin.last k, false))
      | .half true false => .inr (ip p q q)
      | .half true true => .inr (c' (Fin.last k, true))) ?_ ?_
    · refine ⟨g1.symm.trans ((key _ _).trans g0), fun m ↦ (g3 m).symm.trans ((key _ _).trans g0)⟩
    · intro a
      refine Fin.lastCases ?_ (fun a ↦ ?_) a
      · intro h
        rw [g0, g1]
        exact e2 (by rintro rfl; exact h rfl)
      · intro h
        rw [g2, g2]
        exact e1 a (by rintro rfl; exact h rfl)
    · intro y
      obtain ⟨⟨a, b⟩, rfl⟩ := c'.surjective y
      refine Fin.lastCases ?_ (fun a ↦ ?_) a
      · intro h _
        rw [Equiv.symm_apply_apply]
        cases b
        · rw [hp2, g3, g0]
          exact e5 (by rintro rfl; exact h rfl)
        · rw [hq2, g3, g1]
          exact e7 (by rintro rfl; exact h rfl)
      · rw [ip_old hI]
        generalize c (a, b) = m
        intro h h'
        rw [g3]
        by_cases h1 : m = p
        · subst h1
          rw [hp1, Equiv.symm_apply_apply, g0]
          exact e4 (by rintro rfl; exact h rfl)
        · by_cases h2 : m = q
          · subst h2
            rw [hq1, Equiv.symm_apply_apply, g1]
            exact e6 (by rintro rfl; exact h rfl)
          · rw [ip_next h1 h2, g3]
            exact e3 m h1 h2 h' (by rintro rfl; exact h rfl)

end Ins

end Insert
end RemovableCircuits
end GraphPuzzles
