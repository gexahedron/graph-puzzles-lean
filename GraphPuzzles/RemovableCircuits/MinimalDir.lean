module

public import GraphPuzzles.RemovableCircuits.MinimalBasic

@[expose] public section

/-!
# Colourings along one Hamilton circuit cut at the link after a site

`Dir π e c X` says that the colouring `c` of the slots is constant along the light links of the
Hamilton circuit that visits the site `s` at the position `π s`, entering at the slot `e s`, except
possibly along the link leaving `X`.  The prefix from the root to `X` and the suffix from the site
after `X` back to the root are treated separately.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Minimal

variable {N : ℕ}

structure Dir (π : Fin (N + 1) → Fin (N + 1)) (e : Fin (N + 1) → Bool)
    (c : Fin (N + 1) × Bool → Bool) (X : Fin (N + 1)) : Prop where
  surj : Function.Surjective π
  zero : (π 0).1 = 0
  link : ∀ s t, (π s).1 + 1 = (π t).1 → s ≠ X → c (s, !e s) = c (t, e t)
  last : ∀ s, (π s).1 = N → s ≠ X → c (s, !e s) = c (0, e 0)

theorem slot_eq {S : Type} {c : S × Bool → Bool} {u : S} (h : c (u, true) = c (u, false))
    (b b' : Bool) : c (u, b) = c (u, b') := by
  cases b <;> cases b' <;> simp [h]

namespace Dir

variable {π : Fin (N + 1) → Fin (N + 1)} {e : Fin (N + 1) → Bool}
  {c : Fin (N + 1) × Bool → Bool} {X : Fin (N + 1)}

/-- Follow the circuit from `s` to `t`. -/
theorem seg (D : Dir π e c X) {s : Fin (N + 1)} : ∀ (m : ℕ) (t : Fin (N + 1)), (π t).1 = m →
    (π s).1 < m → (∀ u, (π s).1 ≤ (π u).1 → (π u).1 < m → u ≠ X) →
    (∀ u, (π s).1 < (π u).1 → (π u).1 < m → c (u, true) = c (u, false)) →
    c (s, !e s) = c (t, e t) := by
  intro m
  induction m with
  | zero => intro t _ h; omega
  | succ m ih =>
    intro t ht hs hX hh
    by_cases hm : (π s).1 = m
    · exact D.link s t (by omega) (hX s le_rfl hs)
    · obtain ⟨u, hu⟩ := D.surj ⟨m, by have := (π t).2; omega⟩
      have hu' : (π u).1 = m := by rw [hu]
      rw [ih u hu' (by omega) (fun v h1 h2 ↦ hX v h1 (by omega))
        (fun v h1 h2 ↦ hh v h1 (by omega)), ← D.link u t (by omega) (hX u (by omega) (by omega))]
      exact slot_eq (hh u (by omega) (by omega)) _ _

/-- Follow the circuit from `s` to the root. -/
theorem segEnd (D : Dir π e c X) {s : Fin (N + 1)}
    (hX : ∀ u, (π s).1 ≤ (π u).1 → u ≠ X)
    (hh : ∀ u, (π s).1 < (π u).1 → c (u, true) = c (u, false)) :
    c (s, !e s) = c (0, e 0) := by
  obtain ⟨l, hl⟩ := D.surj ⟨N, by omega⟩
  have hl' : (π l).1 = N := by rw [hl]
  by_cases hs : (π s).1 = N
  · exact D.last s hs (hX s le_rfl)
  · have := (π s).2
    rw [D.seg N l hl' (by omega) (fun u h _ ↦ hX u h) (fun u h _ ↦ hh u h),
      ← D.last l hl' (hX l (by omega))]
    exact slot_eq (hh l (by omega)) _ _

theorem ne_of (D : Dir π e c X) {u : Fin (N + 1)} (h : (π u).1 ≠ (π X).1) : u ≠ X := by
  have := D.zero
  rintro rfl; exact h rfl

theorem pos (D : Dir π e c X) (hi : Function.Injective π) {s : Fin (N + 1)} (h : s ≠ 0) :
    0 < (π s).1 := by
  rcases Nat.eq_zero_or_pos (π s).1 with h' | h'
  · exact absurd (hi (Fin.ext (h'.trans D.zero.symm))) h
  · exact h'

/-- If all heavy edges except possibly that of the root respect `c`, the prefix has the colour of
the slot at which the root is left, the suffix the colour of the other one. -/
theorem root (D : Dir π e c X) (hi : Function.Injective π)
    (hh : ∀ u, u ≠ 0 → c (u, true) = c (u, false)) (s : Fin (N + 1)) (hs : s ≠ 0) (b : Bool) :
    ((π s).1 ≤ (π X).1 → c (s, b) = c (0, !e 0)) ∧ ((π X).1 < (π s).1 → c (s, b) = c (0, e 0)) := by
  have hz := D.zero
  have hp := D.pos hi hs
  have h0 : ∀ u, 0 < (π u).1 → u ≠ 0 := by rintro u hu rfl; omega
  constructor
  · intro h
    rw [D.seg (s := 0) (π s).1 s rfl (by omega) (fun u _ h2 ↦ D.ne_of (by omega))
      (fun u h1 _ ↦ hh u (h0 u (by omega)))]
    exact slot_eq (hh s hs) _ _
  · intro h
    rw [← D.segEnd (s := s) (fun u h1 ↦ D.ne_of (by omega)) (fun u h1 ↦ hh u (h0 u (by omega)))]
    exact slot_eq (hh s hs) _ _

/-- If all heavy edges respect `c`, then `c` is constant. -/
theorem const (D : Dir π e c X) (hi : Function.Injective π)
    (hh : ∀ u, c (u, true) = c (u, false)) (x y : Fin (N + 1) × Bool) : c x = c y := by
  have key : ∀ x : Fin (N + 1) × Bool, c x = c (0, false) := by
    rintro ⟨s, b⟩
    by_cases hs : s = 0
    · subst hs; exact slot_eq (hh 0) _ _
    · have := D.root hi (fun u _ ↦ hh u) s hs b
      rcases le_or_gt (π s).1 (π X).1 with h | h
      · rw [this.1 h]; exact slot_eq (hh 0) _ _
      · rw [this.2 h]; exact slot_eq (hh 0) _ _
  rw [key x, key y]

/-- The colours when only the heavy edge of the site `H`, in the prefix, need not respect `c`. -/
theorem before (D : Dir π e c X) (hi : Function.Injective π) {H : Fin (N + 1)} (hH : H ≠ 0)
    (hh : ∀ u, u ≠ H → c (u, true) = c (u, false)) (hHX : (π H).1 ≤ (π X).1) :
    c (H, e H) = c (0, true) ∧ ∀ s, s ≠ H → ∀ b,
      ((π H).1 < (π s).1 ∧ (π s).1 ≤ (π X).1 → c (s, b) = c (H, !e H)) ∧
      (¬ ((π H).1 < (π s).1 ∧ (π s).1 ≤ (π X).1) → c (s, b) = c (0, true)) := by
  have hz := D.zero
  have hp := D.pos hi hH
  have hn : ∀ u, (π u).1 ≠ (π H).1 → u ≠ H := by rintro u hu rfl; exact hu rfl
  have hr := hh 0 hH.symm
  refine ⟨?_, fun s hs b ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [← D.seg (s := 0) (π H).1 H rfl (by omega) (fun u _ h2 ↦ D.ne_of (by omega))
      (fun u _ h2 ↦ hh u (hn u (by omega)))]
    exact slot_eq hr _ _
  · rw [D.seg (s := H) (π s).1 s rfl (by omega) (fun u _ h2 ↦ D.ne_of (by omega))
      (fun u h1 _ ↦ hh u (hn u (by omega)))]
    exact slot_eq (hh s hs) _ _
  · by_cases h0 : s = 0
    · subst h0; exact slot_eq hr _ _
    have hps := D.pos hi h0
    have hne : (π s).1 ≠ (π H).1 := fun h' ↦ hs (hi (Fin.ext h'))
    rcases lt_or_ge (π s).1 (π H).1 with h' | h'
    · rw [slot_eq (hh s hs) b (e s), slot_eq hr true (!e 0)]
      exact (D.seg (s := 0) (π s).1 s rfl (by omega) (fun u _ h2 ↦ D.ne_of (by omega))
        (fun u _ h2 ↦ hh u (hn u (by omega)))).symm
    · rw [slot_eq (hh s hs) b (!e s), slot_eq hr true (e 0)]
      exact D.segEnd (s := s) (fun u h1 ↦ D.ne_of (by omega)) (fun u h1 ↦ hh u (hn u (by omega)))

/-- The same when `H` is in the suffix. -/
theorem after (D : Dir π e c X) (hi : Function.Injective π) {H : Fin (N + 1)} (hH : H ≠ 0)
    (hh : ∀ u, u ≠ H → c (u, true) = c (u, false)) (hHX : (π X).1 < (π H).1) :
    c (H, !e H) = c (0, true) ∧ ∀ s, s ≠ H → ∀ b,
      ((π X).1 < (π s).1 ∧ (π s).1 < (π H).1 → c (s, b) = c (H, e H)) ∧
      (¬ ((π X).1 < (π s).1 ∧ (π s).1 < (π H).1) → c (s, b) = c (0, true)) := by
  have hz := D.zero
  have hn : ∀ u, (π u).1 ≠ (π H).1 → u ≠ H := by rintro u hu rfl; exact hu rfl
  have hr := hh 0 hH.symm
  refine ⟨?_, fun s hs b ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [D.segEnd (s := H) (fun u h1 ↦ D.ne_of (by omega)) (fun u h1 ↦ hh u (hn u (by omega)))]
    exact slot_eq hr _ _
  · rw [← D.seg (s := s) (π H).1 H rfl (by omega) (fun u h1 _ ↦ D.ne_of (by omega))
      (fun u _ h2 ↦ hh u (hn u (by omega)))]
    exact slot_eq (hh s hs) _ _
  · by_cases h0 : s = 0
    · subst h0; exact slot_eq hr _ _
    have hps := D.pos hi h0
    have hne : (π s).1 ≠ (π H).1 := fun h' ↦ hs (hi (Fin.ext h'))
    rcases lt_or_ge (π s).1 (π H).1 with h' | h'
    · rw [slot_eq (hh s hs) b (e s), slot_eq hr true (!e 0)]
      exact (D.seg (s := 0) (π s).1 s rfl (by omega) (fun u _ h2 ↦ D.ne_of (by omega))
        (fun u _ h2 ↦ hh u (hn u (by omega)))).symm
    · rw [slot_eq (hh s hs) b (!e s), slot_eq hr true (e 0)]
      exact D.segEnd (s := s) (fun u h1 ↦ D.ne_of (by omega)) (fun u h1 ↦ hh u (hn u (by omega)))

end Dir

end Minimal
end RemovableCircuits
end GraphPuzzles
