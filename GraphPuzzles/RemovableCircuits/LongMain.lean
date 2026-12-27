module

public import GraphPuzzles.RemovableCircuits.LongRim
public import GraphPuzzles.RemovableCircuits.LongPattern

@[expose] public section

/-!
# A chain with at least five circuits gives a removable circuit

`Long.patternStatement` is in `LongPattern`. Here: the levels `1, 2, 3` of a long chain consist of
the labels `s ± 1`, `s ± 2`, `s ± 3`, the circuits `C_2` and `C_3` alternate between their two
levels, and the joins on the second rim are crossed since each circuit of the chain is connected.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Long

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {t : ℕ} {lev : Fin n → ℕ}

theorem isRoot_iff_lab {x : Bool × Fin n} : IsRoot π s x ↔ lab π x = s := by
  obtain ⟨b, i⟩ := x
  cases b <;> simp [IsRoot, lab, rootPos, Equiv.symm_apply_eq]

theorem root_level (hC : IsChain π s t lev) {c : Bool} {x : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (hy : IsRoot π s (rimNext π s c x)) :
    lev (lab π x) = if x.1 then t - 1 else 1 := by
  have h := next_root hx hy
  obtain ⟨b, i⟩ := x
  cases b
  · rcases h with h | h
    · exact (congrArg lev h).trans hC.first.1
    · exact (congrArg lev h).trans hC.first.2
  · rcases h with h | h
    · exact (congrArg (fun j ↦ lev (π.symm j)) h).trans hC.last.1
    · exact (congrArg (fun j ↦ lev (π.symm j)) h).trans hC.last.2

/-- The circuit `C_2` alternates between the levels one and two. -/
theorem next_true (hn : n % 2 = 1) (hC : IsChain π s t lev) (hM : Marks π s t lev) (ht : 5 ≤ t)
    {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    (lev (lab π x) = 1 → lev (lab π (rimNext π s true x)) = 2) ∧
      (lev (lab π x) = 2 → lev (lab π (rimNext π s true x)) = 1) := by
  have hy := next_true_ne hn hx
  have h1 := hC.rim true x hx hy
  have h2 := hM.2 true x hx hy
  simp only [circ, Bool.true_eq_false, eq_iff_iff, iff_false] at h1 h2
  constructor <;> intro h <;> rw [h] at h1 h2 <;> norm_num at h1 h2 <;> split_ifs at h1 <;> omega

/-- The circuit `C_3` alternates between the levels two and three. -/
theorem next_false (hC : IsChain π s t lev) (hM : Marks π s t lev) (ht : 5 ≤ t)
    {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    (lev (lab π x) = 2 → ¬ IsRoot π s (rimNext π s false x) ∧
        lev (lab π (rimNext π s false x)) = 3) ∧
      (lev (lab π x) = 3 → ¬ IsRoot π s (rimNext π s false x) ∧
        lev (lab π (rimNext π s false x)) = 2) := by
  have h0 : ∀ l, 2 ≤ l → l ≤ 3 → lev (lab π x) = l → ¬ IsRoot π s (rimNext π s false x) := by
    intro l h2 h3 hl hy
    have := root_level hC hx hy
    have := hC.odd
    split_ifs at * <;> omega
  have h1 := hC.rim false x hx
  have h2 := hM.2 false x hx
  simp only [circ, eq_iff_iff, iff_true] at h1 h2
  constructor <;> intro h <;> refine ⟨h0 _ (by omega) (by omega) h, ?_⟩
  · have a := h1 (h0 _ (by omega) (by omega) h)
    have b := h2 (h0 _ (by omega) (by omega) h)
    rw [h] at a b
    norm_num at a b
    split_ifs at a <;> omega
  · have a := h1 (h0 _ (by omega) (by omega) h)
    have b := h2 (h0 _ (by omega) (by omega) h)
    rw [h] at a b
    norm_num at a b
    split_ifs at a <;> omega

/-- On the second rim, the circuit `C_1` alternates between labels of level one. -/
theorem next_first (hC : IsChain π s t lev) (ht : 5 ≤ t) {i : Fin n}
    (hx : ¬ IsRoot π s (true, i)) (h : lev (lab π (true, i)) = 1) :
    ¬ IsRoot π s (rimNext π s false (true, i)) ∧
      lev (lab π (rimNext π s false (true, i))) = 1 := by
  have h0 : ¬ IsRoot π s (rimNext π s false (true, i)) := by
    intro hy
    have := root_level hC hx hy
    simp only [ite_true] at this
    omega
  refine ⟨h0, ?_⟩
  have hr := (hC.range _ (isRoot_iff_lab.not.1 h0)).1
  have h1 := hC.rim false _ hx h0
  simp only [circ, eq_iff_iff, iff_true] at h1
  rw [h] at h1
  norm_num at h1
  split_ifs at h1 <;> omega

theorem two_labels (hM : Marks π s t lev) {l : ℕ} (h1 : 1 < l) (h2 : l + 1 < t) {a b : Fin n}
    (hab : a ≠ b) (ha : a ≠ s ∧ lev a = l) (hb : b ≠ s ∧ lev b = l) {j : Fin n}
    (hj : j ≠ s ∧ lev j = l) : j = a ∨ j = b := by
  have h := hM.1 l h1 h2
  have hs : ({a, b} : Finset (Fin n)) = Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = l := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simpa
    · rw [h, Finset.card_pair hab]
  have hj' : j ∈ ({a, b} : Finset (Fin n)) := by rw [hs]; simpa using hj
  simpa using hj'

/-- Two spokes joined on both rims by edges of colour `c` form a whole circuit of the chain. -/
theorem loop_labels (hC : IsChain π s t lev) {c : Bool} {i i' j : Fin n} (hi : i ≠ s) (hi' : i' ≠ s)
    (hj : j ≠ s) (hA : rimNext π s c (false, i) = (false, i'))
    (hB : rimNext π s c (true, π i) = (true, π i')) (hl : circ c (lev i) = circ c (lev j)) :
    j = i ∨ j = i' := by
  have h := loop (π := π) (s := s) (c := c) (x := (false, i)) (y := (false, j)) hi
    (by rw [hA]; exact hi') (by rw [hA]; exact hB) (hC.conn c _ _ hi hj hl)
  rw [hA] at h
  exact h

theorem eq_of_lab {b : Bool} {x : Bool × Fin n} {j : Fin n} (hb : x.1 = b) (h : lab π x = j) :
    x = (b, if b then π j else j) := by
  obtain ⟨b', i⟩ := x
  subst hb h
  cases b' <;> simp [lab]

/-- **A chain with at least five circuits gives a removable circuit.** -/
theorem longStatement : LongStatement := by
  intro n π s t lev hn hn5 hC hM ht
  have hT := fun {x} hx ↦ next_true (x := x) hn hC hM ht hx
  have hF := fun {x} hx ↦ next_false (x := x) hC hM ht hx
  have hne : ∀ k : ℤ, k ≠ 0 → k < n → -k < n → rot n k s ≠ s := by
    intro k h0 h1 h2 h
    exact h0 (rot_inj (h.trans (rot_zero _).symm) (by omega) (by omega))
  -- the first rim, forward and backward
  have per : ∀ k : ℤ, rot n (k + n) s = rot n k s := fun k ↦ rot_period k s
  have A1 : rimNext π s true (false, rot n 1 s) = (false, rot n 2 s) :=
    next_rot (π := π) (s := s) true false (k := 1) (by omega) (by omega)
  have A2 : rimNext π s false (false, rot n 2 s) = (false, rot n 3 s) :=
    next_rot (π := π) (s := s) false false (k := 2) (by omega) (by omega)
  have A1' : rimNext π s true (false, rot n (-1) s) = (false, rot n (-2) s) := by
    have h := next_rot (π := π) (s := s) true false (k := -1 + n) (by omega) (by omega)
    have hs : step true (-1 + n) = -1 := by
      have : ¬ (-1 + (n : ℤ)) % 2 = 1 := by omega
      simp [step, this]
    rw [hs, show -1 + (n : ℤ) + -1 = -2 + n by ring] at h
    change rimNext π s true (false, rot n (-1 + n) s) = (false, rot n (-2 + n) s) at h
    rwa [per, per] at h
  have A2' : rimNext π s false (false, rot n (-2) s) = (false, rot n (-3) s) := by
    have h := next_rot (π := π) (s := s) false false (k := -2 + n) (by omega) (by omega)
    have hs : step false (-2 + n) = -1 := by
      have : (-2 + (n : ℤ)) % 2 = 1 := by omega
      simp [step, this]
    rw [hs, show -2 + (n : ℤ) + -1 = -3 + n by ring] at h
    change rimNext π s false (false, rot n (-2 + n) s) = (false, rot n (-3 + n) s) at h
    rwa [per, per] at h
  have n1 := hne 1 (by omega) (by omega) (by omega)
  have n1' := hne (-1) (by omega) (by omega) (by omega)
  have n2 := hne 2 (by omega) (by omega) (by omega)
  have n2' := hne (-2) (by omega) (by omega) (by omega)
  have n3 := hne 3 (by omega) (by omega) (by omega)
  have n3' := hne (-3) (by omega) (by omega) (by omega)
  have l1 : lev (rot n 1 s) = 1 := hC.first.1
  have l1' : lev (rot n (-1) s) = 1 := hC.first.2
  have l2 : lev (rot n 2 s) = 2 := by
    have h := (hT (x := (false, rot n 1 s)) n1).1 l1
    rwa [A1] at h
  have l2' : lev (rot n (-2) s) = 2 := by
    have h := (hT (x := (false, rot n (-1) s)) n1').1 l1'
    rwa [A1'] at h
  have l3 : lev (rot n 3 s) = 3 := by
    have h := ((hF (x := (false, rot n 2 s)) n2).1 l2).2
    rwa [A2] at h
  have l3' : lev (rot n (-3) s) = 3 := by
    have h := ((hF (x := (false, rot n (-2) s)) n2').1 l2').2
    rwa [A2'] at h
  -- the length is at least seven
  have hn7 : 7 ≤ n := by
    by_contra hlt
    have h5 : n = 5 := by omega
    have h := per (-2)
    rw [show -2 + (n : ℤ) = 3 by omega] at h
    rw [h] at l3
    omega
  have hdiff : ∀ k l : ℤ, k ≠ l → k - l < 7 → l - k < 7 → rot n k s ≠ rot n l s :=
    fun k l h0 h1 h2 h ↦ h0 (rot_inj h (by omega) (by omega))
  have L2 : ∀ {j}, j ≠ s → lev j = 2 → j = rot n 2 s ∨ j = rot n (-2) s := fun h1 h2 ↦
    two_labels hM (by omega) (by omega) (hdiff 2 (-2) (by omega) (by omega) (by omega))
      ⟨n2, l2⟩ ⟨n2', l2'⟩ ⟨h1, h2⟩
  have L3 : ∀ {j}, j ≠ s → lev j = 3 → j = rot n 3 s ∨ j = rot n (-3) s := fun h1 h2 ↦
    two_labels hM (by omega) (by omega) (hdiff 3 (-3) (by omega) (by omega) (by omega))
      ⟨n3, l3⟩ ⟨n3', l3'⟩ ⟨h1, h2⟩
  have L1 : ∀ {j}, j ≠ s → lev j = 1 → j = rot n 1 s ∨ j = rot n (-1) s := by
    intro j h1 h2
    have hr : ¬ IsRoot π s (false, j) := h1
    have hr' := next_true_ne hn hr
    have hb := next_next hr hr'
    have hy : rimNext π s true (false, j) = (false, lab π (rimNext π s true (false, j))) :=
      eq_of_lab rfl rfl
    rcases L2 (isRoot_iff_lab.not.1 hr') ((hT hr).1 h2) with h | h
    · rw [hy, h, ← A1, next_next (x := (false, rot n 1 s)) n1 (next_true_ne hn n1)] at hb
      exact .inl (Prod.mk.inj hb).2.symm
    · rw [hy, h, ← A1', next_next (x := (false, rot n (-1) s)) n1' (next_true_ne hn n1')] at hb
      exact .inr (Prod.mk.inj hb).2.symm
  -- the second rim
  have rB : ∀ {j}, j ≠ s → ¬ IsRoot π s (true, π j) := fun h h' ↦
    h (by simpa [lab] using isRoot_iff_lab.1 h')
  have lB : ∀ j, lab π (true, π j) = j := fun j ↦ by simp [lab]
  -- `C_1`: the label `s + 1` is next to `s - 1`
  have B1 : rimNext π s false (true, π (rot n 1 s)) = (true, π (rot n (-1) s)) := by
    obtain ⟨h1, h2⟩ := next_first hC ht (rB n1) (by rw [lB, l1])
    rcases L1 (isRoot_iff_lab.not.1 h1) h2 with h | h
    · exact absurd (eq_of_lab (b := true) rfl h) (next_ne (rB n1))
    · exact eq_of_lab (b := true) rfl h
  -- `C_2`: the joins are crossed
  have B2 : rimNext π s true (true, π (rot n 1 s)) = (true, π (rot n (-2) s)) := by
    rcases L2 (isRoot_iff_lab.not.1 (next_true_ne hn (rB n1)))
      ((hT (rB n1)).1 (by rw [lB, l1])) with h | h
    · exfalso
      rcases loop_labels hC n1 n2 n1' A1 (eq_of_lab (b := true) rfl h) (by rw [l1, l1']) with h | h
      · exact hdiff (-1) 1 (by omega) (by omega) (by omega) h
      · exact hdiff (-1) 2 (by omega) (by omega) (by omega) h
    · exact eq_of_lab (b := true) rfl h
  have B2' : rimNext π s true (true, π (rot n (-1) s)) = (true, π (rot n 2 s)) := by
    rcases L2 (isRoot_iff_lab.not.1 (next_true_ne hn (rB n1')))
      ((hT (rB n1')).1 (by rw [lB, l1'])) with h | h
    · exact eq_of_lab (b := true) rfl h
    · exfalso
      rcases loop_labels hC n1' n2' n1 A1' (eq_of_lab (b := true) rfl h) (by rw [l1, l1']) with h | h
      · exact hdiff 1 (-1) (by omega) (by omega) (by omega) h
      · exact hdiff 1 (-2) (by omega) (by omega) (by omega) h
  -- `C_3`: the joins are crossed
  have B3 : rimNext π s false (true, π (rot n 2 s)) = (true, π (rot n (-3) s)) := by
    obtain ⟨h1, h2⟩ := (hF (rB n2)).1 (by rw [lB, l2])
    rcases L3 (isRoot_iff_lab.not.1 h1) h2 with h | h
    · exfalso
      rcases loop_labels hC n2 n3 n2' A2 (eq_of_lab (b := true) rfl h) (by rw [l2, l2']) with h | h
      · exact hdiff (-2) 2 (by omega) (by omega) (by omega) h
      · exact hdiff (-2) 3 (by omega) (by omega) (by omega) h
    · exact eq_of_lab (b := true) rfl h
  -- the coordinates on the second rim
  obtain ⟨k, k1, k2, hk⟩ := exists_coord (rB n1)
  have hk' : π (rot n 1 s) = rot n k (π s) := (Prod.mk.inj hk).2
  have move : ∀ (c : Bool) (l : ℤ) (i j : Fin n), 0 ≤ l → l < n → i = rot n l (π s) →
      rimNext π s c (true, i) = (true, j) → j = rot n (l + step c l) (π s) := by
    rintro c l i j h0 h1 rfl h
    exact (Prod.mk.inj (h.symm.trans (next_rot (π := π) (s := s) c true h0 h1))).2
  have bound : ∀ (l : ℤ) (j : Fin n), 0 ≤ l → l ≤ n → j ≠ s → π j = rot n l (π s) →
      1 ≤ l ∧ l < n := by
    intro l j h0 h1 hj h
    have h2 := rB hj
    rw [h] at h2
    have h3 := (isRoot_rot (π := π) (s := s) true h0 h1).not.1 h2
    omega
  have m1 := move false k _ _ (by omega) k2 hk' B1
  have m2 := move true k _ _ (by omega) k2 hk' B2
  have finish : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → step false k = ε → step true k = -ε →
      step true (k + ε) = ε → step false (k + ε + ε) = ε → PermRemovable π := by
    intro ε hε e1 e2 e3 e4
    rw [e1] at m1
    rw [e2] at m2
    have b1 := bound (k + ε) _ (by omega) (by omega) n1' m1
    have m3 := move true (k + ε) _ _ (by omega) (by omega) m1 B2'
    rw [e3] at m3
    have b2 := bound (k + ε + ε) _ (by omega) (by omega) n2 m3
    have m4 := move false (k + ε + ε) _ _ (by omega) (by omega) m3 B3
    rw [e4] at m4
    refine patternStatement n π s ε hn7 hε ⟨?_, ?_, ?_, ?_⟩
    · rw [m1, hk', rot_rot, add_comm]
    · rw [m3, hk', rot_rot]
      congr 2
      ring
    · rw [m4, hk', rot_rot]
      congr 2
      ring
    · rw [m2, hk', rot_rot, add_comm]
  rcases Int.emod_two_eq_zero_or_one k with hp | hp
  · refine finish 1 (.inl rfl) ?_ ?_ ?_ ?_ <;> unfold step
    · simp [hp]
    · simp [hp]
    · simp [show (k + 1) % 2 = 1 by omega]
    · simp [show (k + 1 + 1) % 2 = 0 by omega]
  · refine finish (-1) (.inr rfl) ?_ ?_ ?_ ?_ <;> unfold step
    · simp [hp]
    · simp [hp]
    · simp [show (k + -1) % 2 = 0 by omega]
    · simp [show (k + -1 + -1) % 2 = 1 by omega]

end Long
end RemovableCircuits
end GraphPuzzles
