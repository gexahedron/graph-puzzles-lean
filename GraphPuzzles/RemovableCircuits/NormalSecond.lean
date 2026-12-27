module

public import GraphPuzzles.RemovableCircuits.NormalSuccess

@[expose] public section

/-!
# The second configuration

The circuit follows `P` from `i` to `j` and `Q` from `j` to `i`.  The residual is traced by the
closed walk of the complementary segments; a site passed on both of them is bypassed through the
root.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

open MarkedPair

variable {N : ℕ} (g : Geo N)

theorem config2 (h : g.Config2) : g.toMarkedPair.Success := by
  obtain ⟨hsr, i, j, hij, hji, hsi, hsj, hrect, hleft, hright⟩ := h
  rw [Fin.lt_def] at hij hji
  have hj := j.2
  have hHi := (g.ht i).2
  have zi : ∀ z : Fin N, (g.ht z).1 = (g.ht i).1 ↔ z.1 = i.1 := fun z ↦ ht_eq_iff g z i
  have zj : ∀ z : Fin N, (g.ht z).1 = (g.ht j).1 ↔ z.1 = j.1 := fun z ↦ ht_eq_iff g z j
  have hrect' : ∀ z : Fin N, ¬ (i.1 < z.1 ∧ z.1 < j.1 ∧ (g.ht j).1 < (g.ht z).1 ∧
      (g.ht z).1 < (g.ht i).1) := fun z hz ↦
    hrect z ⟨.inl ⟨hz.1, hz.2.1⟩, .inr ⟨hz.2.2.1, hz.2.2.2⟩⟩
  have hleft' : ∀ z : Fin N, z.1 < i.1 → (g.ht z).1 < (g.ht i).1 := fun z hz ↦ hleft z hz
  have hright' : ∀ z : Fin N, j.1 < z.1 → (g.ht j).1 < (g.ht z).1 := fun z hz ↦ hright z hz
  set I := i.1 with hI
  set J := j.1 with hJ
  set U := (g.ht i).1 with hU
  set V := (g.ht j).1 with hV
  refine success_of_pos g (fun k ↦ decide (I + 1 ≤ k ∧ k < J + 1))
    (fun k ↦ decide (V + 1 ≤ k ∧ k < U + 1))
    (by simp) (by simp; omega) (by simp) (by simp; omega) ⟨I + 1, by omega, by simp; omega⟩
    ?_ ?_ ?_
  · intro z
    have h1 := zi z
    have h2 := zj z
    have h3 := hrect' z
    unfold AltAt
    simp only [decide_eq_true_eq]
    split_ifs with hs
    · have h5 : z.1 ≠ I := fun h ↦ by
        rw [show z = i from Fin.ext h, hsi] at hs; exact absurd hs (by simp)
      have h6 : z.1 ≠ J := fun h ↦ by
        rw [show z = j from Fin.ext h, hsj] at hs; exact absurd hs (by simp)
      omega
    · omega
  · intro F G hFG hA hB
    have ei := hFG i
    rw [← hI, ← hU] at ei
    have cF := const_of_step F (I + 1) (J + 1) (fun n h1 h2 ↦ hA n (by omega) (by simp; omega))
    have cG := const_of_step G (V + 1) (U + 1) (fun n h1 h2 ↦ hB n (by omega) (by simp; omega))
    refine ⟨F (I + 1), fun k hk h ↦ ?_, fun k hk h ↦ ?_⟩ <;> simp only [decide_eq_true_eq] at h
    · exact cF k h.1 (by omega)
    · rw [cG k h.1 (by omega), ei, cG (U + 1) (by omega) le_rfl]
  · intro f f' hs
    have r0 := hs.root0
    have r1 := hs.root1
    have i1 := hs.site1 i
    have j0 := hs.site0 j
    simp only [hsr, hsi, hsj, Bool.false_eq_true, ite_false] at r0 r1 i1 j0
    rw [← hI, ← hU] at i1
    rw [← hJ, ← hV] at j0
    have pP := hs.perP
    have pQ := hs.perQ
    have fA1 : ∀ k, 2 * J + 2 ≤ 2 * k + 1 → 2 * k + 1 < 2 * N + 2 →
        decide (I + 1 ≤ k ∧ k < J + 1) = false := fun k _ _ ↦ by simp; omega
    have fA2 : ∀ k, 0 ≤ 2 * k + 1 → 2 * k + 1 < 2 * I + 3 →
        decide (I + 1 ≤ k ∧ k < J + 1) = false := fun k _ _ ↦ by simp; omega
    have fB1 : ∀ k, 2 * U + 3 ≤ 2 * k + 1 → 2 * k + 1 < 2 * N + 2 →
        decide (V + 1 ≤ k ∧ k < U + 1) = false := fun k _ _ ↦ by simp; omega
    have fB2 : ∀ k, 0 ≤ 2 * k + 1 → 2 * k + 1 < 2 * V + 2 →
        decide (V + 1 ≤ k ∧ k < U + 1) = false := fun k _ _ ↦ by simp; omega
    have a1 := arc_or f _ _ _ fA1
    have a2 := arc_or f _ _ _ fA2
    have b1 := arc_or f' _ _ _ fB1
    have b2 := arc_or f' _ _ _ fB2
    -- arcs with equal ends are constant
    have ca1 : f (2 * J + 2) = f (2 * N + 2) → ∀ n, 2 * J + 2 ≤ n → n ≤ 2 * N + 2 →
        f n = f (2 * J + 2) := arc_closed f _ _ _ fA1
      (fun n m _ _ _ _ ↦ hs.onceP n m (by omega) (by omega))
    have ca2 : f 0 = f (2 * I + 3) → ∀ n, 0 ≤ n → n ≤ 2 * I + 3 → f n = f 0 :=
      arc_closed f _ _ _ fA2 (fun n m _ _ _ _ ↦ hs.onceP n m (by omega) (by omega))
    have cb1 : f' (2 * U + 3) = f' (2 * N + 2) → ∀ n, 2 * U + 3 ≤ n → n ≤ 2 * N + 2 →
        f' n = f' (2 * U + 3) := arc_closed f' _ _ _ fB1
      (fun n m _ _ _ _ ↦ hs.onceQ n m (by omega) (by omega))
    have cb2 : f' 0 = f' (2 * V + 2) → ∀ n, 0 ≤ n → n ≤ 2 * V + 2 → f' n = f' 0 :=
      arc_closed f' _ _ _ fB2 (fun n m _ _ _ _ ↦ hs.onceQ n m (by omega) (by omega))
    -- it is enough that the two turns have the colour of the root
    suffices hh : f (2 * J + 2) = f 0 ∧ f (2 * I + 3) = f 0 by
      obtain ⟨h1, h2⟩ := hh
      have d1 := ca1 (by rw [h1, pP])
      have d2 := ca2 h2.symm
      have d3 := cb1 (by rw [← i1, h2, r0, pQ])
      have d4 := cb2 (by rw [← j0, h1, r0])
      refine ⟨f 0, rfl, d2 1 (by omega) (by omega), fun z ↦ ?_⟩
      have h3 := zi z
      have h4 := zj z
      have h5 := hrect' z
      have hz := z.2
      have hz' := (g.ht z).2
      by_cases c1 : z.1 ≤ I
      · exact .inl ⟨d2 _ (by omega) (by omega), d2 _ (by omega) (by omega)⟩
      · by_cases c2 : J ≤ z.1
        · exact .inl ⟨(d1 _ (by omega) (by omega)).trans h1, (d1 _ (by omega) (by omega)).trans h1⟩
        · right
          by_cases c3 : (g.ht z).1 < V
          · exact ⟨(d4 _ (by omega) (by omega)).trans r0.symm,
              (d4 _ (by omega) (by omega)).trans r0.symm⟩
          · have h6 := i1.symm.trans h2
            exact ⟨(d3 _ (by omega) (by omega)).trans h6, (d3 _ (by omega) (by omega)).trans h6⟩
    by_cases hP : ∃ n, (2 * J + 2 ≤ n ∧ n < 2 * N + 2 ∨ n < 2 * I + 3) ∧
        Br f (fun k ↦ decide (I + 1 ≤ k ∧ k < J + 1)) n
    · obtain ⟨n, hn, hbn⟩ := hP
      by_cases hQ : ∃ m, (2 * U + 3 ≤ m ∧ m < 2 * N + 2 ∨ m < 2 * V + 2) ∧
          Br f' (fun k ↦ decide (V + 1 ≤ k ∧ k < U + 1)) m
      · obtain ⟨m, hm, hbm⟩ := hQ
        have uP : ∀ n', n' < 2 * N + 2 →
            Br f (fun k ↦ decide (I + 1 ≤ k ∧ k < J + 1)) n' → n' = n :=
          fun n' h1 h2 ↦ hs.onceP _ _ h1 (by omega) h2 hbn
        have uQ : ∀ n', n' < 2 * N + 2 →
            Br f' (fun k ↦ decide (V + 1 ≤ k ∧ k < U + 1)) n' → n' = m :=
          fun n' h1 h2 ↦ hs.onceQ _ _ h1 (by omega) h2 hbm
        rcases hs.both n m (by omega) (by omega) hbn hbm with ⟨rfl, rfl⟩ | ⟨z, hz1, hz2⟩
        · -- the root is broken
          have x1 : f (2 * J + 2) = f 0 := by
            rcases a1 with a1 | ⟨n', h1, h2, h3⟩
            · rw [← a1 (2 * N + 2) (by omega) le_rfl, pP]
            · have := uP n' h2 h3
              omega
          have x2 : f' (2 * U + 3) = f' 0 := by
            rcases b1 with b1 | ⟨n', h1, h2, h3⟩
            · rw [← b1 (2 * N + 2) (by omega) le_rfl, pQ]
            · have := uQ n' h2 h3
              omega
          exact ⟨x1, by rw [i1, x2, r0]⟩
        · have h3 := zi z
          have h4 := zj z
          have hzN := z.2
          rcases hn with hn | hn
          · -- the site lies to the right of `j`
            have h5 := hright' z
            have x1 : f (2 * I + 3) = f 0 := by
              rcases a2 with a2 | ⟨n', h1, h2, h3⟩
              · exact a2 _ (by omega) le_rfl
              · have := uP n' (by omega) h3
                omega
            have x2 : f' (2 * V + 2) = f' 0 := by
              rcases b2 with b2 | ⟨n', h1, h2, h3⟩
              · exact b2 _ (by omega) le_rfl
              · have := uQ n' (by omega) h3
                omega
            exact ⟨by rw [j0, x2, r0], x1⟩
          · -- the site lies to the left of `i`
            have h5 := hleft' z
            have x1 : f (2 * J + 2) = f 0 := by
              rcases a1 with a1 | ⟨n', h1, h2, h3⟩
              · rw [← a1 (2 * N + 2) (by omega) le_rfl, pP]
              · have := uP n' h2 h3
                omega
            have x2 : f' (2 * U + 3) = f' 0 := by
              rcases b1 with b1 | ⟨n', h1, h2, h3⟩
              · rw [← b1 (2 * N + 2) (by omega) le_rfl, pQ]
              · have := uQ n' h2 h3
                omega
            exact ⟨x1, by rw [i1, x2, r0]⟩
      · -- the arcs of `Q` are constant
        have x1 : f' (2 * U + 3) = f' 0 := by
          rcases b1 with b1 | ⟨n', h1, h2, h3⟩
          · rw [← b1 (2 * N + 2) (by omega) le_rfl, pQ]
          · exact absurd ⟨n', .inl ⟨h1, h2⟩, h3⟩ hQ
        have x2 : f' (2 * V + 2) = f' 0 := by
          rcases b2 with b2 | ⟨n', h1, h2, h3⟩
          · exact b2 _ (by omega) le_rfl
          · exact absurd ⟨n', .inr h2, h3⟩ hQ
        exact ⟨by rw [j0, x2, r0], by rw [i1, x1, r0]⟩
    · -- the arcs of `P` are constant
      constructor
      · rcases a1 with a1 | ⟨n', h1, h2, h3⟩
        · rw [← a1 (2 * N + 2) (by omega) le_rfl, pP]
        · exact absurd ⟨n', .inl ⟨h1, h2⟩, h3⟩ hP
      · rcases a2 with a2 | ⟨n', h1, h2, h3⟩
        · exact a2 _ (by omega) le_rfl
        · exact absurd ⟨n', .inr h2, h3⟩ hP

theorem config : ConfigStatement := by
  rintro N g (h | h | h)
  exacts [config1 g h, config2 g h, config3 g h]

end Normal
end RemovableCircuits
end GraphPuzzles
