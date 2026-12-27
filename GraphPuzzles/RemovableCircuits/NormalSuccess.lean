module

public import GraphPuzzles.RemovableCircuits.NormalConfig

@[expose] public section

/-!
# The three configurations have successes
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

open MarkedPair

variable {N : ℕ} (g : Geo N)

theorem success_of_pos (A B : ℕ → Bool) (hA0 : A 0 = false) (hAN : A N = false)
    (hB0 : B 0 = false) (hBN : B N = false) (hne : ∃ k, k < N ∧ A k = true)
    (hs : ∀ z, AltAt g A B z) (hc : ConnSeq g A B)
    (hR : ∀ f f', SeqPair g A B f f' → ∃ v, f 0 = v ∧ f 1 = v ∧ ∀ z : Fin N,
      (f (2 * z.1 + 2) = v ∧ f (2 * z.1 + 3) = v) ∨
        (f' (2 * (g.ht z).1 + 2) = v ∧ f' (2 * (g.ht z).1 + 3) = v)) :
    g.toMarkedPair.Success :=
  ⟨posLinks g A B, altCircuit_of g A B hA0 hAN hB0 hBN hne hs hc,
    not_used_root g A B hA0 hAN hB0 hBN, residual_of_seq g A B hR⟩

/-- A site is determined by its position along `Q`. -/
theorem ht_eq_iff (z x : Fin N) : (g.ht z).1 = (g.ht x).1 ↔ z.1 = x.1 := by
  rw [← Fin.ext_iff, ← Fin.ext_iff, g.ht.injective.eq_iff]

theorem step_or (f A : ℕ → Bool) (n : ℕ) (hA : n % 2 = 1 → A (n / 2) = false) :
    f (n + 1) = f n ∨ Br f A n := by
  by_cases h : f (n + 1) = f n
  · exact .inl h
  · exact .inr ⟨h, hA⟩

/-! ## The first configuration -/

theorem config1 (h : g.Config1) : g.toMarkedPair.Success := by
  obtain ⟨hsr, l, r, hl, hr, hlr, hsl, hsr'⟩ := h
  set H := (g.ht l).1 with hH
  have hrN := (g.ht r).2
  have hzl : ∀ z : Fin N, (g.ht z).1 = H ↔ z.1 = 0 := fun z ↦ by rw [hH, ht_eq_iff, hl]
  have hzr : ∀ z : Fin N, (g.ht z).1 = H + 1 ↔ z.1 + 1 = N := fun z ↦ by
    rw [hlr, ht_eq_iff]; omega
  refine success_of_pos g (fun k ↦ decide (1 ≤ k ∧ k < N)) (fun k ↦ decide (k = H + 1))
    (by simp) (by simp) (by simp) (by simp; omega) ⟨1, by omega, by simp; omega⟩ ?_ ?_ ?_
  · intro z
    have h1 := hzl z
    have h2 := hzr z
    have hz := z.2
    unfold AltAt
    simp only [decide_eq_true_eq]
    split_ifs with hs
    · omega
    · have h3 : z.1 ≠ 0 := fun h ↦ hs (by rw [show z = l from Fin.ext (by omega), hsl])
      have h4 : z.1 + 1 ≠ N := fun h ↦ hs (by rw [show z = r from Fin.ext (by omega), hsr'])
      omega
  · intro F G hFG hA _
    refine ⟨F 1, fun k hk h ↦ ?_, fun k hk h ↦ ?_⟩
    · simp only [decide_eq_true_eq] at h
      exact const_of_step F 1 N (fun n h1 h2 ↦ hA n h2 (by simp; omega)) k h.1 (by omega)
    · simp only [decide_eq_true_eq] at h
      have := hFG l
      rw [hl, ← hH, ← h] at this
      exact this.symm
  · intro f f' hs
    have r0 := hs.root0
    have r1 := hs.root1
    have l0 := hs.site0 l
    have l1 := hs.site1 l
    have e0 := hs.site0 r
    have e1 := hs.site1 r
    simp only [hsr, hsl, hsr', ite_true] at r0 r1 l0 l1 e0 e1
    rw [← hlr] at e0 e1
    rw [← hH] at l0 l1
    rw [hl] at l0 l1
    simp only [Nat.mul_zero, Nat.zero_add] at l0 l1
    rw [show 2 * r.1 + 2 = 2 * N by omega, show 2 * (H + 1) + 3 = 2 * H + 5 by omega] at e0
    rw [show 2 * r.1 + 3 = 2 * N + 1 by omega, show 2 * (H + 1) + 2 = 2 * H + 4 by omega] at e1
    have pP := hs.perP
    have pQ := hs.perQ
    have s1 := step_or f (fun k ↦ decide (1 ≤ k ∧ k < N)) 1 (by simp)
    have s2 := step_or f (fun k ↦ decide (1 ≤ k ∧ k < N)) (2 * N + 1)
      (fun _ ↦ by simp; omega)
    have hB1 : ∀ k, 1 ≤ 2 * k + 1 → 2 * k + 1 < 2 * H + 3 → decide (k = H + 1) = false :=
      fun k _ _ ↦ by simp; omega
    have hB2 : ∀ k, 2 * H + 4 ≤ 2 * k + 1 → 2 * k + 1 < 2 * N + 2 → decide (k = H + 1) = false :=
      fun k _ _ ↦ by simp; omega
    have a1 := arc_or f' (fun k ↦ decide (k = H + 1)) 1 (2 * H + 3) hB1
    have a2 := arc_or f' (fun k ↦ decide (k = H + 1)) (2 * H + 4) (2 * N + 2) hB2
    have key : (∀ n, 1 ≤ n → n ≤ 2 * H + 3 → f' n = f' 1) ∧
        (∀ n, 2 * H + 4 ≤ n → n ≤ 2 * N + 2 → f' n = f' (2 * H + 4)) ∧
        f' 1 = f' (2 * H + 4) := by
      have noP : ∀ m, m < 2 * N + 2 → Br f' (fun k ↦ decide (k = H + 1)) m →
          f 2 = f 1 ∧ f (2 * N + 2) = f (2 * N + 1) := by
        intro m hm hb
        constructor
        · rcases s1 with h | h
          · exact h
          · rcases hs.both _ _ (by omega) hm h hb with h | ⟨z, h, -⟩ <;> omega
        · rcases s2 with h | h
          · exact h
          · rcases hs.both _ _ (by omega) hm h hb with h | ⟨z, h, -⟩ <;> omega
      rcases a1 with a1 | ⟨n, n1, n2, n3⟩
      · rcases a2 with a2 | ⟨m, m1, m2, m3⟩
        · refine ⟨a1, a2, ?_⟩
          have b1 := a1 (2 * H + 3) (by omega) le_rfl
          have b2 := a2 (2 * N + 2) (by omega) le_rfl
          rcases s1 with h | h
          · rw [← b1, ← l0, h, r1, ← pQ, b2]
          · rcases s2 with h' | h'
            · rw [← r0, ← pP, h', e1]
            · have := hs.onceP _ _ (by omega) (by omega) h h'
              omega
        · obtain ⟨c1, c2⟩ := noP m (by omega) m3
          have b1 := a1 (2 * H + 3) (by omega) le_rfl
          refine ⟨a1, arc_closed f' _ _ _ hB2 (fun n m _ h2 _ h4 ↦
            hs.onceQ n m (by omega) (by omega)) ?_, ?_⟩
          · rw [← e1, ← c2, pP, r0, ← b1, ← l0, c1, r1, pQ]
          · rw [← r0, ← pP, c2, e1]
      · obtain ⟨c1, c2⟩ := noP n (by omega) n3
        have a2' : ∀ n, 2 * H + 4 ≤ n → n ≤ 2 * N + 2 → f' n = f' (2 * H + 4) := by
          rcases a2 with a2 | ⟨m, m1, m2, m3⟩
          · exact a2
          · have := hs.onceQ _ _ (by omega) (by omega) n3 m3
            omega
        have b2 := a2' (2 * N + 2) (by omega) le_rfl
        refine ⟨arc_closed f' _ _ _ hB1 (fun n m _ h2 _ h4 ↦
            hs.onceQ n m (by omega) (by omega)) ?_, a2', ?_⟩
        · rw [← r0, ← pP, c2, e1, ← b2, pQ, ← r1, ← c1, l0]
        · rw [← r0, ← pP, c2, e1]
    obtain ⟨k1, k2, k3⟩ := key
    have hall : ∀ n, 1 ≤ n → n ≤ 2 * N + 2 → f' n = f' 1 := fun n h1 h2 ↦ by
      by_cases h : n ≤ 2 * H + 3
      · exact k1 n h1 h
      · rw [k2 n (by omega) h2, k3]
    refine ⟨f' 1, r0, ?_, fun z ↦ .inr ?_⟩
    · rw [r1, ← pQ]; exact hall _ (by omega) le_rfl
    · have := (g.ht z).2
      exact ⟨hall _ (by omega) (by omega), hall _ (by omega) (by omega)⟩

/-! ## The third configuration -/

/-- An inner arc of one order closed by the arc of the other order through the root. -/
theorem loop (f f' A B : ℕ → Bool) (hN : 4 ≤ N) (hper : f' (2 * N + 2) = f' 0)
    (hA : ∀ k, 4 ≤ 2 * k + 1 → 2 * k + 1 < 2 * N - 1 → A k = false)
    (hB0 : B 0 = false) (hBN : B N = false)
    (he : (f (2 * N - 1) = f' 2 ∧ f 4 = f' (2 * N + 1)) ∨
      (f 4 = f' 2 ∧ f (2 * N - 1) = f' (2 * N + 1)))
    (h1 : ∀ n m, n < 2 * N + 2 → m < 2 * N + 2 → Br f A n → Br f A m → n = m)
    (h2 : ∀ n m, n < 2 * N + 2 → m < 2 * N + 2 → Br f' B n → Br f' B m → n = m)
    (h3 : ∀ n m, 4 ≤ n → n < 2 * N - 1 → m = 0 ∨ m = 1 ∨ m = 2 * N + 1 → Br f A n →
      ¬ Br f' B m) :
    ∃ v, (∀ n, 4 ≤ n → n ≤ 2 * N - 1 → f n = v) ∧ f' 0 = v ∧ f' 1 = v := by
  have s0 := step_or f' B 0 (by simp)
  have s1 := step_or f' B 1 (by simp [hB0])
  have s2 := step_or f' B (2 * N + 1) (fun _ ↦ by
    rw [show (2 * N + 1) / 2 = N by omega, hBN])
  rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega, hper] at s2
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1
  rcases arc_or f A 4 (2 * N - 1) hA with h | ⟨n, n1, n2, n3⟩
  · refine ⟨f 4, h, ?_⟩
    have e := h (2 * N - 1) (by omega) le_rfl
    have e2 : f' 2 = f 4 ∧ f' (2 * N + 1) = f 4 := by
      rcases he with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨by rw [← a, e], b.symm⟩
      · exact ⟨a.symm, by rw [← b, e]⟩
    obtain ⟨e3, e4⟩ := e2
    rw [e3] at s1
    rw [e4] at s2
    rcases s0 with s0 | s0
    · rcases s1 with s1 | s1
      · exact ⟨by rw [← s0, ← s1], s1.symm⟩
      · rcases s2 with s2 | s2
        · exact ⟨s2, by rw [s0, s2]⟩
        · have := h2 _ _ (by omega) (by omega) s1 s2
          omega
    · rcases s1 with s1 | s1
      · rcases s2 with s2 | s2
        · exact ⟨s2, s1.symm⟩
        · have := h2 _ _ (by omega) (by omega) s0 s2
          omega
      · have := h2 _ _ (by omega) (by omega) s0 s1
        omega
  · have t0 := s0.resolve_right (h3 n 0 n1 n2 (by omega) n3)
    have t1 := s1.resolve_right (h3 n 1 n1 n2 (by omega) n3)
    have t2 := s2.resolve_right (h3 n (2 * N + 1) n1 n2 (by omega) n3)
    have hends : f 4 = f (2 * N - 1) ∧ f' 0 = f 4 := by
      rcases he with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨by rw [a, b, ← t2, t1, t0], by rw [b, t2]⟩
      · exact ⟨by rw [a, b, ← t2, t1, t0], by rw [a, t1, t0]⟩
    exact ⟨f 4, arc_closed f A _ _ hA (fun n m _ _ _ _ ↦ h1 n m (by omega) (by omega)) hends.1,
      hends.2, by rw [t0, hends.2]⟩

theorem config3 (h : g.Config3) : g.toMarkedPair.Success := by
  obtain ⟨l, b, a, r, hl, hb, ha, hr, qa, ql, qr, qb, hN, sl, sr, sa, sb⟩ := h
  have zl : ∀ z : Fin N, (g.ht z).1 = 1 ↔ z.1 = 0 := fun z ↦ by rw [← ql, ht_eq_iff, hl]
  have za : ∀ z : Fin N, (g.ht z).1 = 0 ↔ z.1 + 2 = N := fun z ↦ by
    rw [← qa, ht_eq_iff]; omega
  have zr : ∀ z : Fin N, (g.ht z).1 + 2 = N ↔ z.1 + 1 = N := fun z ↦ by
    have := ht_eq_iff g z r
    omega
  have zb : ∀ z : Fin N, (g.ht z).1 + 1 = N ↔ z.1 = 1 := fun z ↦ by
    have := ht_eq_iff g z b
    omega
  have hf : ∀ k, 4 ≤ 2 * k + 1 → 2 * k + 1 < 2 * N - 1 →
      decide (k = 1 ∨ k + 1 = N) = false := fun k _ _ ↦ by simp; omega
  have h0 : decide (0 = 1 ∨ 0 + 1 = N) = false := by simp; omega
  have h1 : decide (N = 1 ∨ N + 1 = N) = false := by simp; omega
  refine success_of_pos g (fun k ↦ decide (k = 1 ∨ k + 1 = N))
    (fun k ↦ decide (k = 1 ∨ k + 1 = N)) h0 h1 h0 h1 ⟨1, by omega, by simp⟩ ?_ ?_ ?_
  · intro z
    have h1 := zl z
    have h2 := za z
    have h3 := zr z
    have h4 := zb z
    have hz := z.2
    have hz' := (g.ht z).2
    unfold AltAt
    simp only [decide_eq_true_eq]
    split_ifs with hs
    · have h5 : z.1 ≠ 0 := fun h ↦ by
        rw [show z = l from Fin.ext (by omega), sl] at hs; exact absurd hs (by simp)
      have h6 : z.1 + 1 ≠ N := fun h ↦ by
        rw [show z = r from Fin.ext (by omega), sr] at hs; exact absurd hs (by simp)
      omega
    · have h5 : z.1 ≠ 1 := fun h ↦ hs (by rw [show z = b from Fin.ext (by omega), sb])
      have h6 : z.1 + 2 ≠ N := fun h ↦ hs (by rw [show z = a from Fin.ext (by omega), sa])
      omega
  · intro F G hFG hA hB
    have el := hFG l
    have eb := hFG b
    have ea := hFG a
    have er := hFG r
    rw [hl, ql] at el
    rw [hb, qb] at eb
    rw [qa, show a.1 + 1 = N - 1 by omega] at ea
    rw [hr, show (g.ht r).1 + 1 = N - 1 by omega] at er
    have a1 := hA 1 (by omega) (by simp)
    have a2 := hA (N - 1) (by omega) (by simp; omega)
    have b1 := hB 1 (by omega) (by simp)
    have b2 := hB (N - 1) (by omega) (by simp; omega)
    rw [show N - 1 + 1 = N by omega] at a2 b2
    simp only [Nat.zero_add, Nat.reduceAdd] at el eb ea er a1 b1
    have c1 : F (N - 1) = F 1 := by rw [ea, ← b1, el]
    have c2 : G (N - 1) = F 1 := by rw [← er, a2, c1]
    refine ⟨F 1, fun k hk h ↦ ?_, fun k hk h ↦ ?_⟩ <;> simp only [decide_eq_true_eq] at h
    · rcases h with rfl | h
      · rfl
      · rw [show k = N - 1 by omega, c1]
    · rcases h with rfl | h
      · rw [← ea, c1]
      · rw [show k = N - 1 by omega, c2]
  · intro f f' hs
    have l0 := hs.site0 l
    have b0 := hs.site0 b
    have a1 := hs.site1 a
    have r1 := hs.site1 r
    simp only [sl, sb, sa, sr, ite_true, Bool.false_eq_true, ite_false] at l0 b0 a1 r1
    rw [hl, ql] at l0
    rw [hb, show 2 * (g.ht b).1 + 3 = 2 * N + 1 by omega] at b0
    rw [qa, show 2 * a.1 + 3 = 2 * N - 1 by omega] at a1
    rw [show 2 * r.1 + 3 = 2 * N + 1 by omega,
      show 2 * (g.ht r).1 + 3 = 2 * N - 1 by omega] at r1
    obtain ⟨v, v1, v2, v3⟩ := loop f f' _ _ hN hs.perQ hf h0 h1 (.inl ⟨a1, b0⟩) hs.onceP hs.onceQ
      (fun n m n1 n2 hm h h' ↦ by
        rcases hs.both n m (by omega) (by omega) h h' with h | ⟨z, h, h''⟩ <;> omega)
    obtain ⟨w, w1, w2, w3⟩ := loop f' f _ _ hN hs.perP hf h0 h1 (.inr ⟨l0.symm, r1.symm⟩)
      hs.onceQ hs.onceP
      (fun n m n1 n2 hm h h' ↦ by
        rcases hs.both m n (by omega) (by omega) h' h with h | ⟨z, h, h''⟩ <;> omega)
    have hvw : w = v := by
      have := hs.root0
      rw [v2, v3, ite_self, w2] at this
      exact this
    subst hvw
    refine ⟨w, w2, w3, fun z ↦ ?_⟩
    have h1 := zl z
    have h3 := zr z
    have hz := z.2
    by_cases hz1 : z.1 = 0
    · right
      have := h1.2 hz1
      exact ⟨w1 _ (by omega) (by omega), w1 _ (by omega) (by omega)⟩
    · by_cases hz2 : z.1 + 1 = N
      · right
        have := h3.2 hz2
        exact ⟨w1 _ (by omega) (by omega), w1 _ (by omega) (by omega)⟩
      · left
        exact ⟨v1 _ (by omega) (by omega), v1 _ (by omega) (by omega)⟩

end Normal
end RemovableCircuits
end GraphPuzzles
