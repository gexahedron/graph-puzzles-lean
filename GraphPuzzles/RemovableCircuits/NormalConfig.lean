module

public import GraphPuzzles.RemovableCircuits.NormalSeq

@[expose] public section

/-!
# The three explicit successes
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Normal

open MarkedPair

variable {N : ℕ} (g : Geo N) (A B : ℕ → Bool)

/-! ## Alternating circuits given by positions -/

theorem succ_sub_one_val (z : Fin N) : (z.succ - 1).1 = z.1 := by
  have h : z.succ = z.castSucc + 1 := by simp
  rw [h, add_sub_cancel_right]; rfl

theorem zero_sub_one_val : ((0 : Fin (N + 1)) - 1).1 = N := by
  have h : (0 : Fin (N + 1)) = Fin.last N + 1 := by simp
  rw [h, add_sub_cancel_right]; rfl

theorem inP_true (z : Fin N) : (posLinks g A B).inP (z.succ, true) = A (z.1 + 1) := rfl

theorem inP_false (z : Fin N) : (posLinks g A B).inP (z.succ, false) = A z.1 := by
  simp [posLinks, succ_sub_one_val]

theorem inQ_exit (z : Fin N) :
    (posLinks g A B).inQ (z.succ, !g.sg z) = B ((g.ht z).1 + 1) := by
  simp [posLinks]

theorem inQ_enter (z : Fin N) : (posLinks g A B).inQ (z.succ, g.sg z) = B (g.ht z).1 := by
  simp [posLinks, succ_sub_one_val]

/-- The local conditions at a site. -/
def AltAt (z : Fin N) : Prop :=
  if g.sg z = true then
    ¬ (A z.1 = true ∧ B ((g.ht z).1 + 1) = true) ∧ ¬ (A (z.1 + 1) = true ∧ B (g.ht z).1 = true) ∧
      ((A z.1 = true ∨ B ((g.ht z).1 + 1) = true) ↔ (A (z.1 + 1) = true ∨ B (g.ht z).1 = true))
  else
    ¬ (A z.1 = true ∧ B (g.ht z).1 = true) ∧ ¬ (A (z.1 + 1) = true ∧ B ((g.ht z).1 + 1) = true) ∧
      ((A z.1 = true ∨ B (g.ht z).1 = true) ↔ (A (z.1 + 1) = true ∨ B ((g.ht z).1 + 1) = true))

theorem not_used_root (hA0 : A 0 = false) (hAN : A N = false) (hB0 : B 0 = false)
    (hBN : B N = false) (b : Bool) : (posLinks g A B).used (0, b) = false := by
  have h0 : ((0 : Fin (N + 1)) : ℕ) = 0 := rfl
  simp only [Links.used, posLinks, qpos_zero, zero_sub_one_val, h0, hA0, hAN, hB0, hBN, ite_self,
    Bool.or_self]

/-- The condition of connectivity: the colours of the sites along `P` and along `Q`. -/
def ConnSeq : Prop :=
  ∀ F G : ℕ → Bool, (∀ z : Fin N, F (z.1 + 1) = G ((g.ht z).1 + 1)) →
    (∀ k, k < N → A k = true → F (k + 1) = F k) → (∀ k, k < N → B k = true → G (k + 1) = G k) →
    ∃ v, (∀ k, k < N → A k = true → F k = v) ∧ ∀ k, k < N → B k = true → G k = v

theorem altCircuit_of (hA0 : A 0 = false) (hAN : A N = false) (hB0 : B 0 = false)
    (hBN : B N = false) (hne : ∃ k, k < N ∧ A k = true) (hs : ∀ z, AltAt g A B z)
    (hc : ConnSeq g A B) : (posLinks g A B).IsAltCircuit := by
  set D := posLinks g A B with hD
  have hroot := not_used_root g A B hA0 hAN hB0 hBN
  have hloc : ∀ z : Fin N, (∀ b, ¬ (D.inP (z.succ, b) = true ∧ D.inQ (z.succ, b) = true)) ∧
      D.used (z.succ, true) = D.used (z.succ, false) := by
    intro z
    have h := hs z
    have e1 := inP_true g A B z
    have e2 := inP_false g A B z
    have e3 := inQ_exit g A B z
    have e4 := inQ_enter g A B z
    rw [← hD] at e1 e2 e3 e4
    unfold AltAt at h
    rw [← e1, ← e2, ← e3, ← e4] at h
    unfold Links.used
    cases hz : g.sg z <;>
      simp only [hz, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h <;>
      obtain ⟨h1, h2, h3⟩ := h <;>
      refine ⟨fun b ↦ by cases b <;> assumption, ?_⟩ <;>
      rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true] <;> exact h3.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk, hA⟩ := hne
    refine ⟨wP N (2 * k + 1), ?_⟩
    rw [Links.used, hD, inP_wP g A B k (by omega), hA]; rfl
  · rintro ⟨k, b⟩
    refine Fin.cases ?_ (fun z ↦ (hloc z).1 b) k
    rintro ⟨h, -⟩
    have := hroot b
    rw [Links.used, h] at this
    simp at this
  · rintro ⟨k, b⟩
    refine Fin.cases ?_ (fun z ↦ ?_) k
    · intro h
      rw [← hD] at hroot
      rw [hroot] at h
      exact absurd h (by simp)
    · have := (hloc z).2
      intro h
      cases b
      · exact this.trans h
      · exact this.symm.trans h
  · intro x y hx hy
    set R : Fin (N + 1) × Bool → Fin (N + 1) × Bool → Prop :=
      fun a b ↦ b = flipSlot a ∨ (D.inP a = true ∧ b = g.toMarkedPair.p a) ∨
        (D.inQ a = true ∧ b = g.toMarkedPair.q a) with hR
    have hv := toMarkedPairValid N g
    have hsymm : ∀ a b, R a b → R b a := by
      rintro a b (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact .inl (flipSlot_flipSlot a).symm
      · exact .inr (.inl ⟨by rw [D.symP, h], (hv.p_invol a).symm⟩)
      · exact .inr (.inr ⟨by rw [D.symQ, h], (hv.q_invol a).symm⟩)
    have hstep : ∀ a b, R a b → (Relation.ReflTransGen R x a ↔ Relation.ReflTransGen R x b) :=
      fun a b h ↦ ⟨fun h1 ↦ h1.tail h, fun h1 ↦ h1.tail (hsymm _ _ h)⟩
    classical
    set c : Fin (N + 1) × Bool → Bool := fun a ↦ decide (Relation.ReflTransGen R x a) with hcdef
    have hcs : ∀ a b, R a b → c b = c a := fun a b h ↦ by
      simp only [hcdef]; exact decide_eq_decide.2 (hstep a b h).symm
    have hcf : ∀ a, c (flipSlot a) = c a := fun a ↦ hcs _ _ (.inl rfl)
    have hcb : ∀ k b, c (k, b) = c (k, false) := fun k b ↦ by
      cases b
      · rfl
      · exact hcf (k, false)
    have rP := readerP g
    have rQ := readerQ g
    obtain ⟨v, hv1, hv2⟩ := hc (fun k ↦ c (wP N (2 * k))) (fun k ↦ c (wQ g (2 * k)))
      (fun z ↦ by
        have e1 : wP N (2 * (z.1 + 1)) = (z.succ, false) := wP_succ z false
        have e2 : wQ g (2 * ((g.ht z).1 + 1)) = (z.succ, g.sg z) := wQ_two g z
        rw [e1, e2, hcb _ (g.sg z)])
      (fun k hk hA ↦ by
        change c (wP N (2 * k + 2)) = _
        rw [← hcf (wP N (2 * k)), ← rP.flip]
        exact hcs _ _ (.inr (.inl ⟨by rw [hD, inP_wP g A B k (by omega), hA], rP.link k⟩)))
      (fun k hk hB ↦ by
        change c (wQ g (2 * k + 2)) = _
        rw [← hcf (wQ g (2 * k)), ← rQ.flip]
        exact hcs _ _ (.inr (.inr ⟨by rw [hD, inQ_wQ g A B k (by omega), hB], rQ.link k⟩)))
    have hall : ∀ a, D.used a = true → c a = v := by
      intro a ha
      rw [Links.used, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · have key : ∃ k, k < N + 1 ∧ A k = true ∧ c a = c (wP N (2 * k + 1)) := by
          obtain ⟨k, hk, rfl | rfl⟩ := rP.cases a
          · rw [hD, inP_wP g A B k (by omega)] at ha
            exact ⟨k, hk, ha, rfl⟩
          · rw [rP.link, D.symP] at ha
            refine ⟨k, hk, by rwa [hD, inP_wP g A B k (by omega)] at ha, ?_⟩
            exact hcs _ _ (.inr (.inl ⟨ha, rP.link k⟩))
        obtain ⟨k, hk, hA, h⟩ := key
        have hkN : k ≠ N := fun h ↦ by rw [h, hAN] at hA; exact absurd hA (by simp)
        rw [h, rP.flip, hcf]
        exact hv1 k (by omega) hA
      · have key : ∃ k, k < N + 1 ∧ B k = true ∧ c a = c (wQ g (2 * k + 1)) := by
          obtain ⟨k, hk, rfl | rfl⟩ := rQ.cases a
          · rw [hD, inQ_wQ g A B k (by omega)] at ha
            exact ⟨k, hk, ha, rfl⟩
          · rw [rQ.link, D.symQ] at ha
            refine ⟨k, hk, by rwa [hD, inQ_wQ g A B k (by omega)] at ha, ?_⟩
            exact hcs _ _ (.inr (.inr ⟨ha, rQ.link k⟩))
        obtain ⟨k, hk, hB, h⟩ := key
        have hkN : k ≠ N := fun h ↦ by rw [h, hBN] at hB; exact absurd hB (by simp)
        rw [h, rQ.flip, hcf]
        exact hv2 k (by omega) hB
    have h1 : c x = true := decide_eq_true .refl
    have h2 : c y = true := by rw [hall y hy, ← hall x hx, h1]
    exact of_decide_eq_true h2

/-! ## Arcs -/

/-- A sequence without breaks is constant. -/
theorem const_of_step (f : ℕ → Bool) (a b : ℕ) (h : ∀ n, a ≤ n → n < b → f (n + 1) = f n) :
    ∀ n, a ≤ n → n ≤ b → f n = f a := by
  intro n h1
  induction n, h1 using Nat.le_induction with
  | base => exact fun _ ↦ rfl
  | succ n hn ih => exact fun h2 ↦ (h n hn (by omega)).trans (ih (by omega))

/-- An arc either is constant or has a break. -/
theorem arc_or (f A : ℕ → Bool) (a b : ℕ) (hA : ∀ k, a ≤ 2 * k + 1 → 2 * k + 1 < b → A k = false) :
    (∀ n, a ≤ n → n ≤ b → f n = f a) ∨ ∃ n, a ≤ n ∧ n < b ∧ Br f A n := by
  by_cases h : ∃ n, a ≤ n ∧ n < b ∧ Br f A n
  · exact .inr h
  · refine .inl (const_of_step f a b fun n h1 h2 ↦ ?_)
    by_contra h3
    refine h ⟨n, h1, h2, h3, fun h4 ↦ hA (n / 2) (by omega) (by omega)⟩

/-- An arc with at most one break and with equal ends is constant. -/
theorem arc_closed (f A : ℕ → Bool) (a b : ℕ)
    (hA : ∀ k, a ≤ 2 * k + 1 → 2 * k + 1 < b → A k = false)
    (hone : ∀ n m, a ≤ n → n < b → a ≤ m → m < b → Br f A n → Br f A m → n = m)
    (he : f a = f b) : ∀ n, a ≤ n → n ≤ b → f n = f a := by
  rcases arc_or f A a b hA with h | ⟨n, h1, h2, h3⟩
  · exact h
  · exfalso
    have hst : ∀ m, a ≤ m → m < b → m ≠ n → f (m + 1) = f m := fun m h4 h5 h6 ↦ by
      by_contra h7
      exact h6 (hone m n h4 h5 h1 h2 ⟨h7, fun _ ↦ hA (m / 2) (by omega) (by omega)⟩ h3)
    have e1 := const_of_step f a n (fun m h4 h5 ↦ hst m h4 (by omega) (by omega)) n h1 le_rfl
    have e2 := const_of_step f (n + 1) b (fun m h4 h5 ↦ hst m (by omega) h5 (by omega)) b
      (by omega) le_rfl
    exact h3.1 (by rw [← e2, ← he, e1])

end Normal
end RemovableCircuits
end GraphPuzzles
