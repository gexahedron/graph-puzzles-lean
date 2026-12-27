module

public import GraphPuzzles.RemovableCircuits.RootedDefs

@[expose] public section

/-!
# A minimum counterexample: links in normal form, symmetries, no inner digon
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Minimal

open MarkedPair

variable {N : ℕ}

/-- A counterexample all of whose smaller marked pairs satisfy the theorem. -/
structure Bad (g : Geo N) : Prop where
  below : RootedBelow N
  nosucc : ¬ g.toMarkedPair.Success
  nored : ¬ Reducible g.toMarkedPair

theorem Bad.revQ {g : Geo N} (hS : SymStatement) (h : Bad g) : Bad g.revQ := by
  have e := (hS N g).1
  exact ⟨h.below, by rw [e]; exact h.nosucc, by rw [e]; exact h.nored⟩

theorem Bad.transpose {g : Geo N} (hS : SymStatement) (hI : IsoTransferStatement)
    (hW : SwapStatement) (h : Bad g) : Bad g.transpose := by
  have e := hI _ _ _ _ (hS N g).2
  have w := hW _ g.toMarkedPair.swap
  exact ⟨h.below, fun s ↦ h.nosucc (w.2.1 (e.2.1 s)), fun s ↦ h.nored (w.2.2 (e.2.2 s))⟩

/-- Read the first order backwards. -/
def revP (g : Geo N) : Geo N := g.transpose.revQ.transpose

theorem Bad.revP {g : Geo N} (hS : SymStatement) (hI : IsoTransferStatement)
    (hW : SwapStatement) (h : Bad g) : Bad (revP g) :=
  ((h.transpose hS hI hW).revQ hS).transpose hS hI hW

theorem revP_ht (g : Geo N) (x : Fin N) : (revP g).ht x = g.ht (Fin.rev x) := by
  simp [Minimal.revP, Geo.transpose, Geo.revQ]

theorem revQ_ht (g : Geo N) (x : Fin N) : g.revQ.ht x = Fin.rev (g.ht x) := by
  simp [Geo.revQ]

/-! ## Links -/

variable (g : Geo N)

@[simp] theorem sign_zero : g.sign 0 = g.sgRoot := rfl
@[simp] theorem sign_succ (x : Fin N) : g.sign x.succ = g.sg x := rfl
@[simp] theorem qpos_zero : g.qpos 0 = 0 := rfl
@[simp] theorem qpos_succ (x : Fin N) : g.qpos x.succ = (g.ht x).succ := rfl

theorem qsite_qpos (s : Fin (N + 1)) : g.qsite (g.qpos s) = s := by
  refine Fin.cases ?_ (fun x ↦ ?_) s
  · rfl
  · simp [Geo.qsite]

theorem qpos_inj {s t : Fin (N + 1)} (h : g.qpos s = g.qpos t) : s = t := by
  rw [← qsite_qpos g s, h, qsite_qpos]

theorem add_one_eq {s t : Fin (N + 1)} (h : s.1 + 1 = t.1) : s + 1 = t := by
  apply Fin.ext
  have := t.2
  rw [Fin.val_add, (show ((1 : Fin (N + 1)) : ℕ) = 1 % (N + 1) from rfl), Nat.add_mod_mod, h, Nat.mod_eq_of_lt this]

theorem last_add_one {s : Fin (N + 1)} (h : s.1 = N) : s + 1 = 0 := by
  apply Fin.ext
  rw [Fin.val_add, (show ((1 : Fin (N + 1)) : ℕ) = 1 % (N + 1) from rfl), Nat.add_mod_mod, h]
  simp

theorem p_next {s t : Fin (N + 1)} (h : s.1 + 1 = t.1) :
    g.toMarkedPair.p (s, true) = (t, false) := by
  simp [Geo.toMarkedPair, add_one_eq h]

theorem p_last {s : Fin (N + 1)} (h : s.1 = N) :
    g.toMarkedPair.p (s, true) = (0, false) := by
  simp [Geo.toMarkedPair, last_add_one h]

theorem q_next {s t : Fin (N + 1)} (h : (g.qpos s).1 + 1 = (g.qpos t).1) :
    g.toMarkedPair.q (s, !g.sign s) = (t, g.sign t) := by
  simp [Geo.toMarkedPair, add_one_eq h, qsite_qpos]

theorem q_last {s : Fin (N + 1)} (h : (g.qpos s).1 = N) :
    g.toMarkedPair.q (s, !g.sign s) = (0, g.sign 0) := by
  have : g.qsite 0 = 0 := rfl
  simp [Geo.toMarkedPair, last_add_one h, this]

/-! ## No inner digon -/

variable {g}

/-- A minimum counterexample has no inner digon. -/
theorem Bad.no_inner (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (h : Bad g) (i j : Fin (N + 1)) (a c : Bool) (hij : i ≠ j)
    (hp : (g.toMarkedPair.p (i, a)).1 = j) (hq : (g.toMarkedPair.q (i, c)).1 = j)
    (hin : a = c ∨ g.toMarkedPair.p (i, a) = g.toMarkedPair.q (i, c)) : False := by
  obtain ⟨M', hM'⟩ := hE _ g.toMarkedPair N (hV N g) (by simp) i j a c hij hp hq hin
  obtain ⟨v, -, s⟩ := hR _ _ _ M' (hV N g) hM'
  exact h.nored (.step _ M' hM' v (h.below _ M' (by simp) v fun t ↦ h.nosucc (s t)))

theorem Bad.no_innerDigon (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (h : Bad g) (x y : Fin N) : ¬ g.InnerDigon x y := by
  rintro ⟨hxy, ⟨hh, hs⟩ | ⟨hh, hs⟩⟩
  · have hp := p_next g (s := x.succ) (t := y.succ) (by simp [hxy])
    have hq := q_next g (s := x.succ) (t := y.succ) (by simp [hh])
    refine h.no_inner hV hR hE x.succ y.succ true (!g.sign x.succ) ?_ (by rw [hp]) (by rw [hq]) ?_
    · intro e; have := Fin.succ_injective _ e; subst this; omega
    · rw [hp, hq]
      rcases hs with hs | hs <;> simp [hs]
  · have hp := p_next g (s := x.succ) (t := y.succ) (by simp [hxy])
    have hp' : g.toMarkedPair.p (y.succ, false) = (x.succ, true) := by
      rw [← hp]; exact (hV N g).p_invol _
    have hq := q_next g (s := y.succ) (t := x.succ) (by simp [hh])
    refine h.no_inner hV hR hE y.succ x.succ false (!g.sign y.succ) ?_ (by rw [hp']) (by rw [hq]) ?_
    · intro e; have := Fin.succ_injective _ e; subst this; omega
    · rw [hp', hq]
      rcases hs with hs | hs <;> simp [hs]

/-- No point is first in both orders when the root has sign zero. -/
theorem Bad.no_first (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (h : Bad g) (hr : g.sgRoot = false) (x : Fin N)
    (hx : x.1 = 0) (hh : (g.ht x).1 = 0) : False := by
  have hp := p_next g (s := 0) (t := x.succ) (by simp [hx])
  have hq := q_next g (s := 0) (t := x.succ) (by simp [hh])
  simp only [sign_zero, hr, Bool.not_false] at hq
  exact h.no_inner hV hR hE 0 x.succ true true (Fin.succ_ne_zero x).symm (by rw [hp]) (by rw [hq])
    (Or.inl rfl)

/-- There are at least two points. -/
theorem Bad.two_le (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (h : Bad g) (h0 : 0 < N) : 2 ≤ N := by
  by_contra hN
  obtain rfl : N = 1 := by omega
  have key : ∀ s : Fin 2, s ≠ 0 → 1 = s := by decide
  refine h.no_inner hV hR hE 0 1 true true (by decide) ?_ ?_ (Or.inl rfl)
  · rw [p_next g (s := 0) (t := 1) rfl]
  · have hpos : (g.qpos 1).1 = 1 := by
      have : g.qpos 1 ≠ 0 := fun e ↦ by
        have := qpos_inj g (s := 1) (t := 0) e
        exact absurd this (by decide)
      rw [← key _ this]; rfl
    rcases hs : g.sgRoot
    · have := q_next g (s := 0) (t := 1) (by simp [hpos])
      simp only [sign_zero, hs, Bool.not_false] at this
      rw [this]
    · have := q_last g (s := 1) hpos
      simp only [sign_zero, hs] at this
      rw [← this, (hV 1 g).q_invol]

end Minimal
end RemovableCircuits
end GraphPuzzles
