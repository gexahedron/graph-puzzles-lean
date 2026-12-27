module

public import GraphPuzzles.RemovableCircuits.MinimalRestrict
public import GraphPuzzles.RemovableCircuits.MinimalDir

@[expose] public section

/-!
# The success at a digon between two points that is not inner
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Minimal

open MarkedPair

variable {N : ℕ} {g : Geo N}

/-- Two points with the same points between them in both orders, in the same direction, have
sign one: otherwise the common interval and one of its bounds give an inner digon. -/
theorem Bad.common_interval (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hT : TreeStatement) (hC : CompressRectStatement) (h : Bad g)
    {u v : Fin N} (huv : u < v) (hhuv : g.ht u < g.ht v)
    (hs : g.sg u = false ∨ g.sg v = false)
    (hI : ∀ z, (u < z ∧ z < v) ↔ (g.ht u < g.ht z ∧ g.ht z < g.ht v)) : False := by
  have hin := h.no_innerDigon hV hR hE
  have hF := h.rect hV hT hC u v huv.ne
  have hRect : ∀ z, g.Rect u v z ↔ u < z ∧ z < v := by
    intro z
    have := hI z
    unfold Geo.Rect
    constructor
    · rintro ⟨h1 | h1, -⟩
      · exact h1
      · exact absurd (h1.1.trans h1.2) huv.not_gt
    · intro h1
      exact ⟨Or.inl h1, Or.inl (this.1 h1)⟩
  have hA : ∀ x y, (u < x ∧ x < v) → (u < y ∧ y < v) → x < y → g.ht x < g.ht y := by
    intro x y hx hy
    refine hF.agree (by simp [huv.le]) (by simp [hhuv.le]) hin ?_ ?_ x y ((hRect x).2 hx)
      ((hRect y).2 hy)
    · intro x y z hx hy h1 h2
      rw [hRect] at *
      exact ⟨hx.1.trans h1, h2.trans hy.2⟩
    · intro x y z hx hy h1 h2
      rw [hRect, hI] at *
      exact ⟨hx.1.trans h1, h2.trans hy.2⟩
  rcases hs with hs | hs
  · -- the first point after `u`
    obtain ⟨z, hz⟩ : ∃ z : Fin N, z.1 = u.1 + 1 :=
      ⟨⟨u.1 + 1, by have := v.2; rw [Fin.lt_def] at huv; omega⟩, rfl⟩
    refine hin u z ⟨hz.symm, Or.inl ⟨?_, Or.inl hs⟩⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin N, (g.ht w).1 = (g.ht u).1 + 1 :=
      ⟨g.ht.symm ⟨(g.ht u).1 + 1, by have := (g.ht v).2; rw [Fin.lt_def] at hhuv; omega⟩,
        by simp⟩
    have hzle : g.ht u < g.ht z ∧ g.ht z ≤ g.ht v := by
      by_cases e : z = v
      · subst e; exact ⟨hhuv, le_rfl⟩
      · have := (hI z).1 ⟨by rw [Fin.lt_def]; omega, lt_of_le_of_ne (by
          rw [Fin.le_def]; rw [Fin.lt_def] at huv; omega) e⟩
        exact ⟨this.1, this.2.le⟩
    by_contra hne
    have hw' := (hI w).2 ⟨by rw [Fin.lt_def]; omega, by
      have := hzle.1; have := hzle.2; rw [Fin.lt_def] at *; rw [Fin.le_def] at *; omega⟩
    have hzw : z ≠ w := by rintro rfl; exact hne hw.symm
    have hlt : z < w := lt_of_le_of_ne (by
      have := hw'.1; rw [Fin.lt_def] at this; rw [Fin.le_def]; omega) hzw
    have := hA z w ⟨by rw [Fin.lt_def]; omega, hlt.trans hw'.2⟩ hw' hlt
    have := hzle.1
    rw [Fin.lt_def] at *
    omega
  · -- the last point before `v`
    obtain ⟨z, hz⟩ : ∃ z : Fin N, z.1 + 1 = v.1 :=
      ⟨⟨v.1 - 1, by omega⟩, by rw [Fin.lt_def] at huv; simp only; omega⟩
    refine hin z v ⟨hz, Or.inl ⟨?_, Or.inr hs⟩⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin N, (g.ht w).1 + 1 = (g.ht v).1 :=
      ⟨g.ht.symm ⟨(g.ht v).1 - 1, by omega⟩,
        by rw [Equiv.apply_symm_apply]; rw [Fin.lt_def] at hhuv; simp only; omega⟩
    have hzle : g.ht u ≤ g.ht z ∧ g.ht z < g.ht v := by
      by_cases e : z = u
      · subst e; exact ⟨le_rfl, hhuv⟩
      · have := (hI z).1 ⟨lt_of_le_of_ne (by
          rw [Fin.le_def]; rw [Fin.lt_def] at huv; omega) (Ne.symm e), by rw [Fin.lt_def]; omega⟩
        exact ⟨this.1.le, this.2⟩
    by_contra hne
    have hw' := (hI w).2 ⟨by
      have := hzle.1; have := hzle.2; rw [Fin.lt_def] at *; rw [Fin.le_def] at *; omega,
      by rw [Fin.lt_def]; omega⟩
    have hzw : w ≠ z := by rintro rfl; exact hne hw
    have hlt : w < z := lt_of_le_of_ne (by
      have := hw'.2; rw [Fin.lt_def] at this; rw [Fin.le_def]; omega) hzw
    have := hA w z hw' ⟨hw'.1.trans hlt, by rw [Fin.lt_def]; omega⟩ hlt
    have := hzle.2
    rw [Fin.lt_def] at *
    omega

/-- The common prefix of a point cannot be the same set in both orders when the root has sign
zero: it would give an inner digon at the root. -/
theorem Bad.common_prefix (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hT : TreeStatement) (hC : CompressQuadStatement) (h : Bad g)
    (hr : g.sgRoot = false) (x : Fin N) (hI : ∀ z, z < x ↔ g.ht z < g.ht x) : False := by
  have hF := h.quad hV hT hC x false false
  have hQ : ∀ z, g.Quad x false false z ↔ z < x := by
    intro z
    have := hI z
    simp only [Geo.Quad, Bool.false_eq_true, ite_false]
    tauto
  have hA : ∀ y z, y < x → z < x → y < z → g.ht y < g.ht z := by
    intro y z hy hz
    refine hF.agree rfl rfl (h.no_innerDigon hV hR hE) ?_ ?_ y z ((hQ y).2 hy) ((hQ z).2 hz)
    · intro a b c _ hb _ h2
      rw [hQ] at *
      exact h2.trans hb
    · intro a b c _ hb _ h2
      rw [hQ, hI] at *
      exact h2.trans hb
  have hN : 0 < N := by have := x.2; omega
  obtain ⟨z, hz⟩ : ∃ z : Fin N, z.1 = 0 := ⟨⟨0, hN⟩, rfl⟩
  refine h.no_first hV hR hE hr z hz ?_
  obtain ⟨w, hw⟩ : ∃ w : Fin N, (g.ht w).1 = 0 := ⟨g.ht.symm ⟨0, hN⟩, by simp⟩
  by_contra hne
  have hzw : z ≠ w := by intro e; rw [e] at hne; exact hne hw
  have hlt : z < w := lt_of_le_of_ne (by rw [Fin.le_def]; omega) hzw
  have hwx : w ≤ x := by
    by_contra hc
    have hne' : g.ht w ≠ g.ht x := fun e ↦ hc (g.ht.injective e).le
    exact hc ((hI w).2 (lt_of_le_of_ne (by rw [Fin.le_def, hw]; exact Nat.zero_le _) hne')).le
  rcases hwx.lt_or_eq with hwx | hwx
  · have := hA z w (hlt.trans hwx) hwx hlt
    rw [Fin.lt_def] at this
    omega
  · have := (hI z).1 (hwx ▸ hlt)
    rw [← hwx, Fin.lt_def] at this
    omega

end Minimal
end RemovableCircuits
end GraphPuzzles
