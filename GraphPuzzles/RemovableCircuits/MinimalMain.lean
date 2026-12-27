module

public import GraphPuzzles.RemovableCircuits.MinimalSuccess

@[expose] public section

/-!
# The constraints of a minimum counterexample
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Minimal

open MarkedPair

variable {N : ℕ} {g : Geo N}

theorem Bad.no_digon_opp (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hS : SymStatement) (hT : TreeStatement)
    (hC : CompressRectStatement) (hC' : CompressQuadStatement) (h : Bad g) (x y : Fin N)
    (hxy : x.1 + 1 = y.1) : (g.ht y).1 + 1 ≠ (g.ht x).1 := by
  intro hh
  refine (h.revQ hS).no_digon_same hV hR hE hT hC hC' x y hxy ?_
  rw [revQ_ht, revQ_ht, Fin.val_rev, Fin.val_rev]
  have := (g.ht x).2
  omega

/-- The digon of a point that is last in both orders with the root. -/
theorem Bad.no_last (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hT : TreeStatement)
    (hC : CompressRectStatement) (hC' : CompressQuadStatement) (h : Bad g) (hN : 2 ≤ N) (x : Fin N)
    (hx : x.1 + 1 = N) (hh : (g.ht x).1 + 1 = N) : False := by
  have hF := h.quad hV hT hC' x false false
  have hlt : ∀ z : Fin N, z ≠ x → z < x := fun z hz ↦ by
    have : z.1 ≠ x.1 := fun e ↦ hz (Fin.ext e)
    rw [Fin.lt_def]; omega
  have hltQ : ∀ z : Fin N, z ≠ x → g.ht z < g.ht x := fun z hz ↦ by
    have : (g.ht z).1 ≠ (g.ht x).1 := fun e ↦ hz (g.ht.injective (Fin.ext e))
    rw [Fin.lt_def]; omega
  have hQ : ∀ z, g.Quad x false false z ↔ z ≠ x := by
    intro z
    simp only [Geo.Quad, Bool.false_eq_true, ite_false]
    exact ⟨fun h e ↦ (h.1.ne e), fun h ↦ ⟨hlt z h, hltQ z h⟩⟩
  have hA : ∀ y z, y ≠ x → z ≠ x → y < z → g.ht y < g.ht z := by
    intro y z hy hz
    refine hF.agree rfl rfl (h.no_innerDigon hV hR hE) ?_ ?_ y z ((hQ y).2 hy) ((hQ z).2 hz)
    · intro a b c _ _ _ h2
      rw [hQ]
      rintro rfl
      rw [Fin.lt_def] at h2; omega
    · intro a b c _ _ _ h2
      rw [hQ]
      rintro rfl
      rw [Fin.lt_def] at h2; omega
  obtain ⟨z, hz⟩ : ∃ z : Fin N, z.1 + 1 = x.1 := ⟨⟨x.1 - 1, by omega⟩, by simp only; omega⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin N, (g.ht w).1 + 1 = (g.ht x).1 :=
    ⟨g.ht.symm ⟨(g.ht x).1 - 1, by omega⟩, by rw [Equiv.apply_symm_apply]; simp only; omega⟩
  refine h.no_digon_same hV hR hE hT hC hC' z x hz ?_
  by_contra hne
  have hzx : z ≠ x := by rintro rfl; omega
  have hwx : w ≠ x := by rintro rfl; omega
  have hwz : w.1 ≠ z.1 := fun e ↦ by rw [Fin.ext e] at hw; exact hne hw
  have h1 := hlt w hwx
  have h2 := hA w z hwx hzx (by rw [Fin.lt_def] at h1 ⊢; omega)
  have h3 := hltQ z hzx
  rw [Fin.lt_def] at h2 h3
  omega

/-- No point is extreme in both orders. -/
theorem Bad.no_corner (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hS : SymStatement) (hI : IsoTransferStatement)
    (hW : SwapStatement) (hT : TreeStatement)
    (hC : CompressRectStatement) (hC' : CompressQuadStatement) (h : Bad g) (x : Fin N)
    (hx : x.1 = 0 ∨ x.1 + 1 = N) : (g.ht x).1 ≠ 0 ∧ (g.ht x).1 + 1 ≠ N := by
  have hN := h.two_le hV hR hE (by have := x.2; omega)
  have key : ∀ g' : Geo N, Bad g' → ∀ y : Fin N, y.1 + 1 = N →
      (g'.ht y).1 ≠ 0 ∧ (g'.ht y).1 + 1 ≠ N := by
    intro g' h' y hy
    refine ⟨fun e ↦ ?_, fun e ↦ h'.no_last hV hR hE hT hC hC' hN y hy e⟩
    refine (h'.revQ hS).no_last hV hR hE hT hC hC' hN y hy ?_
    rw [revQ_ht, Fin.val_rev]
    omega
  rcases hx with hx | hx
  · have := key _ (h.revP hS hI hW) (Fin.rev x) (by rw [Fin.val_rev]; omega)
    rwa [revP_ht, Fin.rev_rev] at this
  · exact key g h x hx

/-- There is no proper common interval on at least two points. -/
theorem Bad.simple (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hS : SymStatement) (hT : TreeStatement)
    (hC : CompressRectStatement) (hC' : CompressQuadStatement) (h : Bad g) (a b c d : ℕ)
    (hab : a + 2 ≤ b) (hb : b ≤ N)
    (hI : ∀ x : Fin N, (a ≤ x.1 ∧ x.1 < b) ↔ (c ≤ (g.ht x).1 ∧ (g.ht x).1 < d)) :
    a = 0 ∧ b = N := by
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w : Fin N, ¬ (a ≤ w.1 ∧ w.1 < b) := by
    by_cases ha : a = 0
    · exact ⟨⟨b, by omega⟩, by simp⟩
    · exact ⟨⟨0, by omega⟩, by simp only; omega⟩
  have hw' : ¬ (c ≤ (g.ht w).1 ∧ (g.ht w).1 < d) := fun e ↦ hw ((hI w).2 e)
  have hF := h.quad hV hT hC' w (decide (w.1 < a)) (decide ((g.ht w).1 < c))
  obtain ⟨x, y, hx, hy, hxy, hadj⟩ := hF.twin (fun z ↦ a ≤ z.1 ∧ z.1 < b) (by
      intro z hz
      have hz' := (hI z).1 hz
      constructor
      · by_cases e : w.1 < a
        · simp only [e, decide_true, ite_true, Fin.lt_def]; omega
        · simp only [e, decide_false, Bool.false_eq_true, ite_false, Fin.lt_def]; omega
      · by_cases e : (g.ht w).1 < c
        · simp only [e, decide_true, ite_true, Fin.lt_def]; omega
        · simp only [e, decide_false, Bool.false_eq_true, ite_false, Fin.lt_def]; omega)
    ⟨⟨a, by omega⟩, ⟨a + 1, by omega⟩, by simp only; omega, by simp only; omega, by simp⟩
  have nP : x.1 ≠ y.1 := fun e ↦ hxy (Fin.ext e)
  have nQ : (g.ht x).1 ≠ (g.ht y).1 := fun e ↦ hxy (g.ht.injective (Fin.ext e))
  have hx' := (hI x).1 hx
  have hy' := (hI y).1 hy
  have cP : x.1 + 1 = y.1 ∨ y.1 + 1 = x.1 := by
    by_contra hc
    have hb1 : min x.1 y.1 + 1 < N := by have := x.2; have := y.2; omega
    have := hadj ⟨min x.1 y.1 + 1, hb1⟩ (by simp only; omega)
    simp only [Fin.lt_def] at this
    omega
  have cQ : (g.ht x).1 + 1 = (g.ht y).1 ∨ (g.ht y).1 + 1 = (g.ht x).1 := by
    by_contra hc
    have hb1 : min (g.ht x).1 (g.ht y).1 + 1 < N := by
      have := (g.ht x).2; have := (g.ht y).2; omega
    obtain ⟨z, hz⟩ : ∃ z : Fin N, (g.ht z).1 = min (g.ht x).1 (g.ht y).1 + 1 :=
      ⟨g.ht.symm ⟨_, hb1⟩, by simp⟩
    have := hadj z ((hI z).2 (by omega))
    simp only [Fin.lt_def] at this
    omega
  have n1 := h.no_digon_same hV hR hE hT hC hC'
  have n2 := h.no_digon_opp hV hR hE hS hT hC hC'
  rcases cP with cP | cP <;> rcases cQ with cQ | cQ
  · exact n1 x y cP cQ
  · exact n2 x y cP cQ
  · exact n2 y x cP cQ
  · exact n1 y x cP cQ

theorem nbr_side {v p q : Fin N} (hp : g.Inv v p) (hq : g.Inv v q) (hpq : ¬ g.Inv p q) :
    v < p ↔ v < q := by
  simp only [Geo.Inv, Fin.lt_def] at *
  omega

theorem nonnbr_side {v p q : Fin N} (np : p ≠ v) (nq : q ≠ v) (hp : ¬ g.Inv v p)
    (hq : ¬ g.Inv v q) (hpq : g.Inv p q) : v < p ↔ v < q := by
  have a1 : p.1 ≠ v.1 := fun e ↦ np (Fin.ext e)
  have a2 : q.1 ≠ v.1 := fun e ↦ nq (Fin.ext e)
  have a3 : (g.ht p).1 ≠ (g.ht v).1 := fun e ↦ np (g.ht.injective (Fin.ext e))
  have a4 : (g.ht q).1 ≠ (g.ht v).1 := fun e ↦ nq (g.ht.injective (Fin.ext e))
  simp only [Geo.Inv, Fin.lt_def] at *
  omega

theorem nbr_quad {v p : Fin N} {b : Bool} (hp : g.Inv v p) (hb : v < p ↔ b = true) :
    g.Quad v b (!b) p := by
  cases b <;> simp only [Geo.Quad, Geo.Inv, Fin.lt_def, Bool.not_true, Bool.not_false, ite_true,
    ite_false, Bool.false_eq_true, iff_true, iff_false] at * <;> omega

theorem nonnbr_quad {v p : Fin N} {b : Bool} (np : p ≠ v) (hp : ¬ g.Inv v p)
    (hb : v < p ↔ b = true) : g.Quad v b b p := by
  have a1 : p.1 ≠ v.1 := fun e ↦ np (Fin.ext e)
  have a3 : (g.ht p).1 ≠ (g.ht v).1 := fun e ↦ np (g.ht.injective (Fin.ext e))
  cases b <;> simp only [Geo.Quad, Geo.Inv, Fin.lt_def, ite_true,
    ite_false, Bool.false_eq_true, iff_true, iff_false] at * <;> omega

/-- A minimum counterexample in normal form satisfies the constraints. -/
theorem minimalStatement (hV : ToMarkedPairValidStatement) (hR : ReductionStatement)
    (hE : ReductionExistsStatement) (hS : SymStatement) (hI : IsoTransferStatement)
    (hW : SwapStatement) (hT : TreeStatement)
    (hC' : CompressQuadStatement) (hC : CompressRectStatement) : MinimalStatement := by
  intro N g _ hB hs hr
  have h : Bad g := ⟨hB, hs, hr⟩
  refine ⟨fun x y hxy ↦ ⟨h.no_digon_same hV hR hE hT hC hC' x y hxy,
      h.no_digon_opp hV hR hE hS hT hC hC' x y hxy⟩,
    h.no_corner hV hR hE hS hI hW hT hC hC', h.simple hV hR hE hS hT hC hC', ?_, ?_, ?_, ?_⟩
  · intro v p₁ p₂ p₃ p₄ h₁ h₂ h₃ h₄ hp
    have e13 := nbr_side h₁ h₃ hp.2.2.2.1
    have e14 := nbr_side h₁ h₄ hp.2.2.2.2.1
    have e24 := nbr_side h₂ h₄ hp.2.2.2.2.2
    have hb : v < p₁ ↔ decide (v < p₁) = true := by simp
    exact (h.quad hV hT hC' v (decide (v < p₁)) (!decide (v < p₁))).p4free p₁ p₂ p₃ p₄
      (nbr_quad h₁ hb) (nbr_quad h₂ ((e24.trans e14.symm).trans hb))
      (nbr_quad h₃ (e13.symm.trans hb)) (nbr_quad h₄ (e14.symm.trans hb)) hp
  · intro v p₁ p₂ p₃ p₄ n₁ n₂ n₃ n₄ h₁ h₂ h₃ h₄ hp
    have e12 := nonnbr_side n₁ n₂ h₁ h₂ hp.1
    have e23 := nonnbr_side n₂ n₃ h₂ h₃ hp.2.1
    have e34 := nonnbr_side n₃ n₄ h₃ h₄ hp.2.2.1
    have hb : v < p₁ ↔ decide (v < p₁) = true := by simp
    have b2 := e12.symm.trans hb
    have b3 := e23.symm.trans b2
    exact (h.quad hV hT hC' v (decide (v < p₁)) (decide (v < p₁))).p4free p₁ p₂ p₃ p₄
      (nonnbr_quad n₁ h₁ hb) (nonnbr_quad n₂ h₂ b2)
      (nonnbr_quad n₃ h₃ b3) (nonnbr_quad n₄ h₄ (e34.symm.trans b3)) hp
  · intro w b x y hx hy hxy hconn
    exact (h.quad hV hT hC' w b b).univPos rfl ⟨x, y, hx, hy, hxy⟩ hconn
  · intro w b x y hx hy hxy hconn
    exact (h.quad hV hT hC' w b (!b)).univNeg (by simp) ⟨x, y, hx, hy, hxy⟩ hconn

end Minimal
end RemovableCircuits
end GraphPuzzles
