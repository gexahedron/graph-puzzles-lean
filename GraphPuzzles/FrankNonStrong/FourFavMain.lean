module

public import GraphPuzzles.FrankNonStrong.FourFav

@[expose] public section

/-!
# Cyclic 4-edge cuts: configurations, and the proof of Lemma 6.6

* `favourable_zero`: the change of the colours for a sign at `B_0`;
* `conf_swap`, `conf_rev`: the two changes that transform configurations into configurations;
* `favourable`: Lemma 6.6.
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Four

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

set_option linter.unusedSectionVars false

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {S B : Finset V} {j : Fin 4 → E}
  {X Y Z : Fin 3} {c : E → Fin 3} {F U : E → ℤ}

/-- The edge of a given colour at a vertex is unique. -/
theorem edge_unique (hc : IsShoreColouring G S c) {x : V} (hx : x ∈ S) {e f : E}
    (he : AtVertex G e x) (hf : AtVertex G f x) (h : c e = c f) : e = f := by
  by_contra hne
  exact hc.1 x hx e f hne he hf h

/-- In a colouring of `B` with the colours `X, Y, X, Y` the `XY`-paths join the terminals of a
pair. -/
theorem hetero_paths (hP : PatternsStatement.{u, v}) (hk : KempeStatement.{u, v})
    (hB : IsFourSetting G B j) (hXY : X ≠ Y) (hc : IsShoreColouring G B c)
    (h0 : c (j 0) = X) (h1 : c (j 1) = Y) (h2 : c (j 2) = X) (h3 : c (j 3) = Y) :
    SameKempe G B c X Y (j 0) (j 1) ∧ SameKempe G B c X Y (j 2) (j 3) ∧
      ¬ SameKempe G B c X Y (j 0) (j 2) ∧ ¬ SameKempe G B c X Y (j 2) (j 0) := by
  have hj := hB.numbering
  have key : ∀ i i', i ≠ i' → c (j i) = X → c (j i') = Y →
      (∀ {c}, IsShoreColouring G B c → c (j i) ≠ c (j i')) →
      SameKempe G B c X Y (j i) (j i') ∧
        ∀ k, SameKempe G B c X Y (j i) (j k) → k = i ∨ k = i' := by
    intro i i' hii' hi hi' h
    obtain ⟨f, -, -, -, e1, -, huniq, c', hc', c1, -, c3, -⟩ :=
      kempe_end hk hB.snark hc hXY (num_port hj i) (.inl hi)
    have hf : f = j i' := by
      by_contra hne
      refine h hc' ?_
      rw [c1, c3 _ (num_port hj i') (fun h' ↦ hii' (hj.1 h').symm) (Ne.symm hne), hi, hi',
        Equiv.swap_apply_left]
    subst hf
    exact ⟨e1, fun k hk ↦ (huniq _ (num_port hj k) hk).imp (fun h ↦ hj.1 h) fun h ↦ hj.1 h⟩
  have k0 := key 0 1 (by decide) h0 h1 fun hc ↦ (hetero_ne hP hB hc).1
  have k2 := key 2 3 (by decide) h2 h3 fun hc ↦ (hetero_ne hP hB hc).2
  exact ⟨k0.1, k2.1, fun h ↦ absurd (k0.2 2 h) (by decide), fun h ↦ absurd (k2.2 0 h) (by decide)⟩

/-- Lemma 6.6 for a sign at `B_0`. -/
theorem favourable_zero (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hweight : WeightStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v}) (hP : PatternsStatement.{u, v})
    (hsep : SeparateStatement.{u, v}) (hJ : JoinStatement.{u, v}) (hB : IsFourSetting G B j)
    (hconf : IsConfiguration G B j X Y Z c F U) {a b : E}
    (ha : AtVertex G a (innerEnd G B (j 0))) (hb : AtVertex G b (innerEnd G B (j 0)))
    (hca : c a = X) (hcb : c b = Y)
    (hne : valueAt G F a (innerEnd G B (j 0)) ≠ valueAt G U b (innerEnd G B (j 0))) :
    HasPair G := by
  have hG := hB.snark
  have hl := hG.simple.loopless
  have hj := hB.numbering
  have hc := hconf.colouring
  have hd := distinct hcuts hbasic hG hB.shore
  have hb0 : innerEnd G B (j 0) ∈ B := innerEnd_mem (num_port hj 0)
  have ha0 : a = j 0 := edge_unique hc hb0 ha (innerEnd_at _) (hca.trans hconf.col0.symm)
  subst ha0
  rw [hconf.stop0] at hne
  have hUb : valueAt G U b (innerEnd G B (j 0)) = -1 :=
    (valueAt_pm hb (directs_val hconf.dirU (meets_of_at hb0 hb) (.inl hcb))).resolve_left hne.symm
  obtain ⟨s, hs, -, -⟩ := star hl hG.cubic hc hb0
  have hz := directs_star hl hG.cubic hc hconf.neXY.symm hconf.neYZ hconf.neXZ hconf.dirU hb0 hb
    (hs Z).1 hcb (hs Z).2
  rw [hUb] at hz
  -- the new directions on `B`
  obtain ⟨p1, p2, p3, p4⟩ := hetero_paths hP hk hB hconf.neXY hc hconf.col0 hconf.col1 hconf.col2
    hconf.col3
  obtain ⟨W, hW, w0, w2⟩ := direct_two hkd hG hc hconf.neXY (innerEnd_at (S := B) (j 0))
    (innerEnd_at (S := B) (j 2)) (meets_of_port (num_port hj 0)) (meets_of_port (num_port hj 2))
    (.inl hconf.col0) (.inl hconf.col2) p3 p4 (y := 1) (z := -1) (.inl rfl) (.inr rfl)
  have w1 := direct_opp hkd hG hc hconf.neXY hW (num_port hj 0) (num_port hj 1)
    (fun h ↦ absurd (hj.1 h) (by decide)) (.inl hconf.col0) p1
  have w3 := direct_opp hkd hG hc hconf.neXY hW (num_port hj 2) (num_port hj 3)
    (fun h ↦ absurd (hj.1 h) (by decide)) (.inl hconf.col2) p2
  rw [w0] at w1
  rw [w2, neg_neg] at w3
  -- the choices on `Bᶜ`
  obtain ⟨⟨cA, hcA, hX⟩, hall⟩ := hJ V E G B j hB Z X Y hconf.neXZ.symm hconf.neYZ.symm hconf.neXY
  obtain ⟨hF, hU, -⟩ := hall cA hcA hX
  obtain ⟨FA, hFA, a0, a1, a2, a3⟩ := hF (-1) 1 (.inr rfl) (.inl rfl)
  obtain ⟨UA, hUA, eY, y0, y1, y2⟩ := hU 2 (-1) (.inr rfl)
  have Γ := Glue.mk' hJ hB hd hconf.neXZ.symm hconf.neYZ.symm hconf.neXY hcA hX hc hFA hUA
    (directs_comm hconf.dirU) hW
  exact good_contact hcuts hstrong hweight hbasic hsep Γ a0 (by rw [a1]; rfl) a2 a3
    (valueAt_zero (directs_zero hconf.dirU (by rw [hconf.col0]; exact hconf.neXY)
      (by rw [hconf.col0]; exact hconf.neXZ))) hconf.stop1
    (valueAt_zero (directs_zero hconf.dirU (by rw [hconf.col2]; exact hconf.neXY)
      (by rw [hconf.col2]; exact hconf.neXZ))) hconf.start3
    w0 w1 w2 w3 (hs Z).1 (hs Z).2 (by rw [hz]; rfl) y0 y1 y2

/-! ### The two changes -/

theorem setting_perm (hB : IsFourSetting G B j) {π : Fin 4 → Fin 4} (hπ : ∀ i, π (π i) = i)
    (hpat : ∀ x y z w : Fin 3, Pat ![x, y, z, w] 1 → Pat (![x, y, z, w] ∘ π) 1) :
    IsFourSetting G B (j ∘ π) where
  snark := hB.snark
  critical := hB.critical
  shore := hB.shore
  hetero := hB.hetero
  minimal := hB.minimal
  numbering := by
    refine ⟨hB.numbering.1.comp fun a b h ↦ by rw [← hπ a, h, hπ], ?_⟩
    rw [← hB.numbering.2]
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨π i, h⟩, fun ⟨i, h⟩ ↦ ⟨π i, by rw [hπ]; exact h⟩⟩
  pairs := by
    obtain ⟨c, hc, ht⟩ := hB.pairs
    refine ⟨c, hc, ?_⟩
    have h1 := isPattern_iff.1 ht
    rw [four_eta fun i ↦ c (j i)] at h1
    have h2 := hpat _ _ _ _ h1
    rw [← four_eta fun i ↦ c (j i)] at h2
    exact h2

/-- Interchange `X` and `Y`, and rename the joining edges by `(0 1)(2 3)`. -/
theorem conf_swap (h : IsConfiguration G B j X Y Z c F U) :
    IsConfiguration G B (j ∘ ![1, 0, 3, 2]) Y X Z c U F :=
  ⟨h.neXY.symm, h.neYZ, h.neXZ, h.colouring, h.col1, h.col0, h.col3, h.col2, h.dirU, h.dirF,
    h.start3, h.stop1, h.start2, h.stop0⟩

/-- Rename the joining edges by `(0 2)(1 3)`, and reverse all directions. -/
theorem conf_rev (h : IsConfiguration G B j X Y Z c F U) :
    IsConfiguration G B (j ∘ ![2, 3, 0, 1]) X Y Z c (fun e ↦ -F e) fun e ↦ -U e := by
  refine ⟨h.neXY, h.neXZ, h.neYZ, h.colouring, h.col2, h.col3, h.col0, h.col1, directs_neg h.dirF,
    directs_neg h.dirU, ?_, ?_, ?_, ?_⟩ <;> rw [valueAt_neg]
  · exact congrArg Neg.neg h.stop0
  · exact congrArg Neg.neg h.start2
  · exact congrArg Neg.neg h.stop1
  · exact congrArg Neg.neg h.start3

/-- **Lemma 6.6** (`fc:lem:favourable`). -/
theorem favourable (hcuts : CutsStatement.{u, v}) (hstrong : StrongStatement.{u, v})
    (hweight : WeightStatement.{u, v}) (hbasic : SnarkBasicStatement.{u, v})
    (hk : KempeStatement.{u, v}) (hkd : KempeDirectStatement.{u, v}) (hP : PatternsStatement.{u, v})
    (hsep : SeparateStatement.{u, v}) (hJ : JoinStatement.{u, v}) (hB : IsFourSetting G B j)
    (hconf : IsConfiguration G B j X Y Z c F U) {i : Fin 4} {a b : E}
    (ha : AtVertex G a (innerEnd G B (j i))) (hb : AtVertex G b (innerEnd G B (j i)))
    (hca : c a = X) (hcb : c b = Y)
    (hne : valueAt G F a (innerEnd G B (j i)) ≠ valueAt G U b (innerEnd G B (j i))) :
    HasPair G := by
  have hs1 := setting_perm hB (π := ![1, 0, 3, 2]) (by decide) (by decide)
  have hs2 := setting_perm hB (π := ![2, 3, 0, 1]) (by decide) (by decide)
  have hne' : valueAt G (fun e ↦ -F e) a (innerEnd G B (j i)) ≠
      valueAt G (fun e ↦ -U e) b (innerEnd G B (j i)) := by
    rw [valueAt_neg, valueAt_neg]
    exact fun h ↦ hne (neg_injective h)
  fin_cases i
  · exact favourable_zero hcuts hstrong hweight hbasic hk hkd hP hsep hJ hB hconf ha hb hca hcb hne
  · exact favourable_zero hcuts hstrong hweight hbasic hk hkd hP hsep hJ hs1 (conf_swap hconf)
      hb ha hcb hca hne.symm
  · exact favourable_zero hcuts hstrong hweight hbasic hk hkd hP hsep hJ hs2 (conf_rev hconf)
      ha hb hca hcb hne'
  · exact favourable_zero hcuts hstrong hweight hbasic hk hkd hP hsep hJ
      (setting_perm hs2 (π := ![1, 0, 3, 2]) (by decide) (by decide)) (conf_swap (conf_rev hconf))
      hb ha hcb hca hne'.symm

end Four
end FrankNonStrong
end GraphPuzzles
