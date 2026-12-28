module

public import GraphPuzzles.FrankNonStrong.CutsGap
public import GraphPuzzles.FrankNonStrong.StatementsFinite
public import GraphPuzzles.FrankNonStrong.StatementsRepair

@[expose] public section

/-!
# Lane `cuts`: Lemmas 5.20, 5.21 and 5.24
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {g : ℕ}

omit [DecidableEq E] in
theorem indep_aux (h : Env G g 5) {A : Finset V} (hs : IsShore G A 5)
    (hm : ∀ X ⊆ A, IsShore G X 5 → X = A) (h25 : 25 ≤ A.card) :
    ∀ x ∈ A, ∀ y ∈ A, 0 < ee G {x} Aᶜ → 0 < ee G {y} Aᶜ → ee G {x} {y} = 0 := by
  intro x hx y hy px py
  by_contra h0
  obtain ⟨-, h1, h2⟩ := h.remove_two hx hy px py (Nat.pos_of_ne_zero h0)
  have hA := hs.2
  have hsub : (A \ {x}) \ {y} ⊆ A := Finset.sdiff_subset.trans Finset.sdiff_subset
  have c1 := h.cyc (S := (A \ {x}) \ {y}) (by omega) (by omega)
  have c2 := Shore.HasCycle.mono hs.1.2 (Finset.compl_subset_compl.mpr hsub)
  have c3 := h.cut _ c1 c2
  rw [hm _ hsub ⟨⟨c1, c2⟩, by omega⟩] at h1
  omega

theorem minFive (hPo : PortsStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (h : Env G g 5) {A : Finset V} (hs : IsShore G A 5) (hm : ∀ X ⊆ A, IsShore G X 5 → X = A)
    (h25 : 25 ≤ A.card) : MinFive G A where
  inner := (distinctPorts_iff hG.simple).mp (hPo V E G hG h5 A hs).2
  outer x hx := by
    have := (distinctPorts_iff hG.simple).mp (hPo V E G hG h5 Aᶜ (shore_compl hs)).2 x
      (Finset.mem_compl.mpr hx)
    rwa [compl_compl] at this
  indep := indep_aux h hs hm h25
  five := hs.2
  cyc := hs.1.1
  cycCompl := hs.1.2
  min := hm

omit [DecidableEq E] in
theorem exists_minimal {X : Finset V} (hX : IsShore G X 5) :
    ∃ A ⊆ X, IsShore G A 5 ∧ ∀ Y ⊆ A, IsShore G Y 5 → Y = A := by
  classical
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun Y ↦ Y ⊆ X ∧ IsShore G Y 5) Finset.card ⟨X, by simp [hX]⟩
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hA
  exact ⟨A, h1, h2, fun Y hY hs ↦ Finset.eq_of_subset_of_card_le hY
    (hmin Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY.trans h1, hs⟩))⟩

end

/-- **Lemma 5.20** (`nh:indep`). -/
theorem indepProof (hB : SnarkBasicStatement.{u, v}) (h25 : TwentyFiveStatement.{u, v}) :
    IndepStatement.{u, v} := by
  intro V E _ _ _ _ G hG A B hAB
  have h := envOf hB hG.snark hG.snark.girth hG.five
  have key : ∀ X, IsShore G X 5 → (∀ Y ⊆ X, IsShore G Y 5 → Y = X) →
      ∀ x ∈ portEnds G X, ∀ y ∈ portEnds G X, ¬ IsNbr G x y := by
    intro X hX hm x hx y hy hxy
    obtain ⟨hx, px⟩ := mem_portEnds.mp hx
    obtain ⟨hy, py⟩ := mem_portEnds.mp hy
    have := indep_aux h hX hm (h25 V E G hG X hX) x hx y hy px py
    have := isNbr_iff.mp hxy
    unfold ee at *
    omega
  exact ⟨key A hAB.shoreA hAB.minA, key B hAB.shoreB hAB.minB⟩

/-- **Lemma 5.21** (`nh:split`). -/
theorem splitProof (hB : SnarkBasicStatement.{u, v}) (hPo : PortsStatement.{u, v})
    (h25 : TwentyFiveStatement.{u, v}) (h6 : GirthSixStatement.{u, v}) :
    SplitStatement.{u, v} := by
  intro V E _ _ _ _ G hG A B hAB
  have h := envOf hB hG.snark (h6 V E G hG) hG.five
  have mA := minFive hPo hG.snark hG.five h hAB.shoreA hAB.minA (h25 V E G hG A hAB.shoreA)
  have mB := minFive hPo hG.snark hG.five h hAB.shoreB hAB.minB (h25 V E G hG B hAB.shoreB)
  refine ⟨fun C hC ↦ ⟨mA.no_split h hC, mB.no_split h hC⟩, fun C hC sA sB ↦ ?_⟩
  rcases mA.few C with hc | hc
  · exact ⟨C, .inl rfl, mA.split_six h mB hAB.disj hC sA sB hc⟩
  · exact ⟨Cᶜ, .inr rfl, mA.split_six h mB hAB.disj (shore_compl hC) (splits_compl sA)
      (splits_compl sB) hc⟩

/-- **Lemma 5.24** (`nh:nofive`). -/
theorem noFiveProof (hR : ReadingStatement.{u, v}) (hE : EveryRimStatement.{u, v})
    (hRG : RimGapsStatement.{u, v}) (hAb : ABipStatement.{u, v})
    (h25 : TwentyFiveStatement.{u, v}) : NoFiveStatement.{u, v} := by
  intro V E _ _ _ _ G hG
  have h1 : ∀ X, ¬ IsShore G X 5 := by
    intro X hX
    obtain ⟨A, a1, a2, a3⟩ := exists_minimal hX
    obtain ⟨B, b1, b2, b3⟩ := exists_minimal (shore_compl hX)
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun x hx hx' ↦
      Finset.mem_compl.mp (b1 hx') (a1 hx)
    obtain ⟨χ, hχ⟩ := hAb V E G hG A B ⟨a2, b2, a3, b3, hd⟩
    have hA := h25 V E G hG A a2
    obtain ⟨w, hw, hwp⟩ := exists_inner (G := G) (A := A) (X := A) (by rw [a2.2]; omega)
    obtain ⟨C, hC⟩ := hE V E G hG.snark hG.five hG.near hG.noPair w
    have h6 := rim_six hR hRG hG.snark hG.five hG.noPair hC hw (inner_nbr hw hwp).2 hχ
    have h7 : (C.filter (Crosses G A)).card ≤ cutCard G A :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ C))
    rw [a2.2] at h7
    omega
  refine ⟨h1, fun X hX ↦ ?_⟩
  have h2 := hG.five X hX
  have h3 : cutCard G X ≠ 5 := fun h4 ↦ h1 X ⟨hX, h4⟩
  omega

end Cuts
end FrankNonStrong
end GraphPuzzles
