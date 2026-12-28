module

public import GraphPuzzles.FrankNonStrong.CutsStar
public import GraphPuzzles.FrankNonStrong.StatementsRepair

@[expose] public section

/-!
# Lane `cuts`: Lemmas 5.28 and 5.29
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Cuts

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

section

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E}

omit [DecidableEq E] in
theorem minLarge (h : Env G 6 6) (hO : 38 ≤ Fintype.card V)
    (h6P : ∀ H : Finset V, IsShore G H 6 → Even H.card ∧ DistinctPorts G H)
    (hBS : ∀ H : Finset V, IsShore G H 6 → ∀ χ : V → Bool,
      (∀ e, Inside G H e → χ (G.endAt e 0) ≠ χ (G.endAt e 1)) →
      ∀ a b : ℕ, (H.filter fun x ↦ χ x = true).card = a →
        (H.filter fun x ↦ χ x = false).card = b →
        b ≤ a → (a = b ∧ H.card = 6) ∨ (a = b + 2 ∧ H.card ≤ 10))
    (h8 : ∀ H, IsLarge G H → 10 ≤ H.card ∧ 10 ≤ Hᶜ.card) {A : Finset V} (hA : IsLarge G A)
    (hm : ∀ X, IsLarge G X → A.card ≤ X.card) : MinLarge G A where
  inner := (distinctPorts_iff h.simple).mp (h6P A hA.1).2
  outer x hx := by
    have := (distinctPorts_iff h.simple).mp (h6P Aᶜ (shore_compl hA.1)).2 x
      (Finset.mem_compl.mpr hx)
    rwa [compl_compl] at this
  indep := by
    intro x hx y hy px py
    by_contra h0
    obtain ⟨-, h1, h2⟩ := h.remove_two hx hy px py (Nat.pos_of_ne_zero h0)
    have hA6 := hA.1.2
    have hA10 := h8 A hA
    have hsub : (A \ {x}) \ {y} ⊆ A := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hsub' := Finset.compl_subset_compl.mpr hsub
    have c1 := h.cyc (S := (A \ {x}) \ {y}) (by omega) (by omega)
    have c2 := Shore.HasCycle.mono hA.1.1.2 hsub'
    have c3 := h.cut _ c1 c2
    have c4 := Finset.card_le_card hsub'
    have := hm ((A \ {x}) \ {y}) ⟨⟨⟨c1, c2⟩, by omega⟩, by omega, by omega⟩
    omega
  six := hA.1.2
  cyc := hA.1.1.1
  cycCompl := hA.1.1.2
  ten X hX := (h8 X hX).1
  tenA := (h8 A hA).1
  big := by
    have := hm _ (large_compl hA)
    have := Finset.card_add_card_compl A
    omega
  min := hm
  notBip χ hχ h1 h2 := by
    have := hBS A hA.1 χ hχ 6 6 h1 h2 le_rfl
    have := (h8 A hA).1
    omega

end

/-- **Lemma 5.28** (`nh:center`). -/
theorem centerProof (hB : SnarkBasicStatement.{u, v}) (hO : OrderStatement.{u, v})
    (h6P : SixPortsStatement.{u, v}) (hBS : BipShoreStatement.{u, v})
    (h8 : EightStatement.{u, v}) (h6 : GirthSixStatement.{u, v}) (h5 : NoFiveStatement.{u, v}) :
    CenterStatement.{u, v} := by
  intro V E _ _ _ _ G hG A hA hmin
  have h := envSix hB h6 h5 hG
  have m := minLarge h (hO V E G hG) (h6P V E G hG) (hBS V E G hG) (h8 V E G hG).2 hA hmin
  -- an edge of a large cut at an inner vertex of `A` leads to a cut that splits `A`
  have key : ∀ w ∈ A, w ∉ portEnds G A → ∀ X, ∀ e ∈ ports G X, AtVertex G e w →
      Splits X A ∧ ∃ y ∈ A, 0 < ee G {w} {y} ∧ ¬ (w ∈ X ↔ y ∈ X) := by
    intro w hw hwp X e he ⟨i, hi⟩
    have hcr := (Finset.mem_filter.mp he).2
    have hj : ∃ y, G.Joins e w y ∧ ¬ (w ∈ X ↔ y ∈ X) := by
      unfold Crosses at hcr
      fin_cases i
      · change G.endAt e 0 = w at hi
        rw [hi] at hcr
        exact ⟨_, .inl ⟨hi, rfl⟩, by tauto⟩
      · change G.endAt e 1 = w at hi
        rw [hi] at hcr
        exact ⟨_, .inr ⟨rfl, hi⟩, by tauto⟩
    obtain ⟨y, hj, hX⟩ := hj
    have hy := (inner_nbr hw hwp).2 y ⟨e, hj⟩
    refine ⟨?_, y, hy, isNbr_iff.mp ⟨e, hj⟩, hX⟩
    by_cases hwX : w ∈ X
    · have hyX : y ∉ X := by tauto
      exact ⟨⟨w, Finset.mem_inter.mpr ⟨hw, hwX⟩⟩, y, Finset.mem_sdiff.mpr ⟨hy, hyX⟩⟩
    · have hyX : y ∈ X := by tauto
      exact ⟨⟨y, Finset.mem_inter.mpr ⟨hy, hyX⟩⟩, w, Finset.mem_sdiff.mpr ⟨hw, hwX⟩⟩
  by_cases hsp : ∃ C, IsLarge G C ∧ Splits C A
  · obtain ⟨C, hC, hs⟩ := hsp
    obtain ⟨s, L, K, hst, -⟩ := m.star h hC hs
    have hsA : s ∈ A := hst.sub (Finset.mem_insert_self s L)
    have hsp : s ∉ portEnds G A := fun h1 ↦ by
      have := (mem_portEnds.mp h1).2
      have := hst.inner
      unfold ee at *
      omega
    refine ⟨s, hsA, hsp, fun X hX e he hat ↦ ?_⟩
    obtain ⟨hsX, y, hy, hsy, hne⟩ := key s hsA hsp X e he hat
    obtain ⟨t, M, J, ht, hT⟩ := m.star h hX hsX
    obtain rfl := m.unique h hst ht
    have hyM : y ∈ M := by
      by_contra hyM
      have g1 := h.deg s
      have g2 := ec_mono (G := G) (F := Finset.univ) {s} (Finset.subset_univ (M ∪ {y}))
      rw [ec_union _ (Finset.disjoint_singleton_right.mpr hyM)] at g2
      have g3 := ec_ge_mul (G := G) (F := Finset.univ) (X := M) (Y := {s}) (k := 1) fun x hx ↦ by
        rw [ec_comm]; exact ht.adj x hx
      rw [ec_comm M, ht.three] at g3
      unfold ee at *
      omega
    have i1 : s ∈ insert s M := Finset.mem_insert_self s M
    have i2 : y ∈ insert s M := Finset.mem_insert_of_mem hyM
    rcases hT with hT | hT <;> rw [hT] at i1 i2
    · exact hne ⟨fun _ ↦ (Finset.mem_inter.mp i2).2, fun _ ↦ (Finset.mem_inter.mp i1).2⟩
    · exact hne ⟨fun h1 ↦ absurd h1 (Finset.mem_sdiff.mp i1).2,
        fun h1 ↦ absurd h1 (Finset.mem_sdiff.mp i2).2⟩
  · have h10 := m.tenA
    obtain ⟨w, hw, hwp⟩ := exists_inner (G := G) (A := A) (X := A) (by rw [m.six]; omega)
    exact ⟨w, hw, hwp, fun X hX e he hat ↦ hsp ⟨X, hX, (key w hw hwp X e he hat).1⟩⟩

/-- **Lemma 5.29** (`nh:nolarge`). -/
theorem noLargeProof (hO : OrderStatement.{u, v}) (hE : EveryRimStatement.{u, v})
    (hBp : BipStatement.{u, v}) (hBS : BipShoreStatement.{u, v}) (hCe : CenterStatement.{u, v})
    (h6 : GirthSixStatement.{u, v}) (h5 : NoFiveStatement.{u, v}) : NoLargeStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG X hX
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun Y ↦ IsLarge G Y) Finset.card ⟨X, by simp [hX]⟩
  have hA := (Finset.mem_filter.mp hA).2
  have hmin : ∀ Y, IsLarge G Y → A.card ≤ Y.card := fun Y hY ↦
    hmin Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)
  obtain ⟨w, hw, hwp, hno⟩ := hCe V E G hG A hA hmin
  obtain ⟨χ, hχ⟩ := hBp V E G hG.snark (h5 V E G hG).2 (h6 V E G hG) hG.noPair w
    (hE V E G hG.snark hG.five hG.near hG.noPair w) (by
      rintro Y hY ⟨e, he, hat⟩
      by_contra h1
      push Not at h1
      exact hno Y ⟨hY, h1.1, h1.2⟩ e he hat)
  have hsub : closedNbhd G w ⊆ A := by
    intro x hx
    simp only [closedNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | hx
    · exact hw
    · exact (inner_nbr hw hwp).2 x hx
  have hsub := Finset.compl_subset_compl.mpr hsub
  have hχ' : ∀ e, Inside G Aᶜ e → χ (G.endAt e 0) ≠ χ (G.endAt e 1) := fun e he ↦
    hχ e ⟨hsub he.1, hsub he.2⟩
  have hO := hO V E G hG
  have h1 := hmin _ (large_compl hA)
  have h2 := Finset.card_add_card_compl A
  have hs := shore_compl hA.1
  rcases le_total (Aᶜ.filter fun x ↦ χ x = false).card (Aᶜ.filter fun x ↦ χ x = true).card with
    hle | hle
  · have := hBS V E G hG Aᶜ hs χ hχ' _ _ rfl rfl hle
    omega
  · have := hBS V E G hG Aᶜ hs (fun x ↦ !χ x) (fun e he h3 ↦ hχ' e he (by simpa using h3))
      (Aᶜ.filter fun x ↦ χ x = false).card (Aᶜ.filter fun x ↦ χ x = true).card
      (by simp) (by simp) hle
    omega

end Cuts
end FrankNonStrong
end GraphPuzzles
