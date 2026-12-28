module

public import GraphPuzzles.FrankNonStrong.RimCut
public import GraphPuzzles.FrankNonStrong.RimTrim

@[expose] public section

/-!
# Compression

Lemma 5.6 of *Graph Puzzles IV.10*. The rim is numbered `1, …, n` such that the interval `I`
consists of the positions `1, …, 2 k + 1`. For an odd mark `j ≤ 2 k + 1` the matching `T_j` is
`ivPartner j` on all of `1, …, n`, and `RimTrim` removes its pairs outside `I` one by one.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace GraphPuzzles
namespace FrankNonStrong
namespace Rim

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E} {w : V} {C : Finset E} {r : ℕ → V} {n : ℕ}

/-- `D_J` is an involution of the rim whose only fixed point is the third anchor. -/
theorem gapMap_props (c : Ctx G w C r n) {b : ℕ} {γ : V} {D : V → V} (hD : IsMateMap G w C D)
    (hg : IsGap G w C (Finset.univ.erase w) r b γ)
    (hthree : ∀ x, IsAnchor G w x → x = r 0 ∨ x = r b ∨ x = γ) {x : V} (hx : x ≠ w) :
    gapMap D (r 0) (r b) x ≠ w ∧ gapMap D (r 0) (r b) (gapMap D (r 0) (r b) x) = x ∧
      (gapMap D (r 0) (r b) x = x ↔ x = γ) := by
  have hs := c.snark.simple
  have h3 := c.snark.cubic
  have h0b : r 0 ≠ r b := fun h ↦ by
    have h1 := hg.lt
    rw [c.ecard] at h1
    have h2 := c.injLt c.pos h1 h
    have h4 := hg.pos
    omega
  by_cases h0 : x = r 0
  · subst h0
    refine ⟨?_, ?_, ?_⟩
    · simpa only [gapMap, ↓reduceIte] using c.ne b
    · simp only [gapMap, h0b.symm, ↓reduceIte]
    · simp only [gapMap, ↓reduceIte]
      exact ⟨fun h ↦ absurd h.symm h0b, fun h ↦ absurd h.symm hg.neFirst⟩
  by_cases hb : x = r b
  · subst hb
    refine ⟨?_, ?_, ?_⟩
    · simpa only [gapMap, h0, ↓reduceIte] using c.ne 0
    · simp only [gapMap, h0, ↓reduceIte]
    · simp only [gapMap, h0, ↓reduceIte]
      exact ⟨fun h ↦ absurd h h0b, fun h ↦ absurd h.symm hg.neLast⟩
  have h1 : gapMap D (r 0) (r b) x = D x := by simp only [gapMap, h0, hb, ↓reduceIte]
  rw [h1]
  obtain ⟨hD1, hD2⟩ := hD x hx
  by_cases ha : IsAnchor G w x
  · have h2 : x = γ := by
      rcases hthree x ha with h | h | h
      · exact absurd h h0
      · exact absurd h hb
      · exact h
    rw [hD1 ha, h1, hD1 ha]
    exact ⟨hx, rfl, fun _ ↦ h2, fun _ ↦ rfl⟩
  · have hm := hD2 ha
    have hna := mate_not_anchor hs h3 c.rim (mate_symm hm)
    have h4 : D x ≠ r 0 := fun h ↦ hna (h ▸ hg.first)
    have h5 : D x ≠ r b := fun h ↦ hna (h ▸ hg.last)
    refine ⟨hm.2.1, ?_, fun h ↦ ?_, ?_⟩
    · simp only [gapMap, h4, h5, ↓reduceIte]
      exact mate_unique hs h3 c.rim ((hD (D x) hm.2.1).2 hna) (mate_symm hm)
    · obtain ⟨-, -, e, -, he⟩ := hm
      exact absurd h.symm (joins_ne hs he)
    · rintro rfl
      exact absurd hg.third ha

/-- **Lemma 5.6, compression.** -/
theorem compress_core (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGap : RimGapsStatement.{u, v}) (hRule : RimGapRuleStatement.{u, v}) :
    CompressStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h5 hP w C D ρ b γ hC hD hg s k hk hsk
  have c := mkCtx hB hR hG hC hg.reading
  have hrule := hRule V E G hG h5 hP w C D ρ b γ hC hD hg
  have hn5 := c.five
  rw [show Fintype.card V - 2 = Fintype.card V - 1 - 1 by omega] at hrule
  set n := Fintype.card V - 1 with hn
  obtain ⟨K, hK⟩ := c.odd
  have hbn : b < n := by have := hg.lt; rwa [c.ecard] at this
  -- the three anchors
  have hthree : ∀ x, IsAnchor G w x → x = ρ 0 ∨ x = ρ b ∨ x = γ := by
    obtain ⟨β', γ', h1, -⟩ := gaps hGap h5 hP c hg.first
    obtain ⟨h2, h3, h4, h6⟩ := h1
    have hb0 := hg.pos
    obtain ⟨g, hgn, rfl⟩ := c.surj (x := γ) (by
      obtain ⟨e, he⟩ := hg.third
      exact (joins_ne hG.simple he).symm)
    have h7 := (h6 b hbn).1 hg.last
    have h8 := (h6 g hgn).1 hg.third
    have h9 : g ≠ 0 := fun h ↦ hg.neFirst (by rw [h])
    have h10 : g ≠ b := fun h ↦ hg.neLast (by rw [h])
    intro x hx
    obtain ⟨i, hi, rfl⟩ := c.surj (x := x) (by
      obtain ⟨e, he⟩ := hx
      exact (joins_ne hG.simple he).symm)
    have h11 := (h6 i hi).1 hx
    have h12 : i = 0 ∨ i = b ∨ i = g := by omega
    rcases h12 with rfl | rfl | rfl <;> simp
  have hgm := fun {x : V} (hx : x ≠ w) ↦ gapMap_props c hD hg hthree hx
  have hγw : γ ≠ w := by
    obtain ⟨e, he⟩ := hg.third
    exact (joins_ne hG.simple he).symm
  -- positions
  let f : ℕ → V := fun x ↦ ρ (s + (x - 1))
  have hfw : ∀ x, f x ≠ w := fun x ↦ c.ne _
  have hfi : ∀ x ∈ Finset.Icc 1 n, ∀ y ∈ Finset.Icc 1 n, f x = f y → x = y := by
    intro x hx y hy h
    rw [Finset.mem_Icc] at hx hy
    have := (c.shift s).injLt (i := x - 1) (j := y - 1) (by omega) (by omega) h
    omega
  have hidx : ∀ x, ∃ y, x ≠ w → y ∈ Finset.Icc 1 n ∧ f y = x := by
    intro x
    by_cases hx : x = w
    · exact ⟨0, fun h ↦ absurd hx h⟩
    · obtain ⟨i, hi, h⟩ := (c.shift s).surj hx
      exact ⟨i + 1, fun _ ↦ ⟨by rw [Finset.mem_Icc]; omega, by simpa [f] using h⟩⟩
  choose idx hidx using hidx
  have hif : ∀ x ∈ Finset.Icc 1 n, idx (f x) = x := fun x hx ↦
    hfi _ (hidx _ (hfw x)).1 _ hx (hidx _ (hfw x)).2
  let DJ := gapMap D (ρ 0) (ρ b)
  let μ : ℕ → ℕ := fun x ↦ idx (DJ (f x))
  have hμf : ∀ x, f (μ x) = DJ (f x) := fun x ↦ (hidx _ (hgm (hfw x)).1).2
  have hholed : IsHoled K μ (idx γ) := by
    rw [IsHoled, ← hK]
    refine ⟨fun x hx ↦ ⟨(hidx _ (hgm (hfw x)).1).1, ?_⟩, fun x hx ↦ ?_⟩
    · change idx (DJ (f (μ x))) = x
      rw [hμf, show DJ (DJ (f x)) = f x from (hgm (hfw x)).2.1, hif x hx]
    · have h1 := (hgm (hfw x)).2.2
      constructor
      · intro h
        have h2 := hμf x
        rw [h] at h2
        rw [← h1.1 h2.symm, hif x hx]
      · intro h
        have h2 : f x = γ := by rw [h, (hidx _ hγw).2]
        change idx (DJ (f x)) = x
        rw [show DJ (f x) = f x from h1.2 h2, hif x hx]
  have htest : Test k K μ := by
    intro j hj hjo
    rw [Finset.mem_Icc] at hj
    obtain ⟨T, hT⟩ := exists_markMap (c.shift (s + (j - 1)))
    obtain ⟨p, hp0, hpa, hpl, hp1, hp2⟩ := hrule (s + (j - 1)) (by omega) T hT
    unfold IsAltPath at hpa
    rw [c.ecard] at hpa
    obtain ⟨him, hpD, hpT⟩ := hpa
    have hpinj : ∀ i < n, ∀ j < n, p i = p j → i = j := by
      have h7 : Set.InjOn p (Finset.range n) := by
        rw [← Finset.card_image_iff, him, c.ecard, Finset.card_range]
      exact fun i hi j hj hij ↦ h7 (by simpa using hi) (by simpa using hj) hij
    have hpw : ∀ i < n, p i ≠ w := fun i hi ↦ by
      have h7 : p i ∈ Finset.univ.erase w := him ▸ Finset.mem_image_of_mem _ (by simpa using hi)
      exact Finset.ne_of_mem_erase h7
    have hj' : j ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
    have hq0 : idx (p 0) = j := by rw [hp0]; exact hif j hj'
    -- `T` in positions
    have hTf : ∀ x ∈ Finset.Icc 1 n, x ≠ j → ivPartner j x ∈ Finset.Icc 1 n ∧
        T (f x) = f (ivPartner j x) := by
      intro x hx hxj
      rw [Finset.mem_Icc] at hx ⊢
      rcases lt_or_gt_of_ne hxj with h | h
      · have h1 := hT (n + x - j) (by omega)
        beta_reduce at h1
        have h2 : ρ (s + (j - 1) + (n + x - j)) = f x := by
          change _ = ρ (s + (x - 1))
          rw [show s + (j - 1) + (n + x - j) = s + (x - 1) + n by omega, c.per]
        rw [h2] at h1
        rw [h1]
        by_cases h4 : x % 2 = 1
        · have h5 : rankPartner (n + x - j) = n + x - j + 1 := by
            unfold rankPartner; split_ifs <;> omega
          have h6 : ivPartner j x = x + 1 := by unfold ivPartner; split_ifs <;> omega
          rw [h5, h6]
          refine ⟨by omega, ?_⟩
          change _ = ρ (s + (x + 1 - 1))
          rw [show s + (j - 1) + (n + x - j + 1) = s + (x + 1 - 1) + n by omega, c.per]
        · have h5 : rankPartner (n + x - j) = n + x - j - 1 := by
            unfold rankPartner; split_ifs <;> omega
          have h6 : ivPartner j x = x - 1 := by unfold ivPartner; split_ifs <;> omega
          rw [h5, h6]
          refine ⟨by omega, ?_⟩
          change _ = ρ (s + (x - 1 - 1))
          rw [show s + (j - 1) + (n + x - j - 1) = s + (x - 1 - 1) + n by omega, c.per]
      · have h1 := hT (x - j) (by omega)
        beta_reduce at h1
        have h2 : ρ (s + (j - 1) + (x - j)) = f x := by
          change _ = ρ (s + (x - 1))
          rw [show s + (j - 1) + (x - j) = s + (x - 1) by omega]
        rw [h2] at h1
        rw [h1]
        by_cases h4 : x % 2 = 1
        · have h5 : rankPartner (x - j) = x - j - 1 := by
            unfold rankPartner; split_ifs <;> omega
          have h6 : ivPartner j x = x - 1 := by unfold ivPartner; split_ifs <;> omega
          rw [h5, h6]
          refine ⟨by omega, ?_⟩
          change _ = ρ (s + (x - 1 - 1))
          rw [show s + (j - 1) + (x - j - 1) = s + (x - 1 - 1) by omega]
        · have h5 : rankPartner (x - j) = x - j + 1 := by
            unfold rankPartner; split_ifs <;> omega
          have h6 : ivPartner j x = x + 1 := by unfold ivPartner; split_ifs <;> omega
          rw [h5, h6]
          refine ⟨by omega, ?_⟩
          change _ = ρ (s + (x + 1 - 1))
          rw [show s + (j - 1) + (x - j + 1) = s + (x + 1 - 1) by omega]
    have hqf : ∀ i < n, f (idx (p i)) = p i := fun i hi ↦ (hidx _ (hpw i hi)).2
    have hqm : ∀ i < n, idx (p i) ∈ Finset.Icc 1 n := fun i hi ↦ (hidx _ (hpw i hi)).1
    refine ⟨fun t ↦ idx (p t), hq0, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← hK, altPath_Icc]
      refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
          exact hqm t (by simpa using ht)
        · rw [Finset.card_image_of_injOn, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
          intro i hi j hj hij
          have hi' : i < n := by simpa using hi
          have hj' : j < n := by simpa using hj
          refine hpinj i hi' j hj' ?_
          rw [← hqf i hi', ← hqf j hj']
          exact congrArg f hij
      · change idx (DJ (f (idx (p (2 * i))))) = _
        rw [hqf _ (by omega), show DJ (p (2 * i)) = _ from hpD i hi]
      · have h1 : idx (p (2 * i + 1)) ≠ j := fun h ↦ by
          have h2 := hqf (2 * i + 1) (by omega)
          rw [h, ← hq0, hqf 0 (by omega)] at h2
          have := hpinj _ (by omega) _ (by omega) h2
          omega
        obtain ⟨h2, h3⟩ := hTf _ (hqm (2 * i + 1) (by omega)) h1
        rw [hqf _ (by omega), hpT i hi] at h3
        beta_reduce
        rw [h3, hif _ h2]
    · change idx (DJ (f (idx (p (2 * K))))) = _
      rw [hqf _ (by omega), show 2 * K = n - 1 by omega, hpl,
        show DJ γ = γ from (hgm hγw).2.2.2 rfl]
      beta_reduce
      rw [hpl]
    · obtain ⟨t, ht, h1⟩ := hp1 (by omega)
      refine ⟨t, by omega, ?_⟩
      beta_reduce
      rw [h1, show s + (j - 1) - 1 = s + (j - 1 - 1) by omega]
      exact hif (j - 1) (by rw [Finset.mem_Icc]; omega)
    · obtain ⟨t, ht, h1⟩ := hp2 (by omega)
      refine ⟨t, by omega, ?_⟩
      beta_reduce
      rw [h1, show s + (j - 1) + 1 = s + (j + 1 - 1) by omega]
      exact hif (j + 1) (by rw [Finset.mem_Icc]; omega)
  obtain ⟨μ', h', h1, h2, h3⟩ := compress_nat (by omega) hholed htest
  refine ⟨μ', h', h1, h2, fun x hx y hy hxy ↦ ?_⟩
  have hbig : ∀ z ∈ Finset.Icc 1 (2 * k + 1), z ∈ Finset.Icc 1 n := fun z hz ↦ by
    rw [Finset.mem_Icc] at hz ⊢; omega
  have h4 : μ x = y := by
    change idx (DJ (f x)) = y
    rw [show DJ (f x) = f y from hxy, hif y (hbig y hy)]
  have h6 := h3 x hx (by rw [h4]; exact hy)
  refine ⟨?_, by rw [h6, h4]⟩
  rintro rfl
  have h7 : f x = γ := (hgm (hfw x)).2.2.1 hxy
  rw [Finset.mem_Icc] at hx
  have h7' : ρ (s + (x - 1)) = γ := h7
  have h8 : IsAnchor G w (ρ (s + (x - 1))) := by rw [h7']; exact hg.third
  by_cases h9 : s + (x - 1) = 0
  · exact hg.neFirst (by rw [← h7', h9])
  · by_cases h10 : s + (x - 1) = b
    · exact hg.neLast (by rw [← h7', h10])
    · exact hg.inner _ (by omega) (by omega) h8

end Rim
end FrankNonStrong
end GraphPuzzles
