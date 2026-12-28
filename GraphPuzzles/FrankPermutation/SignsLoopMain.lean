module

public import GraphPuzzles.FrankPermutation.SignsLoopCharge

@[expose] public section

/-!
# Corrections in case (i) and in the trimmed case

Sections 11.3 to 11.5 of *Graph Puzzles IV.9*: `signsOneStatement` and `signsTrimmedStatement`.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace SignsLoop

open PM

/-- The corrections: prescribed on `U a`, `V 1`, `W N`, and `h ξ` on the ordinary labels. -/
def dl (a N : ℕ) (ξ : PM → ℤˣ) (x : PM) : ℤˣ :=
  if x = U a then 1 else if x = V 1 then -1 else if x = W N then 1 else hs x * ξ x

variable {a N : ℕ} {rA rB : PM → ℤ} {cut : Prop} {ξ : PM → ℤˣ}

theorem dl_ord {x : PM} (hx : x ∈ ord a N) : dl a N ξ x = hs x * ξ x := by
  obtain ⟨h1, h2, h3⟩ := (mem_ord x).1 hx
  have h4 : x ≠ W N := by
    rintro rfl
    simp at h1
  simp [dl, h2, h3, h4]

theorem eff_noShift (δ : PM → ℤˣ) (x : PM) : eff noShift δ x = δ x := by
  simp [eff, noShift]

theorem eff_ord {x : PM} (hx : x ∈ ord a N) : eff leftShift (dl a N ξ) x = -ts x * ξ x := by
  rw [eff, dl_ord hx]
  cases x <;> simp [leftShift, isLeft, hs, ts]

theorem eff_Ua : eff leftShift (dl a N ξ) (U a) = -1 := by
  simp [eff, leftShift, isLeft, dl]

theorem eff_V1 : eff leftShift (dl a N ξ) (V 1) = -1 := by
  simp [eff, leftShift, isLeft, dl]

theorem eff_WN : eff leftShift (dl a N ξ) (W N) = 1 := by
  simp [eff, leftShift, isLeft, dl]

/-! ### The first list -/

theorem A_dl (h : ListA a N (trim a N) rA) (hN : 1 ≤ N)
    (h1 : ∀ x y, RA a N rA x y → ξ y = -ξ x)
    (h2 : ∀ x ∈ ord a N, (∀ y, ¬ RA a N rA x y ∧ ¬ RA a N rA y x) → ξ x = hs x) :
    (∀ x y, Next (trim a N) rA x y → HPair x y = false → dl a N ξ x = dl a N ξ y) ∧
      ∀ x ∈ trim a N, (∀ z ∈ trim a N, rA x ≤ rA z) → dl a N ξ x = 1 := by
  have lA := isLink_RA (a := a) (N := N) h.inj
  constructor
  · intro x y hn hp
    obtain ⟨hx, hy, hc⟩ := A_next_single h hN hn hp
    rw [dl_ord hx.1]
    rcases hc with rfl | hc
    · rw [h2 x hx.1 fun y ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩, hx.2]
      · simp [dl]
      · have := hR.1.right_unique h.inj hn
        subst this
        exact ((mem_ord _).1 hR.2.2.1).2.1 rfl
      · exact ne_of_sign hR.2.2.2 hx.2 rfl
    · rw [dl_ord hc, h1 x y ⟨hn, hx, hc, hy⟩, hx.2, hy]
      simp
  · intro x hx hmin
    by_cases hxa : x = U a
    · simp [dl, hxa]
    have hs1 := A_first_sign h hx hmin
    have hxo : x ∈ ord a N := (mem_ord x).2 ⟨hx, hxa, ne_of_sign hs1 rfl⟩
    rw [dl_ord hxo, h2 x hxo fun y ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩, hs1]
    · simp
    · exact ne_of_sign hs1 hR.2.1.2 rfl
    · have := hmin y hR.1.1
      have := hR.1.2.2.1
      omega

/-! ### The second list -/

theorem B_dl (h : ListB a N (trim a N) rB) (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hU : ∀ z ∈ trim a N, rB (U a) ≤ rB z)
    (h1 : ∀ x y, RB a N rB cut x y → ξ y = -ξ x)
    (h2 : ∀ x ∈ ord a N, (∀ y, ¬ RB a N rB cut x y ∧ ¬ RB a N rB cut y x) → ξ x = -ts x) :
    (∀ x y, Next (trim a N) rB x y → VPair x y = false → x ≠ V N →
      eff leftShift (dl a N ξ) x = eff leftShift (dl a N ξ) y) ∧
      (∀ y, Next (trim a N) rB (V N) y → eff leftShift (dl a N ξ) y = 1) ∧
      (cut → 2 ≤ N → eff leftShift (dl a N ξ) (V N) = 1) ∧
      eff leftShift (dl a N ξ) (P 1) = 1 := by
  have hV : V 1 ∈ trim a N := by simp [hN]
  have hVN : V N ∈ trim a N := by simp [hN]
  have hUa : U a ∈ trim a N := by simp
  -- a label without a link has the effective correction `1`
  have free : ∀ x ∈ ord a N, (∀ y, ¬ RB a N rB cut x y ∧ ¬ RB a N rB cut y x) →
      eff leftShift (dl a N ξ) x = 1 := by
    intro x hx hR
    rw [eff_ord hx, h2 x hx hR]
    exact Int.units_mul_self _
  have hcut : cut → 2 ≤ N → eff leftShift (dl a N ξ) (V N) = 1 := by
    intro hc hN2
    refine free _ ((mem_ord _).2 ⟨hVN, by simp, by simp; omega⟩) fun y ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
    · exact ne_of_sign (s := ts) rfl hR.2.1.2 rfl
    · exact hR.2.2.2 ⟨hc, rfl⟩
  refine ⟨fun x y hn hp hxN ↦ ?_, fun y hn ↦ ?_, hcut, ?_⟩
  · by_cases hxa : x = U a
    · subst hxa
      have hlt : rB (U a) < rB (V 1) := lt_of_le_ne h.inj hUa hV (hU _ hV) (by simp)
      have hy : y = V 1 := by
        have h3 := hn.2.2.2 _ hV
        have h4 := hn.2.2.1
        have h5 := B_V1_le h hn.2.1 (by rintro rfl; omega)
        exact h.inj hn.2.1 hV (by omega)
      rw [hy, eff_Ua, eff_V1]
    · obtain ⟨hy, hx⟩ := B_next_single h hN hU hn hp hxa
      have hx := hx hxN
      by_cases hc : cut ∧ y = V N
      · have hN2 : 2 ≤ N := by
          have := ((mem_ord y).1 hy.1).2.2
          rw [hc.2, ne_eq, V.injEq] at this
          omega
        rw [hc.2, hcut hc.1 hN2]
        refine free x hx.1 fun w ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
        · have := hR.1.right_unique h.inj hn
          subst this
          exact hR.2.2.2 hc
        · exact ne_of_sign hR.2.2.1.2 hx.2 rfl
      · rw [eff_ord hx.1, eff_ord hy.1, h1 x y ⟨hn, hx, hy, hc⟩, hx.2, hy.2]
        simp
  · obtain ⟨hy, -⟩ := B_next_single h hN hU hn (by
      rw [← Bool.not_eq_true]
      intro hp
      cases y with
      | W i =>
        have h3 := (mem_trim_W i).1 hn.2.1
        simp only [VPair, decide_eq_true_eq] at hp
        omega
      | U i => cases hp
      | V i => cases hp
      | P i => cases hp) (by simp)
    refine free y hy.1 fun w ↦ ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
    · exact ne_of_sign hy.2 hR.2.1.2 rfl
    · have := hR.1.left_unique h.inj hn
      subst this
      exact ne_of_sign (s := ts) rfl hR.2.1.2 rfl
  · refine free _ ((mem_ord _).2 ⟨by simp [ha], by simp, by simp⟩) fun w ↦
      ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
    · have := h.last w hR.1.2.1
      have := hR.1.2.2.1
      omega
    · exact ne_of_sign hR.2.2.1.2 (show ts (P 1) = -1 from rfl) rfl

/-! ### The two statements -/

/-- The trimmed case. -/
theorem signsTrimmedStatement (hC : ChargeStatement) (hL : LoopStatement) :
    SignsTrimmedStatement := by
  intro a N rA rB ha hN2 hA hUA hB hU hΦ
  have hN : 1 ≤ N := by omega
  obtain ⟨ξ, x1, x2, x3, x4⟩ := exists_xi (cut := True) hC hL hA hB ha hN hU fun _ ↦ hΦ
  obtain ⟨a1, a2⟩ := A_dl hA hN x1 x2
  obtain ⟨b1, b2, b3, b4⟩ := B_dl hB ha hN hU x3 x4
  refine ⟨dl a N ξ, ⟨fun x hx y hy hlt hb hp ↦ ?_, fun x hx y hy hmin hmax ↦ ?_⟩,
    ⟨fun x hx y hy hlt hb hp ↦ ?_, fun x hx y hy hmin hmax ↦ ?_⟩⟩
  · rw [eff_noShift, eff_noShift]
    exact a1 x y ⟨hx, hy, hlt, hb⟩ hp
  · have hV : V 1 ∈ trim a N := by simp [hN]
    have e : y = V 1 := hA.inj hy hV (le_antisymm (hA.last y hy) (hmax _ hV))
    rw [eff_noShift, eff_noShift, a2 x hx hmin, e]
    simp [dl]
  · by_cases hxN : x = V N
    · subst hxN
      rw [b2 y ⟨hx, hy, hlt, hb⟩, b3 trivial hN2]
    · exact b1 x y ⟨hx, hy, hlt, hb⟩ hp hxN
  · have hP : P 1 ∈ trim a N := by simp [ha]
    have hUa : U a ∈ trim a N := by simp
    have e : y = P 1 := hB.inj hy hP (le_antisymm (hB.last y hy) (hmax _ hP))
    have e' : x = U a := hB.inj hx hUa (le_antisymm (hmin _ hUa) (hU x hx))
    rw [e, e', b4, eff_Ua, neg_neg]

/-- Case (i). -/
theorem signsOneStatement (hC : ChargeStatement) (hL : LoopStatement) : SignsOneStatement := by
  intro a N rA rB ha hN hA hWA hB hU
  have hA' := ListA.toTrim hA
  have hB' := ListB.toTrim hB
  have hU' : ∀ z ∈ trim a N, rB (U a) ≤ rB z := fun z hz ↦ hU z (trim_subset hz)
  obtain ⟨ξ, x1, x2, x3, x4⟩ := exists_xi (cut := False) hC hL hA' hB' ha hN hU' False.elim
  obtain ⟨a1, a2⟩ := A_dl hA' hN x1 x2
  obtain ⟨b1, b2, -, b4⟩ := B_dl hB' ha hN hU' x3 x4
  have hW : W N ∈ full a N := by simp [hN]
  have hVN : V N ∈ full a N := by simp [hN]
  have hVW : Next (full a N) rB (V N) (W N) :=
    ⟨hVN, hW, hB.pair _ hVN _ hW (by simp [VPair, hN])⟩
  have hdW : dl a N ξ (W N) = 1 := by simp [dl]
  refine ⟨dl a N ξ, ⟨fun x hx y hy hlt hb hp ↦ ?_, fun x hx y hy hmin hmax ↦ ?_⟩,
    ⟨fun x hx y hy hlt hb hp ↦ ?_, fun x hx y hy hmin hmax ↦ ?_⟩⟩
  · rw [eff_noShift, eff_noShift]
    have hyW : y ≠ W N := by
      rintro rfl
      have := hWA x hx
      omega
    have hy' := mem_trim_of_mem_full hy hyW
    by_cases hxW : x = W N
    · subst hxW
      rw [hdW, a2 y hy' fun z hz ↦ ?_]
      have hz' := trim_subset hz
      have h1 := lt_of_le_ne hA.inj hW hz' (hWA z hz') (by rintro rfl; simp at hz)
      have h2 := hb z hz'
      omega
    · exact a1 x y ⟨mem_trim_of_mem_full hx hxW, hy', hlt, fun z hz ↦ hb z (trim_subset hz)⟩ hp
  · have hV : V 1 ∈ full a N := by simp [hN]
    have e : y = V 1 := hA.inj hy hV (le_antisymm (hA.last y hy) (hmax _ hV))
    have e' : x = W N := hA.inj hx hW (le_antisymm (hmin _ hW) (hWA x hx))
    rw [eff_noShift, eff_noShift, e, e', hdW]
    simp [dl]
  · have hn : Next (full a N) rB x y := ⟨hx, hy, hlt, hb⟩
    have hxV : x ≠ V N := by
      rintro rfl
      rw [hn.right_unique hB.inj hVW] at hp
      simp [VPair, hN] at hp
    have hyW : y ≠ W N := by
      rintro rfl
      exact hxV (hn.left_unique hB.inj hVW)
    have hy' := mem_trim_of_mem_full hy hyW
    by_cases hxW : x = W N
    · subst hxW
      rw [eff_WN, b2 y ⟨by simp [hN], hy', hVW.2.2.1.trans hlt, fun z hz hh ↦ ?_⟩]
      have hz' := trim_subset hz
      have h1 := hVW.2.2.2 z hz'
      have h2 := hb z hz'
      have h3 : rB z ≠ rB (W N) := fun e ↦ by
        rw [hB.inj hz' hW e] at hz
        simp at hz
      omega
    · exact b1 x y ⟨mem_trim_of_mem_full hx hxW, hy', hlt, fun z hz ↦ hb z (trim_subset hz)⟩ hp hxV
  · have hP : P 1 ∈ full a N := by simp [ha]
    have hUa : U a ∈ full a N := by simp
    have e : y = P 1 := hB.inj hy hP (le_antisymm (hB.last y hy) (hmax _ hP))
    have e' : x = U a := hB.inj hx hUa (le_antisymm (hmin _ hUa) (hU x hx))
    rw [e, e', b4, eff_Ua, neg_neg]

end SignsLoop
end FrankPermutation
end GraphPuzzles
