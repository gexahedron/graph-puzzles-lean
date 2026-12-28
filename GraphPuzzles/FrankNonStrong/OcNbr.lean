module

public import GraphPuzzles.FrankNonStrong.OcMark

@[expose] public section

/-! # Section 4, Lemmas 4.6 and 4.7: the neighbours of the mark, and moving the mark -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V} {T₀ : Finset E} {D : V → V}
  {ρ : ℕ → V} {b : ℕ} {γ : V}

/-- The ranks of the anchors in a reading of a gap. -/
theorem gap_ranks (hgaps : GapsStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (hnp : ¬ HasPair G) (hc : IsCentralPair G w Φ R) (hy : Cyc R.card ρ)
    (hgap : IsGap G w Φ R ρ b γ) :
    ∃ g, b < g ∧ g < R.card ∧ ρ g = γ ∧ b % 2 = 1 ∧ g % 2 = 0 ∧
      ∀ i < R.card, IsAnchor G w (ρ i) ↔ i = 0 ∨ i = b ∨ i = g := by
  have hodd := hy.odd
  have hbn := hgap.lt
  have hb := hgap.pos
  obtain ⟨β, g, ⟨h1, h2, h3, hall⟩, h4, h6, -, -⟩ :=
    hgaps V E G hG h5 hnp w Φ R ρ hc hgap.reading hgap.first
  obtain rfl : b = β := by
    rcases (hall b hgap.lt).1 hgap.last with h | h | h
    · omega
    · exact h
    · have := hgap.inner β h1 (by omega)
      exact absurd ((hall β (by omega)).2 (by simp)) this
  obtain ⟨e, he⟩ := hgap.third
  obtain ⟨k, hk, rfl⟩ := reading_exists hgap.reading (hc.anchors e _ he)
  have hkg : k = g := by
    rcases (hall k hk).1 ⟨e, he⟩ with rfl | rfl | h
    · exact absurd rfl hgap.neFirst
    · exact absurd rfl hgap.neLast
    · exact h
  subst hkg
  rw [Nat.odd_iff] at h4 h6
  exact ⟨k, h2, h3, rfl, h4, by omega, hall⟩

/-- `D_J` is an involution on `R` with the single fixed point `γ`. -/
theorem gapD_facts (hG : IsSnark G) (hS : IsGapSetting G w Φ R T₀ D ρ b γ) (hy : Cyc R.card ρ)
    {g : ℕ} (hg : g < R.card) (hγ : ρ g = γ)
    (hall : ∀ i < R.card, IsAnchor G w (ρ i) ↔ i = 0 ∨ i = b ∨ i = g) :
    IsInv R (gapMap D (ρ 0) (ρ b)) ∧ gapMap D (ρ 0) (ρ b) γ = γ ∧
      ∀ x ∈ R, gapMap D (ρ 0) (ρ b) x = x → x = γ := by
  have h3 := hy.three
  have hgap := hS.gap
  have hmem := reading_mem hgap.reading (by omega)
  have hne : ρ 0 ≠ ρ b := fun h ↦ by
    have := hy.inj (by omega) hgap.lt h
    have := hgap.pos
    omega
  obtain ⟨h1, h2⟩ := gapMap_inv (A := IsAnchor G w) (hmem 0) (hmem b) hne hgap.first hgap.last
    (chordMap_inv hG hS.pair hS.even hS.chords)
  refine ⟨h1, (h2 γ (hγ ▸ hmem g)).2 ⟨hgap.third, hgap.neFirst, hgap.neLast⟩, fun x hx h ↦ ?_⟩
  obtain ⟨h4, h5, h6⟩ := (h2 x hx).1 h
  obtain ⟨k, hk, rfl⟩ := reading_exists hgap.reading hx
  rcases (hall k hk).1 h4 with rfl | rfl | rfl
  · exact absurd rfl h5
  · exact absurd rfl h6
  · exact hγ

/-- The contact test for signs that alternate along `D_J` and `T_m`: the ranks of `α` and `β` have
the same parity, and the rank of `γ` has the other one. -/
theorem finish (hcon : ContactStatement.{u, v}) (hG : IsSnark G) (h5 : NoCyclicCutBelow G 5)
    (hc : IsCentralPair G w Φ R) (h0 : IsEvenMatching G w Φ R T₀)
    (hD : IsChordMap G w Φ R T₀ D) {r : ℕ → V} (hr : IsReading G Φ R r) (hy : Cyc R.card r)
    {T : V → V} (hT : IsMarkMap R.card r T) {τ : V → Bool} {ia ib ic : ℕ} (hia : ia < R.card)
    (hib : ib < R.card) (hic : ic < R.card) (hab : r ia ≠ r ib) (haa : IsAnchor G w (r ia))
    (hba : IsAnchor G w (r ib)) (hca : IsAnchor G w (r ic))
    (hτD : ∀ x ∈ R, gapMap D (r ia) (r ib) x ≠ x → τ (gapMap D (r ia) (r ib) x) = !τ x)
    (hτT : ∀ x ∈ R, T x ≠ x → τ (T x) = !τ x)
    (hm : τ (r 0) = true) (hneg : τ (r (R.card - 1)) = false) (hc1 : τ (r ic) = true)
    (hpa : (ia + ic) % 2 = 1) (hpb : (ib + ic) % 2 = 1) : HasPair G := by
  have hmem := reading_mem hr (by omega)
  have hinv := chordMap_inv hG hc h0 hD
  have hopp : τ (r ib) = !τ (r ia) := by
    have h : gapMap D (r ia) (r ib) (r ia) = r ib := by simp [gapMap]
    have := hτD (r ia) (hmem ia) (by rw [h]; exact hab.symm)
    rwa [h] at this
  have hτD' : ∀ x ∈ R, D x ≠ x → τ (D x) = !τ x := by
    intro x hx h
    have hxa : ¬ IsAnchor G w x := (hinv x hx).2.2.not.1 h
    have h1 := gapMap_other D (fun h ↦ hxa (h ▸ haa) : x ≠ r ia) (fun h ↦ hxa (h ▸ hba) : x ≠ r ib)
    have := hτD x hx (by rwa [h1])
    rwa [h1] at this
  rcases Nat.mod_two_eq_zero_or_one ic with h | h
  · cases h1 : τ (r ia)
    · exact contact_R hcon hG h5 hc h0 hD hr hy hT hτD' hτT hm hneg
        hib (by omega) hba (by rw [hopp, h1]; rfl) hic h hca hc1 haa h1
    · exact contact_R hcon hG h5 hc h0 hD hr hy hT hτD' hτT hm hneg
        hia (by omega) haa h1 hic h hca hc1 hba (by rw [hopp, h1]; rfl)
  · cases h1 : τ (r ia)
    · exact contact_R hcon hG h5 hc h0 hD hr hy hT hτD' hτT hm hneg
        hic h hca hc1 hib (by omega) hba (by rw [hopp, h1]; rfl) haa h1
    · exact contact_R hcon hG h5 hc h0 hD hr hy hT hτD' hτT hm hneg
        hic h hca hc1 hia (by omega) haa h1 hba (by rw [hopp, h1]; rfl)

/-- **Lemma 4.6** (`oc:neighbour`). -/
theorem neighbour (hread : ReadingStatement.{u, v}) (hcon : ContactStatement.{u, v})
    (hgaps : GapsStatement.{u, v}) : NeighbourStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hnp w Φ R T₀ D ρ b γ hS i hi T hT
  have hs := hG.simple
  have hc := hS.pair
  have hgap := hS.gap
  have hρ := hgap.reading
  have hy := cyc_of hread hs hc hρ
  have h3 := hy.three
  have hodd := hy.odd
  have hbn := hgap.lt
  have hb := hgap.pos
  obtain ⟨g, hbg, hgn, hγ, hb1, hg0, hall⟩ := gap_ranks hgaps hG h5 hnp hc hy hgap
  obtain ⟨hJ, hJγ, hJ'⟩ := gapD_facts hG hS hy hgn hγ hall
  have hr := reading_shift hρ hy i
  have hyr := cyc_of hread hs hc hr
  obtain ⟨hTi, hT0, hT0'⟩ := mark_facts hr hyr hT
  have hmem := reading_mem hρ (by omega)
  obtain ⟨K, p, hKR, hK, hp0, hp, hpl⟩ := exists_path hJ hTi (hmem i) hT0 hT0' hJ'
  have hne : ρ 0 ≠ ρ b := fun h ↦ by have := hy.inj (by omega) hbn h; omega
  have ha0 := hgap.first
  have hab := hgap.last
  have hag : IsAnchor G w (ρ g) := hγ ▸ hgap.third
  -- the argument for a neighbour `t` that precedes `m` in the reading `r`
  have core : ∀ (r : ℕ → V) (ia ib ic : ℕ), IsReading G Φ R r → r 0 = ρ i → IsMarkMap R.card r T →
      ia < R.card → ib < R.card → ic < R.card → r ia = ρ 0 → r ib = ρ b → r ic = ρ g →
      (ia + ic) % 2 = 1 → (ib + ic) % 2 = 1 → EvenOn p K.card (r (R.card - 1)) := by
    intro r ia ib ic hr' hr0 hTr hia hib hic ea eb ec hpa hpb
    by_contra hno
    obtain ⟨τ, h1, h2, h4, h6, h7⟩ := exists_signs hJ hTi hKR hK hp (by rw [hp0]; exact hT0)
      (by rw [hpl, hJγ]) (by rw [hp0]; exact hT0') (by rw [hpl]; exact hJ') hno
    refine hnp (finish hcon hG h5 hc hS.even hS.chords hr' (cyc_of hread hs hc hr') hTr hia hib hic
      (by rwa [ea, eb]) (by rwa [ea]) (by rwa [eb]) (by rwa [ec]) (by rwa [ea, eb]) h7
      (by rw [hr0, ← hp0, h1]) h4 (by rw [ec, hγ, ← hpl, h2]) hpa hpb)
  refine ⟨K, p, hKR, hK, hp0, hp, hpl, fun hi0 ↦ ?_, fun hib ↦ ?_⟩
  · have h := core (fun j ↦ ρ (i + j)) (R.card - i) (b - i) (g - i) hr rfl hT (by omega) (by omega)
      (by omega) (by
        rw [show i + (R.card - i) = 0 + R.card by omega, hρ.period])
      (by congr 1; omega)
      (by congr 1; omega) (by omega) (by omega)
    have e : ρ (i + (R.card - 1)) = ρ (i - 1) := by
      rw [show i + (R.card - 1) = i - 1 + R.card by omega, hρ.period]
    exact e ▸ h
  · have hrev := reading_rev hread hs hc hr
    have e : ∀ j < R.card, rev R.card (fun j ↦ ρ (i + j)) j = ρ (i + (R.card - j)) :=
      fun j hj ↦ rev_lt hj
    have h := core (rev R.card fun j ↦ ρ (i + j)) i (R.card - (b - i)) (R.card - (g - i)) hrev
      (by rw [e 0 (by omega), Nat.sub_zero, hρ.period]) (mark_rev hyr hT) (by omega) (by omega)
      (by omega) (by
        rw [e i (by omega), show i + (R.card - i) = 0 + R.card by omega, hρ.period])
      (by rw [e _ (by omega)]; congr 1; omega) (by rw [e _ (by omega)]; congr 1; omega)
      (by omega) (by omega)
    rw [e _ (by omega)] at h
    rwa [show i + (R.card - (R.card - 1)) = i + 1 by omega] at h

omit [Fintype V] [DecidableEq V] in
/-- The matchings `T_x` and `T_y` for vertices `x = r 0` and `y = r 2`. -/
theorem mark_move {n : ℕ} {r : ℕ → V} (hy : Cyc n r) (hper : ∀ i, r (i + n) = r i) {Tx Ty : V → V}
    (hx : IsMarkMap n r Tx) (hy' : IsMarkMap n (fun j ↦ r (2 + j)) Ty) :
    Tx (r 1) = r 2 ∧ Tx (r 2) = r 1 ∧ Ty (r 0) = r 1 ∧
      ∀ j < n, 3 ≤ j → Tx (r j) = Ty (r j) := by
  have h3 := hy.three
  have hodd := hy.odd
  refine ⟨hx 1 (by omega), hx 2 (by omega), ?_, fun j hj h3j ↦ ?_⟩
  · have h := hy' (n - 2) (by omega)
    rw [partner_odd (by omega)] at h
    simp only at h
    rw [show 2 + (n - 2) = 0 + n by omega, hper, show 2 + (n - 2 + 1) = 1 + n by omega, hper] at h
    exact h
  · have h := hy' (j - 2) (by omega)
    simp only at h
    rw [show 2 + (j - 2) = j by omega] at h
    rw [h, hx j hj]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one j with h1 | h1
    · rw [partner_even (by omega) h1, partner_even (by omega) (by omega)]; omega
    · rw [partner_odd h1, partner_odd (by omega)]; omega

/-- **Lemma 4.7** (`oc:move`). -/
theorem move (hread : ReadingStatement.{u, v}) (hgaps : GapsStatement.{u, v})
    (hnbr : NeighbourStatement.{u, v}) : MoveStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hnp w Φ R T₀ D ρ b γ hS i hi Tx Ty hTx hTy
  have hs := hG.simple
  have hc := hS.pair
  have hgap := hS.gap
  have hρ := hgap.reading
  have hy := cyc_of hread hs hc hρ
  have h3 := hy.three
  have hbn := hgap.lt
  obtain ⟨g, hbg, hgn, hγ, hb1, hg0, hall⟩ := gap_ranks hgaps hG h5 hnp hc hy hgap
  obtain ⟨hJ, -, -⟩ := gapD_facts hG hS hy hgn hγ hall
  have hr := reading_shift hρ hy i
  have hyr := cyc_of hread hs hc hr
  obtain ⟨hTi, hT0, -⟩ := mark_facts hr hyr hTx
  obtain ⟨K, p, hKR, hK, hp0, hp, hpl, -, hv⟩ := hnbr V E G hG h5 hnp w Φ R T₀ D ρ b γ hS i
    (by omega) Tx hTx
  obtain ⟨hm1, hm2, hm3, hm4⟩ := mark_move (r := fun j ↦ ρ (i + j)) hyr hr.period hTx (by
    have : (fun j ↦ ρ (i + (2 + j))) = fun j ↦ ρ (i + 2 + j) := by funext j; rw [Nat.add_assoc]
    rwa [this])
  simp only [Nat.add_zero] at hm3
  -- the index of `v` on the path
  obtain ⟨k, hk, hkv⟩ := hv (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
    have : k ≠ 0 := by
      rintro rfl
      rw [Nat.mul_zero, hp0] at hkv
      have := hyr.inj (i := 0) (j := 1) (by omega) (by omega) hkv
      omega
    omega⟩
  rw [show 2 * (j + 1) = 2 * j + 2 by ring] at hk hkv
  have hmemK : ∀ a, a < K.card → p a ∈ R := fun a ha ↦ hKR (alt_mem hp ha)
  have hTb : ∀ s, 2 * s + 2 < K.card → Tx (p (2 * s + 2)) = p (2 * s + 1) := fun s h ↦ by
    rw [← hp.2.2 s h, (hTi _ (hmemK _ (by omega))).2]
  have hDb : ∀ s, 2 * s + 1 < K.card →
      gapMap D (ρ 0) (ρ b) (p (2 * s + 1)) = p (2 * s) := fun s h ↦ by
    rw [← hp.2.1 s h, (hJ _ (hmemK _ (by omega))).2]
  have hky : p (2 * j + 1) = ρ (i + 2) := by rw [← hTb j hk, hkv, hm1]
  -- outside `x, v, y` the two matchings agree
  have hsame : ∀ z ∈ R, z ≠ ρ i → z ≠ ρ (i + 1) → z ≠ ρ (i + 2) → Tx z = Ty z := by
    intro z hz h1 h2 h4
    obtain ⟨a, ha, rfl⟩ := reading_exists hr hz
    refine hm4 a ha ?_
    by_contra h
    have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h4 rfl
  have hsameK : ∀ a < K.card, a ≠ 0 → a ≠ 2 * j + 1 → a ≠ 2 * j + 2 → Ty (p a) = Tx (p a) := by
    intro a ha h1 h2 h4
    refine (hsame _ (hmemK a ha) ?_ ?_ ?_).symm
    · rw [← hp0]; exact fun h ↦ h1 (alt_inj hp ha (by omega) h)
    · rw [← hkv]; exact fun h ↦ h4 (alt_inj hp ha (by omega) h)
    · rw [← hky]; exact fun h ↦ h2 (alt_inj hp ha (by omega) h)
  have q1 : ∀ n, n ≤ 2 * j + 1 → (if n ≤ 2 * j + 1 then p (2 * j + 1 - n) else p n) =
      p (2 * j + 1 - n) := fun n h ↦ by simp only [h, ↓reduceIte]
  have q2 : ∀ n, ¬ n ≤ 2 * j + 1 → (if n ≤ 2 * j + 1 then p (2 * j + 1 - n) else p n) = p n :=
    fun n h ↦ by simp only [h, ↓reduceIte]
  refine ⟨K, p, j, hKR, hK, hk, hp0, hky, hkv, hpl, hp, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      have hn := Finset.mem_range.1 hn
      split_ifs
      · exact alt_mem hp (by omega)
      · exact alt_mem hp hn
    · intro hx
      obtain ⟨n, hn, rfl⟩ := alt_exists hp hx
      by_cases h : n ≤ 2 * j + 1
      · refine Finset.mem_image.2 ⟨2 * j + 1 - n, Finset.mem_range.2 (by omega), ?_⟩
        rw [q1 _ (by omega)]
        congr 1
        omega
      · exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, q2 n h⟩
  · intro a ha
    simp only
    by_cases h : a ≤ j
    · rw [q1 _ (by omega), q1 _ (by omega), show 2 * j + 1 - 2 * a = 2 * (j - a) + 1 by omega,
        hDb _ (by omega)]
      congr 1
      omega
    · rw [q2 _ (by omega), q2 _ (by omega)]
      exact hp.2.1 a ha
  · intro a ha
    simp only
    rcases Nat.lt_trichotomy a j with h | rfl | h
    · rw [q1 _ (by omega), q1 _ (by omega),
        show 2 * j + 1 - (2 * a + 1) = 2 * (j - a - 1) + 2 by omega,
        hsameK _ (by omega) (by omega) (by omega) (by omega), hTb _ (by omega)]
      congr 1
      omega
    · rw [q1 _ (by omega), q2 _ (by omega), Nat.sub_self, hp0, hm3, hkv]
    · rw [q2 _ (by omega), q2 _ (by omega),
        hsameK _ (by omega) (by omega) (by omega) (by omega), hp.2.2 a ha]
  · intro z hz hzK
    refine hsame z hz ?_ ?_ ?_ <;> rintro rfl
    · exact hzK (hp0 ▸ alt_mem hp (by omega))
    · exact hzK (hkv ▸ alt_mem hp hk)
    · exact hzK (hky ▸ alt_mem hp (by omega))

end Oc
end FrankNonStrong
end GraphPuzzles
