module

public import GraphPuzzles.FrankNonStrong.OcNbr

@[expose] public section

/-! # Section 4, Lemma 4.8: the gap rule -/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Oc

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : LoopMultigraph V E} {w : V} {Φ : Finset E} {R : Finset V} {T₀ : Finset E} {D : V → V}
  {ρ : ℕ → V} {b : ℕ} {γ : V}

/-- `Z` is closed under `D` and `T`. -/
def Closed (Z : Finset V) (D T : V → V) : Prop := ∀ x ∈ Z, D x ∈ Z ∧ T x ∈ Z

/-- `K` is the smallest set that contains `m` and is closed under `D` and `T`. -/
def IsClosure (K : Finset V) (D T : V → V) (m : V) : Prop :=
  m ∈ K ∧ Closed K D T ∧ ∀ Z, m ∈ Z → Closed Z D T → K ⊆ Z

/-! ### Reading backwards from the vertex of rank `s` -/

/-- The reading that begins at `ρ s` and goes backwards. -/
def back (n : ℕ) (ρ : ℕ → V) (s : ℕ) : ℕ → V := rev n fun j ↦ ρ (s + j)

omit [Fintype V] [DecidableEq V] in
theorem back_apply {n : ℕ} (hper : ∀ i, ρ (i + n) = ρ i) {s j : ℕ} (hj : j < n) (hjs : j ≤ s) :
    back n ρ s j = ρ (s - j) := by
  unfold back
  rw [rev_lt hj, show s + (n - j) = s - j + n by omega, hper]

omit [Fintype V] [DecidableEq V] in
/-- The map of `T_m` for the mark `ρ (s - k)`, in the backward reading. -/
theorem mark_back {n : ℕ} (hper : ∀ i, ρ (i + n) = ρ i) (hodd : n % 2 = 1) {s k i : ℕ}
    (hk : k < n) (hks : i + k = s) (hy : Cyc n fun j ↦ ρ (i + j)) {T : V → V}
    (hT : IsMarkMap n (fun j ↦ ρ (i + j)) T) : IsMarkMap n (fun j ↦ back n ρ s (k + j)) T := by
  have e : ∀ j < n, back n ρ s (k + j) = rev n (fun j ↦ ρ (i + j)) j := by
    intro j hj
    rw [rev_lt hj]
    unfold back rev
    rcases Nat.lt_or_ge (k + j) n with h | h
    · rw [Nat.mod_eq_of_lt h]
      change ρ (s + (n - (k + j))) = _
      congr 1
      omega
    · rw [show k + j = k + j - n + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      change ρ (s + (n - (k + j - n))) = _
      rw [show s + (n - (k + j - n)) = i + (n - j) + n by omega, hper]
  intro j hj
  simp only
  rw [e j hj, e _ (partner_lt hodd hj)]
  exact mark_rev hy hT j hj

/-- The gap from `ρ s` back to `ρ (s - l)`. -/
theorem gap_back (hread : ReadingStatement.{u, v}) (hs : G.IsSimple)
    (hS : IsGapSetting G w Φ R T₀ D ρ b γ) {s l : ℕ} {c : V} (hl : 0 < l) (hln : l < R.card)
    (hls : l ≤ s) (h1 : IsAnchor G w (ρ s)) (h2 : IsAnchor G w (ρ (s - l)))
    (h3 : ∀ i, s - l < i → i < s → ¬ IsAnchor G w (ρ i)) (h4 : IsAnchor G w c) (h5 : c ≠ ρ s)
    (h6 : c ≠ ρ (s - l)) : IsGapSetting G w Φ R T₀ D (back R.card ρ s) l c := by
  have hρ := hS.gap.reading
  have hy := cyc_of hread hs hS.pair hρ
  have hr := reading_shift hρ hy s
  have e : ∀ j, j < R.card → j ≤ s → back R.card ρ s j = ρ (s - j) := fun j ↦
    back_apply hρ.period
  have e0 : back R.card ρ s 0 = ρ s := e 0 (by omega) (by omega)
  refine ⟨hS.pair, hS.even, hS.chords, ⟨reading_rev hread hs hS.pair hr, hl, hln, ?_, ?_, ?_, h4,
    ?_, ?_⟩⟩
  · rwa [e0]
  · rwa [e l hln hls]
  · intro i hi hil
    rw [e i (by omega) (by omega)]
    exact h3 _ (by omega) (by omega)
  · rwa [e0]
  · rwa [e l hln hls]

/-! ### The path contains the gap -/

/-- First paragraph of the proof: for the vertices at even distance from `α` the paths have the
same vertex set, and it contains all vertices of the gap. -/
theorem gap_same (hread : ReadingStatement.{u, v}) (hgaps : GapsStatement.{u, v})
    (hnbr : NeighbourStatement.{u, v}) (hmove : MoveStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (hnp : ¬ HasPair G) (hS : IsGapSetting G w Φ R T₀ D ρ b γ)
    {TT : ℕ → V → V} (hTT : ∀ i, IsMarkMap R.card (fun j ↦ ρ (i + j)) (TT i)) :
    ∃ K, (∀ a, 2 * a ≤ b → IsClosure K (gapMap D (ρ 0) (ρ b)) (TT (2 * a)) (ρ (2 * a))) ∧
      γ ∈ K ∧ ∀ j ≤ b, ρ j ∈ K := by
  have hs := hG.simple
  have hc := hS.pair
  have hgap := hS.gap
  have hρ := hgap.reading
  have hy := cyc_of hread hs hc hρ
  have h3 := hy.three
  obtain ⟨g, hbg, hgn, hγ, hb1, hg0, hall⟩ := gap_ranks hgaps hG h5 hnp hc hy hgap
  obtain ⟨hJ, hJγ, -⟩ := gapD_facts hG hS hy hgn hγ hall
  -- the vertex set of an alternating path from the mark to `γ` is the closure of the mark
  have hclos : ∀ i (K : Finset V) (p : ℕ → V), K ⊆ R → Odd K.card → p 0 = ρ i →
      p (K.card - 1) = γ → IsAltPath K (gapMap D (ρ 0) (ρ b)) (TT i) p →
      IsClosure K (gapMap D (ρ 0) (ρ b)) (TT i) (ρ i) := by
    intro i K p hKR hK hp0 hpl hp
    have hr := reading_shift hρ hy i
    obtain ⟨hTi, hT0, -⟩ := mark_facts hr (cyc_of hread hs hc hr) (hTT i)
    refine ⟨hp0 ▸ alt_mem hp hK.pos, ?_, fun Z hZ hcl ↦ alt_sub hp (hp0 ▸ hZ) hcl⟩
    exact alt_closed hJ hTi hKR hK hp (by rw [hp0]; exact hT0) (by rw [hpl, hJγ])
  obtain ⟨K, p, hKR, hK, hp0, hp, hpl, -, -⟩ := hnbr V E G hG h5 hnp w Φ R T₀ D ρ b γ hS 0
    (by omega) (TT 0) (hTT 0)
  have hall' : ∀ a, 2 * a ≤ b →
      IsClosure K (gapMap D (ρ 0) (ρ b)) (TT (2 * a)) (ρ (2 * a)) := by
    intro a
    induction a with
    | zero => exact fun _ ↦ hclos 0 K p hKR hK hp0 hpl hp
    | succ a ih =>
      intro ha
      have h := ih (by omega)
      obtain ⟨K', p', j, h1, h2, h4, h6, h7, -, h8, h9, h10, -⟩ :=
        hmove V E G hG h5 hnp w Φ R T₀ D ρ b γ hS (2 * a) (by omega) (TT (2 * a)) (TT (2 * a + 2))
          (hTT _) (hTT _)
      have hx := hclos _ K' p' h1 h2 h6 h8 h9
      have hy := hclos (2 * a + 2) K' _ h1 h2 (by simpa using h7) (by
        have : ¬ K'.card - 1 ≤ 2 * j + 1 := by omega
        simpa only [this, ↓reduceIte] using h8) h10
      obtain rfl : K = K' := (h.2.2 K' hx.1 hx.2.1).antisymm (hx.2.2 K h.1 h.2.1)
      exact hy
  refine ⟨K, hall', hpl ▸ alt_mem hp (by have := hK.pos; omega), fun j hj ↦ ?_⟩
  rcases Nat.even_or_odd' j with ⟨a, rfl | rfl⟩
  · exact (hall' a hj).1
  · obtain ⟨K', p', -, -, h1, h2, -, -, h4⟩ := hnbr V E G hG h5 hnp w Φ R T₀ D ρ b γ hS (2 * a)
      (by omega) (TT (2 * a)) (hTT _)
    obtain ⟨k, hk, hk'⟩ := h4 (by omega)
    have h := hall' a (by omega)
    exact alt_sub h2 (h1 ▸ h.1) h.2.1 (hk' ▸ alt_mem h2 hk)

/-- A family of mark maps with a given member. -/
theorem exists_family (hread : ReadingStatement.{u, v}) (hs : G.IsSimple)
    (hc : IsCentralPair G w Φ R) (hρ : IsReading G Φ R ρ) {i : ℕ} {T : V → V}
    (hT : IsMarkMap R.card (fun j ↦ ρ (i + j)) T) :
    ∃ TT : ℕ → V → V, TT i = T ∧ ∀ k, IsMarkMap R.card (fun j ↦ ρ (k + j)) (TT k) := by
  have hy := cyc_of hread hs hc hρ
  choose TT hTT using fun k ↦ exists_mark (cyc_of hread hs hc (reading_shift hρ hy k))
  refine ⟨fun k ↦ if k = i then T else TT k, by simp, fun k ↦ ?_⟩
  by_cases h : k = i
  · subst h; simpa using hT
  · simpa [h] using hTT k

theorem gap_contains (hread : ReadingStatement.{u, v}) (hgaps : GapsStatement.{u, v})
    (hnbr : NeighbourStatement.{u, v}) (hmove : MoveStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (hnp : ¬ HasPair G) (hS : IsGapSetting G w Φ R T₀ D ρ b γ)
    {i : ℕ} (hi : i ≤ b) (hi0 : i % 2 = 0) {T : V → V}
    (hT : IsMarkMap R.card (fun j ↦ ρ (i + j)) T) {Z : Finset V} (hZ : ρ i ∈ Z)
    (hcl : Closed Z (gapMap D (ρ 0) (ρ b)) T) : γ ∈ Z ∧ ∀ j ≤ b, ρ j ∈ Z := by
  obtain ⟨TT, h1, h2⟩ := exists_family hread hG.simple hS.pair hS.gap.reading hT
  obtain ⟨K, h3, h4, h6⟩ := gap_same hread hgaps hnbr hmove hG h5 hnp hS h2
  have h := h3 (i / 2) (by omega)
  rw [show 2 * (i / 2) = i by omega, h1] at h
  have hsub := h.2.2 Z hZ hcl
  exact ⟨hsub h4, fun j hj ↦ hsub (h6 j hj)⟩

/-- Second paragraph of the proof: for the mark `α` no further component exists. -/
theorem start_full (hread : ReadingStatement.{u, v}) (hgaps : GapsStatement.{u, v})
    (hnbr : NeighbourStatement.{u, v}) (hmove : MoveStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (hnp : ¬ HasPair G) (hS : IsGapSetting G w Φ R T₀ D ρ b γ)
    {T : V → V} (hT : IsMarkMap R.card ρ T) {Z : Finset V} (hZR : Z ⊆ R) (hZ : ρ 0 ∈ Z)
    (hcl : Closed Z (gapMap D (ρ 0) (ρ b)) T) : R ⊆ Z := by
  have hs := hG.simple
  have hc := hS.pair
  have hgap := hS.gap
  have hρ := hgap.reading
  have hper := hρ.period
  have hy := cyc_of hread hs hc hρ
  have h3 := hy.three
  have hodd := hy.odd
  have hb := hgap.pos
  have hbn := hgap.lt
  obtain ⟨g, hbg, hgn, hγ, hb1, hg0, hall⟩ := gap_ranks hgaps hG h5 hnp hc hy hgap
  have hinv := chordMap_inv hG hc hS.even hS.chords
  obtain ⟨hTi, -, -⟩ := mark_facts hρ hy hT
  have hmem := reading_mem hρ (by omega)
  have hT' : IsMarkMap R.card (fun j ↦ ρ (0 + j)) T := by simpa using hT
  obtain ⟨hγZ, hJZ⟩ := gap_contains hread hgaps hnbr hmove hG h5 hnp hS (Nat.zero_le b) rfl hT' hZ
    hcl
  have hag : IsAnchor G w (ρ g) := (hall g hgn).2 (by simp)
  have hn0 : ρ R.card = ρ 0 := by have := hper 0; rwa [Nat.zero_add] at this
  have hne : ∀ i < R.card, ∀ j < R.card, i ≠ j → ρ i ≠ ρ j := fun i hi j hj h h' ↦
    h (hy.inj hi hj h')
  -- `Z` contains the anchors, so it is closed under `D_0` and under each `D_J`
  have hanch : ∀ x ∈ R, IsAnchor G w x → x ∈ Z := by
    intro x hx hxa
    obtain ⟨k, hk, rfl⟩ := reading_exists hρ hx
    rcases (hall k hk).1 hxa with rfl | rfl | rfl
    · exact hZ
    · exact hJZ _ le_rfl
    · exact hγ ▸ hγZ
  have hDZ : ∀ x ∈ Z, D x ∈ Z := by
    intro x hx
    by_cases hxa : IsAnchor G w x
    · rwa [(hinv x (hZR hx)).2.2.2 hxa]
    · have := (hcl x hx).1
      rwa [gapMap_other D (fun h ↦ hxa (h ▸ hgap.first) : x ≠ ρ 0)
        (fun h ↦ hxa (h ▸ hgap.last) : x ≠ ρ b)] at this
  have hgapZ : ∀ α β, α ∈ Z → β ∈ Z → ∀ x ∈ Z, gapMap D α β x ∈ Z := by
    intro α β hα hβ x hx
    unfold gapMap
    split_ifs
    · exact hβ
    · exact hα
    · exact hDZ x hx
  -- the gap between `α` and `γ`
  have hJ1 : ∀ k, g ≤ k → k ≤ R.card → ρ k ∈ Z := by
    have hS1 : IsGapSetting G w Φ R T₀ D (back R.card ρ R.card) (R.card - g) (ρ b) :=
      gap_back hread hs hS (by omega) (by omega) (by omega) (by rw [hn0]; exact hgap.first)
        (by rwa [show R.card - (R.card - g) = g by omega])
        (fun i hi hin h ↦ by have := (hall i hin).1 h; omega) hgap.last
        (by rw [hn0]; exact hne _ hbn _ (by omega) (by omega))
        (by rw [show R.card - (R.card - g) = g by omega]; exact hne _ hbn _ hgn (by omega))
    have hB : ∀ j ≤ R.card - g, back R.card ρ R.card j = ρ (R.card - j) := fun j hj ↦
      back_apply hper (by omega) (by omega)
    have hT1 : IsMarkMap R.card (fun j ↦ back R.card ρ R.card (0 + j)) T := by
      have h1 : (fun j ↦ ρ (R.card + j)) = ρ := by funext j; rw [Nat.add_comm, hper]
      exact mark_back hper hodd (by omega) (Nat.add_zero _) (by rwa [h1]) (by rwa [h1])
    have h := (gap_contains hread hgaps hnbr hmove hG h5 hnp hS1 (Nat.zero_le _) rfl hT1 (Z := Z)
      (by rw [hB 0 (by omega), Nat.sub_zero, hn0]; exact hZ) fun x hx ↦ ⟨?_, (hcl x hx).2⟩).2
    · intro k hk hkn
      have := h (R.card - k) (by omega)
      rwa [hB _ (by omega), show R.card - (R.card - k) = k by omega] at this
    · refine hgapZ _ _ ?_ ?_ x hx
      · rw [hB 0 (by omega), Nat.sub_zero, hn0]; exact hZ
      · rw [hB _ le_rfl, show R.card - (R.card - g) = g by omega, hγ]; exact hγZ
  -- the successor of `β` is on the path
  have hb1Z : ρ (b + 1) ∈ Z := by
    have := (hcl _ (hJZ b le_rfl)).2
    rwa [hT b hbn, partner_odd hb1] at this
  have hrank : ∀ k < R.card, ρ k ∉ Z → b + 2 ≤ k ∧ k < g := by
    intro k hk hkZ
    refine ⟨?_, ?_⟩
    · by_contra h
      rcases Nat.lt_or_ge b k with h1 | h1
      · obtain rfl : k = b + 1 := by omega
        exact hkZ hb1Z
      · exact hkZ (hJZ k h1)
    · by_contra h
      exact hkZ (hJ1 k (by omega) (by omega))
  -- the gap between `β` and `γ`, with the mark `ρ (b + 1)`
  obtain ⟨T2, hT2⟩ := exists_mark (cyc_of hread hs hc (reading_shift hρ hy (b + 1)))
  have hyb := cyc_of hread hs hc (reading_shift hρ hy (b + 1))
  obtain ⟨hT2i, -, -⟩ := mark_facts (reading_shift hρ hy (b + 1)) hyb hT2
  have hTT2 : ∀ k < R.card, ρ k ∉ Z → T2 (ρ k) = T (ρ k) := by
    intro k hk hkZ
    obtain ⟨h1, h2⟩ := hrank k hk hkZ
    have h := hT2 (k - (b + 1)) (by omega)
    simp only at h
    rw [show b + 1 + (k - (b + 1)) = k by omega] at h
    rw [h, hT k hk]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one k with h4 | h4
    · rw [partner_even (by omega) h4, partner_even (by omega) (by omega)]; omega
    · rw [partner_odd h4, partner_odd (by omega)]; omega
  have hT2Z : ∀ x ∈ Z, T2 x ∈ Z := by
    intro x hx
    by_contra hno
    obtain ⟨k, hk, hk'⟩ := reading_exists hρ (hT2i x (hZR hx)).1
    have h1 := hTT2 k hk (hk' ▸ hno)
    rw [hk', (hT2i x (hZR hx)).2] at h1
    -- `T` maps the vertex outside `Z` to `x ∈ Z`
    refine hno ?_
    have h2 := (hTi _ (hT2i x (hZR hx)).1).2
    rw [← h1] at h2
    rw [← h2]
    exact (hcl x hx).2
  have hS2 : IsGapSetting G w Φ R T₀ D (back R.card ρ g) (g - b) (ρ 0) :=
    gap_back hread hs hS (by omega) (by omega) (by omega) hag
      (by rw [show g - (g - b) = b by omega]; exact hgap.last)
      (fun i hi hin h ↦ by have := (hall i (by omega)).1 h; omega) hgap.first
      (hne _ (by omega) _ hgn (by omega))
      (by rw [show g - (g - b) = b by omega]; exact hne _ (by omega) _ hbn (by omega))
  have hB : ∀ j ≤ g - b, back R.card ρ g j = ρ (g - j) := fun j hj ↦
    back_apply hper (by omega) (by omega)
  have h := (gap_contains hread hgaps hnbr hmove hG h5 hnp hS2 (i := g - b - 1) (by omega) (by omega)
    (mark_back hper hodd (by omega) (by omega : b + 1 + (g - b - 1) = g) hyb hT2) (Z := Z)
    (by rw [hB _ (by omega), show g - (g - b - 1) = b + 1 by omega]; exact hb1Z)
    fun x hx ↦ ⟨?_, hT2Z x hx⟩).2
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := reading_exists hρ hx
    by_contra hkZ
    obtain ⟨h1, h2⟩ := hrank k hk hkZ
    have := h (g - k) (by omega)
    rw [hB _ (by omega), show g - (g - k) = k by omega] at this
    exact hkZ this
  · refine hgapZ _ _ ?_ ?_ x hx
    · rw [hB 0 (by omega), Nat.sub_zero, hγ]; exact hγZ
    · rw [hB _ le_rfl, show g - (g - b) = b by omega]; exact hJZ b le_rfl

/-- The path contains all vertices of `R`, for a mark at even distance from `α`. -/
theorem gap_full (hread : ReadingStatement.{u, v}) (hgaps : GapsStatement.{u, v})
    (hnbr : NeighbourStatement.{u, v}) (hmove : MoveStatement.{u, v}) (hG : IsSnark G)
    (h5 : NoCyclicCutBelow G 5) (hnp : ¬ HasPair G) (hS : IsGapSetting G w Φ R T₀ D ρ b γ)
    {i : ℕ} (hi : i ≤ b) (hi0 : i % 2 = 0) {T : V → V}
    (hT : IsMarkMap R.card (fun j ↦ ρ (i + j)) T) {Z : Finset V} (hZ : ρ i ∈ Z)
    (hcl : Closed Z (gapMap D (ρ 0) (ρ b)) T) : R ⊆ Z := by
  have hs := hG.simple
  have hc := hS.pair
  have hρ := hS.gap.reading
  have hy := cyc_of hread hs hc hρ
  have h3 := hy.three
  obtain ⟨TT, h1, h2⟩ := exists_family hread hs hc hρ hT
  obtain ⟨K, h4, h6, h7⟩ := gap_same hread hgaps hnbr hmove hG h5 hnp hS h2
  obtain ⟨g, hbg, hgn, hγ, hb1, hg0, hall⟩ := gap_ranks hgaps hG h5 hnp hc hy hS.gap
  obtain ⟨hJ, -, -⟩ := gapD_facts hG hS hy hgn hγ hall
  have h := h4 (i / 2) (by omega)
  rw [show 2 * (i / 2) = i by omega, h1] at h
  have h0 := h4 0 (by omega)
  have hmark0 : IsMarkMap R.card ρ (TT 0) := by simpa using h2 0
  have hTi := (mark_facts hρ hy hmark0).1
  have hmem := reading_mem hρ (by omega) 0
  have hKR : K ⊆ R := h0.2.2 R hmem fun x hx ↦ ⟨(hJ x hx).1, (hTi x hx).1⟩
  have hRK := start_full hread hgaps hnbr hmove hG h5 hnp hS hmark0 hKR h0.1 h0.2.1
  exact hRK.trans (h.2.2 Z hZ hcl)

/-- **Lemma 4.8, gap rule** (`oc:gaprule`). -/
theorem gapRule (hread : ReadingStatement.{u, v}) (hgaps : GapsStatement.{u, v})
    (hnbr : NeighbourStatement.{u, v}) (hmove : MoveStatement.{u, v}) : GapRuleStatement.{u, v} := by
  intro V E _ _ _ _ G hG h5 hnp w Φ R T₀ D ρ b γ hS i hi T hT
  have hs := hG.simple
  have hc := hS.pair
  have hgap := hS.gap
  have hρ := hgap.reading
  have hy := cyc_of hread hs hc hρ
  have h3 := hy.three
  have hbn := hgap.lt
  obtain ⟨K, p, hKR, hK, hp0, hp, hpl, hn1, hn2⟩ := hnbr V E G hG h5 hnp w Φ R T₀ D ρ b γ hS i hi
    T hT
  obtain ⟨g, hbg, hgn, hγ, hb1, hg0, hall⟩ := gap_ranks hgaps hG h5 hnp hc hy hgap
  obtain ⟨hJ, hJγ, -⟩ := gapD_facts hG hS hy hgn hγ hall
  have hr := reading_shift hρ hy i
  have hyr := cyc_of hread hs hc hr
  obtain ⟨hTi, hT0, -⟩ := mark_facts hr hyr hT
  have hcl : Closed K (gapMap D (ρ 0) (ρ b)) T :=
    alt_closed hJ hTi hKR hK hp (by rw [hp0]; exact hT0) (by rw [hpl, hJγ])
  have hiK : ρ i ∈ K := hp0 ▸ alt_mem hp hK.pos
  have hRK : R ⊆ K := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact gap_full hread hgaps hnbr hmove hG h5 hnp hS hi h hT hiK hcl
    · have hne : ρ 0 ≠ ρ b := fun h ↦ by have := hy.inj (by omega) hbn h; omega
      have hB : ∀ j ≤ b, back R.card ρ b j = ρ (b - j) := fun j hj ↦
        back_apply hρ.period (by omega) hj
      have hS' : IsGapSetting G w Φ R T₀ D (back R.card ρ b) b γ :=
        gap_back hread hs hS hgap.pos hbn le_rfl hgap.last (by rw [Nat.sub_self]; exact hgap.first)
          (fun k hk hkb ↦ hgap.inner k (by omega) hkb) hgap.third hgap.neLast
          (by rw [Nat.sub_self]; exact hgap.neFirst)
      refine gap_full hread hgaps hnbr hmove hG h5 hnp hS' (i := b - i) (by omega) (by omega)
        (mark_back hρ.period hy.odd (by omega) (by omega : i + (b - i) = b) hyr hT) ?_ ?_
      · rw [hB _ (by omega), show b - (b - i) = i by omega]; exact hiK
      · rw [hB 0 (by omega), hB b le_rfl, Nat.sub_zero, Nat.sub_self, ← gapMap_comm D hne]
        exact hcl
  obtain rfl : K = R := hKR.antisymm hRK
  exact ⟨p, hp0, hp, hpl, hn1, hn2⟩

end Oc
end FrankNonStrong
end GraphPuzzles
