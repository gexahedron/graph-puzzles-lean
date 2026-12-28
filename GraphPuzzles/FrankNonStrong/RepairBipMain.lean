module

public import GraphPuzzles.FrankNonStrong.RepairBip

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Large cyclic connectivity at a vertex: the proof of Lemma 5.19
-/

namespace GraphPuzzles
namespace FrankNonStrong
namespace Repair

open LoopMultigraph Frank FiveFlowOddness SixFlow FrankPermutation

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : LoopMultigraph V E}

/-- If the last two inner vertices of a gap from `r 0` to `r b` have odd type, the last one is the
mate of the second vertex after `r 0`. -/
theorem gap_mate (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h6 : GirthAtLeast G 6) {w : V}
    {C : Finset E} {r : ℕ → V} {n : ℕ} {ed : ℕ → E} {ou : V → E} (F : Frame G w C r n ed ou)
    (hrule : PairRule G w C r n) {b g : ℕ} (hA : AnchorRanks G w n r b g) (o1 : Odd b)
    (o2 : Odd (g - b)) (g1 : 5 ≤ b)
    (h1 : OddType G w C r (b - 2)) (h2 : OddType G w C r (b - 1)) :
    IsMate G w C (r (b - 1)) (r 2) := by
  obtain ⟨p1, p2, p3, p4⟩ := hA
  obtain ⟨t, ht, ⟨t₀, ht₀⟩, ha, hm⟩ := hrule (b - 3) (by rwa [show b - 3 + 1 = b - 2 by omega])
    (by rwa [show b - 3 + 2 = b - 1 by omega])
  rw [show b - 3 + 2 = b - 1 by omega] at hm
  obtain ⟨bo, hbo⟩ := o1
  obtain ⟨go, hgo⟩ := o2
  rcases Nat.lt_or_ge (b - 3 + t) n with h | h
  · exfalso
    rcases (p4 _ h).mp ha with h' | h' | h'
    · omega
    · refine F.no_mate hB hG h6 (i := b - 1) (d := 3) (by omega) (by omega) ?_
      rwa [show b - 1 + 3 = b - 3 + t + 2 by omega]
    · omega
  · have h3 : r (b - 3 + t) = r (b - 3 + t - n) := by
      rw [← F.per (b - 3 + t - n)]; congr 1; omega
    rw [h3] at ha
    rcases (p4 _ (by omega)).mp ha with h' | h' | h'
    · rwa [show b - 3 + t + 2 = 2 + n by omega, F.per] at hm
    · omega
    · omega

/-- The types alternate on the interior of every gap. -/
theorem alternate (hB : SnarkBasicStatement.{u, v}) (hG : IsSnark G) (h6 : GirthAtLeast G 6) {w : V}
    {C : Finset E} {r ρ : ℕ → V} {n : ℕ} {ed ed' : ℕ → E} {ou ou' : V → E}
    (F : Frame G w C r n ed ou) (F' : Frame G w C ρ n ed' ou') {b g g' : ℕ}
    (hrule : PairRule G w C r n) (hrule' : PairRule G w C ρ n) (hA : AnchorRanks G w n r b g)
    (hA' : AnchorRanks G w n ρ b g') (o1 : Odd b) (o2 : Odd (g - b)) (o2' : Odd (g' - b))
    (g1 : 5 ≤ b)
    (hρ : ∀ i k, (i + k) % n = b → ρ i = r k)
    (hE : ∀ k, EvenType G w C r (k + 1) → EvenType G w C r (k + 2) → IsAnchor G w (r k))
    (hO : ∀ m, OddType G w C r (m + 1) → OddType G w C r (m + 2) → IsAnchor G w (r (m + 3)))
    (h1 : EvenType G w C r 1) (hb : OddType G w C r (b - 1)) {i : ℕ} (hi0 : 0 < i) (hib : i + 1 < b) :
    ¬ (OddType G w C r i ∧ OddType G w C r (i + 1)) ∧
      ¬ (EvenType G w C r i ∧ EvenType G w C r (i + 1)) := by
  obtain ⟨p1, p2, p3, p4⟩ := id hA
  obtain ⟨bo, hbo⟩ := id o1
  have hO' : ∀ i, 0 < i → i + 1 < b → OddType G w C r i → OddType G w C r (i + 1) → i = b - 2 := by
    intro i h0 h2 h3 h4
    have := hO (i - 1) (by rwa [show i - 1 + 1 = i by omega])
      (by rwa [show i - 1 + 2 = i + 1 by omega])
    have := (p4 _ (by omega)).mp this
    omega
  have hE' : ∀ i, 0 < i → i + 1 < b → EvenType G w C r i → EvenType G w C r (i + 1) → i = 1 := by
    intro i h0 h2 h3 h4
    have := hE (i - 1) (by rwa [show i - 1 + 1 = i by omega])
      (by rwa [show i - 1 + 2 = i + 1 by omega])
    have := (p4 _ (by omega)).mp this
    omega
  have hty : ∀ i, 0 < i → i < b → OddType G w C r i ∨ EvenType G w C r i := by
    intro i h0 h2
    refine F.odd_or_even fun h ↦ ?_
    have := (p4 _ (by omega)).mp h
    omega
  -- both exceptional pairs cannot occur together
  have hnot : ¬ (EvenType G w C r 2 ∧ OddType G w C r (b - 2)) := by
    rintro ⟨h2, h3⟩
    have m1 := gap_mate hB hG h6 F hrule hA o1 o2 g1 h3 hb
    have hrev : ∀ i k, i + k = b → ∀ d ≤ n, ρ (i + d) = r (k + (n - d)) := by
      intro i k h d hd
      refine hρ _ _ ?_
      rw [show i + d + (k + (n - d)) = b + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have m2 := gap_mate hB hG h6 F' hrule' hA' o1 o2' g1
      ((F.rev_types (hrev (b - 2) 2 (by omega))).2 h2)
      ((F.rev_types (hrev (b - 1) 1 (by omega))).2 h1)
    rw [hρ (b - 1) 1 (by rw [show b - 1 + 1 = b by omega, Nat.mod_eq_of_lt (by omega)]),
      hρ 2 (b - 2) (by rw [show 2 + (b - 2) = b by omega, Nat.mod_eq_of_lt (by omega)])] at m2
    refine no_four hB hG h6 (F.nbr_succ 1) (nbr_symm (mate_nbr m1)) ?_ (nbr_symm (mate_nbr m2))
      (F.ne_lt (by omega) (by omega) (by omega)) (F.ne_lt (by omega) (by omega) (by omega))
    have := F.nbr_succ (b - 2)
    rw [show b - 2 + 1 = b - 1 by omega] at this
    exact nbr_symm this
  -- without the pair at the beginning the types alternate up to `b - 2`
  have hup : ¬ EvenType G w C r 2 → ∀ k, k + 1 ≤ b - 2 →
      (Even k → EvenType G w C r (k + 1)) ∧ (Odd k → OddType G w C r (k + 1)) := by
    intro h2 k
    induction k with
    | zero => exact fun _ ↦ ⟨fun _ ↦ h1, fun h ↦ absurd h (by decide)⟩
    | succ k ih =>
      intro hk
      obtain ⟨a1, a2⟩ := ih (by omega)
      constructor
      · intro he
        have hk' : Odd k := by
          rcases Nat.even_or_odd k with h | h
          · exact absurd he (Nat.not_even_iff_odd.mpr h.add_one)
          · exact h
        refine (hty (k + 1 + 1) (by omega) (by omega)).resolve_left fun h ↦ ?_
        have := hO' (k + 1) (by omega) (by omega) (a2 hk') h
        omega
      · intro ho
        have hk' : Even k := by
          rcases Nat.even_or_odd k with h | h
          · exact h
          · exact absurd ho (Nat.not_odd_iff_even.mpr h.add_one)
        refine (hty (k + 1 + 1) (by omega) (by omega)).resolve_right fun h ↦ ?_
        have h3 := hE' (k + 1) (by omega) (by omega) (a1 hk') h
        have : k = 0 := by omega
        subst this
        exact h2 h
  -- with the pair at the beginning and without the pair at the end they alternate from `2`
  have hdown : EvenType G w C r 2 → ∀ k, k + 2 ≤ b - 1 → ¬ OddType G w C r (b - 2) →
      (Even k → EvenType G w C r (k + 2)) ∧ (Odd k → OddType G w C r (k + 2)) := by
    intro h2 k
    induction k with
    | zero => exact fun _ _ ↦ ⟨fun _ ↦ h2, fun h ↦ absurd h (by decide)⟩
    | succ k ih =>
      intro hk hl
      obtain ⟨a1, a2⟩ := ih (by omega) hl
      constructor
      · intro he
        have hk' : Odd k := by
          rcases Nat.even_or_odd k with h | h
          · exact absurd he (Nat.not_even_iff_odd.mpr h.add_one)
          · exact h
        have e : k + 1 + 2 = k + 2 + 1 := by omega
        rw [e]
        refine (hty (k + 2 + 1) (by omega) (by omega)).resolve_left fun h ↦ ?_
        have h3 := hO' (k + 2) (by omega) (by omega) (a2 hk') h
        exact hl (h3 ▸ a2 hk')
      · intro ho
        have hk' : Even k := by
          rcases Nat.even_or_odd k with h | h
          · exact h
          · exact absurd ho (Nat.not_odd_iff_even.mpr h.add_one)
        have e : k + 1 + 2 = k + 2 + 1 := by omega
        rw [e]
        refine (hty (k + 2 + 1) (by omega) (by omega)).resolve_right fun h ↦ ?_
        have h3 := hE' (k + 2) (by omega) (by omega) (a1 hk') h
        omega
  have hn2 : ¬ EvenType G w C r 2 := by
    intro h2
    have hl : ¬ OddType G w C r (b - 2) := fun h ↦ hnot ⟨h2, h⟩
    have h3 := (hdown h2 (b - 3) (by omega) hl).1 ⟨bo - 1, by omega⟩
    rw [show b - 3 + 2 = b - 1 by omega] at h3
    exact F.not_both hb h3
  have hnb : ¬ OddType G w C r (b - 2) := by
    intro h2
    have h3 := (hup hn2 (b - 3) (by omega)).1 ⟨bo - 1, by omega⟩
    rw [show b - 3 + 1 = b - 2 by omega] at h3
    exact F.not_both h2 h3
  constructor
  · rintro ⟨h2, h3⟩
    have := hO' i hi0 hib h2 h3
    exact hnb (this ▸ h2)
  · rintro ⟨h2, h3⟩
    have := hE' i hi0 hib h2 h3
    subst this
    exact hn2 h3

/-- **Lemma 5.19** (`nh:bip`). -/
theorem bip (hB : SnarkBasicStatement.{u, v}) (hR : ReadingStatement.{u, v})
    (hGaps : RimGapsStatement.{u, v}) (hEnd : EndTypesStatement.{u, v})
    (hRep : RepairStatement.{u, v}) (hHex : HexShoreStatement.{u, v}) : BipStatement.{u, v} := by
  classical
  intro V E _ _ _ _ G hG h6' h6 hP w ⟨C, hC⟩ hcut
  have h5 : NoCyclicCutBelow G 5 := fun X hX ↦ (h6' X hX).trans' (by omega)
  obtain ⟨r, hr⟩ : ∃ r, IsReading G C (Finset.univ.erase w) r := by
    obtain ⟨-, h, -⟩ := hR V E G C (Finset.univ.erase w) hG.simple (by rw [hC.conn]; simp)
      (fun v hv ↦ hC.two v (Finset.ne_of_mem_erase hv))
    obtain ⟨e, he⟩ : ∃ e, AtVertex G e w := by
      have : 0 < G.degreeIn Finset.univ w := by
        rw [FiveFlowOddness.Frame.degreeIn_univ, hG.cubic]; omega
      obtain ⟨e, -, he⟩ := (Iso.degreeIn_pos G).mp this
      exact ⟨e, he⟩
    obtain ⟨x, hx⟩ := atVertex_joins he
    have hxw : x ≠ w := (joins_ne hG.simple hx).symm
    obtain ⟨f, hf, hfx⟩ := (Iso.degreeIn_pos G).mp (by rw [hC.two x hxw]; omega : 0 < G.degreeIn C x)
    obtain ⟨y, hy⟩ := atVertex_joins hfx
    obtain ⟨r, hr, -⟩ := h x (by simp [hxw]) f hf y hy
    exact ⟨r, hr⟩
  obtain ⟨n, ed, ou, F⟩ := exists_frame hB hR hG hC hr
  have h3 := F.three
  -- consecutive vertices have different types
  have hcons : ∀ i, ¬ IsAnchor G w (r i) → ¬ IsAnchor G w (r (i + 1)) →
      (OddType G w C r i ↔ ¬ OddType G w C r (i + 1)) := by
    intro i ha ha'
    have hs := shift_reading hR hG hC hr i
    obtain ⟨n₁, ed₁, ou₁, F₁⟩ := exists_frame hB hR hG hC hs
    have hn1 : n₁ = n := by have := F₁.card; rw [F.card] at this; omega
    subst hn1
    obtain ⟨s, b, g, hs0, hsb, -, -, -, -, hgap⟩ :=
      exists_gap hR hGaps hG h5 hP hC hs F₁ (by simpa using ha)
    have hrd := hgap.reading
    obtain ⟨n₂, ed₂, ou₂, F₂⟩ := exists_frame hB hR hG hC hrd
    have hn2 : n₂ = n₁ := by have := F₂.card; rw [F.card] at this; omega
    subst hn2
    obtain ⟨g₂, hA, o1, o2, -, q1, q2, q3, hγ⟩ := gap_ranks hGaps hG h5 h6 hP hC hgap F₂
    set r₂ : ℕ → V := fun k ↦ r (k + (n₂ - s) + i) with hr₂
    have hbn : b < n₂ := by omega
    -- the reversed reading from the other end of the gap
    have hrev := shift_reading hR hG hC (rev_reading hR hG hC hrd F.card) (n₂ - b)
    obtain ⟨n₃, ed₃, ou₃, F₃⟩ := exists_frame hB hR hG hC hrev
    have hn3 : n₃ = n₂ := by have := F₃.card; rw [F.card] at this; omega
    subst hn3
    set r₃ : ℕ → V := fun k ↦ r₂ (n₃ - (k + (n₃ - b)) % n₃) with hr₃
    have hρ : ∀ i k, (i + k) % n₃ = b → r₃ i = r₂ k := by
      intro i k h
      refine (F₂.rev_eq _ _).mpr ?_
      rw [show i + (n₃ - b) + k = i + k + (n₃ - b) by omega, ← Nat.mod_add_mod, h,
        show b + (n₃ - b) = n₃ by omega, Nat.mod_self]
    have hgap₃ : IsGap G w C (Finset.univ.erase w) r₃ b (r₂ g₂) := by
      obtain ⟨p1, p2, p3, p4⟩ := hA
      have e0 : r₃ 0 = r₂ b := hρ 0 b (by rw [Nat.zero_add, Nat.mod_eq_of_lt hbn])
      have eb : r₃ b = r₂ 0 := hρ b 0 (by rw [Nat.add_zero, Nat.mod_eq_of_lt hbn])
      refine ⟨hrev, hgap.pos, hgap.lt, e0 ▸ hgap.last, eb ▸ hgap.first, ?_,
        (p4 _ p3).mpr (by simp), ?_, ?_⟩
      · intro k k0 k1
        rw [hρ k (b - k) (by rw [show k + (b - k) = b by omega, Nat.mod_eq_of_lt hbn])]
        exact hgap.inner _ (by omega) (by omega)
      · rw [e0]; exact F₂.ne_lt p3 hbn (by omega)
      · rw [eb]; exact F₂.ne_lt p3 (by omega) (by omega)
    obtain ⟨g₃, hA₃, -, o2', -, -, -, -, -⟩ := gap_ranks hGaps hG h5 h6 hP hC hgap₃ F₃
    have hsucc : ∀ {ρ : ℕ → V}, IsReading G C (Finset.univ.erase w) ρ →
        ∀ k, IsAnchor G w (ρ k) → EvenType G w C ρ (k + 1) := by
      intro ρ hρ k hk
      have h1 := (hEnd V E G hG h5 hP w C _ hC (shift_reading hR hG hC hρ k) (by simpa using hk)).1
      obtain ⟨m, ed₄, ou₄, F₄⟩ := exists_frame hB hR hG hC hρ
      exact (F₄.even_shift (k := k + 1) fun d _ ↦ by congr 1; omega).mp h1
    have hrule₂ := pairRule hB hR hRep hHex hG h6' h6 hP hcut hC hrd F₂
    have hrule₃ := pairRule hB hR hRep hHex hG h6' h6 hP hcut hC hrev F₃
    -- the reversed reading with the mark of `r₂`, for counting
    have hrev₀ := rev_reading hR hG hC hrd F.card
    obtain ⟨n₅, ed₅, ou₅, F₅⟩ := exists_frame hB hR hG hC hrev₀
    have hn5 : n₅ = n₃ := by have := F₅.card; rw [F.card] at this; omega
    subst hn5
    obtain ⟨hE, hO⟩ := pairs_at_anchors F₂ F₅ (fun i k h ↦ (F₂.rev_eq i k).mpr h) hrule₂
      (pairRule hB hR hRep hHex hG h6' h6 hP hcut hC hrev₀ F₅) (hsucc hrd) (hsucc hrev₀)
    have hlast : OddType G w C r₂ (b - 1) := by
      have h1 := hsucc hrev 0 hgap₃.first
      refine (F₃.rev_types (ρ := r₂) (i := b - 1) (k := 0 + 1) fun d hd ↦ ?_).2 h1
      refine (hρ _ _ ?_).symm
      rw [show 0 + 1 + (n₅ - d) + (b - 1 + d) = b + n₅ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hbn]
    have es : ∀ d, r₂ (s + d) = r (i + d) := by
      intro d
      simp only [hr₂]
      rw [show s + d + (n₅ - s) + i = i + d + n₅ by omega, F.per]
    have hs1 : s + 1 < b := by
      have h1 : r₂ (s + 1) = r (i + 1) := es 1
      by_contra h
      have h2 : s + 1 = b := by omega
      refine ha' ?_
      rw [← h1, h2]
      exact hgap.last
    obtain ⟨n1, n2⟩ := alternate hB hG h6 F₂ F₃ hrule₂ hrule₃ hA hA₃ o1 o2 o2' q1 hρ
      hE hO (hsucc hrd 0 hgap.first) hlast hs0 hs1
    have t1 : OddType G w C r₂ s ↔ OddType G w C r i := F.odd_shift fun d _ ↦ es d
    have t2 : OddType G w C r₂ (s + 1) ↔ OddType G w C r (i + 1) := F.odd_shift fun d _ ↦ by
      rw [show s + 1 + d = s + (1 + d) by omega, es]; congr 1; omega
    rw [← t1, ← t2]
    have a1 : ¬ IsAnchor G w (r₂ s) := by rw [show s = s + 0 by omega, es]; exact ha
    have a2 : ¬ IsAnchor G w (r₂ (s + 1)) := by rw [es]; exact ha'
    constructor
    · exact fun h h' ↦ n1 ⟨h, h'⟩
    · intro h
      by_contra h'
      exact n2 ⟨(F₂.odd_or_even a1).resolve_left h', (F₂.odd_or_even a2).resolve_left h⟩
  let χ : V → Bool := fun x ↦ decide (∃ i, r i = x ∧ OddType G w C r i)
  have hχ : ∀ i, χ (r i) = true ↔ OddType G w C r i := by
    intro i
    simp only [χ, decide_eq_true_eq]
    exact ⟨fun ⟨k, hk, h⟩ ↦ F.odd_congr hk h, fun h ↦ ⟨i, rfl, h⟩⟩
  have hdiff : ∀ i k, (OddType G w C r i ↔ ¬ OddType G w C r k) → χ (r i) ≠ χ (r k) := by
    intro i k h he
    have h1 := hχ i
    rw [he, hχ k] at h1
    tauto
  refine ⟨χ, fun e he ↦ ?_⟩
  have hmem : ∀ x, AtVertex G e x → x ≠ w ∧ ¬ IsAnchor G w x := by
    intro x hx
    have h1 : x ∈ (closedNbhd G w)ᶜ := by
      rcases atVertex_iff.mp hx with h | h
      · exact h ▸ he.1
      · exact h ▸ he.2
    unfold closedNbhd at h1
    rw [Finset.mem_compl, Finset.mem_filter] at h1
    push Not at h1
    exact h1 (Finset.mem_univ x)
  have hkey : ∃ i k, G.Joins e (r i) (r k) ∧ (OddType G w C r i ↔ ¬ OddType G w C r k) := by
    by_cases hc : e ∈ C
    · obtain ⟨i, -, rfl⟩ := F.edAll e hc
      exact ⟨i, i + 1, F.edJoin i, hcons i (hmem _ (joins_left (F.edJoin i))).2
        (hmem _ (joins_right (F.edJoin i))).2⟩
    · have hj : G.Joins e (G.endAt e 0) (G.endAt e 1) := .inl ⟨rfl, rfl⟩
      obtain ⟨a0, a1⟩ := hmem _ (joins_left hj)
      obtain ⟨b0, b1⟩ := hmem _ (joins_right hj)
      obtain ⟨i, -, hi⟩ := F.surj _ a0
      obtain ⟨k, -, hk⟩ := F.surj _ b0
      rw [← hi, ← hk] at hj
      have hm : IsMate G w C (r i) (r k) := ⟨F.ne i, F.ne k, e, hc, hj⟩
      refine ⟨i, k, hj, fun h h' ↦ F.not_both h' (F.even_mate h hm), fun h ↦ ?_⟩
      have h1 := (F.odd_or_even (by rw [hk]; exact b1)).resolve_left h
      exact F.odd_mate h1 (mate_symm hm)
  obtain ⟨i, k, hj, h⟩ := hkey
  have h1 := hdiff i k h
  rcases hj with ⟨h2, h4⟩ | ⟨h2, h4⟩ <;> rw [h2, h4]
  · exact h1
  · exact h1.symm

end Repair
end FrankNonStrong
end GraphPuzzles
