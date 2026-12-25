module

public import GraphPuzzles.Planarity.PermCycles

@[expose] public section

/-!
# Two sets of positions on a cycle

Let `PX`, `PY` be nonempty sets of positions on a cycle of length `N` (given as `N`-periodic
predicates on `ℕ`).  Then either they alternate (`y, x, y, x` at four distinct positions), or
they share three positions, or `PY` lies in a closed arc `[a, b]` between two consecutive
positions of `PX` (Diestel, *Graph Theory*, proof of Lemma 4.4.3: "either `y` has three
neighbours in common with `x`, or `y` has two neighbours separated by neighbours of `x`, or all
neighbours of `y` lie on a segment between two consecutive neighbours of `x`").
-/

namespace GraphPuzzles.Planarity

open Classical in
theorem position_trichotomy {N : ℕ} (hN : 0 < N) (PX PY : ℕ → Prop)
    (hPX : ∀ p, PX (p + N) ↔ PX p) (hPY : ∀ p, PY (p + N) ↔ PY p) (hx : ∃ p, PX p)
    (hy : ∃ p, PY p) :
    (∃ p₁ p₂ p₃ p₄, p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ p₄ < p₁ + N ∧
      PY p₁ ∧ PX p₂ ∧ PY p₃ ∧ PX p₄) ∨
    (∃ q₁ q₂ q₃, q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₁ + N ∧
      (PX q₁ ∧ PY q₁) ∧ (PX q₂ ∧ PY q₂) ∧ (PX q₃ ∧ PY q₃)) ∨
    (∃ a b, a < b ∧ b ≤ a + N ∧ PX a ∧ PX b ∧ (∀ p, a < p → p < b → ¬ PX p) ∧
      ∀ q, a ≤ q → q < a + N → PY q → q ≤ b) := by
  have shiftX : ∀ n p, PX p → PX (p + N * n) := by
    intro n p hp
    induction n with
    | zero => simpa using hp
    | succ n ih => rw [Nat.mul_succ, ← add_assoc]; exact (hPX _).mpr ih
  have shiftY : ∀ n p, PY p ↔ PY (p + N * n) := by
    intro n p
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, ← add_assoc, hPY]; exact ih
  have downY : ∀ p, N ≤ p → (PY p ↔ PY (p - N)) := by
    intro p hp
    have := hPY (p - N)
    rwa [Nat.sub_add_cancel hp] at this
  by_cases hI : ∃ q, PY q ∧ ¬ PX q
  · -- a position of `y` only
    obtain ⟨q₀, hq₀Y, hq₀X⟩ := hI
    obtain ⟨a₀, ha₀⟩ := hx
    set q := q₀ + N * a₀ with hq
    have hqY : PY q := (shiftY a₀ q₀).mp hq₀Y
    have hqX : ¬ PX q := by
      intro h
      apply hq₀X
      have key : ∀ n p, PX (p + N * n) → PX p := by
        intro n p hp
        induction n with
        | zero => simpa using hp
        | succ n ih => rw [Nat.mul_succ, ← add_assoc] at hp; exact ih ((hPX _).mp hp)
      exact key a₀ q₀ h
    have ha₀q : a₀ ≤ q := by
      have : a₀ ≤ N * a₀ := Nat.le_mul_of_pos_left a₀ hN
      omega
    set l := Nat.findGreatest PX q with hl
    have hlX : PX l := Nat.findGreatest_spec ha₀q ha₀
    have hlq : l < q := lt_of_le_of_ne (Nat.findGreatest_le q) (fun h ↦ hqX (h ▸ hlX))
    have hlmax : ∀ p, l < p → p ≤ q → ¬ PX p := fun p h1 h2 ↦ Nat.findGreatest_is_greatest h1 h2
    have hlN : q < l + N := by
      by_contra hc
      exact hlmax (l + N) (by omega) (by omega) ((hPX l).mpr hlX)
    have hex : ∃ p, q < p ∧ PX p := ⟨l + N, hlN, (hPX l).mpr hlX⟩
    set r := Nat.find hex with hr
    have hrq : q < r := (Nat.find_spec hex).1
    have hrX : PX r := (Nat.find_spec hex).2
    have hrmin : ∀ p, q < p → p < r → ¬ PX p := fun p h1 h2 hp ↦ Nat.find_min hex h2 ⟨h1, hp⟩
    have hrl : r ≤ l + N := Nat.find_min' hex ⟨hlN, (hPX l).mpr hlX⟩
    by_cases hout : ∃ q', r < q' ∧ q' < l + N ∧ PY q'
    · obtain ⟨q', h1, h2, h3⟩ := hout
      exact Or.inl ⟨q, r, q', l + N, hrq, h1, h2, by omega, hqY, hrX, h3, (hPX l).mpr hlX⟩
    · refine Or.inr (Or.inr ⟨l, r, by omega, hrl, hlX, hrX, fun p h1 h2 ↦ ?_, fun q' h1 h2 h3 ↦ ?_⟩)
      · by_cases hpq : p ≤ q
        · exact hlmax p h1 hpq
        · exact hrmin p (by omega) h2
      · by_contra hc
        exact hout ⟨q', by omega, h2, h3⟩
  · -- every position of `y` is a position of `x`
    push Not at hI
    obtain ⟨q, hqY⟩ := hy
    have hqX := hI q hqY
    by_cases h2 : ∃ q'', q < q'' ∧ q'' < q + N ∧ PY q''
    · set q'' := Nat.find h2 with hq''
      have hq''1 : q < q'' := (Nat.find_spec h2).1
      have hq''2 : q'' < q + N := (Nat.find_spec h2).2.1
      have hq''Y : PY q'' := (Nat.find_spec h2).2.2
      have hq''min : ∀ p, q < p → p < q'' → ¬ PY p :=
        fun p h1 h2' hp ↦ Nat.find_min h2 h2' ⟨h1, by omega, hp⟩
      by_cases h3 : ∃ q₃, q'' < q₃ ∧ q₃ < q + N ∧ PY q₃
      · obtain ⟨q₃, h31, h32, h33⟩ := h3
        exact Or.inr (Or.inl ⟨q, q'', q₃, hq''1, h31, h32, ⟨hqX, hqY⟩, ⟨hI _ hq''Y, hq''Y⟩,
          ⟨hI _ h33, h33⟩⟩)
      · push Not at h3
        -- the positions of `y` in `[q, q + N)` are `q` and `q''`
        have hYwin : ∀ q', q ≤ q' → q' < q + N → PY q' → q' = q ∨ q' = q'' := by
          intro q' h1 h2' h3'
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact Or.inl h.symm
          · right
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hq''min q' h hlt h3'
            · exact h3 q' hgt h2' h3'
        by_cases h4 : ∃ x', q < x' ∧ x' < q'' ∧ PX x'
        · obtain ⟨x', h41, h42, h43⟩ := h4
          by_cases h5 : ∃ x'', q'' < x'' ∧ x'' < q + N ∧ PX x''
          · obtain ⟨x'', h51, h52, h53⟩ := h5
            exact Or.inl ⟨q, x', q'', x'', h41, h42, h51, h52, hqY, h43, hq''Y, h53⟩
          · push Not at h5
            refine Or.inr (Or.inr ⟨q'', q + N, hq''2, by omega, hI _ hq''Y, (hPX q).mpr hqX,
              fun p h1 h2' ↦ h5 p h1 h2', fun q' h1 h2' h3' ↦ ?_⟩)
            by_cases hq'N : q' < q + N
            · rcases hYwin q' (by omega) hq'N h3' with h | h <;> omega
            · have hd := (downY q' (by omega)).mp h3'
              rcases hYwin (q' - N) (by omega) (by omega) hd with h | h <;> omega
        · push Not at h4
          refine Or.inr (Or.inr ⟨q, q'', hq''1, by omega, hqX, hI _ hq''Y,
            fun p h1 h2' ↦ h4 p h1 h2', fun q' h1 h2' h3' ↦ ?_⟩)
          rcases hYwin q' h1 h2' h3' with h | h <;> omega
    · push Not at h2
      have hex : ∃ p, q < p ∧ PX p := ⟨q + N, by omega, (hPX q).mpr hqX⟩
      refine Or.inr (Or.inr ⟨q, Nat.find hex, (Nat.find_spec hex).1,
        Nat.find_min' hex ⟨by omega, (hPX q).mpr hqX⟩, hqX, (Nat.find_spec hex).2,
        fun p h1 h2' hp ↦ Nat.find_min hex h2' ⟨h1, hp⟩, fun q' h1 h2' h3' ↦ ?_⟩)
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [← h]; exact le_of_lt (Nat.find_spec hex).1
      · exact absurd h3' (h2 q' h h2')

end GraphPuzzles.Planarity
