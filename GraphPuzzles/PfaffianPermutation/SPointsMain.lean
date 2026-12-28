module

public import GraphPuzzles.PfaffianPermutation.SPointsRow

@[expose] public section

/-!
# Section 4.3: points and formula (4.2)

`distStatement` and `pointsStatement`: the points computed from a state describe the labels of
every arrangement that the state represents, and their keys and parities give the parities of the
distances.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SPoints

open BergeFulkersonPermutation Search

variable {n : ℕ}

section

variable {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}

/-- The entries of `y` for the row `A` describe the label `x`. -/
def DescA (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (s : State) (y : Pt) (x : Fin n) : Prop :=
  DescRow (posA π p) p s.k s.a x y.ka y.ca y.la y.wa y.pa

/-- The entries of `y` for the row `B` describe the label `x`. -/
def DescB (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (s : State) (y : Pt) (x : Fin n) : Prop :=
  DescRow (posB π p) p s.k s.b x y.kb y.cb y.lb y.wb y.pb

theorem dist_a (h : Rep π p γ s) (hn : n % 2 = 1) {y z : Pt} {x x' : Fin n} (hne : x ≠ x')
    (hy : DescA π p s y x) (hz : DescA π p s z x') :
    (y.ka ≠ z.ka → dA y z = off x x' % 2 ∧ (y.ka < z.ka ↔ posA π p x < posA π p x')) ∧
      (y.ka = z.ka → 2 ≤ y.wa ∧ 2 ≤ z.wa) := by
  rw [off_cut (p 0) x x']
  exact (rowA h).dist hn hne hy hz

theorem dist_b (h : Rep π p γ s) (hn : n % 2 = 1) {y z : Pt} {x x' : Fin n} (hne : x ≠ x')
    (hy : DescB π p s y x) (hz : DescB π p s z x') :
    (y.kb ≠ z.kb → dB y z = off (π x) (π x') % 2 ∧ (y.kb < z.kb ↔ posB π p x < posB π p x')) ∧
      (y.kb = z.kb → 2 ≤ y.wb ∧ 2 ≤ z.wb) := by
  rw [off_cut (π (p 0)) (π x) (π x')]
  exact (rowB h).dist hn hne hy hz

end

/-- **Formula (4.2)** for two points. -/
theorem distStatement : DistStatement := by
  intro n π p γ s hn h y z x x' hne hy hz
  have ha := dist_a h hn hne hy.rowA hz.rowA
  have hb := dist_b h hn hne hy.rowB hz.rowB
  exact ⟨ha.1, hb.1, ha.2, hb.2⟩

/-! ### The masks -/

theorem testBit_shift_one (a i : ℕ) : (1 <<< a).testBit i = true ↔ a = i := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

theorem testBit_outMask (y : Pt) (l : List Pt) (i : ℕ) : (outMask y l).testBit i = true ↔
    ∃ z ∈ l, z.lab = i ∧ z.lab ≠ y.lab ∧ dA y z = 1 ∧ dB y z = 1 := by
  induction l with
  | nil => simp [outMask]
  | cons x l ih =>
    unfold outMask
    split_ifs with h <;> simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    · rw [Nat.testBit_or, Bool.or_eq_true, testBit_shift_one, ih, List.exists_mem_cons_iff]
      tauto
    · rw [ih, List.exists_mem_cons_iff]
      tauto

theorem testBit_innMask (y : Pt) (l : List Pt) (i : ℕ) : (innMask y l).testBit i = true ↔
    ∃ z ∈ l, z.lab = i ∧ z.lab ≠ y.lab ∧ dA y z = 0 ∧ dB y z = 0 := by
  induction l with
  | nil => simp [innMask]
  | cons x l ih =>
    unfold innMask
    split_ifs with h <;> simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    · rw [Nat.testBit_or, Bool.or_eq_true, testBit_shift_one, ih, List.exists_mem_cons_iff]
      tauto
    · rw [ih, List.exists_mem_cons_iff]
      tauto

section

variable {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}

/-- The list `ps` contains, for every placed label, a point describing it, and nothing else. -/
structure Base (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (s : State) (ps : List Pt) : Prop where
  all : ∀ i < s.k, ∃ z ∈ ps, z.lab = i
  desc : ∀ z ∈ ps, z.lab < s.k ∧ z.wa = 0 ∧ z.wb = 0 ∧ DescA π p s z (p z.lab) ∧
    DescB π p s z (p z.lab)

/-- The arrows between a point and the placed labels, computed by `withArrows`. -/
theorem desc_withArrows (h : Rep π p γ s) (hn : n % 2 = 1) {ps : List Pt} (hps : Base π p s ps)
    {y : Pt} {x : Fin n}
    (hlab : (y.lab < s.k ∧ p y.lab = x) ∨ (y.lab = s.k ∧ Unplaced p s.k x ∧ y.g = γ x))
    (ha : DescA π p s y x) (hb : DescB π p s y x) : Desc π p γ s (withArrows ps y) x := by
  have hne : ∀ i < s.k, i ≠ y.lab ↔ x ≠ p i := by
    intro i hi
    rcases hlab with ⟨h1, rfl⟩ | ⟨h1, h2, -⟩
    · exact ⟨fun h' e ↦ h' (h.inj _ h1 _ hi e).symm, fun h' e ↦ h' (by rw [e])⟩
    · exact ⟨fun _ e ↦ h2 i hi e.symm, fun _ ↦ by omega⟩
  have hd : ∀ z ∈ ps, x ≠ p z.lab → dA y z = off x (p z.lab) % 2 ∧
      dB y z = off (π x) (π (p z.lab)) % 2 := by
    intro z hz hx
    obtain ⟨-, hwa, hwb, hza, hzb⟩ := hps.desc z hz
    have h1 := dist_a h hn hx ha hza
    have h2 := dist_b h hn hx hb hzb
    exact ⟨(h1.1 fun e ↦ by have := (h1.2 e).2; omega).1,
      (h2.1 fun e ↦ by have := (h2.2 e).2; omega).1⟩
  refine ⟨hlab, ha, hb, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (testBit_outMask y ps i).trans ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl, h1, h2, h3⟩
      have hk := (hps.desc z hz).1
      obtain ⟨e1, e2⟩ := hd z hz ((hne _ hk).1 h1)
      exact ⟨hk, by rw [← e1, h2], by rw [← e2, h3]⟩
    · rintro ⟨hi, harr⟩
      obtain ⟨z, hz, rfl⟩ := hps.all i hi
      have hx : x ≠ p z.lab := fun e ↦ not_arrow_self π x (by rwa [← e] at harr)
      obtain ⟨e1, e2⟩ := hd z hz hx
      exact ⟨z, hz, rfl, (hne _ hi).2 hx, e1.trans harr.1, e2.trans harr.2⟩
  · refine (testBit_innMask y ps i).trans ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl, h1, h2, h3⟩
      have hk := (hps.desc z hz).1
      have hx := (hne _ hk).1 h1
      obtain ⟨e1, e2⟩ := hd z hz hx
      exact ⟨hk, (arrow_rev π hn hx).2 ⟨by rw [← e1, h2], by rw [← e2, h3]⟩⟩
    · rintro ⟨hi, harr⟩
      obtain ⟨z, hz, rfl⟩ := hps.all i hi
      have hx : x ≠ p z.lab := fun e ↦ not_arrow_self π x (by rwa [← e] at harr)
      obtain ⟨e1, e2⟩ := hd z hz hx
      have harr' := (arrow_rev π hn hx).1 harr
      exact ⟨z, hz, rfl, (hne _ hi).2 hx, e1.trans harr'.1, e2.trans harr'.2⟩

theorem base_placedPt (h : Rep π p γ s) : Base π p s ((List.range s.k).map (placedPt s)) := by
  constructor
  · exact fun i hi ↦ ⟨placedPt s i, List.mem_map_of_mem (List.mem_range.2 hi), rfl⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
    have hi' := List.mem_range.1 hi
    exact ⟨hi', rfl, rfl, (rowA h).desc_placed hi' _ _, (rowB h).desc_placed hi' _ _⟩

theorem base_placed (h : Rep π p γ s) : Base π p s (placed s) := by
  have hb := base_placedPt h
  constructor
  · intro i hi
    obtain ⟨z, hz, e⟩ := hb.all i hi
    exact ⟨_, List.mem_map_of_mem hz, e⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact hb.desc y hy

theorem placed_eq (s : State) : placed s = (List.range s.k).map fun i ↦
    withArrows ((List.range s.k).map (placedPt s)) (placedPt s i) := by
  simp only [placed, List.map_map]
  rfl

theorem cands_lab {y : Pt} (hy : y ∈ cands s) : y.lab = s.k := by
  simp only [cands, List.mem_flatMap] at hy
  obtain ⟨u, -, v, -, hy⟩ := hy
  split_ifs at hy
  · simp only [List.mem_flatMap, List.mem_map] at hy
    obtain ⟨_, -, _, -, rfl⟩ := hy
    rfl
  · simp at hy

end

/-- **Section 4.3**: the placed labels and the candidates. -/
theorem pointsStatement : PointsStatement := by
  intro n π p γ s hn h
  constructor
  · refine ⟨_, placed_eq s, fun i hi ↦ ⟨rfl, ?_⟩⟩
    exact desc_withArrows h hn (base_placedPt h) (Or.inl ⟨hi, rfl⟩)
      ((rowA h).desc_placed hi _ _) ((rowB h).desc_placed hi _ _)
  · intro x hx
    obtain ⟨u, hu⟩ := (rowA h).exists_gap hx
    obtain ⟨v, hv⟩ := (rowB h).exists_gap hx
    have hg : γ x = u.g := h.groupA x hx u hu
    have hg' : γ x = v.g := h.groupB x hx v hv
    let y : Pt :=
      { lab := s.k
        ka := 2 * before' (posA π p) p s.k (p u.lab) + 1
        ca := (posA π p (p u.lab) % 2 + (posA π p x - posA π p (p u.lab)) % 2) % 2
        kb := 2 * before' (posB π p) p s.k (p v.lab) + 1
        cb := (posB π p (p v.lab) % 2 + (posB π p x - posB π p (p v.lab)) % 2) % 2
        la := u.lab
        wa := u.w
        pa := (posA π p x - posA π p (p u.lab)) % 2
        lb := v.lab
        wb := v.w
        pb := (posB π p x - posB π p (p v.lab)) % 2
        g := u.g }
    have hy : y ∈ cands s := by
      refine List.mem_flatMap.2
        ⟨_, (rowA h).mem_openGaps hu.1 ((rowA h).gap_width_ne_zero hx hu), List.mem_flatMap.2
        ⟨_, (rowB h).mem_openGaps hv.1 ((rowB h).gap_width_ne_zero hx hv), ?_⟩⟩
      simp only [← hg, ← hg', beq_self_eq_true, ↓reduceIte]
      refine List.mem_flatMap.2 ⟨_, (rowA h).mem_pars hx hu, List.mem_map.2
        ⟨_, (rowB h).mem_pars hx hv, ?_⟩⟩
      simp only [y, hg]
    exact ⟨_, List.mem_map_of_mem hy, desc_withArrows h hn (base_placed h)
      (Or.inr ⟨rfl, hx, hg.symm⟩) ((rowA h).desc_unplaced hx hu) ((rowB h).desc_unplaced hx hv)⟩

end SPoints
end PfaffianPermutation
end GraphPuzzles
