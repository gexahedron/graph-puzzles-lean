module

public import GraphPuzzles.PfaffianPermutation.SCoverView

@[expose] public section

/-!
# Covered arrows in the search (b)

`patternStatement` and `sweepStatement` of Section 4.3 of *Graph Puzzles IV.8*: a five-label
support that covers the arrow between a root and a label gives an accepted choice, so the test for
one root loses nothing.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SCover

open BergeFulkersonPermutation Search

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {p : ℕ → Fin n} {γ : Fin n → ℕ} {s : State}

/-- **Section 4.3, the four patterns.** -/
theorem patternStatement : Search.PatternStatement := patterns_read

theorem patterns_facts : ∀ P ∈ patterns, (P.2 = 1 ∨ P.2 = 3) ∧ (∀ i < 5, P.1.getD i 0 < 5) ∧
    ∀ i < 5, ∀ j < 5, P.1.getD i 0 = P.1.getD j 0 → i = j := by
  decide

theorem dread {rev : Bool} {r a b : Fin n} {u v : ℕ} (hu : u < 5) (hv : v < 5)
    (ha : D rev r a % 2 = u % 2) (hb : D rev r b % 2 = v % 2) (hn : n % 2 = 1)
    (h1 : u < v → D rev r a < D rev r b) (h2 : v < u → D rev r b < D rev r a)
    (h : (v + 5 - u) % 5 % 2 = 1) : D rev a b % 2 = 1 := by
  have := D_lt rev r a
  rw [D_root rev r]
  rcases lt_trichotomy u v with h' | h' | h'
  · have := h1 h'
    split_ifs <;> omega
  · omega
  · have := h2 h'
    split_ifs <;> omega

/-- A pattern read from the root, with a point for every label. -/
structure Reading (π : Equiv.Perm (Fin n)) (p : ℕ → Fin n) (γ : Fin n → ℕ) (s : State)
    (rev : Bool) (r : Fin n) (P : List ℕ × ℕ) (g : ℕ → Fin n) (y : ℕ → Pt) : Prop where
  mem : P ∈ patterns
  root : g 0 = r
  reads : ReadsPattern (D rev r) (fun z ↦ D rev (π r) (π z)) P.1 g
  desc : ∀ j, 0 < j → j < 5 → Desc π p γ s (y j) (g j)

section

variable (hD : DistStatement) {t : Pt} {r : Fin n} (R : Root π p γ s t r) {rev : Bool}
  {P : List ℕ × ℕ} {g : ℕ → Fin n} {y : ℕ → Pt} (H : Reading π p γ s rev r P g y)
include H

theorem Reading.ne {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j) : g i ≠ g j := by
  intro e
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := H.reads.1 i j h hj
    rw [e] at this
    exact lt_irrefl _ this
  · have := H.reads.1 j i h hi
    rw [e] at this
    exact lt_irrefl _ this

theorem Reading.arrow (hn : n % 2 = 1) {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (h : patArrow P.1 i j = true) : DArrow π rev (g i) (g j) := by
  obtain ⟨-, hlt, -⟩ := patterns_facts P H.mem
  obtain ⟨h1, h2, h3, h4⟩ := H.reads
  simp only [patArrow, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨dread hi hj (h2 i hi) (h2 j hj) hn (fun l ↦ h1 i j l hj) (fun l ↦ h1 j i l hi) h.1.2,
    dread (hlt i hi) (hlt j hj) (h4 i hi) (h4 j hj) hn (h3 i hi j hj) (h3 j hj i hi) h.2⟩

include hD R

theorem Reading.roleOK {j : ℕ} (h0 : 0 < j) (hj : j < 5) :
    roleOK P.1 j (view s.k rev t (y j)) = true := by
  have hne : g j ≠ r := by
    rw [← H.root]
    exact H.ne hj (by omega) (by omega)
  have h := view_parity hD R rev hne (H.desc j h0 hj)
  simp only [Search.roleOK, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h.1.trans (H.reads.2.1 j hj), h.2.trans (H.reads.2.2.2 j hj)⟩

theorem Reading.compat (hs : SignRule π) {i j : ℕ} (hi0 : 0 < i) (hi : i < 5) (hj0 : 0 < j)
    (hj : j < 5) (hij : i ≠ j) :
    compat P.1 i j (view s.k rev t (y i)) (view s.k rev t (y j)) = true := by
  have hir : g i ≠ r := by
    rw [← H.root]
    exact H.ne hi (by omega) (by omega)
  have hjr : g j ≠ r := by
    rw [← H.root]
    exact H.ne hj (by omega) (by omega)
  obtain ⟨-, -, hinj⟩ := patterns_facts P H.mem
  have b1 := fun tie ↦ view_before hD R rev hir hjr (H.ne hi hj hij) (H.desc i hi0 hi)
    (H.desc j hj0 hj) tie
  have b2 := fun tie ↦ view_before hD R rev hjr hir (H.ne hj hi hij.symm) (H.desc j hj0 hj)
    (H.desc i hi0 hi) tie
  simp only [Search.compat, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · split_ifs with h
    · exact (b1 _).1 (H.reads.1 i j h hj) (.inl rfl)
    · exact (b2 _).1 (H.reads.1 j i (by omega) hi) (.inr rfl)
  · split_ifs with h
    · exact (b1 _).2 (H.reads.2.2.1 i hi j hj h) (.inl rfl)
    · have : P.1.getD i 0 ≠ P.1.getD j 0 := fun e ↦ hij (hinj i hi j hj e)
      exact (b2 _).2 (H.reads.2.2.1 j hj i hi (by omega)) (.inr rfl)
  · rw [or_iff_not_imp_left, Bool.not_eq_false]
    intro h
    exact view_mask R.odd hs rev t (H.desc i hi0 hi) (H.desc j hj0 hj) (H.arrow R.odd hi hj h)
  · rw [or_iff_not_imp_left, Bool.not_eq_false]
    intro h
    exact view_mask R.odd hs rev t (H.desc j hj0 hj) (H.desc i hi0 hi) (H.arrow R.odd hj hi h)

theorem Reading.choice (hs : SignRule π) {vs : List View} {e i j l : ℕ}
    (he : 0 < e ∧ e < 5) (hi : 0 < i ∧ i < 5) (hj : 0 < j ∧ j < 5) (hl : 0 < l ∧ l < 5)
    (hei : e ≠ i) (hej : e ≠ j) (hel : e ≠ l) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hvs : ∀ j, 0 < j → j < 5 → view s.k rev t (y j) ∈ vs) :
    choice P.1 e i j l vs (view s.k rev t (y e)) = true := by
  have c {a b : ℕ} (ha : 0 < a ∧ a < 5) (hb : 0 < b ∧ b < 5) (hab : a ≠ b) :=
    H.compat hD R hs ha.1 ha.2 hb.1 hb.2 hab
  have o {a : ℕ} (ha : 0 < a ∧ a < 5) := H.roleOK hD R ha.1 ha.2
  simp only [Search.choice, List.any_eq_true, List.mem_filter, Bool.and_eq_true]
  exact ⟨_, ⟨hvs i hi.1 hi.2, o hi, c he hi hei⟩, _, ⟨hvs j hj.1 hj.2, ⟨o hj, c he hj hej⟩,
    c hi hj hij⟩, _, hvs l hl.1 hl.2, ⟨⟨o hl, c he hl hel⟩, c hi hl hil⟩, c hj hl hjl⟩

theorem Reading.covered (hs : SignRule π) {vs : List View}
    (hvs : ∀ j, 0 < j → j < 5 → view s.k rev t (y j) ∈ vs) :
    covered vs (view s.k rev t (y P.2)) = true := by
  simp only [Search.covered, List.any_eq_true]
  refine ⟨P, H.mem, ?_⟩
  rcases (patterns_facts P H.mem).1 with h | h
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    apply H.choice hD R hs <;> first | exact hvs | decide
  · simp only [h, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply H.choice hD R hs <;> first | exact hvs | decide

end

/-- An arrow at the root has an accepted choice. -/
theorem head_covered (hD : DistStatement) (hPat : PatternStatement) (hs : SignRule π)
    (hcov : AllCovered π) {t : Pt} {r : Fin n} (R : Root π p γ s t r) (rev : Bool) {l : List Pt}
    (hl : ∀ x, x ≠ r → ∃ y ∈ l, Desc π p γ s y x) {z : Pt} (hz : z ∈ l) {x : Fin n} (hx : x ≠ r)
    (hzx : Desc π p γ s z x) (ha : (view s.k rev t z).da = 1) (hb : (view s.k rev t z).db = 1) :
    covered (l.map (view s.k rev t)) (view s.k rev t z) = true := by
  have hpar := view_parity hD R rev hx hzx
  have harr : DArrow π rev r x := ⟨hpar.1 ▸ ha, hpar.2 ▸ hb⟩
  have hex : ∃ P ∈ patterns, ∃ g : ℕ → Fin n, g 0 = r ∧ g P.2 = x ∧
      ReadsPattern (D rev r) (fun z ↦ D rev (π r) (π z)) P.1 g := by
    cases rev
    · exact (hPat n π R.odd hs r x harr (hcov _ _ harr)).1
    · exact (hPat n π R.odd hs x r harr (hcov _ _ harr)).2
  obtain ⟨P, hP, g, g0, gx, hr⟩ := hex
  have hne : ∀ j, 0 < j → j < 5 → g j ≠ r := by
    intro j h0 hj e
    have := hr.1 0 j h0 hj
    rw [e, g0] at this
    exact lt_irrefl _ this
  have hy : ∀ j, ∃ w, 0 < j → j < 5 →
      w ∈ l ∧ Desc π p γ s w (g j) ∧ (j = P.2 → w = z) := by
    intro j
    by_cases hj : 0 < j ∧ j < 5
    · by_cases e : j = P.2
      · subst e
        exact ⟨z, fun _ _ ↦ ⟨hz, gx ▸ hzx, fun _ ↦ rfl⟩⟩
      · obtain ⟨w, hw, hd⟩ := hl _ (hne j hj.1 hj.2)
        exact ⟨w, fun _ _ ↦ ⟨hw, hd, fun h ↦ absurd h e⟩⟩
    · exact ⟨z, fun h h' ↦ absurd ⟨h, h'⟩ hj⟩
  choose y hy using hy
  have H : Reading π p γ s rev r P g y := ⟨hP, g0, hr, fun j h0 hj ↦ (hy j h0 hj).2.1⟩
  have h := H.covered hD R hs (vs := l.map (view s.k rev t))
    fun j h0 hj ↦ List.mem_map_of_mem (hy j h0 hj).1
  have hP2 : 0 < P.2 ∧ P.2 < 5 := by
    have := (patterns_facts P hP).1
    omega
  rwa [(hy P.2 hP2.1 hP2.2).2.2 rfl] at h

/-- **Section 4.3, covered arrows.** -/
theorem sweepStatement (hP : Search.PointsStatement) (hD : Search.DistStatement)
    (hPat : Search.PatternStatement) : Search.SweepStatement := by
  intro n π p γ s hn hs hcov hrep ys hys t ht rev
  obtain ⟨⟨P, hPs, hPd⟩, -⟩ := hP n π p γ s hn hrep
  have hlen : (placed s).length = s.k := by rw [hPs, List.length_map, List.length_range]
  rw [hPs] at ht
  obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.1 ht
  rw [List.mem_range] at hi₀
  have R : Root π p γ s (P i₀) (p i₀) := ⟨hn, hrep, (hPd i₀ hi₀).2,
    width_zero hi₀ (hPd i₀ hi₀).2.rowA, width_zero hi₀ (hPd i₀ hi₀).2.rowB⟩
  let l := (placed s).filter (fun x ↦ x.lab != (P i₀).lab) ++ ys
  have hmem : ∀ i < s.k, i ≠ i₀ → P i ∈ l := by
    intro i hi hne
    refine List.mem_append_left _ (List.mem_filter.2 ⟨?_, ?_⟩)
    · rw [hPs]
      exact List.mem_map_of_mem (List.mem_range.2 hi)
    · rw [(hPd i hi).1, (hPd i₀ hi₀).1]
      simpa using hne
  have hl : ∀ x, x ≠ p i₀ → ∃ y ∈ l, Desc π p γ s y x := by
    intro x hx
    by_cases h : Unplaced p s.k x
    · obtain ⟨y, hy, hd⟩ := hys.2 x h
      exact ⟨y, List.mem_append_right _ hy, hd⟩
    · simp only [Unplaced, not_forall, not_not] at h
      obtain ⟨i, hi, rfl⟩ := h
      exact ⟨P i, hmem i hi fun e ↦ hx (by rw [e]), (hPd i hi).2⟩
  have key := fun {z} (hz : z ∈ l) {x} hx hd ha hb ↦
    head_covered hD hPat hs hcov R rev hl (z := z) hz (x := x) hx hd ha hb
  let vs := l.map (view s.k rev (P i₀))
  let hs' := vs.filter fun x ↦ x.da == 1 && x.db == 1
  have hno : (!rev && hs'.any (fun h ↦ h.pt.lab != s.k && !covered vs h)) = false := by
    rw [Bool.and_eq_false_iff]
    right
    rw [List.any_eq_false]
    intro h hh hc
    obtain ⟨hv, hab⟩ := List.mem_filter.1 hh
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    rw [Bool.and_eq_true, view_pt] at hc
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hab
    rcases List.mem_append.1 hz with h' | h'
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 h'
      rw [hPs] at h1
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h1
      rw [List.mem_range] at hi
      rw [(hPd i hi).1, (hPd i₀ hi₀).1] at h2
      have hne : p i ≠ p i₀ := fun e ↦ by
        simp [hrep.inj i hi i₀ hi₀ e] at h2
      have := key hz hne (hPd i hi).2 hab.1 hab.2
      simp [vs, this] at hc
    · simp [hys.1 z h'] at hc
  refine ⟨(vs.filter fun h ↦ h.pt.lab == s.k &&
    (!(h.da == 1 && h.db == 1) || covered vs h)).map View.pt, ?_, ?_, ?_⟩
  · unfold sweepOne
    simp only [hlen]
    change (if (!rev && hs'.any (fun h ↦ h.pt.lab != s.k && !covered vs h)) = true then none
      else _) = _
    rw [hno]
    rfl
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
    have := (List.mem_filter.1 hv).2
    rw [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  · intro x hx
    obtain ⟨y, hy, hd⟩ := hys.2 x hx
    have hyl : y ∈ l := List.mem_append_right _ hy
    refine ⟨y, List.mem_map.2 ⟨view s.k rev (P i₀) y, List.mem_filter.2
      ⟨List.mem_map_of_mem hyl, ?_⟩, view_pt _ _ _ _⟩, hd⟩
    rw [Bool.and_eq_true, view_pt, beq_iff_eq]
    refine ⟨hys.1 y hy, ?_⟩
    rw [Bool.or_eq_true, or_iff_not_imp_left]
    intro h
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
    exact key hyl (fun e ↦ hx i₀ hi₀ e.symm) hd h.1 h.2

end SCover
end PfaffianPermutation
end GraphPuzzles
