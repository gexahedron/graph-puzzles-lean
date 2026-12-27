module

public import GraphPuzzles.RemovableCircuits.ChainLocal

@[expose] public section

/-!
# The chain of the chosen cover

The circuits of the two layers `phaseLayer π s false` and `phaseLayer π s true` form a path from
the circuit at one end of `s` to the circuit at the other.  The circuits of odd index are those of
colour `false`.  The level of a label is the smaller index of the two circuits through its spoke.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Chain

open LoopMultigraph

variable {n : ℕ}

/-- The circuits of the chosen cover with their indices along the path. -/
structure Indexed (π : Equiv.Perm (Fin n)) (s : Fin n) (F : Finset (Finset (PermEdge n)))
    (t : ℕ) (idx : Finset (PermEdge n) → ℕ) : Prop where
  odd : n % 2 = 1
  cover : IsSpokeCover π (some s) F
  layer : ∀ S ∈ F, ∃ c, S ⊆ phaseLayer π s c
  through : ∀ c, ∀ e ∈ phaseLayer π s c, ∃ S ∈ F, e ∈ S ∧ S ⊆ phaseLayer π s c
  two : 2 ≤ t
  bound : ∀ S ∈ F, 1 ≤ idx S ∧ idx S ≤ t
  inj : ∀ S ∈ F, ∀ T ∈ F, idx S = idx T → S = T
  surj : ∀ i, 1 ≤ i → i ≤ t → ∃ S ∈ F, idx S = i
  meet : ∀ S ∈ F, ∀ T ∈ F, (S ≠ T ∧ ∃ j, Sum.inr j ∈ S ∧ Sum.inr j ∈ T) ↔
    (idx S + 1 = idx T ∨ idx T + 1 = idx S)
  left : ∀ S ∈ F, Sum.inl (false, s) ∈ S → idx S = 1
  right : ∀ S ∈ F, Sum.inl (true, π s) ∈ S → idx S = t

namespace Indexed

variable {π : Equiv.Perm (Fin n)} {s : Fin n} {F : Finset (Finset (PermEdge n))}
  {t : ℕ} {idx : Finset (PermEdge n) → ℕ} (h : Indexed π s F t idx)
include h

theorem deg {S : Finset (PermEdge n)} (hS : S ∈ F) {x : Bool × Fin n}
    (hx : Sum.inl x ∈ S ∨ Sum.inl (prv x) ∈ S ∨ Sum.inr (lab π x) ∈ S) :
    (if Sum.inl x ∈ S then 1 else 0) + (if Sum.inl (prv x) ∈ S then 1 else 0) +
      (if Sum.inr (lab π x) ∈ S then 1 else 0) = 2 := by
  obtain ⟨C, rfl⟩ := h.cover.circuit S hS
  rw [← degree_eq]
  exact C.twoRegular x ((mem_support_iff π _ x).mpr hx)

/-- At a vertex that is not an end of `s`, a circuit of the cover contains a rim edge exactly when
it contains the spoke. -/
theorem spoke_iff {S : Finset (PermEdge n)} (hS : S ∈ F) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) :
    Sum.inr (lab π x) ∈ S ↔ Sum.inl x ∈ S ∨ Sum.inl (prv x) ∈ S := by
  obtain ⟨c, hc⟩ := h.layer S hS
  have hd := fun hx ↦ h.deg hS (x := x) hx
  have hb : ¬ (Sum.inl x ∈ S ∧ Sum.inl (prv x) ∈ S) := by
    rintro ⟨h1, h2⟩
    have h1 := (inl_mem π s).mp (hc h1)
    have h2 := (inl_mem π s).mp (hc h2)
    rw [phase_prv π s h.odd hx, h1] at h2
    cases c <;> simp at h2
  by_cases h1 : Sum.inl x ∈ S <;> by_cases h2 : Sum.inl (prv x) ∈ S <;>
    by_cases h3 : Sum.inr (lab π x) ∈ S <;> simp_all

theorem exists_rim {S : Finset (PermEdge n)} (hS : S ∈ F) : ∃ x, Sum.inl x ∈ S := by
  obtain ⟨C, hC⟩ := h.cover.circuit S hS
  obtain ⟨e, he⟩ := C.nonempty
  rw [hC] at he
  rcases e with x | j
  · exact ⟨x, he⟩
  · have hd := h.deg hS (x := (false, j)) (Or.inr (Or.inr he))
    by_cases h1 : Sum.inl (false, j) ∈ S
    · exact ⟨_, h1⟩
    · by_cases h2 : Sum.inl (prv (false, j)) ∈ S
      · exact ⟨_, h2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)] at hd
        split_ifs at hd
        omega

theorem colour_unique {S : Finset (PermEdge n)} (hS : S ∈ F) {c d : Bool}
    (hc : S ⊆ phaseLayer π s c) (hd : S ⊆ phaseLayer π s d) : c = d := by
  obtain ⟨x, hx⟩ := h.exists_rim hS
  exact ((inl_mem π s).mp (hc hx)).symm.trans ((inl_mem π s).mp (hd hx))

theorem ne_s {S : Finset (PermEdge n)} (hS : S ∈ F) {j : Fin n} (hj : Sum.inr j ∈ S) :
    j ≠ s := by
  obtain ⟨c, hc⟩ := h.layer S hS
  exact (inr_mem π s).mp (hc hj)

theorem rim_unique {S T : Finset (PermEdge n)} (hS : S ∈ F) (hT : T ∈ F) {x : Bool × Fin n}
    (h1 : Sum.inl x ∈ S) (h2 : Sum.inl x ∈ T) : S = T :=
  Finset.card_le_one.mp (h.cover.rim x).le S (Finset.mem_filter.mpr ⟨hS, h1⟩) T
    (Finset.mem_filter.mpr ⟨hT, h2⟩)

theorem spoke_unique {S T : Finset (PermEdge n)} (hS : S ∈ F) (hT : T ∈ F) {j : Fin n}
    {c : Bool} (hSc : S ⊆ phaseLayer π s c) (hTc : T ⊆ phaseLayer π s c)
    (h1 : Sum.inr j ∈ S) (h2 : Sum.inr j ∈ T) : S = T := by
  by_contra hne
  have hj := h.ne_s hS h1
  obtain ⟨U, hU, h3, hUc⟩ := h.through (!c) (Sum.inr j) ((inr_mem π s).mpr hj)
  have hd : ∀ W, W ∈ F → W ⊆ phaseLayer π s c → W ≠ U := by
    rintro W hW hWc rfl
    have := h.colour_unique hW hWc hUc
    cases c <;> simp at this
  have hcard : ({S, T, U} : Finset (Finset (PermEdge n))).card = 3 :=
    Finset.card_eq_three.mpr ⟨S, T, U, hne, hd S hS hSc, hd T hT hTc, rfl⟩
  have hle : ({S, T, U} : Finset (Finset (PermEdge n))) ⊆
      F.filter fun S ↦ Sum.inr j ∈ S := by
    intro W hW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl | rfl <;> simp_all
  have := Finset.card_le_card hle
  rw [h.cover.spoke j, hcard] at this
  split_ifs at this <;> omega

/-- The circuits of odd index are those of colour `false`. -/
theorem parity : ∀ i, ∀ S ∈ F, idx S = i + 1 → ∀ c, S ⊆ phaseLayer π s c →
    (c = false ↔ (i + 1) % 2 = 1) := by
  intro i
  induction i with
  | zero =>
    intro S hS hi c hc
    obtain ⟨T, hT, hrT, hTc⟩ := h.through false (Sum.inl (false, s))
      ((inl_mem π s).mpr (phase_root π s (by simp [IsRoot, rootPos])))
    have hST : S = T := h.inj S hS T hT (hi.trans (h.left T hT hrT).symm)
    subst hST
    simp [h.colour_unique hS hc hTc]
  | succ i ih =>
    intro T hT hi d hd
    have hb := (h.bound T hT).2
    obtain ⟨S, hS, hSi⟩ := h.surj (i + 1) (by omega) (by omega)
    obtain ⟨c, hc⟩ := h.layer S hS
    have h1 := ih S hS hSi c hc
    obtain ⟨hne, j, hjS, hjT⟩ := (h.meet S hS T hT).mpr (Or.inl (by omega))
    have hcd : c ≠ d := by
      rintro rfl
      exact hne (h.spoke_unique hS hT hc hd hjS hjT)
    have h2 : (d = false ↔ ¬ c = false) := by
      cases c <;> cases d <;> simp_all
    rw [h2, h1]
    omega

theorem parity' {S : Finset (PermEdge n)} (hS : S ∈ F) {c : Bool}
    (hc : S ⊆ phaseLayer π s c) : c = false ↔ idx S % 2 = 1 := by
  have hb := (h.bound S hS).1
  have := h.parity (idx S - 1) S hS (by omega) c hc
  rwa [Nat.sub_add_cancel hb] at this

/-- The levels: a level `l` of a spoke means that its two circuits have the indices `l` and
`l + 1`; the circuit of colour `c` has the index `circ c l`. -/
theorem exists_level : ∃ lev : Fin n → ℕ, ∀ j, j ≠ s → (1 ≤ lev j ∧ lev j < t) ∧
    ∀ c, ∀ S ∈ F, S ⊆ phaseLayer π s c → Sum.inr j ∈ S → idx S = circ c (lev j) := by
  have key : ∀ j, ∃ l, j ≠ s → (1 ≤ l ∧ l < t) ∧
      ∀ c, ∀ S ∈ F, S ⊆ phaseLayer π s c → Sum.inr j ∈ S → idx S = circ c l := by
    intro j
    by_cases hj : j = s
    · exact ⟨0, fun h' ↦ absurd hj h'⟩
    obtain ⟨S, hS, hjS, hSc⟩ := h.through false (Sum.inr j) ((inr_mem π s).mpr hj)
    obtain ⟨T, hT, hjT, hTc⟩ := h.through true (Sum.inr j) ((inr_mem π s).mpr hj)
    have hne : S ≠ T := by
      rintro rfl
      exact absurd (h.colour_unique hS hSc hTc) (by decide)
    have h1 := (h.meet S hS T hT).mp ⟨hne, j, hjS, hjT⟩
    have p1 : idx S % 2 = 1 := (h.parity' hS hSc).mp rfl
    have p2 : ¬ idx T % 2 = 1 := fun h' ↦ absurd ((h.parity' hT hTc).mpr h') (by decide)
    have b1 := h.bound S hS
    have b2 := h.bound T hT
    refine ⟨min (idx S) (idx T), fun _ ↦ ⟨by omega, ?_⟩⟩
    intro c W hW hWc hjW
    cases c
    · rw [h.spoke_unique hW hS hWc hSc hjW hjS]
      unfold circ
      by_cases hm : min (idx S) (idx T) % 2 = 1
      · simp only [hm]; simp; omega
      · simp only [hm]; simp; omega
    · rw [h.spoke_unique hW hT hWc hTc hjW hjT]
      unfold circ
      by_cases hm : min (idx S) (idx T) % 2 = 1
      · simp only [hm]; simp; omega
      · simp only [hm]; simp; omega
  choose lev hlev using key
  exact ⟨lev, hlev⟩

end Indexed

theorem circ_eq (c : Bool) (l : ℕ) : circ c l = l ∨ circ c l = l + 1 := by
  unfold circ
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem circ_not (c : Bool) (l : ℕ) : circ c l + circ (!c) l = 2 * l + 1 := by
  unfold circ
  by_cases h : l % 2 = 1 <;> cases c <;> simp [h] <;> omega

/-- A circuit of the model display has an even number of spokes. -/
theorem even_spokes {π : Equiv.Perm (Fin n)} (C : (permGraph π).OrdinaryCircuit) :
    Even (Finset.univ.filter fun j : Fin n ↦ Sum.inr j ∈ C.edges).card := by
  have h := Weighted.even_cut C.even (Finset.univ.filter fun v : Bool × Fin n ↦ v.1 = false)
  have he : (C.edges.filter fun e ↦ e ∈ cutEdges (permGraph π)
      (Finset.univ.filter fun v : Bool × Fin n ↦ v.1 = false)) =
      (Finset.univ.filter fun j : Fin n ↦ Sum.inr j ∈ C.edges).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext e
    rcases e with x | j
    · simp [Weighted.mem_cutEdges, permGraph]
    · simp [Weighted.mem_cutEdges, permGraph]
  rwa [he, Finset.card_map] at h

namespace Indexed

variable {π : Equiv.Perm (Fin n)} {s : Fin n} {F : Finset (Finset (PermEdge n))}
  {t : ℕ} {idx : Finset (PermEdge n) → ℕ} (h : Indexed π s F t idx)
include h

theorem isChain : ∃ lev, IsChain π s t lev := by
  obtain ⟨lev, hlev⟩ := h.exists_level
  have hnr : ∀ {x}, ¬ IsRoot π s x → lab π x ≠ s := fun {x} hx ↦ mt (isRoot_iff π s x).mpr hx
  -- the circuit of colour `c` at a vertex
  have hM : ∀ (c : Bool) (x : Bool × Fin n), ¬ IsRoot π s x → ∃ S ∈ F,
      S ⊆ phaseLayer π s c ∧ Sum.inr (lab π x) ∈ S ∧ idx S = circ c (lev (lab π x)) ∧
      (phase π s x = c → Sum.inl x ∈ S) ∧ (phase π s x ≠ c → Sum.inl (prv x) ∈ S) := by
    intro c x hx
    obtain ⟨S, hS, hjS, hSc⟩ := h.through c (Sum.inr (lab π x)) ((inr_mem π s).mpr (hnr hx))
    refine ⟨S, hS, hSc, hjS, (hlev _ (hnr hx)).2 c S hS hSc hjS, fun hp ↦ ?_, fun hp ↦ ?_⟩
    · rcases (h.spoke_iff hS hx).mp hjS with h1 | h1
      · exact h1
      · have := (inl_mem π s).mp (hSc h1)
        rw [phase_prv π s h.odd hx, hp] at this
        cases c <;> simp at this
    · rcases (h.spoke_iff hS hx).mp hjS with h1 | h1
      · exact absurd ((inl_mem π s).mp (hSc h1)) hp
      · exact h1
  -- the index of a circuit through a rim edge at a vertex
  have hI : ∀ (S) (_ : S ∈ F) (c : Bool) (_ : S ⊆ phaseLayer π s c) (x : Bool × Fin n),
      ¬ IsRoot π s x → Sum.inl x ∈ S ∨ Sum.inl (prv x) ∈ S →
      idx S = circ c (lev (lab π x)) := fun S hS c hc x hx hm ↦
    (hlev _ (hnr hx)).2 c S hS hc ((h.spoke_iff hS hx).mpr hm)
  -- the circuits at the ends of `s`
  have hn1 : n ≠ 1 := by
    rintro rfl
    obtain ⟨S, hS, hi⟩ := h.surj 1 le_rfl (by have := h.two; omega)
    obtain ⟨T, hT, hj⟩ := h.surj 2 (by omega) h.two
    obtain ⟨-, j, hj, -⟩ := (h.meet S hS T hT).mpr (Or.inl (by omega))
    exact h.ne_s hS hj (Subsingleton.elim _ _)
  have hne : ∀ i : Fin n, finRotate n i ≠ i := by
    intro i hi
    have h1 := offset_next i i
    have := i.isLt
    rw [hi, offset_self, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hroot : ∀ x, IsRoot π s x → ∃ S ∈ F, S ⊆ phaseLayer π s false ∧ Sum.inl x ∈ S ∧
      ¬ IsRoot π s (nxt x) ∧ ¬ IsRoot π s (prv x) ∧
      idx S = circ false (lev (lab π (nxt x))) ∧ idx S = circ false (lev (lab π (prv x))) := by
    intro x hx
    obtain ⟨S, hS, hxS, hc⟩ := h.through false (Sum.inl x)
      ((inl_mem π s).mpr (phase_root π s hx))
    have h1 : ¬ IsRoot π s (nxt x) := fun h' ↦ hne x.2 (h'.trans hx.symm)
    have h2 : ¬ IsRoot π s (prv x) := fun h' ↦ by
      have h3 : (prv x).2 = x.2 := h'.trans hx.symm
      apply hne (prv x).2
      rw [h3]
      nth_rewrite 1 [← h3]
      exact Equiv.apply_symm_apply _ _
    have hd := h.deg hS (x := x) (Or.inl hxS)
    have hsp : Sum.inr (lab π x) ∉ S := fun h' ↦ h.ne_s hS h' ((isRoot_iff π s x).mp hx)
    have hpS : Sum.inl (prv x) ∈ S := by
      by_contra h'
      simp [hxS, hsp, h'] at hd
    exact ⟨S, hS, hc, hxS, h1, h2, hI S hS _ hc _ h1 (Or.inr (by simpa using hxS)),
      hI S hS _ hc _ h2 (Or.inl hpS)⟩
  have hodd : t % 2 = 1 := by
    obtain ⟨S, hS, hc, hxS, -⟩ := hroot (true, π s) (by simp [IsRoot, rootPos])
    rw [← h.right S hS hxS]
    exact (h.parity' hS hc).mp rfl
  have hsmall : ∀ l, 1 ≤ l → l < t → ∃ j, j ≠ s ∧ lev j = l := by
    intro l h1 h2
    obtain ⟨S, hS, hSi⟩ := h.surj l h1 h2.le
    obtain ⟨T, hT, hTi⟩ := h.surj (l + 1) (by omega) h2
    obtain ⟨hST, j, hjS, hjT⟩ := (h.meet S hS T hT).mpr (Or.inl (by omega))
    have hj := h.ne_s hS hjS
    obtain ⟨c, hc⟩ := h.layer S hS
    obtain ⟨d, hd⟩ := h.layer T hT
    have hcd : d = !c := by
      have : c ≠ d := by
        rintro rfl
        exact hST (h.spoke_unique hS hT hc hd hjS hjT)
      cases c <;> cases d <;> simp_all
    subst hcd
    have e1 := (hlev j hj).2 _ S hS hc hjS
    have e2 := (hlev j hj).2 _ T hT hd hjT
    have := circ_not c (lev j)
    exact ⟨j, hj, by omega⟩
  -- the number of labels of each level
  have hcount : ∀ m, 1 ≤ m → m ≤ t →
      ((Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = m).card +
        (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = m - 1).card) % 2 = 0 := by
    intro m h1 h2
    obtain ⟨S, hS, hSi⟩ := h.surj m h1 h2
    obtain ⟨c, hc⟩ := h.layer S hS
    obtain ⟨C, hC⟩ := h.cover.circuit S hS
    have he := even_spokes C
    rw [hC] at he
    have hp := h.parity' hS hc
    have hset : (Finset.univ.filter fun j : Fin n ↦ Sum.inr j ∈ S) =
        (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = m) ∪
          (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = m - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hj
        have hjs := h.ne_s hS hj
        have e1 := (hlev j hjs).2 c S hS hc hj
        rcases circ_eq c (lev j) with h' | h'
        · exact Or.inl ⟨hjs, by omega⟩
        · exact Or.inr ⟨hjs, by omega⟩
      · intro hj
        have hjs : j ≠ s := by rcases hj with h' | h' <;> exact h'.1
        have hl : lev j = m ∨ lev j = m - 1 := by rcases hj with h' | h' <;> simp [h'.2]
        obtain ⟨T, hT, hjT, hTc⟩ := h.through c (Sum.inr j) ((inr_mem π s).mpr hjs)
        have e1 := (hlev j hjs).2 c T hT hTc hjT
        have hpT := h.parity' hT hTc
        have hTS : idx T = idx S := by
          have h3 : idx T % 2 = 1 ↔ idx S % 2 = 1 := hpT.symm.trans hp
          have h4 := (hlev j hjs).1
          rcases circ_eq c (lev j) with h' | h' <;> omega
        rwa [← h.inj T hT S hS hTS]
    rw [hset, Finset.card_union_of_disjoint, Nat.even_iff] at he
    · exact he
    · rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      omega
  have hzero : ∀ l, l = 0 ∨ t ≤ l →
      (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = l).card = 0 := by
    intro l hl
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨hj, rfl⟩
    have := (hlev j hj).1
    omega
  have heven : ∀ l, (Finset.univ.filter fun j ↦ j ≠ s ∧ lev j = l).card % 2 = 0 := by
    intro l
    induction l with
    | zero => rw [hzero 0 (Or.inl rfl)]
    | succ l ih =>
      by_cases hl : l + 1 < t
      · have := hcount (l + 1) (by omega) hl.le
        rw [Nat.add_sub_cancel] at this
        omega
      · rw [hzero _ (Or.inr (by omega))]
  refine ⟨lev, hodd, by have := h.two; omega, fun j hj ↦ (hlev j hj).1, hsmall, heven,
    ?_, ?_, ?_, ?_⟩
  · intro c x hx hy
    obtain ⟨S, hS, hc, -, hSi, hp, hq⟩ := hM c x hx
    rw [← hSi]
    by_cases hph : phase π s x = c
    · rw [rimNext_pos π s hph] at hy ⊢
      exact (hI S hS c hc _ hy (Or.inr (by simpa using hp hph))).symm
    · rw [rimNext_neg π s hph] at hy ⊢
      exact (hI S hS c hc _ hy (Or.inl (hq hph))).symm
  · obtain ⟨S, hS, hc, hxS, h1, h2, e1, e2⟩ := hroot (false, s) (by simp [IsRoot, rootPos])
    have hi := h.left S hS hxS
    have r1 := (hlev _ (hnr h1)).1
    have r2 := (hlev _ (hnr h2)).1
    rw [rot_one, rot_neg_one]
    change lev (lab π (nxt (false, s))) = 1 ∧ lev (lab π (prv (false, s))) = 1
    rcases circ_eq false (lev (lab π (nxt (false, s)))) with h' | h' <;>
      rcases circ_eq false (lev (lab π (prv (false, s)))) with h'' | h'' <;> omega
  · obtain ⟨S, hS, hc, hxS, h1, h2, e1, e2⟩ := hroot (true, π s) (by simp [IsRoot, rootPos])
    have hi := h.right S hS hxS
    have r1 := (hlev _ (hnr h1)).1
    have r2 := (hlev _ (hnr h2)).1
    rw [rot_one, rot_neg_one]
    change lev (lab π (nxt (true, π s))) = t - 1 ∧ lev (lab π (prv (true, π s))) = t - 1
    rcases circ_eq false (lev (lab π (nxt (true, π s)))) with h' | h' <;>
      rcases circ_eq false (lev (lab π (prv (true, π s)))) with h'' | h'' <;> omega
  · intro c x y hx hy hxy
    obtain ⟨S, hS, hc, hxS, hSi, -⟩ := hM c x hx
    obtain ⟨T, hT, -, hyT, hTi, -⟩ := hM c y hy
    have hST : S = T := h.inj S hS T hT (by rw [hSi, hTi, hxy])
    subst hST
    obtain ⟨C, rfl⟩ := h.cover.circuit S hS
    have hw := Weighted.circuit_const C
      (fun w ↦ Relation.ReflTransGen (LayerAdj π s c) x w) (fun e he ↦ by
        have ha := layerAdj_ends π s (hc he)
        exact propext ⟨fun h' ↦ h'.tail ha, fun h' ↦ h'.tail (layerAdj_symm π s c ha)⟩)
      ((mem_support_iff π _ x).mpr (Or.inr (Or.inr hxS)))
      ((mem_support_iff π _ y).mpr (Or.inr (Or.inr hyT)))
    exact hw.mp Relation.ReflTransGen.refl

end Indexed

/-- The chain of the chosen cover of a display without a removable circuit. -/
theorem chainStatement : LayerCoverStatement → PathStatement → ChainStatement := by
  intro hL hP n π s hn h5 hr
  obtain ⟨F, hF, h1, h2⟩ := hL n π (some s) _ (layerCover π s hn)
  obtain ⟨t, idx, ht, hb, hi, hs, hm, hl, hrr⟩ := hP n π s F (by omega) hr hF
  refine ⟨t, Indexed.isChain (F := F) (idx := idx)
    ⟨hn, hF, ?_, ?_, ht, hb, hi, hs, hm, hl, hrr⟩⟩
  · intro S hS
    obtain ⟨H, hH, hSH, -⟩ := h1 S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl
    · exact ⟨_, hSH⟩
    · exact ⟨_, hSH⟩
  · intro c
    exact h2 _ (by cases c <;> simp)

end Chain
end RemovableCircuits
end GraphPuzzles
