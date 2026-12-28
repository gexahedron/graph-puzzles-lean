module

public import GraphPuzzles.PfaffianPermutation.SCandGraph

@[expose] public section

/-!
# The tests (T1)–(T3)

`candStatement`: no candidate that describes a label of the arrangement is discarded by one of the
tests (T1), (T2), (T3) of Section 4.3 of *Graph Puzzles IV.8*.
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SCand

open Search BergeFulkersonPermutation

variable {n : ℕ}

/-- One row: the placed labels read from the unplaced label `x`. Here `ρ` is the row (`1` or `π`),
`m` is half the key of `x`, rounded down. -/
theorem row_turn (ρ : Fin n → Fin n) (p : ℕ → Fin n) (k : ℕ)
    (l : List Gap) (x : Fin n) (hx : Unplaced p k x)
    (hc : RowCore (fun z ↦ off (ρ (p 0)) (ρ z)) p k l) (q c la w d : ℕ)
    (hd : DescRow (fun z ↦ off (ρ (p 0)) (ρ z)) p k l x q c la w d) :
    (turn (q / 2) (l.map Gap.lab)).Perm (List.range k) ∧
      (turn (q / 2) (l.map Gap.lab)).Pairwise
        fun i j ↦ off (ρ x) (ρ (p i)) < off (ρ x) (ρ (p j)) := by
  have hq : q + 1 = 2 * before' (fun z ↦ off (ρ (p 0)) (ρ z)) p k x := by
    rcases hd.2 with ⟨⟨i, hi, e⟩, -⟩ | ⟨-, h, -⟩
    · exact absurd e (hx i hi)
    · exact h
  refine turn_sorted n (fun i ↦ off (ρ (p 0)) (ρ (p i))) (fun i ↦ off (ρ x) (ρ (p i)))
    (off (ρ (p 0)) (ρ x)) k (q / 2) _ hc.2.1 (rowFits_sorted n _ l hc.2.2)
    (fun i _ ↦ Fifteen.off_lt _ _) (fun i _ ↦ off_cut _ _ _) ?_ (Fifteen.off_lt _ _)
  have : before' (fun z ↦ off (ρ (p 0)) (ρ z)) p k x = ((Finset.range k).filter fun i ↦
    off (ρ (p 0)) (ρ (p i)) < off (ρ (p 0)) (ρ x)).card := rfl
  omega

/-- The keys of an unplaced and of a placed label are distinct. -/
theorem key_ne {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {r : List Gap} {x z : Fin n}
    {q c l w d q' c' l' w' d' : ℕ} (hx : Unplaced p k x) (hz : ∃ i < k, p i = z)
    (h : DescRow f p k r x q c l w d) (h' : DescRow f p k r z q' c' l' w' d') : q ≠ q' := by
  rcases h.2 with ⟨⟨i, hi, e⟩, -⟩ | ⟨-, h1, -⟩
  · exact absurd e (hx i hi)
  rcases h'.2 with ⟨-, h2, -⟩ | ⟨hu, -⟩
  · omega
  · obtain ⟨i, hi, e⟩ := hz
    exact absurd e (hu i hi)

/-- **Section 4.3, (T1)–(T3).** No candidate that describes a label is discarded. -/
theorem candStatement (hP : Search.PointsStatement) (hD : Search.DistStatement)
    (hG : Search.GroupStatement) : Search.CandStatement := by
  intro n tri π p γ s hn hsign htri hrep x hx
  obtain ⟨⟨P, hpl, hPd⟩, hc⟩ := hP n π p γ s hn hrep
  obtain ⟨y, hy, hd⟩ := hc x hx
  refine ⟨y, ?_, hd⟩
  have hylab : y.lab = s.k := by
    rcases hd.lab with ⟨h1, h2⟩ | ⟨h, -⟩
    · exact absurd h2 (hx _ h1)
    · exact h
  have hlab : ∀ i < s.k, (P i).lab = i := fun i hi ↦ (hPd i hi).1
  have hne : ∀ i < s.k, x ≠ p i := fun i hi e ↦ hx i hi e.symm
  -- the agreement graph
  have hadj : Adj π p P s.k y x := by
    refine ⟨hrep.inj, hx, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      simp only [Search.adj, Bool.or_eq_true, hlab i hi, (hPd j hj).2.out, (hPd j hj).2.inn, hi, true_and]
      rw [agree_iff hn]; exact or_comm
    · intro i hi
      simp only [Search.adj, Bool.or_eq_true, hlab i hi, hd.out, hd.inn, hi, true_and]
      rw [agree_iff hn]; exact or_comm
    · intro i hi
      rw [← Bool.not_eq_true]
      simp [Search.adj, hylab, (hPd i hi).2.out, (hPd i hi).2.inn]
    · rw [← Bool.not_eq_true]
      simp [Search.adj, hylab, hd.out, hd.inn]
  -- the rows
  have hdA : ∀ i < s.k, dA y (P i) = off x (p i) % 2 := fun i hi ↦
    ((hD n π p γ s hn hrep y (P i) x (p i) (hne i hi) hd (hPd i hi).2).1
      (key_ne hx ⟨i, hi, rfl⟩ hd.rowA (hPd i hi).2.rowA)).1
  have hdB : ∀ i < s.k, dB y (P i) = off (π x) (π (p i)) % 2 := fun i hi ↦
    ((hD n π p γ s hn hrep y (P i) x (p i) (hne i hi) hd (hPd i hi).2).2.1
      (key_ne hx ⟨i, hi, rfl⟩ hd.rowB (hPd i hi).2.rowB)).1
  obtain ⟨pA, sA⟩ := row_turn id p s.k s.a x hx hrep.coreA _ _ _ _ _ hd.rowA
  obtain ⟨pB, sB⟩ := row_turn π p s.k s.b x hx hrep.coreB _ _ _ _ _ hd.rowB
  have hoA : inOrder (placed s) s.a = (s.a.map Gap.lab).map P := by
    rw [hpl]
    exact inOrder_eq s.k P hlab s.a fun u hu ↦
      List.mem_range.1 (hrep.coreA.2.1.mem_iff.1 (List.mem_map_of_mem hu))
  have hoB : inOrder (placed s) s.b = (s.b.map Gap.lab).map P := by
    rw [hpl]
    exact inOrder_eq s.k P hlab s.b fun u hu ↦
      List.mem_range.1 (hrep.coreB.2.1.mem_iff.1 (List.mem_map_of_mem hu))
  have hkn : s.k < n := by
    have h1 : ((Finset.range s.k).image p).card = s.k := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj e
      exact hrep.inj i (by simpa using hi) j (by simpa using hj) e
    have h2 : (Finset.range s.k).image p ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro e
      have := e ▸ Finset.mem_univ x
      simp only [Finset.mem_image, Finset.mem_range] at this
      obtain ⟨i, hi, e⟩ := this
      exact hx i hi e
    have := Finset.card_lt_card h2
    rwa [h1, Finset.card_univ, Fintype.card_fin] at this
  unfold goodCands
  simp only [List.mem_filter]
  refine ⟨hy, ?_⟩
  unfold candOK
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true,
    ← Bool.not_eq_true]
  constructor
  · -- (T1)
    intro h
    unfold testOne at h
    rw [List.any_eq_true] at h
    obtain ⟨u, hu, h⟩ := h
    rw [hpl, List.mem_map] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, bne_iff_ne, hlab i hi] at h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h.2
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact noDirectedTriangle n π hn hsign ⟨x, p i, p j, ((hd.out i).1 h.1).2,
      (((hPd i hi).2.out j).1 hj.1).2, ((hd.inn j).1 hj.2).2⟩
  · -- (T2) and (T3)
    intro h
    rw [hoA, hoB, map_turn P, map_turn P, List.map_map, List.map_map] at h
    have eA : (turn (y.ka / 2) (s.a.map Gap.lab)).map ((fun q ↦ (q, dA y q)) ∘ P)
        = (turn (y.ka / 2) (s.a.map Gap.lab)).map fun i ↦ (P i, off x (p i) % 2) :=
      List.map_congr_left fun i hi ↦ by
        simp only [Function.comp, hdA i (List.mem_range.1 (pA.mem_iff.1 hi))]
    have eB : (turn (y.kb / 2) (s.b.map Gap.lab)).map ((fun q ↦ (q.lab, dB y q)) ∘ P)
        = (turn (y.kb / 2) (s.b.map Gap.lab)).map fun i ↦ (i, off (π x) (π (p i)) % 2) :=
      List.map_congr_left fun i hi ↦ by
        have := List.mem_range.1 (pB.mem_iff.1 hi)
        simp only [Function.comp, hdB i this, hlab i this]
    rw [eA, eB] at h
    obtain ⟨M, m1, m2, m3, m4⟩ := someSup_spec _ P _ _ 1 [y] (by omega) h
    have hMk : ∀ i ∈ M, i < s.k := fun i hi ↦ List.mem_range.1 (pA.mem_iff.1 (m1.subset hi))
    have hMd : M.Nodup := m1.nodup (pA.nodup_iff.2 List.nodup_range)
    rw [← List.map_reverse] at m4
    unfold supTest at m4
    rw [Bool.and_eq_true] at m4
    obtain ⟨m4, m5⟩ := m4
    have hRk : ∀ i ∈ M.reverse, i < s.k := fun i hi ↦ hMk i (List.mem_reverse.1 hi)
    have hRd : M.reverse.Nodup := List.nodup_reverse.2 hMd
    -- the row `A`
    have hxM : x ∉ M.map p := by
      intro hm
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hm
      exact hx i (hMk i hi) e
    have hA := altRow_insert hn x (M.map p) (by rw [List.length_map]; omega) hxM
      (by rw [List.pairwise_map]; exact sA.sublist m1) (by rw [List.map_map]; exact m2)
    have hS : labs p x M.reverse = insert x (M.map p).toFinset := by
      unfold labs
      rw [List.map_reverse, List.toFinset_reverse]
    rw [← hS, List.length_map] at hA
    -- the row `B`
    have m6 := alternates_spec _ _ _ _ m5
    set N := (turn (y.kb / 2) (s.b.map Gap.lab)).filter
      fun i ↦ (mask (M.reverse.map P ++ [y])).testBit i with hN
    have hNs : N.Sublist (turn (y.kb / 2) (s.b.map Gap.lab)) := List.filter_sublist
    have hNM : ∀ i, i ∈ N ↔ i ∈ M := by
      intro i
      rw [hN, List.mem_filter, testBit_mask, pB.mem_iff, List.mem_range]
      constructor
      · rintro ⟨hi, u, hu, e⟩
        simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hu
        rcases hu with ⟨j, hj, rfl⟩ | rfl
        · rw [hlab j (hMk j hj)] at e
          exact e ▸ hj
        · omega
      · intro hi
        refine ⟨hMk i hi, P i, ?_, hlab i (hMk i hi)⟩
        simp only [List.mem_append, List.mem_map, List.mem_reverse]
        exact Or.inl ⟨i, hi, rfl⟩
    have hNp : N.Perm M := (List.perm_ext_iff_of_nodup
      (hNs.nodup (pB.nodup_iff.2 List.nodup_range)) hMd).2 hNM
    have hxN : π x ∉ N.map fun i ↦ π (p i) := by
      intro hm
      obtain ⟨i, hi, e⟩ := List.mem_map.1 hm
      exact hx i (hMk i ((hNM i).1 hi)) (π.injective e)
    have hB := altRow_insert hn (π x) (N.map fun i ↦ π (p i))
      (by rw [List.length_map, hNp.length_eq]; omega) hxN
      (by rw [List.pairwise_map]; exact sB.sublist hNs) (by rw [List.map_map]; exact m6)
    have hSB : (labs p x M.reverse).image π = insert (π x) (N.map fun i ↦ π (p i)).toFinset := by
      rw [hS]
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, List.mem_toFinset, List.mem_map, hNM]
      constructor
      · rintro ⟨a, rfl | ⟨i, hi, rfl⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, hi, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨p i, Or.inr ⟨i, hi, rfl⟩, rfl⟩
    have hsup : IsSupport π (labs p x M.reverse) := by
      refine ⟨by rw [hA.2]; omega, hA.1, ?_⟩
      rw [hSB]; exact hB.1
    rw [Bool.or_eq_true] at m4
    rcases m4 with h1 | h1
    · -- (T2)
      have h2 := (oddEdges_spec hn hadj _ hRk hRd).1 h1
      have h3 := (agreementSign n π hn _ hsup).1 (hsign _ hsup)
      omega
    · -- (T3)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_append,
        List.length_map, List.length_reverse, List.length_singleton] at h1
      obtain ⟨⟨h1, h2⟩, h3⟩ := h1
      refine htri h1 _ hsup (fun e ↦ ?_) (hasTri_spec hadj _ hRk h3)
      have hc := hA.2
      rw [e, Finset.card_univ, Fintype.card_fin] at hc
      have hle : M.length ≤ s.k := by
        have := m1.length_le
        rwa [pA.length_eq, List.length_range] at this
      have hg := (hG n π p γ s hrep).2
      rcases h2 with h2 | h2 <;> omega

end SCand
end PfaffianPermutation
end GraphPuzzles
