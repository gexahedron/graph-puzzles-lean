module

public import GraphPuzzles.SignedPermutationSnarks.S9FailCount

@[expose] public section

/-!
# Failed tests (Lemma 9.11)

`barrier`: *The components*, *The spoke paths* and the *Conclusion* of the proof, for an arbitrary
good test graph without common blocks. `s9FailedStatement`: Lemma 9.11.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Fail

open TestGraph

variable {ι : Type} [DecidableEq ι] {Θ : TestGraph ι}

/-- Part (e) for one path. -/
theorem altPath {S K : Finset (TV ι)} (hin : ∀ x ∈ S, ∀ y ∈ S, ¬ Θ.Adj x y)
    (hout : ∀ x ∈ Θ.verts, ∀ y ∈ Θ.verts, x ∉ S → y ∉ S → Θ.Adj x y → x ∈ K ∧ y ∈ K)
    {mk : ι → TV ι} {l : List ι} {g g' : Bool} (hv : ∀ i ∈ l, mk i ∈ Θ.verts)
    (hadj : ∀ i i', Consec l i i' → Θ.Adj (mk i) (mk i'))
    (hends : (∀ i, l.head? = some i → (mk i ∈ S ↔ g = true)) ∧
      ∀ i, l.getLast? = some i → (mk i ∈ S ↔ g' = true)) : AltPath mk l S K g g' := by
  refine ⟨fun j i i' h h' ↦ ?_, hends⟩
  have ha := hadj i i' ⟨j, h, h'⟩
  have h1 := hin (mk i)
  have h2 := hout _ (hv i (List.mem_of_getElem? h)) _ (hv i' (List.mem_of_getElem? h'))
  by_cases hi : mk i ∈ S <;> by_cases hi' : mk i' ∈ S
  · exact absurd ha (h1 hi _ hi')
  · exact .inr (by simp [hi, hi'])
  · exact .inr (by simp [hi, hi'])
  · exact .inl (h2 hi hi' ha)

/-- *The components*, *The spoke paths* and *Conclusion*. -/
theorem barrier (hTutte : S9TutteStatement) (hCount : S9CountStatement)
    (hBound : S9CostBoundStatement) (hBig : S9BigCompStatement) (hEven : S9EvenStatement)
    (hG : Θ.Good) (hc : ¬ Θ.Conflict) (hPM : ¬ Θ.HasPM) (hBlock : ¬ Θ.CommonBlock Θ.Q)
    (hSingle : ∀ S ⊆ Θ.verts, Θ.Q ⊆ S → TV.z ∉ S → Θ.zerosIn S + Θ.wIn S ≤ 1 →
      ∃ x ∈ Θ.verts \ S, ∃ y ∈ Θ.verts \ S, Θ.Adj x y) :
    ∃ S K, Θ.Barrier S K := by
  classical
  have hV := hG.toValid
  obtain ⟨hQv, hQc, hQe⟩ := hEven ι Θ hG hc
  obtain ⟨S, hQ, hS, hT, hleaf⟩ := hTutte ι Θ hV hQv hQe hPM
  obtain ⟨hzS, hodd, hsum⟩ := components hCount hBound hG hQc hQ hS hT
  have hsub : ∀ {K}, Θ.IsComp S K → K ⊆ Θ.verts := fun h ↦ h.2.1.trans Finset.sdiff_subset
  have hle : ∀ {K}, Θ.IsComp S K → ex Θ K ≤ ∑ K ∈ Θ.comps S, ex Θ K := fun h ↦
    Finset.single_le_sum (f := ex Θ) (fun _ _ ↦ Nat.zero_le _) ((mem_comps Θ).mpr h)
  have hle2 : ∀ {K L}, Θ.IsComp S K → Θ.IsComp S L → L ≠ K →
      ex Θ K + ex Θ L ≤ ∑ K ∈ Θ.comps S, ex Θ K := by
    intro K L hK hL hne
    rw [← Finset.add_sum_erase _ _ ((mem_comps Θ).mpr hK)]
    exact Nat.add_le_add_left (Finset.single_le_sum (f := ex Θ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hne, (mem_comps Θ).mpr hL⟩)) _
  -- a component with more than one vertex
  have hbig : ∀ K, Θ.IsComp S K → 1 < K.card →
      (∀ x ∈ K, 2 ≤ Θ.degIn K x) ∧ ¬ Θ.ContainsZ K ∧ (∃ i, TV.u i ∈ K) ∧ (∃ i, TV.v i ∈ K) ∧
      Θ.cost K = 4 + ex Θ K ∧ (TV.z ∈ K → Θ.hasZ = true ∧ ¬ Θ.IsComp S {TV.z}) ∧
      (TV.z ∉ K → 2 ≤ ex Θ K) := by
    intro K hK h1
    have hdeg := hleaf K ((mem_comps Θ).mpr hK) (hodd K hK) h1
    have hKz : K ≠ {TV.z} := by rintro rfl; simp at h1
    obtain ⟨h4, h6⟩ := hBound ι Θ hG K (hsub hK) hK.1 hKz
    have hex : Θ.cost K = 4 + ex Θ K := by
      simp only [ex, hKz, ↓reduceIte]; omega
    have hz : TV.z ∈ K → Θ.hasZ = true ∧ ¬ Θ.IsComp S {TV.z} := fun h ↦
      ⟨z_mem.mp (hsub hK h), fun h' ↦
        hKz (comp_eq_of_mem Θ hK h' h (Finset.mem_singleton_self _))⟩
    have hnZ : ¬ Θ.ContainsZ K := by
      intro h
      have h6 := h6 h hc (Finset.disjoint_left.mpr fun x hx hxQ ↦
        (Finset.mem_sdiff.mp (hK.2.1 hx)).2 (hQ hxQ))
      have h7 := hle hK
      simp only [hz h.1, not_false_eq_true, and_self, ↓reduceIte] at hsum
      omega
    obtain ⟨hU, hV', hb⟩ := hBig ι Θ hV S K hK h1 hdeg hnZ
    refine ⟨hdeg, hnZ, hU, hV', hex, hz, fun h ↦ ?_⟩
    have hpar := (hCount ι Θ hV).1 K (hsub hK)
    simp only [h, ↓reduceIte] at hpar
    have hne4 : Θ.cost K ≠ 4 := fun h4 ↦ hBlock (by
      obtain ⟨G, p, q, ℓ, h1, h2, h3, h5, h6, h7⟩ := hb h4 h
      exact ⟨G, p, q, ℓ, h1, h2, h3, h5, h6, fun i hi ↦
        ⟨fun hx ↦ (h7 i hi).1 (hQ hx), fun hx ↦ (h7 i hi).2 (hQ hx)⟩⟩)
    omega
  have hadj2 : ∀ {x y}, x ∈ Θ.verts → y ∈ Θ.verts → x ∉ S → y ∉ S → Θ.Adj x y →
      ∃ L, Θ.IsComp S L ∧ 1 < L.card ∧ x ∈ L ∧ y ∈ L := by
    intro x y hx hy hxS hyS h
    obtain ⟨L, hL, hxL⟩ := exists_comp Θ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hyL := hL.2.2.1 x hxL y (Finset.mem_sdiff.mpr ⟨hy, hyS⟩) h
    exact ⟨L, hL, Finset.one_lt_card.mpr ⟨x, hxL, y, hyL, adj_ne hV h⟩, hxL, hyL⟩
  obtain ⟨K, hK, hK1⟩ : ∃ K, Θ.IsComp S K ∧ 1 < K.card := by
    have h1 : Θ.zerosIn S + Θ.wIn S ≤ 1 := by split_ifs at hsum <;> omega
    obtain ⟨x, hx, y, hy, h⟩ := hSingle S hS hQ hzS h1
    rw [Finset.mem_sdiff] at hx hy
    obtain ⟨L, hL, hL1, -⟩ := hadj2 hx.1 hy.1 hx.2 hy.2 h
    exact ⟨L, hL, hL1⟩
  obtain ⟨hdeg, hnZ, hU, hV', hex, hz, hnz⟩ := hbig K hK hK1
  have hKle := hle hK
  -- the cases (2) and (3)
  have hcases : Θ.zerosIn S + Θ.wIn S = 0 ∧ (TV.z ∈ K → ex Θ K = 0) ∧
      (TV.z ∉ K → ex Θ K = 2 ∧ (Θ.hasZ = true → Θ.IsComp S {TV.z})) := by
    by_cases h : TV.z ∈ K
    · simp only [hz h, not_false_eq_true, and_self, ↓reduceIte] at hsum
      exact ⟨by omega, fun _ ↦ by omega, fun h' ↦ absurd h h'⟩
    · have h2 := hnz h
      by_cases h3 : Θ.hasZ = true ∧ ¬ Θ.IsComp S {TV.z}
      · simp only [h3, not_false_eq_true, and_self, ↓reduceIte] at hsum
        omega
      · simp only [h3, ↓reduceIte] at hsum
        exact ⟨by omega, fun h' ↦ absurd h' h, fun _ ↦ ⟨by omega, fun h4 ↦
          by_contra fun h5 ↦ h3 ⟨h4, h5⟩⟩⟩
  obtain ⟨h0, hcz, hcn⟩ := hcases
  have ha0 : Θ.zerosIn S = 0 := by omega
  have hw0 : Θ.wIn S = 0 := by omega
  have hone : ∀ L, Θ.IsComp S L → 1 < L.card → L = K := by
    intro L hL hL1
    by_contra hne
    obtain ⟨-, -, -, -, -, hz', hnz'⟩ := hbig L hL hL1
    have h2 := hle2 hK hL hne
    by_cases h : TV.z ∈ K
    · simp only [hz h, not_false_eq_true, and_self, ↓reduceIte] at hsum
      have := hnz' fun h' ↦ hne (comp_eq_of_mem Θ hL hK h' h)
      omega
    · obtain ⟨h3, h4⟩ := hcn h
      have h5 : TV.z ∉ L := fun h' ↦ (hz' h').2 (h4 (hz' h').1)
      have := hnz' h5
      split_ifs at hsum <;> omega
  have hin : ∀ x ∈ S, ∀ y ∈ S, ¬ Θ.Adj x y := fun x hx y hy ↦ not_adj_of_wIn hw0 hx hy
  have hout : ∀ x ∈ Θ.verts, ∀ y ∈ Θ.verts, x ∉ S → y ∉ S → Θ.Adj x y → x ∈ K ∧ y ∈ K := by
    intro x hx y hy hxS hyS h
    obtain ⟨L, hL, hL1, h1, h2⟩ := hadj2 hx hy hxS hyS h
    rw [hone L hL hL1] at h1 h2
    exact ⟨h1, h2⟩
  -- membership in `S` alternates along the edges that do not lie in `K`
  have halt : ∀ x ∈ Θ.verts, ∀ y ∈ Θ.verts, Θ.Adj x y → ¬ (x ∈ K ∧ y ∈ K) →
      (x ∈ S ↔ y ∉ S) := by
    intro x hx y hy h hn
    have h1 := hin x
    have h2 := hout x hx y hy
    by_cases hxS : x ∈ S
    · exact ⟨fun _ hyS ↦ h1 hxS y hyS h, fun _ ↦ hxS⟩
    · exact ⟨fun h' ↦ absurd h' hxS, fun hyS ↦ absurd (h2 hxS hyS h) hn⟩
  have hzc : Θ.hasZ = true → TV.z ∉ K → Θ.IsComp S {TV.z} ∧
      (∀ i, Θ.A.head? = some i → TV.u i ∈ S) ∧ ∀ i, Θ.A.getLast? = some i → TV.u i ∈ S := by
    intro hz1 hzK
    have hC := (hcn hzK).2 hz1
    have key : ∀ i, i ∈ Θ.A → (Θ.A.head? = some i ∨ Θ.A.getLast? = some i) → TV.u i ∈ S := by
      intro i hi h
      by_contra hn
      have := hC.2.2.1 TV.z (Finset.mem_singleton_self _) (TV.u i)
        (Finset.mem_sdiff.mpr ⟨u_mem.mpr hi, hn⟩) (.inl (by simp [arcW, hz1, h]))
      simp at this
    exact ⟨hC, fun i h ↦ key i (List.mem_of_head? h) (.inl h),
      fun i h ↦ key i (List.mem_of_getLast? h) (.inr h)⟩
  have hvE : ∀ i ∈ Θ.E, TV.v i ∈ Θ.verts := fun i hi ↦ v_mem.mpr ((mem_EF hV).mpr (.inl hi))
  have hvF : ∀ i ∈ Θ.F, TV.v i ∈ Θ.verts := fun i hi ↦ v_mem.mpr ((mem_EF hV).mpr (.inr hi))
  refine ⟨S, K, ?_⟩
  exact {
    sub := hS
    Q_sub := hQ
    z_notMem := hzS
    zeros := ha0
    inner := hin
    comp := hK
    big := hK1
    odd := hodd K hK
    single := fun L hL hne ↦ by
      have h1 := Finset.card_pos.mpr hL.1
      by_contra h2
      exact hne (hone L hL (by omega))
    deg := hdeg
    hasU := hU
    hasV := hV'
    notZ := hnZ
    cost_z := fun h ↦ by rw [hex, hcz h]
    cost_noz := fun h ↦ by rw [hex, (hcn h).1]
    z_comp := hzc
    spoke := fun i hi hu hv ↦ by
      have hui := u_mem.mpr hi
      have hvi := v_mem.mpr hi
      cases ht : Θ.t i
      · have := halt _ hui _ hvi (.inl (by simp [arcW, hi, ht])) fun h ↦ hu h.1
        simp [this]
      · have hwi := w_mem.mpr ⟨hi, ht⟩
        have h1 := halt _ hui _ hwi (.inl (by simp [arcW, hi, ht])) fun h ↦ hu h.1
        have h2 := halt _ hwi _ hvi (.inl (by simp [arcW, hi, ht])) fun h ↦ hv h.2
        simp [h1, h2]
    altE := altPath hin hout hvE (fun i i' h ↦ .inl (by simp [arcW, h]))
      (endPair_iff (g := Θ.e) (g' := Θ.e') hQ ha0 fun p hp ↦ by simp [ends, hp])
    altF := altPath hin hout hvF (fun i i' h ↦ .inl (by simp [arcW, h]))
      (endPair_iff (g := Θ.f) (g' := Θ.f') hQ ha0 fun p hp ↦ by simp [ends, hp])
    altA := fun hzK ↦ by
      refine altPath hin hout (fun i hi ↦ u_mem.mpr hi) (fun i i' h ↦ .inl (by simp [arcW, h])) ?_
      by_cases hz1 : Θ.hasZ = true
      · obtain ⟨-, h1, h2⟩ := hzc hz1 hzK
        exact ⟨fun i h ↦ by simp [h1 i h, hG.a_true], fun i h ↦ by simp [h2 i h, a'_true hG hz1]⟩
      · exact endPair_iff hQ ha0 fun p hp ↦ by simp [ends, hz1, hp] }

/-- **Lemma 9.11 (f).** -/
theorem two_le_length (hG : Θ.Good) {S K : Finset (TV ι)} (h : Θ.Barrier S K) :
    2 ≤ Θ.E.length := by
  by_contra hlt
  have h1 := List.length_pos_iff.mpr hG.E_ne
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp (show Θ.E.length = 1 by omega)
  have h2 := h.altE.2.1 i (by simp [hi])
  have h3 := h.altE.2.2 i (by simp [hi])
  have h4 := hG.evenE
  rw [h2, Bool.eq_iff_iff.symm] at h3
  rw [hi, h3, List.length_singleton] at h4
  revert h4
  cases Θ.e' <;> decide

/-- The next label is a cyclic neighbour. -/
theorem cycAdj_cycNext {l : List ι} (hl : l.Nodup) (h2 : 2 ≤ l.length) {x : ι} (hx : x ∈ l) :
    Strip.CycAdj l x (cycNext l x) := by
  have hlt : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have he : cycNext l x = l[(l.idxOf x + 1) % l.length] := by
    simp [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hidx : l.idxOf (cycNext l x) = (l.idxOf x + 1) % l.length := by
    rw [he]; exact hl.idxOf_getElem _ hlt
  refine ⟨hx, he ▸ List.getElem_mem hlt, fun hne ↦ ?_, .inl hidx.symm⟩
  rw [← hne] at hidx
  have hx' := List.idxOf_lt_length_iff.mpr hx
  rcases Nat.lt_or_ge (l.idxOf x + 1) l.length with h | h
  · rw [Nat.mod_eq_of_lt h] at hidx
    omega
  · rw [show l.idxOf x + 1 = l.length by omega, Nat.mod_self] at hidx
    omega

/-- The graphs of the tests of `(G, σ)` are good. -/
theorem good_of_isTest (hTest : S9TestGoodStatement) (hInt : S9NoIntervalStatement) (T : Strip ι)
    (h1 : T.H1) (h3 : T.H3) (h4 : T.H4) (h : T.IsTest Θ) : Θ.Good := by
  obtain ⟨hR, hE⟩ := hTest ι T h1.odd h1.five
  rcases h with ⟨d, r, hr, rfl⟩ | ⟨x, hx, h5, rfl⟩
  · exact (hR d r hr.1 hr.2.1).1
  · refine (hE x hx fun hB ↦ ?_).1
    exact (hInt ι T h1 h3 h4 h5).2 _ _
      ⟨cycAdj_cycNext T.nodup (by have := h1.five; unfold Strip.len at this; omega) hx, hB⟩

/-- **Lemma 9.11.** -/
theorem s9FailedStatement (hTutte : S9TutteStatement) (hCount : S9CountStatement)
    (hBound : S9CostBoundStatement) (hBig : S9BigCompStatement) (hBlock : S9NoBlockStatement)
    (hSingle : S9NotAllSingleStatement) (hTest : S9TestGoodStatement) (hEven : S9EvenStatement)
    (hInt : S9NoIntervalStatement) : S9FailedStatement := by
  intro ι _ T Θ h1 h3 h4 hT hc hPM
  have hG := good_of_isTest hTest hInt T h1 h3 h4 hT
  obtain ⟨S, K, h⟩ := barrier hTutte hCount hBound hBig hEven hG hc hPM
    (hBlock ι T Θ h1 h3 h4 hT) (hSingle ι T Θ h1 h3 h4 hT hc)
  exact ⟨S, K, h, fun _ ↦ two_le_length hG h⟩

end S9Fail
end SignedPermutationSnarks
end GraphPuzzles
