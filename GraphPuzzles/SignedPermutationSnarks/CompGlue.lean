module

public import GraphPuzzles.SignedPermutationSnarks.CompBlock

@[expose] public section

/-!
# Lemma 5.2, assembling the matching

The matching of `H(T, t) - Q` is put together from matchings of the pieces and from the row
edges between different pieces.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Comp

variable {ι : Type} [DecidableEq ι]

open Classical in
/-- The assembly. -/
theorem hasPM_of_pieces (T T' : Strip ι) (t : ι → Bool) (P : ι → Finset ι) (pA pB : ι → ℕ)
    (HA : Pieces T.α T'.α P pA) (HB : Pieces T.β T'.β P pB) {c c' e e' : Bool}
    {LA LB : ℕ → Prop} (hA : RowMatch T'.α.length c c' LA) (hB : RowMatch T'.β.length e e' LB)
    (hloc : ∀ i ∈ T'.α, LocPM T t (P i) (pA i) (pB i) (BQ (P i).card (pA i) (pB i)
      (decide (Pre c LA (T'.rkA i))) (decide (Post T'.α.length c' LA (T'.rkA i)))
      (decide (Pre e LB (T'.rkB i))) (decide (Post T'.β.length e' LB (T'.rkB i))))) :
    T.HasPM t (T.endSet c c' e e') := by
  have hββ : T.β.length = T.len := beta_length T
  have hmem : ∀ i, i ∈ T'.α ↔ i ∈ T'.β := fun i ↦ T'.perm.mem_iff
  obtain ⟨gA, hgA⟩ := exists_rowEdges HA hA
  obtain ⟨gB, hgB⟩ := exists_rowEdges HB hB
  let QL : Set (MV ι) := {x | match x with
    | .u j => Loc T'.α P pA c c' LA j
    | .v k => Loc T'.β P pB e e' LB k
    | .w _ => False}
  let R : ι → Set (MV ι) := fun i ↦ Reg t (P i) (pA i) (pB i)
  -- the pieces have disjoint vertex sets
  have huniq : ∀ i ∈ T'.α, ∀ i' ∈ T'.α, ∀ x, x ∈ R i → x ∈ R i' → i = i' := by
    rintro i hi i' hi' (j | k | x) hx hx'
    · exact HA.piece_unique hi hi' hx.1 hx.2 hx'.1 hx'.2
    · exact HB.piece_unique ((hmem _).mp hi) ((hmem _).mp hi') hx.1 hx.2 hx'.1 hx'.2
    · exact HA.disj i hi i' hi' x hx.1 hx'.1
  -- the sets `Q_J`
  have hQ : ∀ i ∈ T'.α, ∀ x ∈ R i, x ∈ QL ↔ x ∈ BQ (P i).card (pA i) (pB i)
      (decide (Pre c LA (T'.rkA i))) (decide (Post T'.α.length c' LA (T'.rkA i)))
      (decide (Pre e LB (T'.rkB i))) (decide (Post T'.β.length e' LB (T'.rkB i))) := by
    rintro i hi (j | k | x) hx
    · constructor
      · rintro ⟨i', hi', h⟩
        have hpos : 0 < (P i').card := Finset.card_pos.mpr ⟨i', HA.self i' hi'⟩
        have : i = i' := by
          rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
            exact HA.piece_unique hi hi' hx.1 hx.2 (by omega) (by omega)
        subst this
        exact h.imp (fun h ↦ ⟨decide_eq_true h.1, h.2⟩) (fun h ↦ ⟨decide_eq_true h.1, h.2⟩)
      · intro h
        exact ⟨i, hi, Or.imp (fun h ↦ ⟨of_decide_eq_true h.1, h.2⟩)
          (fun h ↦ ⟨of_decide_eq_true h.1, h.2⟩) h⟩
    · constructor
      · rintro ⟨i', hi', h⟩
        have hpos : 0 < (P i').card := Finset.card_pos.mpr ⟨i', HB.self i' hi'⟩
        have : i = i' := by
          rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
            exact HB.piece_unique ((hmem _).mp hi) hi' hx.1 hx.2 (by omega) (by omega)
        subst this
        exact h.imp (fun h ↦ ⟨decide_eq_true h.1, h.2⟩) (fun h ↦ ⟨decide_eq_true h.1, h.2⟩)
      · intro h
        exact ⟨i, (hmem _).mp hi, Or.imp (fun h ↦ ⟨of_decide_eq_true h.1, h.2⟩)
          (fun h ↦ ⟨of_decide_eq_true h.1, h.2⟩) h⟩
    · exact Iff.rfl
  -- the pieces cover `H(T, t)`
  have hcov : ∀ x ∈ T.mverts t, ∃ i ∈ T'.α, x ∈ R i := by
    rintro (j | k | x) hx
    · obtain ⟨i, hi, h⟩ := HA.exists_piece (j := j) hx
      exact ⟨i, hi, h⟩
    · obtain ⟨i, hi, h⟩ := HB.exists_piece (j := k) (hββ ▸ hx)
      exact ⟨i, (hmem _).mpr hi, h⟩
    · obtain ⟨i, hi, h⟩ := HA.cover x hx.1
      exact ⟨i, hi, h, hx.2⟩
  have hsub : ∀ i ∈ T'.α, ∀ x ∈ R i, x ∈ T.mverts t := by
    rintro i hi (j | k | x) hx
    · exact lt_of_lt_of_le hx.2 (HA.le i hi)
    · exact lt_of_lt_of_le hx.2 (hββ ▸ HB.le i ((hmem _).mp hi))
    · refine ⟨?_, hx.2⟩
      by_contra hc
      -- a label of a piece is a label of `T`: compare the sizes
      have hsz : (P i).card ≤ ((P i).filter (· ∈ T.α)).card := by
        have hinj : (Finset.Ico (pA i) (pA i + (P i).card)).card ≤
            ((P i).filter (· ∈ T.α)).card := by
          refine Finset.card_le_card_of_surjOn (fun x ↦ T.α.idxOf x) ?_
          intro j hj
          have hj := Finset.mem_Ico.mp (Finset.mem_coe.mp hj)
          have hjl : j < T.α.length := lt_of_lt_of_le hj.2 (HA.le i hi)
          have hjm := List.getElem_mem hjl
          have hidx : T.α.idxOf T.α[j] = j := T.nodup.idxOf_getElem j hjl
          refine ⟨T.α[j], ?_, hidx⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨(HA.int i hi _ hjm).mpr (by rw [hidx]; exact hj), hjm⟩
        simpa using hinj
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (· ∈ T.α) (P i)) hsz
      have hxP : x ∈ P i := hx.1
      rw [← heq] at hxP
      exact hc (Finset.mem_filter.mp hxP).2
  have hendA : ∀ j, MV.u j ∈ T.endSet c c' e e' ↔ EndQ T.α.length c c' j := by
    intro j
    simp [Strip.endSet, EndQ, Strip.len]
  have hendB : ∀ j, MV.v j ∈ T.endSet c c' e e' ↔ EndQ T.β.length e e' j := by
    intro j
    simp [Strip.endSet, EndQ, hββ]
  have hendQ : ∀ x ∈ T.mverts t, x ∈ T.endSet c c' e e' → x ∈ QL := by
    rintro (j | k | x) hx hq
    · exact loc_of_endQ HA hA.two hx ((hendA j).mp hq)
    · exact loc_of_endQ HB hB.two (hββ ▸ hx) ((hendB k).mp hq)
    · simp [Strip.endSet] at hq
  have hne : Nonempty (MV ι → MV ι) := ⟨id⟩
  choose! f hf using hloc
  let G : MV ι → MV ι := fun x ↦ match x with
    | .u j => .u (gA j)
    | .v k => .v (gB k)
    | .w i => .w i
  let F : MV ι → MV ι := fun x ↦
    if x ∈ QL then G x else if h : ∃ i ∈ T'.α, x ∈ R i then f h.choose x else x
  have hFQ : ∀ x ∈ QL, F x = G x := fun x hx ↦ by simp only [F, hx, ↓reduceIte]
  have hFR : ∀ i ∈ T'.α, ∀ x ∈ R i, x ∉ QL → F x = f i x := by
    intro i hi x hx hq
    have h : ∃ i ∈ T'.α, x ∈ R i := ⟨i, hi, hx⟩
    have : h.choose = i := huniq _ h.choose_spec.1 i hi x h.choose_spec.2 hx
    simp only [F, hq, ↓reduceIte, h, ↓reduceDIte, this]
  refine ⟨F, fun x hx ↦ ?_⟩
  by_cases hq : x ∈ QL
  · obtain ⟨hx1, hx2⟩ := hx
    rw [hFQ x hq]
    rcases x with j | k | x
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hgA j hx1 hq (fun h ↦ hx2 ((hendA j).mpr h))
      refine ⟨⟨h1, fun h ↦ h4 ((hendA _).mp h)⟩, ?_, ?_⟩
      · change T.MAdj t (.u j) (.u (gA j))
        have h1' : gA j < T.len := h1
        have hx1' : j < T.len := hx1
        rcases h2 with h2 | h2
        · rw [h2]; exact .inl (.rowA j (by omega))
        · have := Strip.MArc.rowA (T := T) (t := t) (gA j) (by omega)
          rw [← h2] at this
          exact .inr this
      · rw [hFQ _ (show MV.u (gA j) ∈ QL from h3)]
        exact congrArg MV.u h5
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hgB k (hββ ▸ hx1) hq (fun h ↦ hx2 ((hendB k).mpr h))
      refine ⟨⟨show gB k < T.len from hββ ▸ h1, fun h ↦ h4 ((hendB _).mp h)⟩, ?_, ?_⟩
      · change T.MAdj t (.v k) (.v (gB k))
        have h1' : gB k < T.len := hββ ▸ h1
        have hx1' : k < T.len := hx1
        rcases h2 with h2 | h2
        · rw [h2]; exact .inl (.rowB k (by omega))
        · have := Strip.MArc.rowB (T := T) (t := t) (gB k) (by omega)
          rw [← h2] at this
          exact .inr this
      · rw [hFQ _ (show MV.v (gB k) ∈ QL from h3)]
        exact congrArg MV.v h5
    · exact hq.elim
  · obtain ⟨i, hi, hxi⟩ := hcov x hx.1
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf i hi x ⟨hxi, fun h ↦ hq ((hQ i hi x hxi).mpr h)⟩
    have h2' : f i x ∉ QL := fun h ↦ h2 ((hQ i hi _ h1).mp h)
    rw [hFR i hi x hxi hq]
    refine ⟨⟨hsub i hi _ h1, fun h ↦ h2' (hendQ _ (hsub i hi _ h1) h)⟩, h3, ?_⟩
    rw [hFR i hi _ h1 h2']
    exact h4

omit [DecidableEq ι] in
/-- The row edges of a matching `f` along one row `k 0, …, k (n - 1)`; `tgt r` is the neighbour
of `k r` on the spoke path. -/
theorem rowMatch_of {n : ℕ} {c c' : Bool} (hn : 2 ≤ n) (k : ℕ → MV ι)
    (hk : ∀ r s, k r = k s → r = s) (Q : Set (MV ι)) (f : MV ι → MV ι) (tgt : ℕ → MV ι)
    (h0 : k 0 ∈ Q ↔ c = true) (h1 : k (n - 1) ∈ Q ↔ c' = true)
    (hQ : ∀ r, k r ∈ Q → (r = 0 ∧ c = true) ∨ (r = n - 1 ∧ c' = true))
    (hf : ∀ r < n, k r ∉ Q → f (k r) ∉ Q ∧ f (f (k r)) = k r)
    (ht : ∀ r s, k r ≠ tgt s)
    (hN : ∀ r < n, k r ∉ Q → (r + 1 < n ∧ f (k r) = k (r + 1)) ∨
      (∃ s, r = s + 1 ∧ f (k r) = k s) ∨ f (k r) = tgt r) :
    ∃ L : ℕ → Prop, RowMatch n c c' L ∧
      ∀ r < n, (Pre c L r ∨ Post n c' L r) ↔ ¬ (k r ∉ Q ∧ f (k r) = tgt r) := by
  refine ⟨fun r ↦ r + 1 < n ∧ k r ∉ Q ∧ f (k r) = k (r + 1),
    ⟨hn, fun r h ↦ h.1, ?_, ?_, ?_⟩, ?_⟩
  · rintro r ⟨h2, h3, h4⟩ ⟨h5, h6, h7⟩
    have := (hf r (by omega) h3).2
    rw [h4, h7] at this
    have := hk _ _ this
    omega
  · rintro ⟨h2, h3, h4⟩
    exact Bool.eq_false_iff.mpr fun h ↦ h3 (h0.mpr h)
  · rintro r ⟨h2, h3, h4⟩ h5
    have := (hf r (by omega) h3).1
    rw [h4, show r + 1 = n - 1 by omega] at this
    exact Bool.eq_false_iff.mpr fun h ↦ this (h1.mpr h)
  · intro r hr
    constructor
    · rintro ((⟨rfl, hc⟩ | ⟨s, rfl, h2, h3, h4⟩) | (⟨h2, hc⟩ | ⟨h2, h3, h4⟩)) ⟨h5, h6⟩
      · exact h5 (h0.mpr hc)
      · have := (hf s (by omega) h3).2
        rw [h4, h6] at this
        exact ht _ _ this.symm
      · exact h5 (by rw [show r = n - 1 by omega]; exact h1.mpr hc)
      · rw [h4] at h6
        exact ht _ _ h6
    · intro h
      by_cases hq : k r ∈ Q
      · rcases hQ r hq with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact .inl (.inl ⟨h2, h3⟩)
        · exact .inr (.inl ⟨by omega, h3⟩)
      · rcases hN r hr hq with h2 | ⟨s, rfl, h2⟩ | h2
        · exact .inr (.inr ⟨h2.1, hq, h2.2⟩)
        · have h3 := hf (s + 1) hr hq
          rw [h2] at h3
          exact .inl (.inr ⟨s, rfl, by omega, h3.1, h3.2⟩)
        · exact absurd ⟨hq, h2⟩ h

end Comp
end SignedPermutationSnarks
end GraphPuzzles
