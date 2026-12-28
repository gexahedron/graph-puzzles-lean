module

public import GraphPuzzles.FrankPermutation.FrankStatementsJoint
public import GraphPuzzles.BergeFulkersonPermutation.CoverDegree
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# An admissible signed pair of the reduced graph extends (Lemma 13.6)

If the extended pair is not admissible, there is a cyclic cut with four edges, all of weight one
in `F + 2U`, which separates the two holes. It does not split the block, so its trace on the
reduced graph `H` is a cut whose edges come from edges of the cut of `G` with the same weights:
the total weight is at most four. The two directional weights differ by two and are at least
two, so that the total weight is at least six.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace JExtend

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness SixFlow BergeFulkersonPermutation

/-- The two directional weights add up to the weight of the cut. -/
theorem outWeight_add {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : LoopMultigraph V E) (w : E → ℤ) (X : Finset V) :
    outWeight G w X + outWeight G w Xᶜ = ∑ e ∈ Finset.univ.filter (Crosses G X), |w e| := by
  rw [Finset.sum_filter]
  unfold outWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h : max (w e) 0 + max (-w e) 0 = |w e| := by
    rcases le_total 0 (w e) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by omega)]; omega
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by omega)]; omega
  by_cases h0 : G.endAt e 0 ∈ X <;> by_cases h1 : G.endAt e 1 ∈ X <;>
    simp [Crosses, h0, h1]
  omega

variable {k m : ℕ} {π : Equiv.Perm (Fin (k + m))} {ρ : Equiv.Perm (Fin k)}

theorem lab_lift (h : Reduces π ρ) (v : Bool × Fin k) :
    lab π (liftV m v) = Fin.castAdd m (lab ρ v) := by
  obtain ⟨b, i⟩ := v
  cases b
  · rfl
  · change π.symm (Fin.castAdd m i) = Fin.castAdd m (ρ.symm i)
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]

theorem lab_block (h : Reduces π ρ) (b : Bool) (p : Fin (k + m)) (hp : k ≤ p.val) :
    k ≤ (lab π (b, p)).val := by
  cases b
  · exact hp
  · change k ≤ (π.symm p).val
    by_contra hlt
    push Not at hlt
    have e : π.symm p = Fin.castAdd m ⟨_, hlt⟩ := Fin.ext rfl
    rw [Equiv.symm_apply_eq, h] at e
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd] at this
    have := (ρ ⟨_, hlt⟩).isLt
    omega

theorem liftV_injective : Function.Injective (liftV (k := k) m) := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  simpa [liftV] using h

/-- The edge of `H` to which an edge of `G` belongs; the edges at the block go to the caps. -/
def proj (hk : 0 < k) : PEdge (k + m) → PEdge k
  | .inl (b, i) => .inl (b, ⟨min i.val (k - 1), by omega⟩)
  | .inr i => .inr ⟨min i.val (k - 1), by omega⟩

/-- Every edge of the trace of the cut comes from an edge of the cut with the same value. -/
theorem lift_cross (h : Reduces π ρ) (hk : 0 < k) (hm : 0 < m) {I : Finset (Fin (k + m))}
    (hI : (∀ i, k ≤ i.val → i ∈ I) ∨ ∀ i, k ≤ i.val → i ∉ I)
    {f' : PEdge k → ℤ} {f : PEdge (k + m) → ℤ} (hf : ∀ e, f (liftE m e) = f' e)
    (hl : ∀ (b : Bool) (i : Fin (k + m)) (j : Fin k), i.val + 1 = k + m → j.val + 1 = k →
      f (.inl (b, i)) = f' (.inl (b, j)))
    (e : PEdge k)
    (he : Crosses (permGraph ρ) (Finset.univ.filter fun v ↦ liftV m v ∈ over π I) e) :
    ∃ e', Crosses (permGraph π) (over π I) e' ∧ f e' = f' e ∧ proj hk e' = e := by
  have hblock : ∀ b (p q : Fin (k + m)), k ≤ p.val → k ≤ q.val →
      ((b, p) ∈ over π I ↔ (b, q) ∈ over π I) := by
    intro b p q hp hq
    simp only [over, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hI with hI | hI
    · simp [hI _ (lab_block h b p hp), hI _ (lab_block h b q hq)]
    · simp [hI _ (lab_block h b p hp), hI _ (lab_block h b q hq)]
  rw [crosses_iff_ne] at he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases e with ⟨b, i⟩ | i
  · have hi := i.isLt
    change ((b, Fin.castAdd m i) ∈ over π I ↔ (b, Fin.castAdd m (finRotate k i)) ∉ over π I) at he
    have hp : proj (m := m) hk (liftE m (.inl (b, i))) = .inl (b, i) := by
      simp only [liftE, Sum.map_inl, Prod.map, proj, Fin.val_castAdd]
      congr 2
      apply Fin.ext
      simp only
      omega
    by_cases hc : i.val + 1 = k
    · let l : Fin (k + m) := ⟨k + m - 1, by omega⟩
      let s : Fin (k + m) := ⟨k, by omega⟩
      have e1 : finRotate (k + m) (Fin.castAdd m i) = s := by
        rw [Cover.finRotate_eq_sh]
        apply Fin.ext
        simp only [sh, s, Fin.val_castAdd, hc]
        exact Nat.mod_eq_of_lt (by omega)
      have e2 : finRotate (k + m) l = Fin.castAdd m (finRotate k i) := by
        rw [Cover.finRotate_eq_sh, Cover.finRotate_eq_sh]
        apply Fin.ext
        have : k + m - 1 + 1 = k + m := by omega
        simp only [sh, l, Fin.val_castAdd, hc, this, Nat.mod_self]
      have hs := hblock b s l (le_refl k) (by simp only [l]; omega)
      by_cases hx : Crosses (permGraph π) (over π I) (liftE m (.inl (b, i)))
      · exact ⟨_, hx, hf _, hp⟩
      · refine ⟨.inl (b, l), ?_, hl b l i (by simp only [l]; omega) hc, ?_⟩
        · rw [crosses_iff_ne] at hx ⊢
          change ¬ ((b, Fin.castAdd m i) ∈ over π I ↔
            (b, finRotate (k + m) (Fin.castAdd m i)) ∉ over π I) at hx
          change ((b, l) ∈ over π I ↔ (b, finRotate (k + m) l) ∉ over π I)
          rw [e1] at hx
          rw [e2]
          tauto
        · simp only [proj, l]
          congr 2
          apply Fin.ext
          simp only
          omega
    · refine ⟨liftE m (.inl (b, i)), ?_, hf _, hp⟩
      have e1 : finRotate (k + m) (Fin.castAdd m i) = Fin.castAdd m (finRotate k i) := by
        rw [Cover.finRotate_eq_sh, Cover.finRotate_eq_sh]
        apply Fin.ext
        simp only [sh, Fin.val_castAdd]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [crosses_iff_ne]
      change ((b, Fin.castAdd m i) ∈ over π I ↔
        (b, finRotate (k + m) (Fin.castAdd m i)) ∉ over π I)
      rwa [e1]
  · have hi := i.isLt
    refine ⟨liftE m (.inr i), ?_, hf _, ?_⟩
    · rw [crosses_iff_ne]
      change ((false, Fin.castAdd m i) ∈ over π I ↔ (true, Fin.castAdd m (ρ i)) ∉ over π I) at he
      change ((false, Fin.castAdd m i) ∈ over π I ↔ (true, π (Fin.castAdd m i)) ∉ over π I)
      rwa [h]
    · simp only [liftE, Sum.map_inr, proj, Fin.val_castAdd]
      congr 1
      apply Fin.ext
      simp only
      omega

/-- **Lemma 13.6** (`jt:lem:extend`). -/
theorem extendStatement (hP : ExtendPairStatement) (hN : NoSplitStatement)
    (hI : IntervalsStatement) (hL : JointLocalStatement.{0, 0}) (hC : JointCutsStatement.{0, 0})
    (hO : OutWeightStatement.{0, 0}) : ExtendStatement := by
  rintro k m π ρ hB hR ⟨M', L', c', F', U', hS', hf', hg'⟩
  obtain ⟨M, L, c, F, U, hS, hE⟩ := hP k m π ρ hB hR M' L' c' F' U' hS'
  refine ⟨M, L, c, F, U, hS, ?_⟩
  by_contra hnot
  have hm := hB.min.1
  have hkm := hB.min.2.2.1
  obtain ⟨-, -, hcyc, hcuts, -⟩ := hI _ π (by omega) hB.adj
  obtain ⟨X, hX, hX4, hhole, hone⟩ := hC _ _ (permGraph π) (fun v ↦ Path.degree_perm v) hcyc
    M L c F U hS hnot
  obtain ⟨I, hIc, hI4, hIn, rfl⟩ := (hcuts X).1 ⟨hX, hX4⟩
  obtain ⟨-, ⟨p, q, hpq, hp, hq, hdiv, -⟩, -⟩ := hL _ _ (permGraph ρ) (fun v ↦ Path.degree_perm v)
    M' L' c' F' U' hS'
  have hne : p ≠ q := by rintro rfl; rw [hp] at hq; cases hq
  -- exactly one hole is in the shore
  have hsep : (liftV m p ∈ over π I ∧ liftV m q ∉ over π I) ∨
      (liftV m p ∉ over π I ∧ liftV m q ∈ over π I) := by
    rw [hE.holes, hpq, Finset.image_insert, Finset.image_singleton] at hhole
    have hne' : liftV m p ≠ liftV m q := fun h ↦ hne (liftV_injective h)
    by_cases h1 : liftV m p ∈ over π I <;> by_cases h2 : liftV m q ∈ over π I
    · rw [Finset.inter_eq_left.2 (by simp [Finset.insert_subset_iff, h1, h2]),
        Finset.card_pair hne'] at hhole
      omega
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · rw [Finset.insert_inter_of_notMem h1, Finset.singleton_inter_of_notMem h2] at hhole
      simp at hhole
  have hmem : ∀ v, liftV m v ∈ over π I ↔ Fin.castAdd m (lab ρ v) ∈ I := fun v ↦ by
    simp [over, lab_lift hR]
  have hblock : (∀ i, k ≤ i.val → i ∈ I) ∨ ∀ i, k ≤ i.val → i ∉ I := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨i, hi, hi'⟩, j, hj, hj'⟩ := hcon
    refine hN k m π ρ hB hR I hIc hI4 hIn ⟨⟨j, hj', hj⟩, ⟨i, hi', hi⟩, ?_⟩
    rw [hmem, hmem] at hsep
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨_, h1, (lab ρ p).isLt⟩, _, h2, (lab ρ q).isLt⟩
    · exact ⟨⟨_, h2, (lab ρ q).isLt⟩, _, h1, (lab ρ p).isLt⟩
  have hk : 0 < k := by omega
  have key := lift_cross (f' := fOf F' U') (f := fOf F U) hR hk (by omega) hblock
    (fun e ↦ by simp only [fOf, hE.liftF, hE.liftU])
    (fun b i j hi hj ↦ by simp only [fOf, hE.lastF b i j hi hj, hE.lastU b i j hi hj])
  set Y : Finset (Bool × Fin k) := Finset.univ.filter fun v ↦ liftV m v ∈ over π I with hY
  have hYm : ∀ v, v ∈ Y ↔ liftV m v ∈ over π I := fun v ↦ by simp [hY]
  -- the total weight of the trace is at most four
  have hcard : (Finset.univ.filter (Crosses (permGraph ρ) Y)).card ≤ 4 := by
    rw [← hX4]
    refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
      (Crosses (permGraph π) (over π I))).image (proj hk)) ?_) Finset.card_image_le
    intro e he
    obtain ⟨e', h1, -, h3⟩ := key e (Finset.mem_filter.1 he).2
    exact Finset.mem_image.2 ⟨e', by simpa using h1, h3⟩
  have htot : outWeight (permGraph ρ) (fOf F' U') Y +
      outWeight (permGraph ρ) (fOf F' U') Yᶜ ≤ 4 := by
    rw [outWeight_add, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ))]
    · simpa using hcard
    · intro e he
      obtain ⟨e', h1, h2, -⟩ := key e (Finset.mem_filter.1 he).2
      rw [← h2, (hone e' h1).1]
  have hdiff := (hO _ _ (permGraph ρ) (fOf F' U') Y).2.1
  have hsum : ∑ v ∈ Y, divergence (permGraph ρ) (fOf F' U') v =
      (if p ∈ Y then -2 else 0) + if q ∈ Y then 2 else 0 := by
    rw [← Finset.sum_ite_eq' Y p fun _ ↦ (-2 : ℤ), ← Finset.sum_ite_eq' Y q fun _ ↦ (2 : ℤ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hdiv]
    by_cases h1 : v = p
    · subst h1; simp [hne]
    · simp [h1]
  rw [hsum] at hdiff
  simp only [← hYm] at hsep
  have hin : ∀ a b, a ∈ Y → b ∉ Y → 2 ≤ outWeight (permGraph ρ) (fOf F' U') Y ∧
      2 ≤ outWeight (permGraph ρ) (fOf F' U') Yᶜ := fun a b ha hb ↦
    ⟨hf' Y ⟨a, ha⟩ fun h ↦ hb (h ▸ Finset.mem_univ b),
      hf' Yᶜ ⟨b, Finset.mem_compl.2 hb⟩ fun h ↦
        Finset.mem_compl.1 (h ▸ Finset.mem_univ a : a ∈ Yᶜ) ha⟩
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hin p q h1 h2
    simp only [h1, h2, ↓reduceIte] at hdiff
    omega
  · have := hin q p h2 h1
    simp only [h1, h2, ↓reduceIte] at hdiff
    omega

end JExtend
end FrankPermutation
end GraphPuzzles
