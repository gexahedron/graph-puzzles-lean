module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: Case 2 of the proof of Lemma 8.6

The display of `T|K` has exactly one break. Then the labels of `K` of ratio `λ` occupy the first
or the last places of the second row of `T|K`, and Lemma 5.5 (`SplitStatement`) applies.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Two

variable {ι : Type} [DecidableEq ι]

/-! ## Strips with exactly one break -/

/-- If two consecutive labels at ranks in `[u, v]` always have the same ratio, the ratio is
constant on `[u, v]`. -/
theorem const_run {S : Strip ι} {u v : ℕ}
    (h : ∀ k i i', u ≤ k → k + 1 ≤ v → S.β[k]? = some i → S.β[k + 1]? = some i' → S.ρ i = S.ρ i')
    (hv : v < S.len) {i₀ : ι} (h₀ : S.β[u]? = some i₀) :
    ∀ k i, u ≤ k → k ≤ v → S.β[k]? = some i → S.ρ i = S.ρ i₀ := by
  intro k
  induction k with
  | zero =>
    intro i hu _ hi
    obtain rfl : u = 0 := by omega
    rw [h₀] at hi
    rw [Option.some.inj hi]
  | succ k ih =>
    intro i hu hkv hi
    rcases Nat.lt_or_ge k u with hlt | hge
    · obtain rfl : u = k + 1 := by omega
      rw [h₀] at hi
      rw [Option.some.inj hi]
    · obtain ⟨i', hi', hr⟩ := S.exists_rkB_eq (show k < S.len by omega)
      have hk : S.β[k]? = some i' := S.getElem?_β_iff.mpr ⟨hi', hr⟩
      rw [← h k i' i hge hkv hk hi]
      exact ih i' hge (by omega) hk

/-- A strip that is not constant and has exactly one break: the ratio is `τ` at the first `a`
places of the second row and `-τ` at the other places. -/
theorem oneBreak {S : Strip ι} (hb : S.breaks = 1) (hc : ¬ S.IsConstant) :
    ∃ (a : ℕ) (τ : ℤˣ), 1 ≤ a ∧ a < S.len ∧
      ∀ k i, S.β[k]? = some i → S.ρ i = if k < a then τ else -τ := by
  classical
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hb
  have hmem : ∀ k, (k < S.len ∧ S.IsBreakAt k) ↔ k = k₀ := by
    intro k
    have := Finset.ext_iff.mp hk₀ k
    simpa only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] using this
  have hstep : ∀ k i i', k ≠ k₀ → k + 1 < S.len → S.β[k]? = some i → S.β[k + 1]? = some i' →
      S.ρ i = S.ρ i' := by
    intro k i i' hne hk hi hi'
    by_contra hρ
    refine hne ((hmem k).mp ⟨by omega, i, i', hi, ?_, ?_⟩)
    · rw [Nat.mod_eq_of_lt hk]; exact hi'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact hρ
  have hlen : 0 < S.len := by have := ((hmem k₀).mpr rfl).1; omega
  obtain ⟨i₀, hi₀, hr₀⟩ := S.exists_rkB_eq hlen
  have h₀ : S.β[0]? = some i₀ := S.getElem?_β_iff.mpr ⟨hi₀, hr₀⟩
  have hk₀lt := ((hmem k₀).mpr rfl).1
  have hlt : k₀ + 1 < S.len := by
    by_contra hge
    refine hc ⟨S.ρ i₀, fun i hi ↦ ?_⟩
    exact const_run (S := S) (u := 0) (v := S.len - 1)
      (fun k i i' _ hk ↦ hstep k i i' (by omega) (by omega)) (by omega) h₀ (S.rkB i) i
      (Nat.zero_le _) (by have := S.rkB_lt hi; omega) (S.getElem?_rkB hi)
  obtain ⟨-, i₁, i₂, h₁, h₂, h₁₂⟩ := (hmem k₀).mpr rfl
  rw [Nat.mod_eq_of_lt hlt] at h₂
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h₁₂
  have hA := const_run (S := S) (u := 0) (v := k₀)
    (fun k i i' _ hk ↦ hstep k i i' (by omega) (by omega)) (by omega) h₀
  have hB := const_run (S := S) (u := k₀ + 1) (v := S.len - 1)
    (fun k i i' hu hk ↦ hstep k i i' (by omega) (by omega)) (by omega) h₂
  refine ⟨k₀ + 1, S.ρ i₀, by omega, hlt, fun k i hi ↦ ?_⟩
  have hkl : k < S.len := by
    have h := S.getElem?_β_iff.mp hi
    rw [← h.2]; exact S.rkB_lt h.1
  split_ifs with hk
  · exact hA k i (Nat.zero_le _) (by omega) hi
  · rw [hB k i (by omega) (by omega) hi, ← hA k₀ i₁ (Nat.zero_le _) le_rfl h₁]
    exact (unit_ne_iff _ _).mp (Ne.symm h₁₂)

/-! ## The application of Lemma 5.5 -/

/-- The labels at the first `a` places of the second row. -/
theorem mem_take_β {S : Strip ι} {a : ℕ} {i : ι} :
    i ∈ (S.β.take a).toFinset ↔ i ∈ S.α ∧ S.rkB i < a := by
  rw [List.mem_toFinset, mem_take_iff_idxOf S.nodup_β, S.mem_β_iff]
  rfl

/-- Lemma 5.5 when the labels of ratio `lam` occupy the first `a` places of the second row. -/
theorem split_front (hSplit : SplitStatement) (hSym : SymmetryStatement) {S : Strip ι}
    {lam : ℤˣ} {a : ℕ} (hodd : Odd S.len) (h1 : 1 ≤ a) (ha : a < S.len)
    (hρ : ∀ k i, S.β[k]? = some i → S.ρ i = if k < a then lam else -lam)
    (hev : Even (S.ratioClass lam).card) :
    S.Extends 2 1 (3 * sg lam) (sg lam) ∨
      ∃ I r, I ⊆ S.ratioClass lam ∧ Even I.card ∧ 2 ≤ I.card ∧ Odd r ∧ S.IsBlockAt I r 0 := by
  have hclass : S.ratioClass lam = (S.β.take a).toFinset := by
    ext i
    rw [S.mem_ratioClass, mem_take_β]
    refine and_congr_right fun hi ↦ ?_
    rw [hρ _ i (S.getElem?_rkB hi)]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]
      exact (unit_ne_neg_self lam).symm
  have hcard : ∀ {q : ℕ}, q ≤ a → (S.β.take q).toFinset.card = q := by
    intro q hq
    rw [toFinset_card_of_nodup' (S.nodup_β.sublist (List.take_sublist _ _)), List.length_take,
      S.length_β]
    omega
  have hae : Even a := by rwa [hclass, hcard le_rfl] at hev
  have finish : ∀ {q r : ℕ}, Even q → 2 ≤ q → q ≤ a → Odd r →
      S.IsBlockAt (S.β.take q).toFinset r 0 →
      ∃ I r, I ⊆ S.ratioClass lam ∧ Even I.card ∧ 2 ≤ I.card ∧ Odd r ∧ S.IsBlockAt I r 0 := by
    intro q r hq h2 hqa hr hB
    refine ⟨_, r, ?_, ?_, ?_, hr, hB⟩
    · rw [hclass]
      intro i hi
      rw [mem_take_β] at hi ⊢
      exact ⟨hi.1, by omega⟩
    · rwa [hcard hqa]
    · rwa [hcard hqa]
  rcases unit_cases lam with rfl | rfl
  · have hone : ∀ k i, S.β[k]? = some i → if k < a then S.ρ i = 1 else S.ρ i = -1 := by
      intro k i hi
      have := hρ k i hi
      split_ifs at this ⊢ <;> exact this
    rcases hSplit ι S a hodd h1 ha hae hone with h | ⟨q, r, hq, h2, hqa, hr, hB⟩
    · left; simpa using h
    · exact Or.inr (finish hq h2 hqa hr hB)
  · have hneg : ∀ k i, S.negRho.β[k]? = some i →
        if k < a then S.negRho.ρ i = 1 else S.negRho.ρ i = -1 := by
      intro k i hi
      have := hρ k i hi
      rw [Strip.negRho_ρ, this]
      split_ifs <;> simp
    rcases hSplit ι S.negRho a (by simpa using hodd) h1 (by simpa using ha) hae hneg with
      h | ⟨q, r, hq, h2, hqa, hr, hB⟩
    · left
      have := (hSym ι _ _ _ _ _ h).2.2.2.1
      simpa using this
    · exact Or.inr (finish hq h2 hqa hr ((Strip.negRho_isBlockAt_iff _).mp hB))

/-- The application of Lemma 5.5 in Case 2. -/
theorem split_both (hSplit : SplitStatement) (hSym : SymmetryStatement) {S : Strip ι}
    {lam : ℤˣ} (hodd : Odd S.len) (hb : S.breaks = 1) (hc : ¬ S.IsConstant)
    (hev : Even (S.ratioClass lam).card) :
    S.Extends 2 1 (3 * sg lam) (sg lam) ∨ S.Extends 2 1 (4 * sg lam) (2 * sg lam) ∨
      ∃ I r s, I ⊆ S.ratioClass lam ∧ Even I.card ∧ 2 ≤ I.card ∧ Odd r ∧ S.IsBlockAt I r s := by
  obtain ⟨a, τ, h1, ha, hρ⟩ := oneBreak hb hc
  by_cases hτ : τ = lam
  · subst hτ
    rcases split_front hSplit hSym hodd h1 ha hρ hev with h | ⟨I, r, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨I, r, 0, h⟩)
  · obtain rfl : τ = -lam := (unit_ne_iff _ _).mp hτ
    have hρ' : ∀ k i, S.revB.β[k]? = some i →
        S.revB.ρ i = if k < S.len - a then lam else -lam := by
      intro k i hi
      obtain ⟨hi, hk⟩ := S.revB.getElem?_β_iff.mp hi
      have hi' : i ∈ S.α := hi
      rw [S.revB_rkB hi'] at hk
      have hlt := S.rkB_lt hi'
      rw [Strip.revB_ρ, hρ _ i (S.getElem?_rkB hi'), neg_neg]
      split_ifs <;> first | rfl | omega
    rcases split_front hSplit hSym (S := S.revB) (lam := lam) (a := S.len - a)
      (by simpa using hodd) (by omega) (by rw [Strip.revB_len]; omega) hρ' (by simpa using hev)
      with h | ⟨I, r, hI, he, h2, hr, hB⟩
    · right; left
      have h' := (hSym ι _ _ _ _ _ h).2.2.1
      rw [Strip.revB_revB] at h'
      have e1 : -sg lam = 4 * sg lam := by
        generalize sg lam = z; revert z; decide
      have e2 : -(3 * sg lam) = 2 * sg lam := by
        generalize sg lam = z; revert z; decide
      rwa [e1, e2] at h'
    · right; right
      have hB' := hB.revB
      rw [Strip.revB_revB] at hB'
      exact ⟨I, r, _, by simpa using hI, he, h2, hr, hB'⟩

/-! ## Equation (44) -/

theorem s8AlternativeStatement (hSplit : SplitStatement) (hSym : SymmetryStatement)
    (hAda : S8AdaptedStatement) (hBits : S8BitsStatement) (hClose : S8CloseStatement)
    (hBack : S8BackStatement) : S8AlternativeStatement := by
  intro ι _ T E R K 𝓛 p q H1 H3 hE hcfg hK hbr hnc
  obtain ⟨-, -, -, hpar, -⟩ := hBits ι T E R K 𝓛 p q H1.odd hE hcfg hK
  have hKT : T.IsBlockAt K (R.card + p) (R.card + q) :=
    ((hAda ι T R H1.odd hcfg.dodd).2 hcfg.adapted).2.2.2.2.2.2.2.2.2.2.1 K p q hK
  have hKodd : Odd K.card := hcfg.K3.1
  have hlen : (T.restrict K).len = K.card := hKT.len_restrict
  have hmem : ∀ {i}, i ∈ (T.restrict K).α ↔ i ∈ K := hKT.mem_restrict
  have hclass : ∀ τ, (T.restrict K).ratioClass τ = K.filter fun i ↦ T.ρ i = τ := by
    intro τ
    ext i
    rw [Strip.mem_ratioClass, hmem, Finset.mem_filter, Strip.restrict_ρ]
  have hnconst : ¬ (T.restrict K).IsConstant := by
    rintro ⟨τ, hτ⟩
    exact hcfg.K3.2.1 ⟨τ, fun i hi ↦ hτ i (hmem.mpr hi)⟩
  have hev : Even ((T.restrict K).ratioClass (s8Lam q)).card := by
    rw [← hclass 1] at hpar
    rcases Nat.even_or_odd (q + 1) with h | h
    · rw [s8Lam, h.neg_one_pow]
      exact Nat.not_odd_iff_even.mp fun h' ↦ (Nat.not_odd_iff_even.mpr h) (hpar.mp h')
    · rw [s8Lam, h.neg_one_pow]
      refine Nat.not_odd_iff_even.mp fun h' ↦ ?_
      have := ((T.restrict K).odd_card_ratioClass_neg_iff 1 (by rwa [hlen])).mp h'
      exact Nat.not_odd_iff_even.mpr this (hpar.mpr h)
  rcases split_both hSplit hSym (by rwa [hlen]) hbr hnconst hev with h | h |
    ⟨I, r, s, hI, hIe, hI2, hr, hIB⟩
  · exact absurd (hClose ι T E R K 𝓛 p q H1.odd hE hcfg hK (Or.inr (Or.inl h))) hnc
  · exact absurd (hClose ι T E R K 𝓛 p q H1.odd hE hcfg hK (Or.inr (Or.inr h))) hnc
  rw [hclass] at hI hev
  -- `K_λ` is a proper subset of `K`
  obtain ⟨j, hjK, hj⟩ : ∃ j ∈ K, T.ρ j ≠ s8Lam q := by
    by_contra hcon
    push Not at hcon
    exact hcfg.K3.2.1 ⟨_, hcon⟩
  have hjI : j ∉ I := fun h ↦ hj (Finset.mem_filter.mp (hI h)).2
  have hIK : I ⊂ K :=
    (Finset.ssubset_iff_of_subset fun i hi ↦ (Finset.mem_filter.mp (hI hi)).1).mpr ⟨j, hjK, hjI⟩
  have hIT := hKT.of_restrict hIB
  have hIer : T.IsErasable I := by
    have hconst : ∀ i ∈ (T.restrict I).α, (T.restrict I).ρ i = s8Lam q := fun i hi ↦
      (Finset.mem_filter.mp (hI (hIT.mem_restrict.mp hi))).2
    refine ⟨hIe, ?_, Or.inr ⟨_, hconst⟩⟩
    rcases unit_cases (s8Lam q) with h1 | h1 <;> rw [h1] at hconst
    · rw [(Strip.ratioClass_eq_labels_iff _ 1).mpr hconst, hIT.labels_restrict]
      exact hIe
    · rw [(Strip.ratioClass_eq_empty_iff _ 1).mpr hconst]
      simp
  obtain ⟨hRE, ⟨τ, hτ⟩, -⟩ := hBack ι T E R K I 𝓛 H1 H3 hE hcfg hIT.isBlock hIK hIer
  have hKE : ∀ i ∈ K, i ∉ E := by
    intro i hi
    have := hK.mem_α hi
    rw [Strip.mem_erase_α, hRE] at this
    exact this.2
  have hIeq : I = K.filter fun i ↦ T.ρ i = s8Lam q := by
    refine Finset.Subset.antisymm hI fun i hi ↦ ?_
    obtain ⟨hiK, hiρ⟩ := Finset.mem_filter.mp hi
    by_contra hiI
    apply hj
    rw [hτ j (hKT.mem_α hjK) (hKE j hjK) hjI, ← hτ i (hKT.mem_α hiK) (hKE i hiK) hiI, hiρ]
  rw [← hIeq]
  exact ⟨r, s, hr, hIB, hIe, hIK, hIer⟩

/-! ## Case 2 -/

/-- The number of breaks does not change when the first row is reversed. -/
theorem breaks_revA (S : Strip ι) : S.revA.breaks = S.breaks := by
  classical
  have h : ∀ k, S.revA.IsBreakAt k ↔ S.IsBreakAt k := fun k ↦ by
    simp only [Strip.IsBreakAt, Strip.revA_len, Strip.revA_β, Strip.revA_ρ]
  simp only [Strip.breaks, Strip.revA_len, h]

theorem s8CaseTwoStatement (hSplit : SplitStatement) (hSym : SymmetryStatement)
    (hSame : S7SameStatement) (hHyp : S7HypStatement) (hMax : S8MaxStatement)
    (hAda : S8AdaptedStatement) (hRev : S8ReverseStatement) (hBits : S8BitsStatement)
    (hClose : S8CloseStatement) (hBack : S8BackStatement) : S8CaseTwoStatement := by
  intro ι _ T E R K 𝓛 H1 H3 hE hcfg hbr
  by_contra hnc
  have hAlt := s8AlternativeStatement hSplit hSym hAda hBits hClose hBack
  obtain ⟨p, q, hK⟩ := hcfg.regular.part.block K hcfg.mem
  have hKT : T.IsBlockAt K (R.card + p) (R.card + q) :=
    ((hAda ι T R H1.odd hcfg.dodd).2 hcfg.adapted).2.2.2.2.2.2.2.2.2.2.1 K p q hK
  obtain ⟨r, s, hr, hB, hev, hsub, her⟩ := hAlt ι T E R K 𝓛 p q H1 H3 hE hcfg hK hbr hnc
  have hcfg' := (hBack ι T E R K _ 𝓛 H1 H3 hE hcfg (hKT.of_restrict hB).isBlock hsub her).2.2
  obtain ⟨hSD, -, hα, hβ, -, -, hblk, -⟩ := (hRev ι T R H1.odd hcfg.dodd hcfg.adapted).1
  obtain ⟨hH1, -, hH3, -⟩ := hHyp ι T _ hSD
  have hKsub : K ⊆ T.labels \ R := by rw [← T.labels_erase]; exact hK.subset
  have hrest : (T.flipA R.card).restrict K = (T.restrict K).revA := by
    have e1 : (T.flipA R.card).restrict K = ((T.flipA R.card).erase R).restrict K := by
      have hl : (T.flipA R.card).labels = T.labels := (hSame ι T _ hSD).2.2.2.1
      rw [Strip.erase, hl, Strip.restrict_restrict_of_subset _ hKsub]
    have e2 : T.restrict K = (T.erase R).restrict K := by
      rw [Strip.erase, Strip.restrict_restrict_of_subset _ hKsub]
    rw [e1, e2]
    refine Strip.ext' ?_ ?_ rfl
    · rw [Strip.restrict_α, hα, Strip.revA_α, Strip.restrict_α, List.filter_reverse]
    · rw [Strip.restrict_β, hβ, Strip.revA_β, Strip.restrict_β]
  obtain ⟨r', s', hr', hB', -⟩ := hAlt ι (T.flipA R.card) E R K 𝓛 _ q (hH1 H1) (hH3 H3)
    ((hMax ι T E hE).1 _ hSD) hcfg' (hblk K p q hK) (by rw [hrest, breaks_revA, hbr])
    (fun h ↦ hnc ((hSame ι T _ hSD).2.2.2.2.1.mp h))
  rw [hrest] at hB'
  have hpos := (hB'.unique hB.revA).1
  have hle := hB.leA
  rw [hKT.len_restrict] at hpos hle
  have hKodd := hcfg.K3.1
  obtain ⟨x, hx⟩ := hr
  obtain ⟨y, hy⟩ := hr'
  obtain ⟨z, hz⟩ := hev
  obtain ⟨w, hw⟩ := hKodd
  omega

end S8Two
end SignedPermutationSnarks
end GraphPuzzles
