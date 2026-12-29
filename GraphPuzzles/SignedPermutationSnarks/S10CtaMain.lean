module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Lemma 10.6, Case 3: the set `T` and property (i)

If `K` has two `A`-runs and does not contain `z`, then `V ∖ I` with `I = L_A = L_B` is a balanced
tight set with at least three labels, and it has property (i).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Cta

variable {ι : Type} [DecidableEq ι]

/-- If the runs of `K` contain whole spoke paths, then `L_A = L_B`. -/
theorem la_eq_lb {Θ : TestGraph ι} {K : Finset (TV ι)} (h : Θ.FullSpokes K) :
    Θ.S10LA K = Θ.S10LB K :=
  Finset.filter_congr fun i hi ↦ (h i (List.mem_toFinset.1 hi)).1

/-- An `A`-edge with both ends in `Y` lies in one run of `Y`. -/
theorem run_adj (hRev : S10RevStatement) {l : List ι} (hl : l.Nodup) {Y P : Finset ι}
    (hP : S10IsRun l Y P) {i j : ι} (hi : i ∈ P) (hj : j ∈ Y) (h : Strip.CycAdj l i j) :
    j ∈ P := by
  obtain ⟨-, -, h' | h'⟩ := ((hRev ι l hl).2.2.2 i j).1 h
  · subst h'; exact (hP.2.2 i hi).1 hj
  · subst h'; exact (hP.2.2 i hi).2 hj

/-- The consequence of Lemma 10.1 (a) in the text before Case 2: if `Y` is disjoint from `L_B` and
the shifts are constant on the `A`-edges inside `Y`, then they are bits for `Y`. -/
theorem isBits_shift (hShift : S10ShiftStatement) {T : Strip ι} {Θ : TestGraph ι}
    {S K : Finset (TV ι)} (hF : T.S10Fail Θ S K) {Y : Finset ι} (hY : ∀ i ∈ Y, i ∉ Θ.S10LB K)
    (hA : ∀ i ∈ Y, ∀ j ∈ Y, T.AAdj i j → T.S10shift Θ S i = T.S10shift Θ S j) :
    T.S10IsBits Y (T.S10shift Θ S) := fun i hi j hj ↦
  ⟨hA i hi j hj, fun h ↦ (hShift ι T Θ S K hF).1 i j h (hY i hi) (hY j hj)⟩

/-- **Lemma 10.6, Case 3**: the set `V ∖ I` and property (i). -/
theorem s10Case3Statement (hShift : S10ShiftStatement) (hAGeo : S10AGeoStatement)
    (hBGeo : S10BGeoStatement) (hArcsR : S10ArcsRStatement) (hBd : S10BdStatement)
    (hCross : S10CrossStatement) (hRev : S10RevStatement) : S10Case3Statement := by
  intro ι _ T Θ S K hF hTwo
  obtain ⟨hz, p, ℓ, p', ℓ', k, m, hTR, hpar, hOR, hm, hNF, hFS⟩ := id hTwo
  have hI := la_eq_lb hFS
  have hAG := (hAGeo ι T Θ S K hF).2.2.1 (.inl ⟨p, ℓ, p', ℓ', hTR⟩)
  rw [hI] at hAG
  obtain ⟨hWarc, hXarc, hXW, hU, hruns, hXrun, hWrun⟩ := hAG
  have hBG := hBGeo ι T Θ S K hF
  obtain ⟨hIarc, hIcard⟩ := hBG.1 k m hOR hNF
  have hβ : T.β.Nodup := T.perm.nodup_iff.1 T.nodup
  have hIsub : Θ.S10LB K ⊆ T.labels := by
    rw [← Strip.toFinset_β]; exact hIarc.subset
  have hIlt : (Θ.S10LB K).card < T.len := by
    have := hIarc.2.1
    rwa [← T.perm.length_eq] at this
  have hIne : Θ.S10LB K ≠ T.β.toFinset := by
    rw [Strip.toFinset_β]
    intro h
    rw [h, Strip.card_labels] at hIlt
    exact lt_irrefl _ hIlt
  have hI1 := hIarc.1.card_pos
  have hc : (T.labels \ Θ.S10LB K).card = T.len - (Θ.S10LB K).card := Strip.card_compl hIsub
  have hc2 : 2 ≤ (T.labels \ Θ.S10LB K).card := by
    rw [hU, Finset.card_union_of_disjoint hXW]
    have := hWarc.1.card_pos
    have := hXarc.1.card_pos
    omega
  have hodd := hF.odd
  rw [← hIcard] at hm
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hodd
  have hbd : T.S10bd (T.labels \ Θ.S10LB K) = 6 := by
    rw [(hBd ι T _ Finset.sdiff_subset).1, hruns]
    have h1 := hCross ι T.β (Θ.S10LB K) hβ hIarc.subset
    have h2 := (h1.2.2 hIarc.1 hIne).2.1.2 hIarc
    have h3 := h1.2.1
    rw [Strip.toFinset_β] at h3
    rw [h3, h2]
  have hmem : ∀ i, i ∈ T.labels \ Θ.S10LB K ↔ i ∈ T.α ∧ i ∉ Θ.S10LB K := fun i ↦ by
    rw [Finset.mem_sdiff, Strip.mem_labels]
  have hC := (hShift ι T Θ S K hF).2.2.1 hz
  -- the shifts on the two runs
  have hval : ∀ i ∈ T.labels \ Θ.S10LB K, ∀ j ∈ T.labels \ Θ.S10LB K,
      (i ∈ Θ.S10W K ↔ j ∈ Θ.S10W K) → T.S10shift Θ S i = T.S10shift Θ S j := by
    intro i hi j hj hij
    obtain ⟨hi1, hi2⟩ := (hmem i).1 hi
    obtain ⟨hj1, hj2⟩ := (hmem j).1 hj
    have ci := hC i hi1 (hI ▸ hi2) hi2
    have cj := hC j hj1 (hI ▸ hj2) hj2
    rcases Nat.even_or_odd ℓ with he | ho
    · have he' := hpar.1 he
      exact Bool.eq_iff_iff.2
        ((ci.2.2 p ℓ p' ℓ' hTR he he').trans (hij.trans (cj.2.2 p ℓ p' ℓ' hTR he he').symm))
    · have ho' : Odd ℓ' := by
        rw [← Nat.not_even_iff_odd] at ho ⊢
        exact fun h ↦ ho (hpar.2 h)
      rw [ci.2.1 p ℓ p' ℓ' hTR ho ho', cj.2.1 p ℓ p' ℓ' hTR ho ho']
  have hbase : T.S10Base (T.labels \ Θ.S10LB K) :=
    { sub := Finset.sdiff_subset
      two := hc2
      compl := by omega
      bd := hbd
      bal := ⟨_, isBits_shift hShift hF (fun i hi ↦ ((hmem i).1 hi).2) fun i hi j hj h ↦
        hval i hi j hj
          ⟨fun hiW ↦ run_adj hRev T.nodup hWrun hiW hj h,
            fun hjW ↦ run_adj hRev T.nodup hWrun hjW hi h.symm⟩⟩
      three := by omega }
  refine ⟨hbase, ?_, ?_⟩
  · intro d r hr hΘ
    subst hΘ
    obtain ⟨-, h2, h3, h4⟩ := hBG.2.2.1 d r hr rfl
    obtain ⟨-, a2, a3, a4, a5⟩ := hArcsR ι T d r S K hr hF (.inr hTwo)
    have hrβ := (hRev ι T.β hβ).1 r (T.perm.mem_iff.1 hr)
    exact
      { toS10Base := hbase
        r_mem := (hmem r).2 ⟨hr, h2⟩
        nextB := (hmem _).2 ⟨T.perm.mem_iff.2 hrβ.2.2.1, h3⟩
        prevB := (hmem _).2 ⟨T.perm.mem_iff.2 hrβ.2.2.2.1, h4⟩
        nextA := hXrun.2.1 a3
        run := ⟨_, hXrun, a2, a4, a5⟩ }
  · intro x hx hΘ
    obtain ⟨-, h2, -, h4⟩ := hBG.2.2.2 x hx hΘ
    exact ⟨(hmem _).2 ⟨hx, h2⟩, (hmem _).2 ⟨((hRev ι T.α T.nodup).1 x hx).2.2.1, h4⟩⟩

end S10Cta
end SignedPermutationSnarks
end GraphPuzzles
