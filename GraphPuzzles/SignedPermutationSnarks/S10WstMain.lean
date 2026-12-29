module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# The set `W` in the proof of Proposition 10.3

`s10ThreeWStatement`: a failed test at `r` with one or two `A`-runs, next to a break `rs` between
labels of bit `1`, gives the set `W`: it is `{s}` if the `A`-runs are odd, and the set of the labels
between the two `A`-runs if they are even.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Wst

variable {ι : Type} [DecidableEq ι]

/-- The label `r` is not among the labels after `r`. -/
theorem notMem_labelsAfter {l : List ι} (hl : l.Nodup) (r : ι) : r ∉ labelsAfter l r := by
  unfold labelsAfter
  by_cases hr : r ∈ l
  · have hlt : l.idxOf r < l.length := List.idxOf_lt_length_iff.2 hr
    rw [List.rotate_eq_drop_append_take hlt.le, List.drop_eq_getElem_cons hlt]
    have hn : (l.rotate (l.idxOf r)).Nodup := List.nodup_rotate.2 hl
    rw [List.rotate_eq_drop_append_take hlt.le, List.drop_eq_getElem_cons hlt] at hn
    simp only [List.cons_append, List.nodup_cons, List.getElem_idxOf] at hn
    simpa using hn.1
  · intro h
    exact hr (List.mem_rotate.1 (List.mem_of_mem_tail h))

/-- A single label is an arc. -/
theorem isCycArc_singleton {l : List ι} {s : ι} (hs : s ∈ l) (h1 : 1 < l.length) :
    Strip.IsCycArc l {s} := by
  have hlt : l.idxOf s < l.length := List.idxOf_lt_length_iff.2 hs
  refine ⟨Finset.singleton_nonempty s, by simpa using h1, l.idxOf s, ?_⟩
  rw [List.rotate_eq_drop_append_take hlt.le, List.drop_eq_getElem_cons hlt]
  simp

/-- The shift at `r` is `0` in a test at `r`. -/
theorem s10shift_self (T : Strip ι) (d : Bool) (r : ι) (S : Finset (TV ι)) :
    T.S10shift (T.testR d r) S r = false := by
  have h : r ∉ (T.testR d r).A := by
    refine notMem_labelsAfter ?_ r
    cases d
    · simpa [dirRow] using T.nodup
    · simpa [dirRow] using T.nodup
  simp [Strip.S10shift, h]

/-- If `J = I ∪ {s}`, then the labels are those outside `J`, the label `s`, and those of `I`. -/
theorem eq_union_of_insert {T : Strip ι} {I J : Finset ι} {s : ι} (hs : s ∈ T.α)
    (hI : ∀ i ∈ I, i ∈ T.α) (h : ∀ i, i ∈ J ↔ i = s ∨ i ∈ I) :
    T.labels = T.labels \ J ∪ {s} ∪ I := by
  ext i
  have h1 := hI i
  have h2 : i = s → i ∈ T.α := fun h ↦ h ▸ hs
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Strip.mem_labels, h]
  tauto

/-- **The set `W`** in the proof of Proposition 10.3. -/
theorem s10ThreeWStatement (hshift : S10ShiftStatement) (hA : S10AGeoStatement)
    (hB : S10BGeoStatement) (hArcs : S10ArcsStatement) (hPar : S10ParityStatement)
    (hRev : S10RevStatement) : S10ThreeWStatement := by
  intro ι _ T d r s S K hf hshape hrs hbr hbs
  obtain ⟨hsa, -, hsc, -⟩ := hshift ι T _ S K hf
  obtain ⟨hA1, hA2, hA3, -⟩ := hA ι T _ S K hf
  obtain ⟨hB1, -, hB3, -⟩ := hB ι T _ S K hf
  obtain ⟨hrβ, -, hs⟩ := ((hRev ι T.β (T.perm.nodup_iff.1 T.nodup)).2.2.2 r s).1 hrs
  have hrα : r ∈ T.α := T.mem_labels.1 (T.mem_labels_β.2 hrβ)
  obtain ⟨-, hrB, hn, hp⟩ := hB3 d r hrα rfl
  have hsB : s ∉ (T.testR d r).S10LB K := by
    rcases hs with rfl | rfl
    · exact hn
    · exact hp
  have hs1 : T.S10shift (T.testR d r) S s = true := by
    have h := (hsa r s hrs hrB hsB).1 (hbr.trans hbs.symm)
    rw [s10shift_self] at h
    simpa using h.symm
  have hsA : s ∈ (T.testR d r).A := by
    by_contra h
    simp [Strip.S10shift, h] at hs1
  have hAα : ∀ i ∈ (T.testR d r).A, i ∈ T.α := by
    intro i hi
    have h := List.mem_rotate.1 (List.mem_of_mem_tail (show i ∈ labelsAfter _ r from hi))
    cases d <;> simpa [dirRow] using h
  have hsα := hAα s hsA
  have hlen : 1 < T.α.length := lt_of_lt_of_le (by norm_num) hf.five
  have memA : ∀ i, i ∈ (T.testR d r).S10LA K ↔ i ∈ (T.testR d r).A ∧ TV.u i ∈ K := by
    intro i; simp [TestGraph.S10LA]
  have memB : ∀ i, i ∈ (T.testR d r).S10LB K ↔ i ∈ (T.testR d r).A ∧ TV.v i ∈ K := by
    intro i; simp [TestGraph.S10LB]
  generalize hΘ : T.testR d r = Θ at *
  rcases hshape with ⟨hz, ⟨p, ℓ, k, ℓ', h, hU, hodd, hV, hev, hF, -, hh, hne, -⟩ |
      ⟨p, ℓ, hU, hodd, hfull, -⟩⟩ | ⟨hz, p, ℓ, p', ℓ', k, m, hAA⟩
  · -- one odd `A`-run and one even `B`-run
    have h0 : ∀ i ∈ T.α, i ∉ Θ.S10LA K → i ∉ Θ.S10LB K → T.S10shift Θ S i = false :=
      fun i hi h1 h2 ↦ (hsc hz i hi h1 h2).1 p ℓ hU hodd
    have hsLA : s ∈ Θ.S10LA K := by
      by_contra h1
      simp [h0 s hsα h1 hsB] at hs1
    have hsh : s = h := by
      by_contra h1
      exact hsB ((memB s).2 ⟨hsA, (hne s hsA h1).1 ((memA s).1 hsLA).2⟩)
    subst hsh
    have hiff : ∀ i, i ∈ Θ.S10LA K ↔ i = s ∨ i ∈ Θ.S10LB K := by
      intro i
      by_cases his : i = s
      · subst his; simp [hsLA]
      · rw [memA, memB]
        constructor
        · exact fun h1 ↦ Or.inr ⟨h1.1, (hne i h1.1 his).1 h1.2⟩
        · rintro (h1 | h1)
          · exact absurd h1 his
          · exact ⟨h1.1, (hne i h1.1 his).2 h1.2⟩
    obtain ⟨-, -, -, hX, -⟩ := hA1 p ℓ hU
    obtain ⟨harc, hcard⟩ := hB1 k ℓ' hV hF
    have hℓ' := hV.1
    refine ⟨harc, by obtain ⟨q, hq⟩ := hev; omega, {s}, ?_, ?_, ?_, ?_, by simp, by simp,
      isCycArc_singleton hsα hlen, ?_, Or.inl rfl⟩
    · rw [hX]
      exact eq_union_of_insert hsα (fun i h ↦ hAα i ((memB i).1 h).1) hiff
    · rw [hX, Finset.disjoint_singleton_right]
      simp [hsLA]
    · rw [hX, Finset.disjoint_left]
      intro i hi h1
      exact (Finset.mem_sdiff.1 hi).2 ((hiff i).2 (Or.inr h1))
    · simpa using hsB
    · intro i hi hiB
      rw [Finset.mem_singleton]
      constructor
      · intro h1
        by_contra his
        have h2 : i ∉ Θ.S10LA K := fun h ↦ ((hiff i).1 h).elim his hiB
        simp [h0 i hi h2 hiB] at h1
      · rintro rfl
        exact hs1
  · -- two `B`-runs do not occur
    exfalso
    have h1 : s ∉ Θ.S10LA K := fun h ↦
      hsB ((memB s).2 ⟨hsA, (hfull s hsA).1.1 ((memA s).1 h).2⟩)
    simp [(hsc hz s hsα h1 hsB).1 p ℓ hU hodd] at hs1
  · -- two `A`-runs
    obtain ⟨hU, hpar, hV, hev, hF, hfull⟩ := id hAA
    have hLL : Θ.S10LA K = Θ.S10LB K := by
      ext i
      rw [memA, memB]
      exact and_congr_right fun hi ↦ (hfull i hi).1
    have hℓ : Even ℓ := by
      by_contra h
      have h1 := Nat.not_even_iff_odd.1 h
      have h2 := Nat.not_even_iff_odd.1 (fun h' ↦ h (hpar.2 h'))
      simp [(hsc hz s hsα (hLL ▸ hsB) hsB).2.1 p ℓ p' ℓ' hU h1 h2] at hs1
    have hW : ∀ i ∈ T.α, i ∉ Θ.S10LB K → (T.S10shift Θ S i = true ↔ i ∈ Θ.S10W K) :=
      fun i hi h1 ↦ (hsc hz i hi (hLL ▸ h1) h1).2.2 p ℓ p' ℓ' hU hℓ (hpar.1 hℓ)
    obtain ⟨hWarc, -, hdis, hun, -⟩ := hA3 (Or.inl ⟨p, ℓ, p', ℓ', hU⟩)
    rw [hLL] at hun
    obtain ⟨harc, hcard⟩ := hB1 k m hV hF
    have hm := hV.1
    have hsub : Θ.S10LB K ⊆ T.labels := fun i h ↦ T.mem_labels.2 (hAα i ((memB i).1 h).1)
    have hdisB : Disjoint (T.S10X Θ K ∪ Θ.S10W K) (Θ.S10LB K) := hun ▸ Finset.sdiff_disjoint
    rw [Finset.disjoint_union_left] at hdisB
    refine ⟨harc, by obtain ⟨q, hq⟩ := hev; omega, Θ.S10W K, ?_, hdis, hdisB.1, hdisB.2,
      (hW s hsα hsB).1 hs1, ?_, hWarc, hW, Or.inr ?_⟩
    · rw [← hun, Finset.sdiff_union_of_subset hsub]
    · rw [(hA2 p ℓ p' ℓ' hU).2]
      exact ((hArcs ι T Θ S K hf hz).2.2.2 p ℓ p' ℓ' hU hpar).2
    · by_contra hno
      push Not at hno
      have hbits : T.S10IsBits (Θ.S10LB K) fun _ ↦ false := by
        intro i hi j hj
        refine ⟨fun _ ↦ rfl, fun hij ↦ ?_⟩
        simpa using hno i hi j hj hij
      exact Nat.not_even_iff_odd.2 (hPar ι T Θ S K _ p ℓ p' ℓ' k m hf hz hAA hbits).1 hℓ

end S10Wst
end SignedPermutationSnarks
end GraphPuzzles
