module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Signed permutation snarks: shores of failed tests, Case 2 (`z ∈ K`)

`s10Case2Statement`: if `z ∈ K`, the set `V ∖ I` is a shore of the test at the edge `xy`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Czz

variable {ι : Type} [DecidableEq ι]

/-- The cyclic order read from `x` begins with `x` and the next label. -/
theorem rotate_eq (l : List ι) (hl : 2 ≤ l.length) (x : ι) (hx : x ∈ l) :
    l.rotate (l.idxOf x) = x :: cycNext l x :: (labelsAfter l x).tail := by
  have hi : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx
  have h0 : (l.rotate (l.idxOf x))[0]? = some x := by
    rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hi,
      List.getElem?_eq_getElem hi, List.getElem_idxOf]
  have h1 : (l.rotate (l.idxOf x))[1]? = some (cycNext l x) := by
    have hm : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
    rw [List.getElem?_rotate (by omega), Nat.add_comm 1, List.getElem?_eq_getElem hm]
    simp [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  unfold labelsAfter
  generalize l.rotate (l.idxOf x) = m at h0 h1
  match m, h0, h1 with
  | a :: b :: m, h0, h1 => simp_all

/-- `x` and `y` are different and do not lie on the `A`-path of the test at `xy`. -/
theorem ends_notMem (l : List ι) (hn : l.Nodup) (hl : 2 ≤ l.length) (x : ι) (hx : x ∈ l) :
    x ≠ cycNext l x ∧ x ∉ (labelsAfter l x).tail ∧ cycNext l x ∉ (labelsAfter l x).tail := by
  have h : (l.rotate (l.idxOf x)).Nodup := List.nodup_rotate.2 hn
  rw [rotate_eq l hl x hx] at h
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

/-- **Lemma 10.6, Case 2.** -/
theorem s10Case2Statement (hShift : S10ShiftStatement) (hA : S10AGeoStatement)
    (hB : S10BGeoStatement) (hBd : S10BdStatement) (hCross : S10CrossStatement)
    (hRev : S10RevStatement) : S10Case2Statement := by
  intro ι _ T x S K hx hF hZ
  have hlen : 5 ≤ T.α.length := hF.five
  obtain ⟨hxy, hxA, hyA⟩ := ends_notMem T.α T.nodup_α (by omega) x hx
  obtain ⟨-, -, hG, hXe⟩ := hA ι T _ S K hF
  obtain ⟨hWarc, -, hdis, hcup, hruns, hrunX, hrunW⟩ := hG (Or.inr hZ)
  have hXeq := hXe x hx rfl hZ
  obtain ⟨hB1, -, -, hB4⟩ := hB ι T _ S K hF
  obtain ⟨-, hxB, -, hyB⟩ := hB4 x hx rfl
  obtain ⟨hR, -, -, hAdj⟩ := hRev ι T.α T.nodup_α
  have hy : cycNext T.α x ∈ T.α := (hR x hx).2.2.1
  obtain ⟨p, q, k, m, hp, hpq, hq, hout, hE, hm, hNo, hFull⟩ := hZ
  obtain ⟨hIarc, hIcard⟩ := hB1 k m hE hNo
  have hAB : (T.testE x).S10LA K = (T.testE x).S10LB K := by
    ext i
    simp only [TestGraph.S10LA, TestGraph.S10LB, Finset.mem_filter, List.mem_toFinset]
    exact and_congr_right fun hi ↦ (hFull i hi).1
  have hzK : TV.z ∈ K := by
    by_contra hz
    have h0 : 0 < (T.testE x).A.length := by omega
    have hhead := (hF.bar.z_comp rfl hz).2.1 _ (List.head?_eq_getElem?.trans
      (List.getElem?_eq_getElem h0))
    have hK := (hout 0 _ (List.getElem?_eq_getElem h0)).2 (Or.inl hp)
    exact (Finset.mem_sdiff.1 (hF.bar.comp.2.1 hK)).2 hhead
  rw [hAB] at hcup hruns hrunX hrunW
  have hsub : (T.testE x).S10LB K ⊆ T.labels := by
    intro i hi
    have hi' : i ∈ (T.testE x).A := List.mem_toFinset.1 (Finset.mem_filter.1 hi).1
    exact T.mem_labels.2 (List.mem_rotate.1 (List.mem_of_mem_tail (List.mem_of_mem_tail hi')))
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [T.card_labels] at hcard
  have hI2 : 2 ≤ ((T.testE x).S10LB K).card := by
    have h1 := hE.1
    obtain ⟨a, ha⟩ := hm
    omega
  have hT3 : 3 ≤ (T.labels \ (T.testE x).S10LB K).card := by
    have hW1 := hWarc.1.card_pos
    have hX2 : (T.S10X (T.testE x) K).card = 2 := by rw [hXeq, Finset.card_pair hxy]
    rw [hcup, Finset.card_union_of_disjoint hdis]
    omega
  have hrunB : S10runs T.β (T.labels \ (T.testE x).S10LB K) = 1 := by
    have hsub' : (T.testE x).S10LB K ⊆ T.β.toFinset := by rwa [T.toFinset_β]
    obtain ⟨-, h2, h3⟩ := hCross ι T.β _ T.nodup_β hsub'
    rw [T.toFinset_β] at h2 h3
    rw [h2]
    refine (h3 hIarc.1 ?_).2.1.2 hIarc
    intro h
    exact hxB (h ▸ T.mem_labels.2 hx)
  have hrunXY : S10IsRun T.α (T.labels \ (T.testE x).S10LB K) {x, cycNext T.α x} := hXeq ▸ hrunX
  have hbits : T.S10IsBits (T.labels \ (T.testE x).S10LB K) (T.S10shift (T.testE x) S) := by
    obtain ⟨hS1, -, -, hS4⟩ := hShift ι T _ S K hF
    intro i hi j hj
    refine ⟨fun hadj ↦ ?_, fun hadj ↦
      hS1 i j hadj (Finset.mem_sdiff.1 hi).2 (Finset.mem_sdiff.1 hj).2⟩
    obtain ⟨-, -, hij⟩ := (hAdj i j).1 hadj
    have hstay : ∀ P, S10IsRun T.α (T.labels \ (T.testE x).S10LB K) P → i ∈ P → j ∈ P := by
      intro P hP hiP
      rcases hij with rfl | rfl
      · exact (hP.2.2 i hiP).1 hj
      · exact (hP.2.2 i hiP).2 hj
    rcases Finset.mem_union.1 (hcup ▸ hi) with hiX | hiW
    · have hzero : ∀ a ∈ T.S10X (T.testE x) K, T.S10shift (T.testE x) S a = false := by
        intro a ha
        have hna : a ∉ (T.testE x).A := by
          rw [hXeq, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hxA
          · exact hyA
        simp [Strip.S10shift, hna]
      rw [hzero i hiX, hzero j (hstay _ hrunX hiX)]
    · have hjW := hstay _ hrunW hiW
      have hWA : ∀ a ∈ (T.testE x).S10W K, a ∈ (T.testE x).A := fun a ha ↦
        List.mem_toFinset.1 (Finset.mem_filter.1 ha).1
      have hiB := (Finset.mem_sdiff.1 hi).2
      have hjB := (Finset.mem_sdiff.1 hj).2
      exact hS4 hzK i (hWA i hiW) j (hWA j hjW) (hAB ▸ hiB) hiB (hAB ▸ hjB) hjB
  refine ⟨⟨⟨Finset.sdiff_subset, by omega, by omega, ?_⟩, ⟨_, hbits⟩, hT3⟩,
    Finset.mem_sdiff.2 ⟨T.mem_labels.2 hx, hxB⟩, Finset.mem_sdiff.2 ⟨T.mem_labels.2 hy, hyB⟩,
    fun _ _ ↦ ⟨hrunB, hruns, hrunXY⟩⟩
  rw [(hBd ι T _ Finset.sdiff_subset).1, hruns, hrunB]

end S10Czz
end SignedPermutationSnarks
end GraphPuzzles
