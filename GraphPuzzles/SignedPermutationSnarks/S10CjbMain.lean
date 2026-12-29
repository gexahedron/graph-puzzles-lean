module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 10: Case 4 of the proof of Lemma 10.6, the set `T = V ∖ J`

`s10Case4Statement`: if `K` has one `A`-run, with the label set `J`, then `V ∖ J` is a shore of the
failed test, except for a test at a label with (4c).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Cjb

variable {ι : Type} [DecidableEq ι]

/-! ## Cyclic orders -/

theorem cycAdj_next {l : List ι} (hl : l.Nodup) (h2 : 2 ≤ l.length) {i : ι} (hi : i ∈ l) :
    Strip.CycAdj l i (cycNext l i) := by
  have hk := List.idxOf_lt_length_iff.mpr hi
  have hm : (l.idxOf i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have he : cycNext l i = l[(l.idxOf i + 1) % l.length] := by
    rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hx : l.idxOf (cycNext l i) = (l.idxOf i + 1) % l.length := by
    rw [he, hl.idxOf_getElem]
  refine ⟨hi, he ▸ List.getElem_mem hm, fun h ↦ ?_, Or.inl hx.symm⟩
  rw [← h] at hx
  rcases Nat.lt_or_ge (l.idxOf i + 1) l.length with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at hx; omega
  · rw [show l.idxOf i + 1 = l.length by omega, Nat.mod_self] at hx; omega

theorem cycAdj_dirRow {l : List ι} (hl : l.Nodup) (d : Bool) {i j : ι} :
    Strip.CycAdj (dirRow d l) i j ↔ Strip.CycAdj l i j := by
  cases d
  · exact Strip.cycAdj_reverse hl
  · exact Iff.rfl

theorem cycAdj_rotate {l : List ι} (hl : l.Nodup) (r : ℕ) {i j : ι} :
    Strip.CycAdj (l.rotate r) i j ↔ Strip.CycAdj l i j := by
  induction r with
  | zero => rw [List.rotate_zero]
  | succ r ih =>
    rw [← List.rotate_rotate, Strip.cycAdj_rotate_one (List.nodup_rotate.mpr hl), ih]

/-- A function that has equal values at the ends of all edges inside an arc is constant on it. -/
theorem const_on_arc {l : List ι} (hl : l.Nodup) {J : Finset ι} (hJ : Strip.IsCycArc l J)
    {κ : ι → Bool} (h : ∀ i ∈ J, ∀ j ∈ J, Strip.CycAdj l i j → κ i = κ j) :
    ∀ i ∈ J, ∀ j ∈ J, κ i = κ j := by
  obtain ⟨-, hlt, r, hr⟩ := hJ
  have hm : (l.rotate r).Nodup := List.nodup_rotate.mpr hl
  have hlen : (l.rotate r).length = l.length := List.length_rotate _ _
  have hin : ∀ k (hk : k < J.card), (l.rotate r)[k]'(by omega) ∈ J := by
    intro k hk
    have : (l.rotate r)[k]'(by omega) ∈ ((l.rotate r).take J.card).toFinset := by
      rw [List.mem_toFinset, List.mem_take_iff_getElem]
      exact ⟨k, by omega, rfl⟩
    rwa [hr] at this
  have hc : ∀ k (hk : k < J.card),
      κ ((l.rotate r)[k]'(by omega)) = κ ((l.rotate r)[0]'(by omega)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      refine (h _ (hin k (by omega)) _ (hin (k + 1) hk) ((cycAdj_rotate hl r).mp ?_)).symm
      refine ⟨List.getElem_mem _, List.getElem_mem _, fun he ↦ ?_, Or.inl ?_⟩
      · have := (hm.getElem_inj_iff).mp he
        omega
      · rw [hm.idxOf_getElem, hm.idxOf_getElem, Nat.mod_eq_of_lt (by omega)]
  have hall : ∀ i ∈ J, κ i = κ ((l.rotate r)[0]'(by omega)) := by
    intro i hi
    have : i ∈ ((l.rotate r).take J.card).toFinset := by rwa [hr]
    rw [List.mem_toFinset, List.mem_take_iff_getElem] at this
    obtain ⟨k, hk, rfl⟩ := this
    exact hc k (by omega)
  intro i hi j hj
  rw [hall i hi, hall j hj]

/-- The first label of the `A`-path of the test at the edge from `x` to the next label. -/
theorem exists_head {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length) {x : ι} (hx : x ∈ l) :
    ∃ a, (labelsAfter l x).tail.head? = some a ∧ a ∈ l ∧ a ≠ x ∧ a ≠ cycNext l x := by
  have hk := List.idxOf_lt_length_iff.mpr hx
  have hlen : (l.rotate (l.idxOf x)).length = l.length := List.length_rotate _ _
  have hm : (l.rotate (l.idxOf x)).Nodup := List.nodup_rotate.mpr hl
  have e0 : (l.rotate (l.idxOf x))[0]'(by omega) = x := by
    simp [List.getElem_rotate, Nat.mod_eq_of_lt hk]
  have e1 : (l.rotate (l.idxOf x))[1]'(by omega) = cycNext l x := by
    have hm : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
    rw [cycNext, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    simp [List.getElem_rotate, Nat.add_comm]
  refine ⟨(l.rotate (l.idxOf x))[2]'(by omega), ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [labelsAfter, List.head?_eq_getElem?, List.getElem?_tail, List.getElem?_tail]
    exact List.getElem?_eq_getElem _
  · exact List.mem_rotate.mp (List.getElem_mem _)
  · have := hm.getElem_inj_iff.mp (h.trans e0.symm)
    omega
  · have := hm.getElem_inj_iff.mp (h.trans e1.symm)
    omega

/-! ## Case 4 -/

omit [DecidableEq ι] in
theorem oneRun_of_s10One {Θ : TestGraph ι} {K : Finset (TV ι)} (h : Θ.S10One K) :
    ∃ p ℓ, TestGraph.OneRun .u Θ.A K p ℓ ∧ Odd ℓ := by
  rcases h.2 with ⟨p, ℓ, k, ℓ', h, hs⟩ | ⟨p, ℓ, hs⟩
  · exact ⟨p, ℓ, hs.1, hs.2.1⟩
  · exact ⟨p, ℓ, hs.1, hs.2.1⟩

variable {T : Strip ι} {Θ : TestGraph ι} {S K : Finset (TV ι)}

/-- No `B`-edge inside `V ∖ J` is a break. -/
theorem no_break (hJ : S10Case4JStatement) (hShift : S10ShiftStatement) (hRev : S10RevStatement)
    (hs : T.S10Simple) (hf : T.S10Fail Θ S K) (h1 : Θ.S10One K) {i j : ι}
    (hi : i ∈ T.labels \ Θ.S10LA K) (hj : j ∈ T.labels \ Θ.S10LA K) (hij : T.BAdj i j) :
    T.bitR i ≠ T.bitR j := by
  obtain ⟨p, ℓ, hr, hodd⟩ := oneRun_of_s10One h1
  have hB : ∀ i j, i ∈ T.labels \ Θ.S10LA K → j ∈ T.labels \ Θ.S10LA K → T.BAdj i j →
      i ∉ Θ.S10LB K := by
    intro i j hi hj hij hiB
    have hiA := (Finset.mem_sdiff.mp hi).2
    have hjA := (Finset.mem_sdiff.mp hj).2
    rcases (hJ ι T Θ S K hs hf h1).2.2.2.2 with h | ⟨h, -, -, he, -, hn, hp⟩ | ⟨h, -, -, he, -⟩
    · exact hiA (h ▸ hiB)
    · rw [he, Finset.mem_insert] at hiB
      rcases hiB with rfl | hiB
      · rcases (((hRev ι T.β T.nodup_β).2.2.2 i j).mp hij).2.2 with rfl | rfl
        · exact hjA hn
        · exact hjA hp
      · exact hiA hiB
    · exact hiA (he ▸ Finset.mem_insert_of_mem hiB)
  have hiB := hB i j hi hj hij
  have hjB := hB j i hj hi hij.symm
  rw [Finset.mem_sdiff, Strip.mem_labels] at hi hj
  obtain ⟨ha, -, hc, -⟩ := hShift ι T Θ S K hf
  have h0 := (hc h1.1 i hi.1 hi.2 hiB).1 p ℓ hr hodd
  have h0' := (hc h1.1 j hj.1 hj.2 hjB).1 p ℓ hr hodd
  intro he
  exact (ha i j hij hiB hjB).mp he (h0.trans h0'.symm)

/-- `V ∖ J` is balanced and tight if it has three labels. -/
theorem base (hJ : S10Case4JStatement) (hShift : S10ShiftStatement) (hBd : S10BdStatement)
    (hCross : S10CrossStatement) (hRev : S10RevStatement)
    (hs : T.S10Simple) (hf : T.S10Fail Θ S K) (h1 : Θ.S10One K)
    (h3 : 3 ≤ (T.labels \ Θ.S10LA K).card) : T.S10Base (T.labels \ Θ.S10LA K) := by
  obtain ⟨harc, hJ3, hJn, hruns, -⟩ := hJ ι T Θ S K hs hf h1
  have hsub : Θ.S10LA K ⊆ T.labels := harc.subset
  have hne : Θ.S10LA K ≠ T.α.toFinset := by
    intro h
    have := T.card_labels
    rw [← T.toFinset_α, ← h] at this
    omega
  have hA := (((hCross ι T.α (Θ.S10LA K) T.nodup_α hsub).2.2 harc.1 hne).2.1).mpr harc
  have hbd := hBd ι T (Θ.S10LA K) hsub
  refine ⟨⟨Finset.sdiff_subset, by omega, ?_, by rw [hbd.2, hbd.1, hA, hruns]⟩,
    ⟨fun _ ↦ false, fun i hi j hj ↦ ⟨fun _ ↦ rfl, fun hij ↦ ?_⟩⟩, h3⟩
  · rw [Strip.card_compl hsub]; omega
  · simp [no_break hJ hShift hRev hs hf h1 hi hj hij]

/-- Property (ii): no switching puts all negative edges inside `V ∖ J`. -/
theorem propII (hJ : S10Case4JStatement) (hShift : S10ShiftStatement)
    (hBound : S10BreakBoundStatement) (hCross : S10CrossStatement) (hRev : S10RevStatement)
    (hs : T.S10Simple) (hD : 5 ≤ T.breaks) (hf : T.S10Fail Θ S K) (h1 : Θ.S10One K)
    (κ : ι → Bool) : ¬ T.S10PutsInside κ (T.labels \ Θ.S10LA K) := by
  intro hκ
  obtain ⟨harc, -, -, hruns, -⟩ := hJ ι T Θ S K hs hf h1
  have hsub : Θ.S10LA K ⊆ T.labels := harc.subset
  have hout : ∀ i ∈ Θ.S10LA K, ∀ j,
      ¬ (i ∈ T.labels \ Θ.S10LA K ∧ j ∈ T.labels \ Θ.S10LA K) :=
    fun i hi j h ↦ (Finset.mem_sdiff.mp h.1).2 hi
  have hconst := const_on_arc T.nodup_α harc (κ := κ)
    fun i hi j _ hij ↦ (hκ i j (hout i hi j)).1 hij
  have hB : S10runs T.β (T.labels \ Θ.S10LA K) = 2 := by
    have := (hCross ι T.β (Θ.S10LA K) T.nodup_β (by rwa [T.toFinset_β])).2.1
    rwa [T.toFinset_β, hruns] at this
  have := hBound ι T (T.labels \ Θ.S10LA K) ∅ hs.odd hs.five Finset.sdiff_subset
    (fun i j hij hbit ↦ Or.inl fun hiff ↦ by
      have hi : i ∈ T.labels := T.mem_labels_β.mpr hij.1
      have hj : j ∈ T.labels := T.mem_labels_β.mpr hij.2.1
      by_cases hiX : i ∈ T.labels \ Θ.S10LA K
      · exact no_break hJ hShift hRev hs hf h1 hiX (hiff.mp hiX) hij hbit
      · have hjX := fun h ↦ hiX (hiff.mpr h)
        have hiJ : i ∈ Θ.S10LA K := by
          by_contra h; exact hiX (Finset.mem_sdiff.mpr ⟨hi, h⟩)
        have hjJ : j ∈ Θ.S10LA K := by
          by_contra h; exact hjX (Finset.mem_sdiff.mpr ⟨hj, h⟩)
        exact ((hκ i j (hout i hiJ j)).2 hij).mp hbit (hconst i hiJ j hjJ))
  rw [hB, Finset.card_empty] at this
  omega

/-- **Case 4** of the proof of Lemma 10.6, the set `V ∖ J`. -/
theorem s10Case4Statement (hJ : S10Case4JStatement) (hShift : S10ShiftStatement)
    (hAGeo : S10AGeoStatement) (hBGeo : S10BGeoStatement) (hArcs : S10ArcsStatement)
    (hArcsR : S10ArcsRStatement) (hTwo : S10TwoArcsStatement) (hFirst : S10FirstStatement)
    (hBd : S10BdStatement) (hBound : S10BreakBoundStatement) (hCross : S10CrossStatement)
    (hRev : S10RevStatement) : S10Case4Statement := by
  intro ι _ T Θ S K hs hD hf h1
  have h5 : 5 ≤ T.α.length := hs.five
  have h5' : 5 ≤ T.β.length := T.perm.length_eq ▸ h5
  refine ⟨?_, ?_⟩
  · rintro d r hr rfl hAB
    obtain ⟨p, ℓ, hrun, -⟩ := oneRun_of_s10One h1
    obtain ⟨-, -, -, hX, -⟩ := (hAGeo ι T _ S K hf).1 p ℓ hrun
    obtain ⟨hXarc, hrX, hnX, hev, c, hc, hpos⟩ := hArcsR ι T d r S K hr hf (Or.inl h1)
    rw [hX] at hXarc hrX hnX hev hpos
    obtain ⟨-, -, hnB, hpB⟩ := (hBGeo ι T _ S K hf).2.2.1 d r hr rfl
    have hrβ := T.mem_β_iff.mpr hr
    obtain ⟨-, -, hnm, hpm, -⟩ := (hRev ι T.β T.nodup_β).1 r hrβ
    have hnB' : cycNext T.β r ∈ T.labels \ (T.testR d r).S10LA K :=
      Finset.mem_sdiff.mpr ⟨T.mem_labels_β.mpr hnm, fun h ↦ hnB (hAB h)⟩
    have hpB' : cycPrev T.β r ∈ T.labels \ (T.testR d r).S10LA K :=
      Finset.mem_sdiff.mpr ⟨T.mem_labels_β.mpr hpm, fun h ↦ hpB (hAB h)⟩
    have hrunX := ((hTwo ι T.α _ (T.labels \ (T.testR d r).S10LA K) T.nodup_α hXarc).1).1
    have h3 : 3 ≤ (T.labels \ (T.testR d r).S10LA K).card := by
      have ha : T.AAdj r (cycNext (dirRow d T.α) r) := by
        refine (cycAdj_dirRow T.nodup_α d).mp (cycAdj_next ?_ ?_ ?_) <;> cases d <;>
          simp [dirRow, T.nodup_α, hr] <;> omega
      have hb : T.BAdj r (cycNext T.β r) := cycAdj_next T.nodup_β (by omega) hrβ
      have hne : cycNext (dirRow d T.α) r ≠ cycNext T.β r := fun h ↦ hs.noAdj _ _ ⟨h ▸ ha, hb⟩
      rw [← Finset.card_eq_three.mpr ⟨_, _, _, ha.ne, hb.ne, hne, rfl⟩]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    refine ⟨⟨base hJ hShift hBd hCross hRev hs hf h1 h3, hrX, hnB', hpB', hnX,
      _, hrunX, hrX, hev, c, hc, hpos⟩,
      fun ⟨κ, hκ⟩ ↦ propII hJ hShift hBound hCross hRev hs hD hf h1 κ hκ, ?_⟩
    intro d' v hv _ _ hprev _
    refine hFirst ι T.α _ _ d d' v r c T.nodup_α hrunX hev hc hpos ?_ hprev
    rcases (((hRev ι T.β T.nodup_β).2.2.2 r v).mp hv).2.2 with rfl | rfl
    · exact hnB'
    · exact hpB'
  · rintro x hx rfl
    obtain ⟨hxA, -, hyA, -⟩ := (hBGeo ι T _ S K hf).2.2.2 x hx rfl
    have hxy := cycAdj_next T.nodup_α (by omega) hx
    have hxX : x ∈ T.labels \ (T.testE x).S10LA K :=
      Finset.mem_sdiff.mpr ⟨T.mem_labels.mpr hx, hxA⟩
    have hyX : cycNext T.α x ∈ T.labels \ (T.testE x).S10LA K :=
      Finset.mem_sdiff.mpr ⟨T.mem_labels.mpr hxy.2.1, hyA⟩
    have h3 : 3 ≤ (T.labels \ (T.testE x).S10LA K).card := by
      obtain ⟨a, ha, ham, hax, hay⟩ := exists_head T.nodup_α (by omega) hx
      have haX : a ∈ T.labels \ (T.testE x).S10LA K :=
        Finset.mem_sdiff.mpr ⟨T.mem_labels.mpr ham, (hArcs ι T _ S K hf h1.1).1 a ha⟩
      rw [← Finset.card_eq_three.mpr ⟨_, _, _, hxy.ne, hax.symm, hay.symm, rfl⟩]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> assumption
    exact ⟨base hJ hShift hBd hCross hRev hs hf h1 h3, hxX, hyX,
      fun κ hκ ↦ absurd hκ (propII hJ hShift hBound hCross hRev hs hD hf h1 κ)⟩

end S10Cjb
end SignedPermutationSnarks
end GraphPuzzles
