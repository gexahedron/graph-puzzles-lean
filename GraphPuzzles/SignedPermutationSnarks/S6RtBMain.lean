module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Lemma 6.11: there is no obstruction if `|P| ≥ 4`

The label `r` stands at the first place of both rows of `T`. The blocks of an obstruction for
`T.erase {r}` are common intervals of the display of `T`, and primitivity of `P` makes them
disjoint from `P`. So the values `s_α` and `s_β` alternate along the labels of `P` that follow
`r` and along those that precede `r`, which contradicts (O4) at a second label of ratio `1`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6RtB

variable {ι : Type} [DecidableEq ι]

/-- An arc that contains the first label contains, with every label `i`, all labels before `i`
or all labels after `i`. -/
theorem arc_initial_or_final {l : List ι} (hl : l.Nodup) {P : Finset ι} {r : ι}
    (hP : Strip.IsCycArc l P) (h0 : l[0]? = some r) (hr : r ∈ P) {i : ι} (hi : i ∈ P) :
    (∀ j a, l[j]? = some a → j ≤ l.idxOf i → a ∈ P) ∨
      (∀ j a, l[j]? = some a → l.idxOf i ≤ j → a ∈ P) := by
  obtain ⟨s, hs, hmem⟩ := Strip.IsCycArc.exists_rank hl hP
  have hr0 : l.idxOf r = 0 := idxOf_eq_of_getElem? hl h0
  have h1 := ((hmem r).mp hr).2
  obtain ⟨hil, h2⟩ := (hmem i).mp hi
  have hin := List.idxOf_lt_length_iff.mpr hil
  rw [hr0] at h1
  by_cases his : l.idxOf i < s
  · left
    intro j a hj hji
    obtain ⟨ha, rfl⟩ := (getElem?_eq_some_iff_idxOf hl).mp hj
    refine (hmem a).mpr ⟨ha, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)] at h2 ⊢
    omega
  · by_cases hs0 : s = 0
    · subst hs0
      left
      intro j a hj hji
      obtain ⟨ha, rfl⟩ := (getElem?_eq_some_iff_idxOf hl).mp hj
      refine (hmem a).mpr ⟨ha, ?_⟩
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2 ⊢
      omega
    · right
      intro j a hj hji
      obtain ⟨ha, rfl⟩ := (getElem?_eq_some_iff_idxOf hl).mp hj
      have han := List.idxOf_lt_length_iff.mpr ha
      refine (hmem a).mpr ⟨ha, ?_⟩
      have e : l.idxOf a + l.length - s = (l.idxOf a - s) + l.length := by omega
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

/-- The values on a row from which the first label `r` of the arc `P` is removed: if they
alternate inside `P`, begin with `1` and end with `0`, and the row has even length, then the
value at a label of `P` is given by the parity of its rank. -/
theorem alternate_on_arc {l : List ι} {r : ι} (hl : (r :: l).Nodup) {P : Finset ι}
    (hP : Strip.IsCycArc (r :: l) P) (hr : r ∈ P) (hev : Even l.length) {s : ι → Bool}
    (halt : ∀ j i i', l[j]? = some i → l[j + 1]? = some i' → i ∈ P → i' ∈ P → s i ≠ s i')
    (hhead : ∀ i, l.head? = some i → s i = true)
    (hlast : ∀ i, l.getLast? = some i → s i = false) {i : ι} (hi : i ∈ P) (hil : i ∈ l) :
    s i = true ↔ Even (l.idxOf i) := by
  have hln : l.Nodup := (List.nodup_cons.mp hl).2
  have hri : r ≠ i := fun h ↦ (List.nodup_cons.mp hl).1 (h ▸ hil)
  have hidx : (r :: l).idxOf i = l.idxOf i + 1 := List.idxOf_cons_ne l hri
  have hget : l[l.idxOf i]? = some i := getElem?_idxOf_of_mem hil
  have hlt := List.idxOf_lt_length_iff.mpr hil
  rcases arc_initial_or_final hl hP (by simp) hr hi with h | h
  · have key : ∀ j a, l[j]? = some a → j ≤ l.idxOf i → (s a = true ↔ Even j) := by
      intro j
      induction j with
      | zero =>
        intro a ha _
        have : s a = true := hhead a (by rw [List.head?_eq_getElem?]; exact ha)
        simp [this]
      | succ j ih =>
        intro a ha hj
        obtain ⟨b, hb⟩ : ∃ b, l[j]? = some b :=
          ⟨l[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        have h1 := ih b hb (by omega)
        have h2 := halt j b a hb ha (h (j + 1) b (by simpa using hb) (by omega))
          (h (j + 2) a (by simpa using ha) (by omega))
        rw [Nat.even_add_one, ← h1]
        revert h2
        cases s a <;> cases s b <;> simp
    exact key _ i hget le_rfl
  · have key : ∀ d j a, j + d + 1 = l.length → l[j]? = some a → l.idxOf i ≤ j →
        (s a = true ↔ Even j) := by
      intro d
      induction d with
      | zero =>
        intro j a hj ha _
        have h0 : s a = false := hlast a (by
          rw [List.getLast?_eq_getElem?, show l.length - 1 = j by omega]; exact ha)
        have : ¬ Even j := by
          rw [← hj, Nat.add_zero, Nat.even_add_one] at hev
          exact hev
        simp [h0, this]
      | succ d ih =>
        intro j a hj ha hij
        obtain ⟨b, hb⟩ : ∃ b, l[j + 1]? = some b :=
          ⟨l[j + 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        have h1 := ih (j + 1) b (by omega) hb (by omega)
        have h2 := halt j a b ha hb (h (j + 1) a (by simpa using ha) (by omega))
          (h (j + 2) b (by simpa using hb) (by omega))
        rw [Nat.even_add_one] at h1
        revert h1 h2
        cases s a <;> cases s b <;> simp
    exact key (l.length - 1 - l.idxOf i) _ i (by omega) hget le_rfl

/-- A row from which its first label is erased. -/
theorem filter_erase_first {l l' : List ι} {r : ι} {V : Finset ι} (h : l = r :: l')
    (hl : l.Nodup) (hV : ∀ i ∈ l, i ∈ V) : l.filter (· ∈ V \ {r}) = l' := by
  subst h
  have hr := (List.nodup_cons.mp hl).1
  rw [List.filter_cons_of_neg (by simp), List.filter_eq_self]
  intro a ha
  have h1 : a ≠ r := fun e ↦ hr (e ▸ ha)
  simp [hV a (List.mem_cons_of_mem r ha), h1]

/-- A common interval that contains neither `r ∈ P` nor another label `a` is disjoint from the
primitive common interval `P` if `|P| ≥ 4`. -/
theorem disjoint_of_prim (hO : S6OverlapStatement) {T : Strip ι} {P J : Finset ι} {r a : ι}
    (hP : T.S6PrimCI P) (h4 : 4 ≤ P.card) (hr : r ∈ P) (hJ : T.IsCommonInterval J)
    (h2 : 2 ≤ J.card) (hrJ : r ∉ J) (ha : a ∈ T.labels) (haJ : a ∉ J) (har : a ≠ r) :
    J ∩ P = ∅ := by
  by_contra hne
  have hne : (J ∩ P).Nonempty := Finset.ne_empty_iff_nonempty.mp hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxJ, hxP⟩ := Finset.mem_inter.mp hx
  have hPJ : ¬ P ⊆ J := fun h ↦ hrJ (h hr)
  have hJP : ¬ J ⊆ P := by
    intro h
    rcases hP.2 J h hJ with h' | h'
    · omega
    · exact hrJ (h' ▸ hr)
  by_cases hU : J ∪ P = T.labels
  · have hsub : T.labels \ J ⊆ P := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
      rw [← hU] at hy1
      exact (Finset.mem_union.mp hy1).resolve_left hy2
    rcases hP.2 _ hsub hJ.compl with h' | h'
    · have : ({r, a} : Finset ι) ⊆ T.labels \ J := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_sdiff.mpr ⟨hP.1.subset hr, hrJ⟩
        · rw [Finset.mem_singleton.mp hy]
          exact Finset.mem_sdiff.mpr ⟨ha, haJ⟩
      have h3 := Finset.card_le_card this
      rw [Finset.card_pair har.symm] at h3
      omega
    · rw [← h'] at hxP
      exact (Finset.mem_sdiff.mp hxP).2 hxJ
  · obtain ⟨hcu, hd⟩ := hO ι T J P hJ hP.1
    obtain ⟨hi, -⟩ := hcu ⟨x, hx⟩ hU
    have hd := (hd hJP hPJ).2
    have hc := Finset.card_sdiff_add_card_inter P J
    rw [Finset.inter_comm P J] at hc
    rcases hP.2 _ Finset.inter_subset_right hi with h' | h'
    · rcases hP.2 _ Finset.sdiff_subset hd with h'' | h''
      · omega
      · rw [← h''] at hxP
        exact (Finset.mem_sdiff.mp hxP).2 hxJ
    · rw [← h'] at hr
      exact hrJ (Finset.mem_inter.mp hr).1

/-- **Lemma 6.11**, the case `|P| ≥ 4`: there is no obstruction. -/
theorem s6RootObsStatement (hO : S6OverlapStatement) : S6RootObsStatement := by
  intro ι _ T r t P hodd hα hβ hP h4 hr ⟨i, hiP, hir, hρ⟩ ht ⟨𝒥, sα, sβ, hob⟩
  obtain ⟨α', eα⟩ : ∃ α', T.α = r :: α' := by
    cases h : T.α with
    | nil => simp [h] at hα
    | cons x l => rw [h] at hα; simp at hα; exact ⟨l, by rw [hα]⟩
  obtain ⟨β', eβ⟩ : ∃ β', T.β = r :: β' := by
    cases h : T.β with
    | nil => simp [h] at hβ
    | cons x l => rw [h] at hβ; simp at hβ; exact ⟨l, by rw [hβ]⟩
  have hnA : (r :: α').Nodup := eα ▸ T.nodup
  have hnB : (r :: β').Nodup := eβ ▸ T.perm.nodup_iff.mp T.nodup
  have hUα : (T.erase {r}).α = α' :=
    filter_erase_first eα T.nodup fun i hi ↦ List.mem_toFinset.mpr hi
  have hUβ : (T.erase {r}).β = β' :=
    filter_erase_first eβ (T.perm.nodup_iff.mp T.nodup)
      fun i hi ↦ List.mem_toFinset.mpr (T.perm.mem_iff.mpr hi)
  have hlen : T.len = α'.length + 1 := by simp [Strip.len, eα]
  have hlenB : β'.length = α'.length := by
    have := T.perm.length_eq
    simpa [eα, eβ] using this.symm
  have hUlen : (T.erase {r}).len = α'.length := by rw [Strip.len, hUα]
  have hev : Even α'.length := by
    rw [hlen, Nat.odd_add_one, Nat.not_odd_iff_even] at hodd
    exact hodd
  have hiT : i ∈ T.α := List.mem_toFinset.mp (hP.1.subset hiP)
  have hiA : i ∈ α' := by
    rw [eα] at hiT
    exact (List.mem_cons.mp hiT).resolve_left hir
  have hiB : i ∈ β' := by
    have := T.perm.mem_iff.mp hiT
    rw [eβ] at this
    exact (List.mem_cons.mp this).resolve_left hir
  -- the first label after `r`
  obtain ⟨a, l, ea⟩ : ∃ a l, α' = a :: l := by
    cases h : α' with
    | nil => simp [h] at hiA
    | cons x l => exact ⟨x, l, rfl⟩
  have haA : a ∈ α' := by simp [ea]
  have har : a ≠ r := fun h ↦ (List.nodup_cons.mp hnA).1 (h ▸ haA)
  have hsa : sα a = true := hob.O3A.1 a (by rw [hUα, ea]; rfl)
  -- the blocks are disjoint from `P`
  have hdis : ∀ J ∈ 𝒥, J ∩ P = ∅ := by
    intro J hJ
    obtain ⟨⟨p, q, hne, hp, hq, hA, hB⟩, h2⟩ := hob.blocks J hJ
    rw [hUlen] at hp hq
    have hb : T.IsBlockAt J (p + 1) (q + 1) := by
      refine ⟨hne, by omega, by omega, ?_, ?_⟩
      · rw [Strip.segA, hUα] at hA
        rw [Strip.segA, eα, List.drop_succ_cons]
        exact hA
      · rw [Strip.segB, hUβ] at hB
        rw [Strip.segB, eβ, List.drop_succ_cons]
        exact hB
    have hrJ : r ∉ J := by
      intro h
      rw [← hA, List.mem_toFinset, Strip.segA, hUα] at h
      exact (List.nodup_cons.mp hnA).1 (List.mem_of_mem_drop (List.mem_of_mem_take h))
    have haJ : a ∉ J := by
      intro h
      have := ((hob.O1 J hJ).2 a h).1
      rw [hsa] at this
      cases this
    exact disjoint_of_prim hO hP h4 hr (hb.isCommonInterval (by omega)) h2 hrJ
      (List.mem_toFinset.mpr (by rw [eα]; exact List.mem_cons_of_mem r haA)) haJ har
  have hout : ∀ x ∈ P, ∀ J ∈ 𝒥, x ∉ J := by
    intro x hx J hJ hxJ
    have := Finset.mem_inter.mpr ⟨hxJ, hx⟩
    rw [hdis J hJ] at this
    simp at this
  have hA := alternate_on_arc (s := sα) hnA (eα ▸ hP.1.1) hr hev
    (fun j x y hx hy hxP _ ↦ (hob.O2A j x y (hUα ▸ hx) (hUα ▸ hy)).resolve_left
      fun ⟨J, hJ, h, _⟩ ↦ hout x hxP J hJ h)
    (fun x hx ↦ hob.O3A.1 x (hUα ▸ hx)) (fun x hx ↦ hob.O3A.2 x (hUα ▸ hx)) hiP hiA
  have hB := alternate_on_arc (s := sβ) hnB (eβ ▸ hP.1.2) hr (hlenB ▸ hev)
    (fun j x y hx hy hxP _ ↦ (hob.O2B j x y (hUβ ▸ hx) (hUβ ▸ hy)).resolve_left
      fun ⟨J, hJ, h, _⟩ ↦ hout x hxP J hJ h)
    (fun x hx ↦ hob.O3B.1 x (hUβ ▸ hx)) (fun x hx ↦ hob.O3B.2 x (hUβ ▸ hx)) hiP hiB
  have h4' := hob.O4 i (hUα ▸ hiA) (hout i hiP)
  have ht' := ht i (hUα ▸ hiA)
  have hρ' : (T.erase {r}).ρ i = 1 := hρ
  rw [Strip.rkA, Strip.rkB, hUα, hUβ, hρ'] at ht'
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero,
    ← Nat.not_even_iff_odd, Nat.even_add] at ht'
  rw [← hA, ← hB] at ht'
  revert h4' ht'
  cases sα i <;> cases sβ i <;> cases t i <;> simp

end S6RtB
end SignedPermutationSnarks
end GraphPuzzles
