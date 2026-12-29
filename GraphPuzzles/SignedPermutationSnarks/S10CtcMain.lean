module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Section 10, Lemma 10.6, Case 3: property (iii)

Two `A`-runs of `K`. Let `v` be a `B`-neighbour of `r` of bit `0` that is the first label of its
`A`-run of `V ∖ I`. If `v` is in the run of `r`, this is `S10FirstStatement`. If `v` is between the two
`A`-runs of `K`, the runs are odd by Lemma 10.1, and Lemma 10.2 (a), (b) gives the parity.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Ctc

section Lists

variable {ι : Type} [DecidableEq ι]

theorem add_mod_cases {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b < n ∧ (a + b) % n = a + b) ∨ (n ≤ a + b ∧ (a + b) % n = a + b - n) := by
  rcases Nat.lt_or_ge (a + b) n with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

theorem idxOf_of_getElem? {l : List ι} (hl : l.Nodup) {i : ι} {k : ℕ} (h : l[k]? = some i) :
    l.idxOf i = k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hl.idxOf_getElem k hk

/-- `r` followed by the other labels is a rotation of the row. -/
theorem cons_labelsAfter {l : List ι} {r : ι} (hr : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hm := List.idxOf_lt_length_iff.2 hr
  have h0 : (l.rotate (l.idxOf r))[0]? = some r := by
    rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hm,
      List.getElem?_eq_getElem hm, List.getElem_idxOf]
  unfold labelsAfter
  cases h : l.rotate (l.idxOf r) with
  | nil => simp [h] at h0
  | cons a t => simp only [h, List.getElem?_cons_zero, Option.some.injEq] at h0; simp [h0]

theorem length_labelsAfter {l : List ι} {r : ι} (hr : r ∈ l) :
    (labelsAfter l r).length + 1 = l.length := by
  have := congrArg List.length (cons_labelsAfter hr)
  simpa using this

theorem mem_labelsAfter {l : List ι} {r i : ι} (hr : r ∈ l) (h : i ∈ labelsAfter l r) :
    i ∈ l := by
  have : i ∈ r :: labelsAfter l r := List.mem_cons_of_mem _ h
  rwa [cons_labelsAfter hr, List.mem_rotate] at this

theorem notMem_labelsAfter {l : List ι} {r : ι} (hl : l.Nodup) (hr : r ∈ l) :
    r ∉ labelsAfter l r := by
  have : (r :: labelsAfter l r).Nodup := by
    rw [cons_labelsAfter hr]; exact List.nodup_rotate.2 hl
  exact (List.nodup_cons.1 this).1

/-- The position in the row of the label at the position `j` after `r`. -/
theorem idxOf_after {l : List ι} {r i : ι} {j : ℕ} (hl : l.Nodup) (hr : r ∈ l)
    (h : (labelsAfter l r)[j]? = some i) :
    l.idxOf i = (l.idxOf r + (j + 1)) % l.length := by
  have hj := (List.getElem?_eq_some_iff.1 h).1
  have hn := length_labelsAfter hr
  have h1 : (r :: labelsAfter l r)[j + 1]? = some i := by simpa using h
  rw [cons_labelsAfter hr, List.getElem?_rotate (by omega)] at h1
  rw [idxOf_of_getElem? hl h1, Nat.add_comm]

theorem cycNext_after {l : List ι} {r i i' : ι} {j : ℕ} (hl : l.Nodup) (hr : r ∈ l)
    (h : (labelsAfter l r)[j]? = some i) (h' : (labelsAfter l r)[j + 1]? = some i') :
    cycNext l i = i' := by
  have e := idxOf_after hl hr h
  have e' := idxOf_after hl hr h'
  have hi' := mem_labelsAfter hr (List.mem_of_getElem? h')
  have : (l.idxOf i + 1) % l.length = l.idxOf i' := by
    rw [e, e', Nat.mod_add_mod]; rfl
  unfold cycNext
  have hlt := List.idxOf_lt_length_iff.2 hi'
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem_idxOf]
  rfl

theorem dist_eq {l : List ι} {v r : ι} {D : ℕ} (hl : l.Nodup) (hD : D < l.length)
    (h : l[(D + l.idxOf v) % l.length]? = some r) : S10dist l v r = D := by
  unfold S10dist
  apply idxOf_of_getElem? (List.nodup_rotate.2 hl)
  rw [List.getElem?_rotate hD, h]

/-- The distance from the label at the position `j` after `r` to `r`. -/
theorem dist_after {l : List ι} {r v : ι} {j : ℕ} (hl : l.Nodup) (hr : r ∈ l)
    (h : (labelsAfter l r)[j]? = some v) : S10dist l v r = l.length - (j + 1) := by
  have hj := (List.getElem?_eq_some_iff.1 h).1
  have hn := length_labelsAfter hr
  have hm := List.idxOf_lt_length_iff.2 hr
  have hv := idxOf_after hl hr h
  apply dist_eq hl (by omega)
  have : (l.length - (j + 1) + l.idxOf v) % l.length = l.idxOf r := by
    rw [hv, Nat.add_mod_mod,
      show l.length - (j + 1) + (l.idxOf r + (j + 1)) = l.idxOf r + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  rw [this, List.getElem?_eq_getElem hm, List.getElem_idxOf]

/-- The same distance in the opposite direction. -/
theorem dist_after_reverse {l : List ι} {r v : ι} {j : ℕ} (hl : l.Nodup) (hr : r ∈ l)
    (h : (labelsAfter l r)[j]? = some v) : S10dist l.reverse v r = j + 1 := by
  have hj := (List.getElem?_eq_some_iff.1 h).1
  have hn := length_labelsAfter hr
  have hm := List.idxOf_lt_length_iff.2 hr
  have hv := idxOf_after hl hr h
  have hvl := List.idxOf_lt_length_iff.2 (mem_labelsAfter hr (List.mem_of_getElem? h))
  have hrev : ∀ i ∈ l, l.reverse[l.length - 1 - l.idxOf i]? = some i := by
    intro i hi
    have := List.idxOf_lt_length_iff.2 hi
    rw [List.getElem?_reverse (by omega),
      show l.length - 1 - (l.length - 1 - l.idxOf i) = l.idxOf i by omega,
      List.getElem?_eq_getElem this, List.getElem_idxOf]
  have hv' := idxOf_of_getElem? (List.nodup_reverse.2 hl)
    (hrev v (mem_labelsAfter hr (List.mem_of_getElem? h)))
  apply dist_eq (List.nodup_reverse.2 hl) (by rw [List.length_reverse]; omega)
  rw [hv', List.length_reverse]
  have : (j + 1 + (l.length - 1 - l.idxOf v)) % l.length = l.length - 1 - l.idxOf r := by
    rcases add_mod_cases (a := j + 1) (b := l.length - 1 - l.idxOf v) (n := l.length)
      (by omega) (by omega) with h1 | h1 <;>
    rcases add_mod_cases (a := l.idxOf r) (b := j + 1) (n := l.length)
      (by omega) (by omega) with h2 | h2 <;> omega
  rw [this, hrev r hr]

omit [DecidableEq ι] in
theorem dirRow_nodup {l : List ι} (hl : l.Nodup) (d : Bool) : (dirRow d l).Nodup := by
  cases d
  · exact List.nodup_reverse.2 hl
  · exact hl

omit [DecidableEq ι] in
theorem mem_dirRow {l : List ι} {d : Bool} {i : ι} : i ∈ dirRow d l ↔ i ∈ l := by
  cases d <;> simp [dirRow]

omit [DecidableEq ι] in
theorem length_dirRow {l : List ι} {d : Bool} : (dirRow d l).length = l.length := by
  cases d <;> simp [dirRow]

omit [DecidableEq ι] in
theorem dirRow_of_ne {l : List ι} {d d' : Bool} (h : d' ≠ d) :
    dirRow d' l = (dirRow d l).reverse := by
  cases d <;> cases d' <;> simp_all [dirRow]

end Lists

/-- **Lemma 10.6, Case 3, property (iii).** -/
theorem s10Case3IIIStatement (hShift : S10ShiftStatement) (hA : S10AGeoStatement)
    (hB : S10BGeoStatement) (hArcs : S10ArcsStatement) (hArcsR : S10ArcsRStatement)
    (hFirst : S10FirstStatement) (hRev : S10RevStatement) : S10Case3IIIStatement := by
  intro ι _ T d r S K hr hbr hF hTwo d' v hadj hbv hnext hprev _
  obtain ⟨hz, p, ℓ, p', ℓ', k, m, hAA⟩ := id hTwo
  obtain ⟨hruns, hpar, -, -, -, hfull⟩ := hAA
  have hnA : T.α.Nodup := T.nodup
  have hnB : T.β.Nodup := T.perm.nodup_iff.1 T.nodup
  -- the two label sets agree
  have hLAB : (T.testR d r).S10LB K = (T.testR d r).S10LA K := by
    ext i
    simp only [TestGraph.S10LA, TestGraph.S10LB, Finset.mem_filter, List.mem_toFinset]
    exact and_congr_right fun hi ↦ (hfull i hi).1.symm
  obtain ⟨-, hrB, hrn, hrp⟩ := (hB ι T _ S K hF).2.2.1 d r hr rfl
  have hvB : v ∉ (T.testR d r).S10LB K := by
    obtain ⟨-, -, h | h⟩ := ((hRev ι T.β hnB).2.2.2 r v).1 hadj
    · rwa [h]
    · rwa [h]
  have hvβ : v ∈ T.β := hadj.2.1
  have hvα : v ∈ T.α := T.perm.mem_iff.2 hvβ
  obtain ⟨-, -, -, hU, -, hXrun, -⟩ :=
    (hA ι T _ S K hF).2.2.1 (Or.inl ⟨p, ℓ, p', ℓ', hruns⟩)
  have hvT : v ∈ T.labels \ (T.testR d r).S10LA K :=
    Finset.mem_sdiff.2 ⟨(Strip.mem_labels T).2 hvα, hLAB ▸ hvB⟩
  rw [hLAB] at hprev hnext
  rcases Finset.mem_union.1 (hU ▸ hvT) with hvX | hvW
  · -- `v` lies in the run of `r`
    obtain ⟨-, -, -, hev, c, hc, hpos⟩ := hArcsR ι T d r S K hr hF (Or.inr hTwo)
    exact hFirst ι T.α _ _ d d' v r c hnA hXrun hev hc hpos hvX hprev
  -- `v` lies between the two `A`-runs of `K`
  have hrl : r ∈ dirRow d T.α := mem_dirRow.2 hr
  have hnl := dirRow_nodup hnA d
  have hrA : r ∉ (T.testR d r).A := notMem_labelsAfter hnl hrl
  obtain ⟨hs1, -, hs3, -⟩ := hShift ι T _ S K hF
  have hsr : T.S10shift (T.testR d r) S r = false := by simp [Strip.S10shift, hrA]
  have hsv : T.S10shift (T.testR d r) S v = false := by
    have h := hs1 r v hadj hrB hvB
    rw [hbr, hbv, hsr] at h
    cases hh : T.S10shift (T.testR d r) S v
    · rfl
    · rw [hh] at h; simp at h
  have hodd : Odd ℓ := by
    by_contra hne
    have he := Nat.not_odd_iff_even.1 hne
    have := ((hs3 hz v hvα (hLAB ▸ hvB) hvB).2.2 p ℓ p' ℓ' hruns he (hpar.1 he)).2 hvW
    rw [hsv] at this
    exact Bool.noConfusion this
  obtain ⟨hp, hgap⟩ := (hArcs ι T _ S K hF hz).2.2.2 p ℓ p' ℓ' hruns hpar
  obtain ⟨hℓ1, hlt, hℓ'1, hle, hmem⟩ := hruns
  -- the position of `v`
  simp only [TestGraph.S10W, Finset.mem_filter, List.mem_toFinset] at hvW
  obtain ⟨hvA, hvK, ⟨a, haA, hav, haK⟩, b, hbA, hvb, hbK⟩ := hvW
  have hget : ∀ i ∈ (T.testR d r).A, (T.testR d r).A[(T.testR d r).A.idxOf i]? = some i := by
    intro i hi
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hi), List.getElem_idxOf]
  have hv := hget v hvA
  have ha := (hmem _ a (hget a haA)).1 haK
  have hb := (hmem _ b (hget b hbA)).1 hbK
  have hv' := mt (hmem _ v hv).2 hvK
  generalize (T.testR d r).A.idxOf v = j at *
  have hj1 : p + ℓ ≤ j := by omega
  have hj2 : j < p' := by omega
  have hTmem : ∀ j' i, (T.testR d r).A[j']? = some i → p + ℓ ≤ j' → j' < p' →
      i ∈ T.labels \ (T.testR d r).S10LA K := by
    intro j' i hi h1 h2
    have hiA := List.mem_of_getElem? hi
    refine Finset.mem_sdiff.2 ⟨(Strip.mem_labels T).2 (mem_dirRow.1 (mem_labelsAfter hrl hiA)), ?_⟩
    intro hiL
    have := (hmem j' i hi).1 (Finset.mem_filter.1 hiL).2
    omega
  have hlen : (T.testR d r).A.length + 1 = T.len := by
    have h := length_labelsAfter hrl
    rwa [length_dirRow] at h
  have hoddn := hF.odd
  have hrl' := hRev ι (dirRow d T.α) hnl
  by_cases hd : d' = d
  · subst hd
    have hj : j = p + ℓ := by
      by_contra hne
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj' : j' < (T.testR d' r).A.length := by omega
      have hw := List.getElem?_eq_getElem hj'
      have h1 := cycNext_after hnl hrl hw hv
      have h2 := (hrl'.1 _ (mem_labelsAfter hrl (List.mem_of_getElem? hw))).2.2.2.2.1
      rw [h1] at h2
      rw [h2] at hprev
      exact hprev (hTmem j' _ hw (by omega) (by omega))
    have hD := dist_after hnl hrl hv
    rw [length_dirRow] at hD
    rw [hD]
    refine iff_of_true ?_ rfl
    change Even (T.len - (j + 1))
    rcases hoddn with ⟨x, hx⟩
    rcases hp with ⟨y, hy⟩
    rcases hodd with ⟨w, hw⟩
    exact ⟨x - y - w - 1, by omega⟩
  · rw [dirRow_of_ne hd] at hprev ⊢
    have hj : j + 1 = p' := by
      by_contra hne
      have hj' : j + 1 < (T.testR d r).A.length := by omega
      have hw := List.getElem?_eq_getElem hj'
      have h1 := cycNext_after hnl hrl hv hw
      have h2 := (hrl'.1 v (mem_dirRow.2 hvα)).2.1
      rw [h2, h1] at hprev
      exact hprev (hTmem (j + 1) _ hw (by omega) (by omega))
    rw [dist_after_reverse hnl hrl hv, hj]
    refine iff_of_false ?_ hd
    rcases hp with ⟨y, hy⟩
    rcases hodd with ⟨w, hw⟩
    rcases hgap with ⟨x, hx⟩
    rintro ⟨q, hq⟩
    omega

end S10Ctc
end SignedPermutationSnarks
end GraphPuzzles
