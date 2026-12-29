module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Positions on an arc of a cyclic order

`s10ArcPosStatement`: the number of a label in an arc exists, is unique, and the numbers in the two
directions add up to `|P| + 1`. `s10FirstStatement`: the case `v ∈ X` of property (iii) of
Lemma 10.6.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Lsc

variable {ι : Type} [DecidableEq ι]

/-- In a rotation of `l` the label before the entry `k + 1` is the entry `k`. -/
theorem cycPrev_rotate {l : List ι} (hl : l.Nodup) (s k : ℕ) (hk : k + 1 < (l.rotate s).length) :
    cycPrev l (l.rotate s)[k + 1] = (l.rotate s)[k] := by
  have hn : k + 1 < l.length := by simpa using hk
  have h1 : (k + 1 + s) % l.length < l.length := Nat.mod_lt _ (by omega)
  have h2 : (k + s) % l.length < l.length := Nat.mod_lt _ (by omega)
  have e : ((k + 1 + s) % l.length + l.length - 1) % l.length = (k + s) % l.length := by
    rw [Nat.add_sub_assoc (by omega), Nat.mod_add_mod,
      show k + 1 + s + (l.length - 1) = k + s + l.length by omega, Nat.add_mod_right]
  rw [List.getElem_rotate, List.getElem_rotate, cycPrev, hl.idxOf_getElem, e,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- An arc is an initial segment of the rotation that starts with its first label. -/
theorem rotate_eq_of_first {l : List ι} (hl : l.Nodup) {P : Finset ι} {s : ℕ} {v : ι}
    (hs : ((l.rotate s).take P.card).toFinset = P) (hv : v ∈ P) (hp : cycPrev l v ∉ P) :
    l.rotate s = l.rotate (l.idxOf v) := by
  have hv' : v ∈ (l.rotate s).take P.card := by rw [← List.mem_toFinset, hs]; exact hv
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv'
  rw [List.length_take] at hk
  rw [List.getElem_take] at hp ⊢
  cases k with
  | zero =>
    rw [List.getElem_rotate, hl.idxOf_getElem, Nat.zero_add, List.rotate_mod]
  | succ k =>
    refine absurd ?_ hp
    rw [cycPrev_rotate hl s k (by omega)]
    have : (l.rotate s)[k]'(by omega) ∈ (l.rotate s).take P.card :=
      List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, List.getElem_take⟩
    rw [← List.mem_toFinset, hs] at this
    exact this

/-- A proper arc has a first label. -/
theorem exists_first {l : List ι} (hl : l.Nodup) {P : Finset ι} (h : Strip.IsCycArc l P) :
    ∃ v ∈ P, cycPrev l v ∉ P := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨w, hw⟩, hlt, s, hs⟩ := h
  have hn : (l.rotate s).length = l.length := List.length_rotate _ _
  have hmem : ∀ i (hi : i < l.length), (l.rotate s)[i] ∈ P → i < P.card := by
    intro i hi hm
    rw [← hs, List.mem_toFinset] at hm
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hm
    rw [List.length_take] at hj
    rw [List.getElem_take] at e
    have := (List.nodup_rotate.mpr hl).getElem_inj_iff.mp e
    omega
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨w, hw⟩
  have h0 : (l.rotate s)[0]'(by omega) ∈ P := by
    have : (l.rotate s)[0]'(by omega) ∈ (l.rotate s).take P.card :=
      List.mem_iff_getElem.mpr ⟨0, by rw [List.length_take]; omega, List.getElem_take⟩
    rwa [← List.mem_toFinset, hs] at this
  have h1 := hc _ h0
  have e : cycPrev l ((l.rotate s)[0]'(by omega)) = (l.rotate s)[l.length - 1]'(by omega) := by
    have h2 : (l.length - 1 + s) % l.length < l.length := Nat.mod_lt _ (by omega)
    rw [List.getElem_rotate, List.getElem_rotate, cycPrev, hl.idxOf_getElem]
    have e : ((0 + s) % l.length + l.length - 1) % l.length = (l.length - 1 + s) % l.length := by
      rw [Nat.add_sub_assoc (by omega), Nat.mod_add_mod, Nat.zero_add, Nat.add_comm]
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [e] at h1
  have := hmem _ (by omega) h1
  omega

/-- The number of `r` in the arc `P` is its number counted from the first label of `P`. -/
theorem dist_eq {l : List ι} (hl : l.Nodup) {P : Finset ι} {r v : ι} {c : ℕ}
    (h : S10ArcPos l P r c) (hv : v ∈ P) (hp : cycPrev l v ∉ P) : S10dist l v r = c := by
  obtain ⟨-, s, hs, hr⟩ := h
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  rw [S10dist, ← rotate_eq_of_first hl hs hv hp, (List.nodup_rotate.mpr hl).idxOf_getElem]

theorem mem_of_arcPos {l : List ι} {P : Finset ι} {r : ι} {c : ℕ} (h : S10ArcPos l P r c) :
    r ∈ P := by
  obtain ⟨hc, s, hs, hr⟩ := h
  rw [← hs, List.mem_toFinset]
  exact List.mem_of_getElem? (i := c) (by rw [List.getElem?_take_of_lt hc, hr])

/-- The number of `r` in the opposite direction. -/
theorem arcPos_reverse {l : List ι} {P : Finset ι} {r : ι} {c : ℕ} (hlt : P.card < l.length)
    (h : S10ArcPos l P r c) : S10ArcPos l.reverse P r (P.card - 1 - c) := by
  obtain ⟨hc, s, hs, hr⟩ := h
  refine ⟨by omega, ?_⟩
  have hlen : ((l.rotate s).take P.card).length = P.card := by
    rw [List.length_take, List.length_rotate]; omega
  have h1 : l.reverse ~r (l.rotate s).reverse :=
    List.IsRotated.reverse ⟨s, rfl⟩
  have h2 : (l.rotate s).reverse ~r
      ((l.rotate s).take P.card).reverse ++ ((l.rotate s).drop P.card).reverse := by
    conv_lhs => rw [← List.take_append_drop P.card (l.rotate s), List.reverse_append]
    exact List.isRotated_append
  obtain ⟨t, ht⟩ := h1.trans h2
  refine ⟨t, ?_, ?_⟩
  · rw [ht, List.take_left' (by rw [List.length_reverse, hlen]), List.toFinset_reverse, hs]
  · rw [ht, List.getElem?_append_left (by rw [List.length_reverse, hlen]; omega),
      List.getElem?_reverse (by rw [hlen]; omega), hlen,
      show P.card - 1 - (P.card - 1 - c) = c by omega, List.getElem?_take_of_lt hc, hr]

theorem s10ArcPosStatement : S10ArcPosStatement := by
  intro ι _ l P r hl hP
  refine ⟨fun hr ↦ ?_, fun c c' h h' ↦ ?_, fun c h ↦ ⟨mem_of_arcPos h, arcPos_reverse hP.2.1 h⟩⟩
  · obtain ⟨-, -, s, hs⟩ := hP
    have hr' := hr
    rw [← hs, List.mem_toFinset] at hr'
    obtain ⟨c, hc, e⟩ := List.mem_iff_getElem?.mp hr' |>.imp fun c e ↦
      (⟨(List.getElem?_eq_some_iff.mp e).1, e⟩ : _ ∧ _)
    rw [List.length_take] at hc
    have hc' : c < P.card := by omega
    exact ⟨c, hc', s, hs, by rwa [List.getElem?_take_of_lt hc'] at e⟩
  · obtain ⟨v, hv, hp⟩ := exists_first hl hP
    rw [← dist_eq hl h hv hp, ← dist_eq hl h' hv hp]

theorem s10FirstStatement : S10FirstStatement := by
  intro ι _ l X P d d' v r c hl hP hev hc h hv hp
  have hp' : cycPrev (dirRow d' l) v ∉ P := fun hm ↦ hp (hP.2.1 hm)
  have hlt := hP.1.2.1
  have hcP := h.1
  have hnd : ∀ e, (dirRow e l).Nodup := by
    intro e; cases e <;> simp [dirRow, hl]
  by_cases hd : d' = d
  · subst hd
    rw [dist_eq (hnd _) h hv hp']
    exact iff_of_true hc rfl
  · have hrev : dirRow d' l = (dirRow d l).reverse := by
      cases d <;> cases d' <;> simp_all [dirRow]
    have hlt' : P.card < (dirRow d l).length := by cases d <;> simpa [dirRow] using hlt
    have h' := arcPos_reverse hlt' h
    rw [← hrev] at h'
    rw [dist_eq (hnd _) h' hv hp']
    refine iff_of_false ?_ hd
    rw [Nat.even_iff] at *
    omega

end S10Lsc
end SignedPermutationSnarks
end GraphPuzzles
