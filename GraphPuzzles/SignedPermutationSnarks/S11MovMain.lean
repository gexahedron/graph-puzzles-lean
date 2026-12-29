module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S11Statements

@[expose] public section

/-!
# Signed permutation snarks: the position of the three marks (Lemma 11.5)

`s11ContraStatement` is the contradiction at the end of the proof of Lemma 11.5 (b), and
`s11MoveStatement` is Lemma 11.5, assembled from the steps of its proof.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Mov

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-- The next label in the reversed list is the previous label. -/
theorem cycNext_reverse {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycNext l.reverse i = cycPrev l i := by
  have hk := List.idxOf_lt_length_iff.2 hi
  have hr := idxOf_reverse hl hi
  unfold cycNext cycPrev
  rw [hr, List.length_reverse]
  generalize l.idxOf i = k at hk
  have hm : (l.length - 1 - k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have hidx : l.length - 1 - (l.length - 1 - k + 1) % l.length = (k + l.length - 1) % l.length := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · have e1 : l.length - 1 - 0 + 1 = l.length := by omega
      have e2 : 0 + l.length - 1 = l.length - 1 := by omega
      rw [e1, e2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
    · have e1 : l.length - 1 - k + 1 = l.length - k := by omega
      have e2 : k + l.length - 1 = (k - 1) + l.length := by omega
      rw [e1, e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse hm, hidx]

/-- The neighbours of `v` in `X`. -/
theorem mem_nbrs {X : Finset ι} {v j : ι} : j ∈ T.S11nbrs X v ↔ j ∈ X ∧ T.S11HAdj v j := by
  classical
  simp [Strip.S11nbrs]

/-- An end of a marked `A`-edge. -/
theorem aMarkAt_of_endOf (hN : S11NeighbourStatement) (h5 : 5 ≤ T.len) (hs : T.NoCommonAdj)
    {γ : ι → Bool} {a c : ι} (ha : a ∈ T.α) (hm : T.S11neg γ (false, a) = true)
    (hc : T.S11EndOf a c) : T.S11AMarkAt γ c := by
  rcases hc with rfl | rfl
  · exact Or.inl hm
  · right
    rw [((hN ι T h5 hs a ha).1 false).2.2.2.1]
    exact hm

/-- Marked edges, unfolded. -/
theorem mem_marks {γ : ι → Bool} {b : Bool} {i : ι} (hi : i ∈ T.α)
    (hm : T.S11neg γ (b, i) = true) : (b, i) ∈ T.S11marks γ := by
  simp [Strip.S11marks, Strip.S11edges, Strip.labels, hi, hm]

/-- The marked edges of a state in which (b) fails. -/
theorem marks_eq (hF : S11FewStatement) (hG : T.S11Geo) {γ : ι → Bool} {a a' v d : ι}
    (hB : T.S11Bad γ a a' v d) {e : Bool × ι} (he : e ∈ T.S11marks γ) :
    e = (false, a) ∨ e = (false, a') ∨ e.1 = true := by
  have h3 : (T.S11marks γ).card = 3 := hB.state
  have hf := ((hF ι T hG.odd (by have := hG.five; omega) γ).2.2.2 hG.breaks (by omega)).1
  by_contra hcon
  push Not at hcon
  have hsub : ({(false, a), (false, a'), e} : Finset (Bool × ι)) ⊆
      (T.S11marks γ).filter fun e ↦ e.1 = false := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨mem_marks hB.a_mem hB.mark_a, rfl⟩
    · exact Finset.mem_filter.2 ⟨mem_marks hB.a'_mem hB.mark_a', rfl⟩
    · exact Finset.mem_filter.2 ⟨he, by simpa using hcon.2.2⟩
  have hc := Finset.card_le_card hsub
  have hne : (false, a) ≠ (false, a') := by simpa using hB.ne
  rw [Finset.card_eq_three.2 ⟨_, _, _, hne, hcon.1.symm, hcon.2.1.symm, rfl⟩] at hc
  unfold Strip.S11numNeg at hf
  omega

/-- Two marked edges on `C_B` are equal. -/
theorem markB_unique (hF : S11FewStatement) (hG : T.S11Geo) {γ : ι → Bool}
    (hS : T.S11IsState γ) {e e' : Bool × ι} (he : e ∈ T.S11marks γ) (he' : e' ∈ T.S11marks γ)
    (h1 : e.1 = true) (h1' : e'.1 = true) : e = e' := by
  have h3 : (T.S11marks γ).card = 3 := hS
  have hf := ((hF ι T hG.odd (by have := hG.five; omega) γ).2.2.2 hG.breaks (by omega)).2.1
  exact Finset.card_le_one.1 hf.le e (Finset.mem_filter.2 ⟨he, h1⟩) e'
    (Finset.mem_filter.2 ⟨he', h1'⟩)

/-- The marked `B`-edge joins `v` and `d`. -/
theorem bad_edge (hN : S11NeighbourStatement) (hG : T.S11Geo) {γ : ι → Bool} {a a' v d : ι}
    (hB : T.S11Bad γ a a' v d) : T.BAdj v d ∧ ∃ f ∈ T.S11marks γ, f.1 = true ∧
      ∀ X : Finset ι, (T.S11In X f ↔ v ∈ X ∧ d ∈ X) ∧
        ∀ c, (f.2 = c ∨ T.S11nxt f.1 f.2 = c) → c = v ∨ c = d := by
  rcases hB.mark_f with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · refine ⟨(((hN ι T hG.five hG.simple v hB.v_mem).1 true).2.2.2.2.2.2.2 _).2 (Or.inl rfl),
      (true, v), mem_marks hB.v_mem hm, rfl, fun X ↦ ⟨Iff.rfl, ?_⟩⟩
    rintro c (h | h)
    exacts [Or.inl h.symm, Or.inr h.symm]
  · refine ⟨Strip.CycAdj.symm
      ((((hN ι T hG.five hG.simple d hB.d_mem).1 true).2.2.2.2.2.2.2 _).2 (Or.inl rfl)),
      (true, d), mem_marks hB.d_mem hm, rfl, fun X ↦ ⟨and_comm, ?_⟩⟩
    rintro c (h | h)
    exacts [Or.inr h.symm, Or.inl h.symm]

/-- A shore of a test at a label that contains `v` and `d`: the neighbours of `v` in it are `p`
and `d`. -/
theorem shoreR_nbrs (hP3 : S11PartsThreeStatement) (hF : S11FewStatement)
    (hP : S11PartsStatement) (hN : S11NeighbourStatement) (hG : T.S11Geo) {γ : ι → Bool}
    {a a' v d p : ι} (hB : T.S11Bad γ a a' v d) (hE : T.S11Ends a v p)
    (hv : ¬ T.S11EndOf a' v) (hd : ¬ T.S11EndOf a' d) {δ : Bool} {r : ι} {X : Finset ι}
    (hX : T.S11ShoreR δ r X) (hvX : v ∈ X) (hdX : d ∈ X) :
    T.AAdj v p ∧ T.S11nbrs X v = {p, d} := by
  obtain ⟨hvd, f, hf, hf1, hfX⟩ := bad_edge hN hG hB
  have hfin : T.S11In X f := (hfX X).1.2 ⟨hvX, hdX⟩
  have hft : f ∈ (T.S11marks γ).filter fun e ↦ T.S11In X e := Finset.mem_filter.2 ⟨hf, hfin⟩
  obtain ⟨h23, h2⟩ := hP ι T γ X hG hB.state hX.tight hX.balanced hX.three
    (Finset.card_pos.2 ⟨f, hft⟩)
  have ht : T.S11tIn γ X = 2 := h23.resolve_right fun h ↦ (hP3 ι T γ X hB.state h).1 δ r hX
  obtain ⟨c, -, hcard, hc⟩ := h2 ht
  have hend : ∀ e ∈ T.S11marks γ, T.S11In X e → e.2 = c ∨ T.S11nxt e.1 e.2 = c := fun e he hi ↦
    (hc e (Finset.mem_filter.1 he).1 hi).1 (Finset.mem_filter.1 he).2
  have hcvd := (hfX X).2 c (hend f hf hfin)
  obtain ⟨e, he, hef⟩ := Finset.exists_mem_ne (s := (T.S11marks γ).filter fun e ↦ T.S11In X e)
    (by unfold Strip.S11tIn at ht; omega) f
  obtain ⟨he, heX⟩ := Finset.mem_filter.1 he
  have hec := hend e he heX
  have hda : ¬ T.S11EndOf a d := fun h ↦
    hB.free (aMarkAt_of_endOf hN hG.five hG.simple hB.a_mem hB.mark_a h)
  rcases marks_eq hF hG hB he with rfl | rfl | h1
  · have hpX : p ∈ X := by
      rcases hE with ⟨-, h⟩ | ⟨h, -⟩
      · exact h ▸ heX.2
      · exact h ▸ heX.1
    have hcv : c = v := hcvd.resolve_right fun h ↦ hda (by
      rcases hec with h' | h'
      · exact Or.inl (h.symm.trans h'.symm)
      · exact Or.inr (h.symm.trans h'.symm))
    have hadj : T.AAdj a (T.S11nxt false a) :=
      (((hN ι T hG.five hG.simple a hB.a_mem).1 false).2.2.2.2.2.2.2 _).2 (Or.inl rfl)
    have hvp : T.AAdj v p := by
      rcases hE with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h', h] at hadj; exact hadj
      · rw [h', h] at hadj; exact hadj.symm
    have hpd : p ≠ d := by
      rintro rfl
      exact hG.simple v p ⟨hvp, hvd⟩
    refine ⟨hvp, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_nbrs.2 ⟨hpX, Or.inl hvp⟩
      · exact mem_nbrs.2 ⟨hdX, Or.inr hvd⟩
    · rw [← hcv, hcard, Finset.card_pair hpd]
  · exfalso
    have : T.S11EndOf a' c := by
      rcases hec with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    rcases hcvd with rfl | rfl
    exacts [hv this, hd this]
  · exact absurd (markB_unique hF hG hB.state he hf h1 hf1) hef

/-- **Lemma 11.5 (b), the contradiction.** -/
theorem s11ContraStatement (hTw : S11TwiceStatement) (hP3 : S11PartsThreeStatement)
    (hF : S11FewStatement) (hP : S11PartsStatement) (hN : S11NeighbourStatement) :
    S11ContraStatement := by
  intro ι _ T γ a a' v d p hBase hB hE hv hd
  have hG := hBase.toS11Geo
  by_contra hbit
  obtain ⟨hvd, -⟩ := bad_edge hN hG hB
  have hnv := (hN ι T hG.five hG.simple v hB.v_mem).1
  have hnd := (hN ι T hG.five hG.simple d hB.d_mem).1
  cases hRv : T.bitR v with
  | true =>
    have key : ∀ δ, cycNext (dirRow δ T.α) v = p := by
      intro δ
      obtain ⟨X, hX⟩ := hBase.shoreR δ v hB.v_mem hRv
      have hdX : d ∈ X := by
        rcases ((hnv true).2.2.2.2.2.2.2 d).1 hvd with h | h
        · exact h ▸ hX.mem_nxt
        · exact h ▸ hX.mem_prv
      obtain ⟨-, hnb⟩ := shoreR_nbrs hP3 hF hP hN hG hB hE hv hd hX hX.mem hdX
      have hadj : T.AAdj v (cycNext (dirRow δ T.α) v) := by
        refine ((hnv false).2.2.2.2.2.2.2 _).2 ?_
        cases δ with
        | true => exact Or.inl rfl
        | false => exact Or.inr (cycNext_reverse T.nodup_α hB.v_mem)
      have hmem : cycNext (dirRow δ T.α) v ∈ T.S11nbrs X v := by
          exact mem_nbrs.2 ⟨hX.mem_dir, Or.inl hadj⟩
      rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hmem
      refine hmem.resolve_right fun h ↦ hG.simple v d ⟨h ▸ hadj, hvd⟩
    have h1 : T.S11nxt false v = p := key true
    have h2 : T.S11prv false v = p := (cycNext_reverse T.nodup_α hB.v_mem).symm.trans (key false)
    exact (hnv false).2.2.2.2.2.2.1 (h1.trans h2.symm)
  | false =>
    have hRd : T.bitR d = true := by
      rw [hRv] at hbit
      simpa using Ne.symm hbit
    have key : ∀ δ X, T.S11ShoreR δ d X → T.AAdj v p ∧ T.S11nbrs X v = {p, d} := by
      intro δ X hX
      refine shoreR_nbrs hP3 hF hP hN hG hB hE hv hd hX ?_ hX.mem
      rcases ((hnd true).2.2.2.2.2.2.2 v).1 (Strip.CycAdj.symm hvd) with h | h
      · exact h ▸ hX.mem_nxt
      · exact h ▸ hX.mem_prv
    obtain ⟨X₁, h₁⟩ := hBase.shoreR true d hB.d_mem hRd
    obtain ⟨X₂, h₂⟩ := hBase.shoreR false d hB.d_mem hRd
    exact hTw ι T d X₁ X₂ hG.five hG.simple h₁ h₂
      ⟨v, p, Strip.CycAdj.symm hvd, hRv, (key _ _ h₁).1, (key _ _ h₁).2, (key _ _ h₂).2⟩

/-- The situation of a failure of (b) is symmetric in the two marked `A`-edges. -/
theorem bad_symm {γ : ι → Bool} {a a' v d : ι} (h : T.S11Bad γ a a' v d) :
    T.S11Bad γ a' a v d :=
  ⟨h.state, h.a'_mem, h.a_mem, h.ne.symm, h.mark_a', h.mark_a, h.v_mem, h.d_mem, h.mark_f, h.free⟩

/-- A shore of the test at a marked `A`-edge contains two or three marked edges. -/
theorem shoreE_two_or_three (hP : S11PartsStatement) (hG : T.S11Geo) {γ : ι → Bool} {a : ι}
    {X : Finset ι} (hS : T.S11IsState γ) (ha : a ∈ T.α) (hm : T.S11neg γ (false, a) = true)
    (hX : T.S11ShoreE a X) : T.S11tIn γ X = 2 ∨ T.S11tIn γ X = 3 :=
  (hP ι T γ X hG hS hX.tight hX.balanced hX.three
    (Finset.card_pos.2 ⟨(false, a), Finset.mem_filter.2 ⟨mem_marks ha hm, hX.mem, hX.mem_nxt⟩⟩)).1

/-- **Lemma 11.5.** -/
theorem s11MoveStatement (hTw : S11TwiceStatement) (hP3 : S11PartsThreeStatement)
    (hF : S11FewStatement) (hA : S11MoveAStatement) (hP : S11PartsStatement)
    (hSd : S11SideStatement) (hNB : S11NotBothStatement) (hOT : S11OneTwoStatement)
    (hVD : S11BitsVDStatement) (hN : S11NeighbourStatement) : S11MoveStatement := by
  intro ι _ T hBase γ hS
  have hG := hBase.toS11Geo
  -- one shore with two marks
  have two : ∀ a a' v d X X', T.S11Bad γ a a' v d → T.S11ShoreE a X → T.S11ShoreE a' X' →
      T.S11tIn γ X ≠ 2 := by
    intro a a' v d X X' hB hX hX' ht
    obtain ⟨⟨p, hp⟩, h1, h2, h3⟩ := hOT ι T γ a a' v d X X' hG hB hX hX' ht
    obtain ⟨S, hS'⟩ := hSd ι T γ a' a v d X' hG (bad_symm hB) hX' h3
    exact (hVD ι T γ a a' v d p S hB hp hS').2
      (s11ContraStatement hTw hP3 hF hP hN ι T γ a a' v d p hBase hB hp h1 h2)
  have noBad : ∀ a a' v d, ¬ T.S11Bad γ a a' v d := by
    intro a a' v d hB
    obtain ⟨X, hX⟩ := hBase.shoreE a hB.a_mem
    obtain ⟨X', hX'⟩ := hBase.shoreE a' hB.a'_mem
    have h3 := (shoreE_two_or_three hP hG hS hB.a_mem hB.mark_a hX).resolve_left
      (two a a' v d X X' hB hX hX')
    have h3' := (shoreE_two_or_three hP hG hS hB.a'_mem hB.mark_a' hX').resolve_left
      (two a' a v d X' X (bad_symm hB) hX' hX)
    obtain ⟨S, hs⟩ := hSd ι T γ a a' v d X hG hB hX h3
    obtain ⟨S', hs'⟩ := hSd ι T γ a' a v d X' hG (bad_symm hB) hX' h3'
    exact hNB ι T γ a a' v d S S' hG.five hB hs hs'
  -- the two marked `A`-edges
  have h3 : (T.S11marks γ).card = 3 := hS
  have hf := ((hF ι T hG.odd (by have := hG.five; omega) γ).2.2.2 hG.breaks (by omega)).1
  obtain ⟨⟨b, a⟩, ⟨b', a'⟩, hne, hset⟩ := Finset.card_eq_two.1 hf
  have ha : (b, a) ∈ (T.S11marks γ).filter fun e ↦ e.1 = false := by rw [hset]; simp
  have ha' : (b', a') ∈ (T.S11marks γ).filter fun e ↦ e.1 = false := by rw [hset]; simp
  simp only [Strip.S11marks, Strip.S11edges, Strip.labels, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, List.mem_toFinset] at ha ha'
  obtain ⟨⟨ha, hm⟩, rfl⟩ := ha
  obtain ⟨⟨ha', hm'⟩, rfl⟩ := ha'
  have hne' : a ≠ a' := fun h ↦ hne (by rw [h])
  intro i hi
  have hj := ((hN ι T hG.five hG.simple i hi).1 true).1
  refine ⟨hA ι T γ hG hS i hi, fun hmi ↦ ⟨?_, ?_⟩⟩
  · by_contra hfree
    exact noBad a a' (T.S11nxt true i) i
      ⟨hS, ha, ha', hne', hm, hm', hj, hi, Or.inr ⟨rfl, hmi⟩, hfree⟩
  · by_contra hfree
    exact noBad a a' i (T.S11nxt true i)
      ⟨hS, ha, ha', hne', hm, hm', hi, hj, Or.inl ⟨rfl, hmi⟩, hfree⟩

end S11Mov
end SignedPermutationSnarks
end GraphPuzzles
