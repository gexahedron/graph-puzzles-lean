module

public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: the case distinction in the proof of Lemma 11.5 (b)

* `s11NotBothStatement`: not both shores contain three marked edges.
* `s11OneTwoStatement`: if the shore of the test at `g` contains two marked edges, then `g = vp`,
  the edge `g'` contains neither `v` nor `d`, and the shore of the test at `g'` contains three.
* `s11BitsVDStatement`: the bits at `v` and `d`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Two

variable {ι : Type} [DecidableEq ι]

/-- The two directions of a cyclic order lead to different labels. -/
theorem cycNext_ne_reverse {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i : ι} (hi : i ∈ l) :
    cycNext l i ≠ cycNext l.reverse i := by
  have hlt : l.idxOf i < l.length := List.idxOf_lt_length_iff.2 hi
  have hr : l.reverse.idxOf i = l.length - 1 - l.idxOf i := idxOf_reverse hl hi
  have h1 : (l.idxOf i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have h2 : (l.length - 1 - l.idxOf i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  unfold cycNext
  rw [hr, List.length_reverse, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem (by rw [List.length_reverse]; exact h2), Option.getD_some,
    Option.getD_some, List.getElem_reverse]
  intro h
  have h' := (hl.getElem_inj_iff).1 h
  rcases Nat.eq_zero_or_pos (l.idxOf i) with h0 | h0
  · rw [h0, show l.length - 1 - 0 + 1 = l.length by omega, Nat.mod_self,
      Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rw [Nat.mod_eq_of_lt (show l.length - 1 - l.idxOf i + 1 < l.length by omega)] at h'
    rcases Nat.lt_or_ge (l.idxOf i + 1) l.length with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h'
      omega
    · rw [show l.idxOf i + 1 = l.length by omega, Nat.mod_self] at h'
      omega

/-- The direction of a row is determined by one step. -/
theorem dir_eq {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i : ι} (hi : i ∈ l)
    {d d' : Bool} (h : cycNext (dirRow d l) i = cycNext (dirRow d' l) i) : d = d' := by
  have := cycNext_ne_reverse hl h3 hi
  cases d <;> cases d' <;> simp_all [dirRow]

theorem take_toFinset_mono (l : List ι) {m n : ℕ} (h : m ≤ n) :
    (l.take m).toFinset ⊆ (l.take n).toFinset := by
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  exact (List.take_subset_take_left l h) hx

/-- `S_{g'}` is not contained in a set `S_g`: the end of `g` in it would have a neighbour. -/
theorem not_subset {T : Strip ι} {γ : ι → Bool} {a a' v d : ι} {S S' : Finset ι}
    (h : T.S11Side γ a a' v d S) (h' : T.S11Side γ a' a v d S') : ¬ S' ⊆ S := by
  intro hs
  obtain ⟨c, hc, hE⟩ : ∃ c ∈ S', T.S11EndOf a c := by
    by_cases ha : a ∈ S'
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨_, not_not.1 (mt h'.one'.2 ha), Or.inr rfl⟩
  obtain ⟨-, -, j, hj, hA⟩ := h'.joined c hc hE
  exact h.isolated c (hs hc) hE j (hs hj) hA

/-- Not both shores contain three marked edges. -/
theorem s11NotBothStatement : S11NotBothStatement := by
  intro ι _ T γ a a' v d S S' h5 hB h h'
  obtain ⟨e, m, he, -, -, hS⟩ := h.arc
  obtain ⟨e', m', he', -, -, hS'⟩ := h'.arc
  have hlen : T.β.length = T.len := T.perm.length_eq.symm
  obtain rfl : e = e' := dir_eq (T.perm.nodup_iff.1 T.nodup) (by omega)
    (T.perm.mem_iff.1 hB.v_mem) (he.symm.trans he')
  rcases Nat.le_total m m' with hm | hm
  · exact not_subset h' h (by rw [hS, hS']; exact take_toFinset_mono _ hm)
  · exact not_subset h h' (by rw [hS, hS']; exact take_toFinset_mono _ hm)

/-- `S11Bad` is symmetric in the two marked `A`-edges. -/
theorem bad_symm {T : Strip ι} {γ : ι → Bool} {a a' v d : ι} (h : T.S11Bad γ a a' v d) :
    T.S11Bad γ a' a v d :=
  ⟨h.state, h.a'_mem, h.a_mem, h.ne.symm, h.mark_a', h.mark_a, h.v_mem, h.d_mem, h.mark_f, h.free⟩

section

variable {T : Strip ι} {γ : ι → Bool} {a a' v d : ι}

theorem prv_nxt (hN : S11NeighbourStatement) (hG : T.S11Geo) {i : ι} (hi : i ∈ T.α) :
    T.S11prv false (T.S11nxt false i) = i :=
  ((hN ι T hG.five hG.simple i hi).1 false).2.2.2.1

/-- The label `d` is not an end of `g`. -/
theorem not_endOf_d (hN : S11NeighbourStatement) (hG : T.S11Geo) (h : T.S11Bad γ a a' v d) :
    ¬ T.S11EndOf a d := by
  rintro (rfl | rfl)
  · exact h.free (Or.inl h.mark_a)
  · refine h.free (Or.inr ?_)
    rw [prv_nxt hN hG h.a_mem]
    exact h.mark_a

/-- The marked `A`-edges have no common end. -/
theorem not_common (hM : S11MoveAStatement) (hN : S11NeighbourStatement) (hG : T.S11Geo)
    (h : T.S11Bad γ a a' v d) {c : ι} (hc : T.S11EndOf a c) : ¬ T.S11EndOf a' c := by
  rintro (h' | h') <;> rcases hc with h1 | h1
  · exact h.ne (h1.symm.trans h')
  · refine hM ι T γ hG h.state a h.a_mem ⟨h.mark_a, ?_⟩
    rw [← h1, h']
    exact h.mark_a'
  · refine hM ι T γ hG h.state a' h.a'_mem ⟨h.mark_a', ?_⟩
    rw [← h', h1]
    exact h.mark_a
  · refine h.ne ?_
    rw [← prv_nxt hN hG h.a_mem, ← prv_nxt hN hG h.a'_mem, ← h1, ← h']

/-- The marked edges are `g`, `g'` and `f`, and the ends of `f` are `v` and `d`. -/
theorem marked (h : T.S11Bad γ a a' v d) {e : Bool × ι} (he : e ∈ T.S11marks γ) :
    e = (false, a) ∨ e = (false, a') ∨ ∀ c, e.2 = c ∨ T.S11nxt e.1 e.2 = c → c = v ∨ c = d := by
  obtain ⟨w, hw, hwm, hwe⟩ : ∃ w ∈ T.α, T.S11neg γ (true, w) = true ∧
      ∀ c, w = c ∨ T.S11nxt true w = c → c = v ∨ c = d := by
    rcases h.mark_f with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨v, h.v_mem, h2, fun c hc ↦ hc.imp Eq.symm fun hc ↦ hc.symm.trans h1.symm⟩
    · exact ⟨d, h.d_mem, h2, fun c hc ↦ hc.symm.imp (fun hc ↦ hc.symm.trans h1.symm) Eq.symm⟩
  have hm : ∀ b i, i ∈ T.α → T.S11neg γ (b, i) = true → (b, i) ∈ T.S11marks γ := by
    intro b i hi hn
    simp [Strip.S11marks, Strip.S11edges, Strip.labels, hi, hn]
  have hsub : ({(false, a), (false, a'), (true, w)} : Finset (Bool × ι)) ⊆ T.S11marks γ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hm _ _ h.a_mem h.mark_a
    · exact hm _ _ h.a'_mem h.mark_a'
    · exact hm _ _ hw hwm
  have hcard : ({(false, a), (false, a'), (true, w)} : Finset (Bool × ι)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, by simp [h.ne], by simp, by simp, rfl⟩
  have hst : (T.S11marks γ).card = 3 := h.state
  rw [← Finset.eq_of_subset_of_card_le hsub (by omega)] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr hwe)

/-- A shore of the test at `g` contains two or three marked edges; if two, then `v` is an end
of `g`. -/
theorem two_or_three (hP : S11PartsStatement) (hM : S11MoveAStatement)
    (hN : S11NeighbourStatement) (hG : T.S11Geo) (h : T.S11Bad γ a a' v d) {X : Finset ι}
    (hX : T.S11ShoreE a X) :
    (T.S11tIn γ X = 2 ∨ T.S11tIn γ X = 3) ∧ (T.S11tIn γ X = 2 → T.S11EndOf a v) := by
  have hed : (false, a) ∈ T.S11edges := by
    simp [Strip.S11edges, Strip.labels, h.a_mem]
  have hmem : (false, a) ∈ (T.S11marks γ).filter fun e ↦ T.S11In X e :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hed, h.mark_a⟩, hX.mem, hX.mem_nxt⟩
  obtain ⟨h23, h2⟩ := hP ι T γ X hG h.state hX.tight hX.balanced hX.three
    (Finset.card_pos.2 ⟨_, hmem⟩)
  refine ⟨h23, fun ht ↦ ?_⟩
  obtain ⟨c, -, -, hc⟩ := h2 ht
  have hca : T.S11EndOf a c :=
    ((hc _ hed ⟨hX.mem, hX.mem_nxt⟩).1 h.mark_a).imp Eq.symm Eq.symm
  have ht' : ((T.S11marks γ).filter fun e ↦ T.S11In X e).card = 2 := ht
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_ne
    (show 1 < ((T.S11marks γ).filter fun e ↦ T.S11In X e).card by omega) (false, a)
  obtain ⟨hem, hein⟩ := Finset.mem_filter.1 he
  obtain ⟨hee, heneg⟩ := Finset.mem_filter.1 hem
  have hec := (hc e hee hein).1 heneg
  rcases marked h hem with rfl | rfl | hf
  · exact absurd rfl hne
  · exact absurd (hec.imp Eq.symm Eq.symm) (not_common hM hN hG h hca)
  · rcases hf c hec with rfl | rfl
    · exact hca
    · exact absurd hca (not_endOf_d hN hG h)

end

/-- If the shore of the test at `g` contains two marked edges, then `g = vp`, and the shore of the
test at `g'` contains three. -/
theorem s11OneTwoStatement (hP : S11PartsStatement) (hM : S11MoveAStatement)
    (hN : S11NeighbourStatement) : S11OneTwoStatement := by
  intro ι _ T γ a a' v d X X' hG h hX hX' ht
  have hv := (two_or_three hP hM hN hG h hX).2 ht
  have hv' := not_common hM hN hG h hv
  obtain ⟨h23, h2⟩ := two_or_three hP hM hN hG (bad_symm h) hX'
  refine ⟨?_, hv', not_endOf_d hN hG (bad_symm h), h23.resolve_left fun h' ↦ hv' (h2 h')⟩
  rcases hv with hv | hv
  · exact ⟨_, Or.inl ⟨hv.symm, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨rfl, hv.symm⟩⟩

/-- The bits at `v` and `d`. -/
theorem s11BitsVDStatement : S11BitsVDStatement := by
  intro ι _ T γ a a' v d p S h hE hS
  have hma : γ a ≠ γ (T.S11nxt false a) := by
    simpa [Strip.S11neg] using h.mark_a
  have hvp : γ v ≠ γ p ∧ p ∈ S ∧ T.S11EndOf a p := by
    have h1 := hS.one'
    have h2 := hS.v_notMem
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hma, not_not.1 (mt h1.2 h2), Or.inr rfl⟩
    · exact ⟨hma.symm, h1.2 h2, Or.inl rfl⟩
  have hpd := (hS.joined p hvp.2.1 hvp.2.2).2.1
  have hvd : γ v ≠ γ d := hpd ▸ hvp.1
  refine ⟨hvd, fun hR ↦ ?_⟩
  rcases h.mark_f with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [Strip.S11neg, ← h1, hR, hvd] at h2
  · simp [Strip.S11neg, ← h1, hR, hvd.symm] at h2

end S11Two
end SignedPermutationSnarks
end GraphPuzzles
