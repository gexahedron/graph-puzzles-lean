module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S9Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 9: no common block in a test of `(G, σ)`

The second part of *Components of cost 4* in the proof of Lemma 9.11. A set of at least two labels
that is consecutive in the `A`-path and in a `B`-path of a test is a common interval. It misses two
labels, so it is nontrivial, against Lemma 9.2 if `D ≥ 5`; for `D = 3` it misses the two labels of
a break of bit `1`, against Lemma 9.5 (b).
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Blk

variable {ι : Type} [DecidableEq ι]

theorem cons_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hk : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr h
  have h2 : l.rotate (l.idxOf r) = r :: (l.drop (l.idxOf r + 1) ++ l.take (l.idxOf r)) := by
    rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk]
    simp
  rw [labelsAfter, h2, List.tail_cons]

theorem nodup_cons_labelsAfter {l : List ι} (hl : l.Nodup) {r : ι} (h : r ∈ l) :
    (r :: labelsAfter l r).Nodup := by
  rw [cons_labelsAfter h]; exact List.nodup_rotate.mpr hl

theorem length_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) :
    (labelsAfter l r).length + 1 = l.length := by
  simpa using congrArg List.length (cons_labelsAfter h)

/-- Consecutive labels of a row form an arc. -/
theorem isCycArc_of_infix {l w : List ι} (hl : l.Nodup) (hw : w ≠ []) (hlt : w.length < l.length)
    (h : w <:+: l) : Strip.IsCycArc l w.toFinset := by
  obtain ⟨s, t, rfl⟩ := h
  have hnd : w.Nodup := hl.sublist ((List.infix_append s w t).sublist)
  have hc : w.toFinset.card = w.length := List.toFinset_card_of_nodup hnd
  refine ⟨List.toFinset_nonempty_iff _ |>.mpr hw, by rw [hc]; exact hlt, s.length, ?_⟩
  rw [hc, List.append_assoc, List.rotate_append_length_eq, List.append_assoc, List.take_left]

theorem isCycArc_of_infix_labelsAfter {l w : List ι} (hl : l.Nodup) {r : ι} (hr : r ∈ l)
    (hw : w ≠ []) (h : w <:+: labelsAfter l r) : Strip.IsCycArc l w.toFinset := by
  rw [← Strip.isCycArc_rotate (l.idxOf r), ← cons_labelsAfter hr]
  have := h.length_le
  exact isCycArc_of_infix (nodup_cons_labelsAfter hl hr) hw (by simp; omega)
    (h.trans (List.suffix_cons _ _).isInfix)

/-- The two labels next to `r` are the first and the last label after `r`. -/
theorem head_or_last {l : List ι} {r s : ι} (h : Strip.CycAdj l r s) :
    (labelsAfter l r).head? = some s ∨ (labelsAfter l r).getLast? = some s := by
  obtain ⟨hr, hs, hne, h⟩ := h
  have hlen := length_labelsAfter hr
  have hk : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr hr
  have hk' : l.idxOf s < l.length := List.idxOf_lt_length_iff.mpr hs
  have hidx : l.idxOf r ≠ l.idxOf s := fun e ↦ hne ((List.idxOf_inj hr).mp e)
  have hsome : l[l.idxOf s]? = some s := by rw [List.getElem?_eq_getElem hk']; simp
  have hg : ∀ j, j + 1 < l.length →
      (labelsAfter l r)[j]? = l[(j + 1 + l.idxOf r) % l.length]? := by
    intro j hj
    rw [← List.getElem?_rotate hj, ← cons_labelsAfter hr, List.getElem?_cons_succ]
  rcases h with h | h
  · left
    rw [List.head?_eq_getElem?, hg 0 (by omega), show 0 + 1 + l.idxOf r = l.idxOf r + 1 by omega,
      h, hsome]
  · right
    rw [List.getLast?_eq_getElem?, hg _ (by omega)]
    have : ((labelsAfter l r).length - 1 + 1 + l.idxOf r) % l.length = l.idxOf s := by
      rcases Nat.lt_or_ge (l.idxOf s + 1) l.length with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at h
        rw [show (labelsAfter l r).length - 1 + 1 + l.idxOf r = l.idxOf s + l.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk']
      · rw [show l.idxOf s + 1 = l.length by omega, Nat.mod_self] at h
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [this, hsome]

omit [DecidableEq ι] in
theorem infix_drop_take (l : List ι) (p m : ℕ) : (l.drop p).take m <:+: l :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Labels that are consecutive in the `A`-path and in a `B`-path form a common interval. -/
theorem isCommonInterval (T : Strip ι) {d : Bool} {r x : ι} (hr : r ∈ T.α) (hx : x ∈ T.α)
    {w w' : List ι} (hw : w ≠ []) (h : w.toFinset = w'.toFinset)
    (hA : w <:+: labelsAfter (dirRow d T.α) r)
    (hB : w' <:+: labelsAfter T.β x ∨ w'.reverse <:+: labelsAfter T.β x) :
    T.IsCommonInterval w.toFinset := by
  have hw' : w' ≠ [] := by
    rintro rfl
    exact hw (by simpa using h)
  have hβ : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hxβ : x ∈ T.β := T.perm.mem_iff.mp hx
  constructor
  · cases d
    · exact Strip.isCycArc_reverse.mp (isCycArc_of_infix_labelsAfter (r := r)
        (List.nodup_reverse.mpr T.nodup) (List.mem_reverse.mpr hr) hw hA)
    · exact isCycArc_of_infix_labelsAfter T.nodup hr hw hA
  · rw [h]
    rcases hB with hB | hB
    · exact isCycArc_of_infix_labelsAfter hβ hxβ hw' hB
    · rw [← List.toFinset_reverse]
      exact isCycArc_of_infix_labelsAfter hβ hxβ (by simpa using hw') hB

/-- A common interval that misses two labels is nontrivial. -/
theorem isNontrivialCI {T : Strip ι} {J : Finset ι} (h : T.IsCommonInterval J) (h2 : 2 ≤ J.card)
    {a b : ι} (ha : a ∈ T.α) (hb : b ∈ T.α) (hab : a ≠ b) (haJ : a ∉ J) (hbJ : b ∉ J) :
    T.IsNontrivialCI J := by
  refine ⟨h, h2, ?_⟩
  have h1 : insert a (insert b J) ⊆ T.labels := by
    intro i hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · exact List.mem_toFinset.mpr ha
    · exact List.mem_toFinset.mpr hb
    · exact h.subset hi
  have h3 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem (by simp [hab, haJ]), Finset.card_insert_of_notMem hbJ] at h3
  have h4 : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
  omega

omit [DecidableEq ι] in
theorem endPair_eq (mk : ι → TV ι) {l : List ι} {i i' : ι} (h : l.head? = some i)
    (h' : l.getLast? = some i') (g g' : Bool) : endPair mk l g g' = [(mk i, g), (mk i', g')] := by
  simp [endPair, h, h']

/-- The ends of a test at `r`: the first label of `A` and the two ends of `E` carry `1`-ends. -/
theorem mem_Q_testR (T : Strip ι) (d : Bool) (r : ι) :
    (∀ i, (labelsAfter (dirRow d T.α) r).head? = some i → TV.u i ∈ (T.testR d r).Q) ∧
    ∀ i, (labelsAfter T.β r).head? = some i ∨ (labelsAfter T.β r).getLast? = some i →
      TV.v i ∈ (T.testR d r).Q := by
  constructor
  · intro i hi
    obtain ⟨j, hj⟩ : ∃ j, (labelsAfter (dirRow d T.α) r).getLast? = some j := by
      cases hl : labelsAfter (dirRow d T.α) r with
      | nil => simp [hl] at hi
      | cons a l => exact ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    simp [TestGraph.Q, TestGraph.ones, TestGraph.ends, Strip.testR, endPair_eq _ hi hj]
  · intro i hi
    obtain ⟨a, b, ha, hb⟩ : ∃ a b, (labelsAfter T.β r).head? = some a ∧
        (labelsAfter T.β r).getLast? = some b := by
      cases hl : labelsAfter T.β r with
      | nil => simp [hl] at hi
      | cons a l => exact ⟨a, _, rfl, List.getLast?_eq_some_getLast (by simp)⟩
    have hi' : i = a ∨ i = b := by
      rw [ha, hb] at hi
      simpa [eq_comm] using hi
    simp only [TestGraph.Q, TestGraph.ones, TestGraph.ends, Strip.testR, endPair_eq _ ha hb,
      List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_append]
    rcases hi' with rfl | rfl
    · exact ⟨(.v i, true), by simp⟩
    · exact ⟨(.v i, true), by simp⟩

/-- **Lemma 9.11**, *Components of cost 4*, second part. -/
theorem s9NoBlockStatement (hNI : S9NoIntervalStatement) (hThr : S9ThreeBStatement) :
    S9NoBlockStatement := by
  intro ι _ T Θ h1 h3 h4 hT hB
  obtain ⟨G, p, q, m, hG, hm, hp, hq, hJ, hX⟩ := hB
  have hn := h1.five
  have hlenA : ((Θ.A.drop p).take m).length = m := by simp; omega
  have hne : (Θ.A.drop p).take m ≠ [] := by
    intro h; rw [h] at hlenA; simp at hlenA; omega
  rcases hT with ⟨d, r, ⟨hr, hbr, hD⟩, rfl⟩ | ⟨x, hx, hD, rfl⟩
  · -- a test at the label `r`
    have hG : G = labelsAfter T.β r := by
      rcases hG with rfl | rfl
      · rfl
      · simp [Strip.testR] at hq; omega
    subst hG
    have hrd : r ∈ dirRow d T.α := by cases d <;> simpa [dirRow] using hr
    have hdnd : (dirRow d T.α).Nodup := by cases d <;> simpa [dirRow] using T.nodup
    have hdl : (dirRow d T.α).length = T.len := by cases d <;> simp [dirRow, Strip.len]
    have hnd := nodup_cons_labelsAfter hdnd hrd
    have hinf := infix_drop_take (T.testR d r).A p m
    have hCI := isCommonInterval T hr hr hne hJ hinf (.inl (infix_drop_take _ _ _))
    have hcard : (((T.testR d r).A.drop p).take m).toFinset.card = m := by
      rw [List.toFinset_card_of_nodup ((List.nodup_cons.mp hnd).2.sublist hinf.sublist), hlenA]
    have hrJ : r ∉ (((T.testR d r).A.drop p).take m).toFinset := fun h ↦
      (List.nodup_cons.mp hnd).1 (hinf.subset (List.mem_toFinset.mp h))
    rcases hD with hD | ⟨hD, s, hrs, hbs⟩
    · have hl := length_labelsAfter hrd
      obtain ⟨a, l, hal⟩ : ∃ a l, labelsAfter (dirRow d T.α) r = a :: l :=
        List.exists_cons_of_length_pos (by omega)
      have ha : a ∈ T.α := by
        have : a ∈ r :: labelsAfter (dirRow d T.α) r := by simp [hal]
        rw [cons_labelsAfter hrd, List.mem_rotate] at this
        cases d <;> simpa [dirRow] using this
      have haJ : a ∉ (((T.testR d r).A.drop p).take m).toFinset := fun h ↦
        (hX a (List.mem_toFinset.mp h)).1 ((mem_Q_testR T d r).1 a (by simp [hal]))
      have hra : r ≠ a := by rintro rfl; simp [hal] at hnd
      exact (hNI ι T h1 h3 h4 hD).1
        ⟨_, isNontrivialCI hCI (by omega) hr ha hra hrJ haJ⟩
    · rcases hThr ι T r s _ h1 h3 h4 hD hrs hbr hbs hCI (by omega) with h | h
      · exact hrJ h
      · exact (hX s (List.mem_toFinset.mp h)).2 ((mem_Q_testR T d r).2 s (head_or_last hrs))
  · -- a test at the edge from `x` to the next label
    have hnd := nodup_cons_labelsAfter T.nodup hx
    have hl := length_labelsAfter hx
    have hlen : T.α.length = T.len := rfl
    obtain ⟨a, l, hal⟩ : ∃ a l, labelsAfter T.α x = a :: l :=
      List.exists_cons_of_length_pos (by omega)
    have hA : (T.testE x).A = l := by simp [Strip.testE, hal]
    have hinf : ((T.testE x).A.drop p).take m <:+: l := hA ▸ infix_drop_take _ p m
    have hinf' : ((T.testE x).A.drop p).take m <:+: labelsAfter (dirRow true T.α) x := by
      simp only [dirRow, ↓reduceIte, hal]
      exact hinf.trans (List.suffix_cons _ _).isInfix
    rw [hal] at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxa, hxl⟩, hal', hlnd⟩ := hnd
    have ha : a ∈ T.α := by
      have : a ∈ x :: labelsAfter T.α x := by simp [hal]
      rwa [cons_labelsAfter hx, List.mem_rotate] at this
    have hG' : ∀ y, G = T.arcFwd x y ∨ G = T.arcBwd x y →
        (G.drop q).take m <:+: labelsAfter T.β x ∨
          ((G.drop q).take m).reverse <:+: labelsAfter T.β x := by
      rintro y (rfl | rfl)
      · exact .inl ((infix_drop_take _ _ _).trans (List.take_prefix _ _).isInfix)
      · right
        have := List.reverse_infix.mpr (infix_drop_take (T.arcBwd x y) q m)
        rw [Strip.arcBwd, List.reverse_reverse] at this
        exact this.trans (List.drop_suffix _ _).isInfix
    have hG2 : G = T.arcFwd x (cycNext T.α x) ∨ G = T.arcBwd x (cycNext T.α x) := by
      simp only [Strip.testE, Strip.arcE, Strip.arcF] at hG
      split_ifs at hG <;> tauto
    have hCI := isCommonInterval T hx hx hne hJ hinf' (hG' _ hG2)
    have hcard : (((T.testE x).A.drop p).take m).toFinset.card = m := by
      rw [List.toFinset_card_of_nodup (hlnd.sublist hinf.sublist), hlenA]
    exact (hNI ι T h1 h3 h4 hD).1 ⟨_, isNontrivialCI hCI (by omega) hx ha hxa
      (fun h ↦ hxl (hinf.subset (List.mem_toFinset.mp h)))
      (fun h ↦ hal' (hinf.subset (List.mem_toFinset.mp h)))⟩

end S9Blk
end SignedPermutationSnarks
end GraphPuzzles
