module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Shores of failed tests, Case 1: a test at an edge with a conflict

`s10Case1Statement`: if the test at the edge `xy` of `C_A` has a conflict, then `F` consists of one
label `f`, and `{x, y, f}` is a shore of the test.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Cfl

variable {ι : Type} [DecidableEq ι]

/-! ## Cyclic orders read from a given label -/

/-- A cyclic order read from the label `x`. -/
theorem isRotated_cons_labelsAfter {l : List ι} {x : ι} (hx : x ∈ l) :
    l ~r x :: labelsAfter l x := by
  refine ⟨l.idxOf x, ?_⟩
  have h : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx
  unfold labelsAfter
  rw [List.rotate_eq_drop_append_take h.le, List.drop_eq_getElem_cons h, List.getElem_idxOf]
  rfl

theorem cycAdj_of_isRotated {l l' : List ι} (hl : l.Nodup) (hr : l ~r l') {i j : ι} :
    Strip.CycAdj l' i j ↔ Strip.CycAdj l i j := by
  obtain ⟨n, rfl⟩ := hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← List.rotate_rotate, Strip.cycAdj_rotate_one (List.nodup_rotate.2 hl), ih]

/-- Two consecutive labels at the beginning of a rotation are neighbours. -/
theorem cycAdj_cons_cons {l m : List ι} {a b : ι} (hl : l.Nodup) (hr : l ~r a :: b :: m) :
    Strip.CycAdj l a b := by
  rw [← cycAdj_of_isRotated hl hr]
  have hn : (a :: b :: m).Nodup := hr.nodup_iff.1 hl
  have hab : a ≠ b := by
    intro h
    simp [h] at hn
  refine ⟨by simp, by simp, hab, Or.inl ?_⟩
  simp [hab]

/-- The second label of a cyclic order read from `x` is the next label of `x`. -/
theorem labelsAfter_eq_cons {l : List ι} {x : ι} (h2 : 2 ≤ l.length) :
    ∃ m, labelsAfter l x = cycNext l x :: m := by
  unfold labelsAfter
  have h1 : 1 < (l.rotate (l.idxOf x)).length := by rw [List.length_rotate]; omega
  refine ⟨(l.rotate (l.idxOf x)).drop 2, ?_⟩
  rw [← List.drop_one, List.drop_eq_getElem_cons h1, List.getElem_rotate]
  congr 1
  unfold cycNext
  have h3 : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  simp only [List.getD, List.getElem?_eq_getElem h3, Option.getD_some, Nat.add_comm]

theorem isCycArc_singleton {l : List ι} {f : ι} (hf : f ∈ l) (h2 : 2 ≤ l.length) :
    Strip.IsCycArc l {f} := by
  rw [Strip.isCycArc_iff_isRotated]
  exact ⟨by simp, by rw [Finset.card_singleton]; omega, _, isRotated_cons_labelsAfter hf, by simp⟩

theorem isCycArc_pair {l m : List ι} {a b : ι} (hl : l.Nodup) (hr : l ~r a :: b :: m)
    (h3 : 3 ≤ l.length) : Strip.IsCycArc l {a, b} := by
  have hab := (cycAdj_cons_cons hl hr).ne
  rw [Strip.isCycArc_iff_isRotated]
  refine ⟨by simp, ?_, _, hr, ?_⟩
  · rw [Finset.card_pair hab]; omega
  · rw [Finset.card_pair hab]; simp

/-- Three consecutive labels `a`, `f`, `b`: they form an arc, and `f` is a neighbour of both. -/
theorem triple {l m : List ι} {a f b : ι} (hl : l.Nodup) (hr : l ~r a :: f :: b :: m)
    (h4 : 4 ≤ l.length) :
    Strip.IsCycArc l {a, b, f} ∧ Strip.CycAdj l a f ∧ Strip.CycAdj l b f := by
  have hn : (a :: f :: b :: m).Nodup := hr.nodup_iff.1 hl
  have hc : ({a, b, f} : Finset ι).card = 3 := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact Finset.card_eq_three.2 ⟨a, b, f, hn.1.2.1, hn.1.1, Ne.symm hn.2.1.1, rfl⟩
  refine ⟨?_, cycAdj_cons_cons hl hr, Strip.CycAdj.symm (cycAdj_cons_cons (m := m ++ [a]) hl ?_)⟩
  · rw [Strip.isCycArc_iff_isRotated]
    refine ⟨by simp, by omega, _, hr, ?_⟩
    rw [hc]
    ext i
    simp only [List.take_succ_cons, List.take_zero, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · exact hr.trans ⟨1, by simp⟩

/-! ## Case 1 -/

/-- **Lemma 10.6, Case 1.** -/
theorem s10Case1Statement (hArc : S9ArcStatement) (hGood : S9TestGoodStatement)
    (hBd : S10BdStatement) (hCross : S10CrossStatement) (hRev : S10RevStatement)
    (hTwo : S10TwoArcsStatement) : S10Case1Statement := by
  intro ι _ T x hT hx hconf
  have h5 : 5 ≤ T.α.length := hT.five
  have hβn : T.β.Nodup := T.perm.nodup_iff.1 T.nodup
  have hβl : T.β.length = T.α.length := T.perm.length_eq.symm
  obtain ⟨m, hm⟩ := labelsAfter_eq_cons (l := T.α) (x := x) (by omega)
  have hrα : T.α ~r x :: cycNext T.α x :: m := hm ▸ isRotated_cons_labelsAfter hx
  have hxyA : T.AAdj x (cycNext T.α x) := cycAdj_cons_cons T.nodup hrα
  have hxyB : ¬ T.BAdj x (cycNext T.α x) := fun h ↦ hT.noAdj _ _ ⟨hxyA, h⟩
  obtain ⟨hlen, hRx, hRy⟩ := ((hGood ι T hT.odd hT.five).2 x hx hxyB).2.1 hconf
  have hF : (T.testE x).F = T.arcF x (cycNext T.α x) := rfl
  rw [hF]
  generalize hyd : cycNext T.α x = y at hm hrα hxyA hxyB hlen hRy hF ⊢
  have hy : y ∈ T.α := hxyA.2.1
  have hxy : x ≠ y := hxyA.ne
  obtain ⟨f, hf⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨-, -, hrow, -⟩ := hArc ι T x y hT.odd hx hy hxy hxyB
  have hrβ := isRotated_cons_labelsAfter (T.mem_β_iff.2 hx)
  -- the labels `x`, `f`, `y` are consecutive along `B`
  obtain ⟨harc, hxf, hyf⟩ : Strip.IsCycArc T.β {x, y, f} ∧ T.BAdj x f ∧ T.BAdj y f := by
    rw [hf] at hrow
    rcases hrow with h | h
    · rw [h] at hrβ
      have hr : T.β ~r y :: f :: x :: T.arcE x y := by
        refine hrβ.trans ?_
        have := List.isRotated_append (l := x :: T.arcE x y) (l' := [y, f])
        simpa using this
      obtain ⟨h1, h2, h3⟩ := triple hβn hr (by omega)
      rw [Finset.insert_comm] at h1
      exact ⟨h1, h3, h2⟩
    · rw [h] at hrβ
      exact triple hβn hrβ (by omega)
  have hfα : f ∈ T.α := T.mem_β_iff.1 hxf.2.1
  have hxfA : ¬ T.AAdj x f := fun h ↦ hT.noAdj _ _ ⟨h, hxf⟩
  have hyfA : ¬ T.AAdj y f := fun h ↦ hT.noAdj _ _ ⟨h, hyf⟩
  have hX : ({x, y} ∪ [f].toFinset : Finset ι) = {x, y, f} := by
    ext i; simp
  have hX' : ({x, y} ∪ {f} : Finset ι) = {x, y, f} := by
    ext i; simp
  have hsub : ({x, y, f} : Finset ι) ⊆ T.labels := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simpa [Strip.labels]
  have hcard : ({x, y, f} : Finset ι).card = 3 :=
    Finset.card_eq_three.2 ⟨x, y, f, hxy, hxf.ne, hyf.ne, rfl⟩
  -- the runs along `B`
  have hrunB : S10runs T.β {x, y, f} = 1 := by
    have hs : ({x, y, f} : Finset ι) ⊆ T.β.toFinset := fun i hi ↦
      List.mem_toFinset.2 (T.mem_β_iff.2 (List.mem_toFinset.1 (hsub hi)))
    refine (((hCross ι T.β _ hβn hs).2.2 (by simp) ?_).2.1).2 harc
    intro h
    have := congrArg Finset.card h
    rw [hcard, List.toFinset_card_of_nodup hβn] at this
    omega
  -- the runs along `A`
  have hnb : ∀ i ∈ ({x, y} : Finset ι), cycNext T.α i ∉ ({f} : Finset ι) ∧
      cycPrev T.α i ∉ ({f} : Finset ι) := by
    intro i hi
    have hadj := (hRev ι T.α T.nodup).2.2.2 i f
    have hi' : i ∈ T.α ∧ i ≠ f ∧ ¬ T.AAdj i f := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨hx, hxf.ne, hxfA⟩
      · exact ⟨hy, hyf.ne, hyfA⟩
    simp only [Finset.mem_singleton]
    exact ⟨fun h ↦ hi'.2.2 (hadj.2 ⟨hi'.1, hi'.2.1, Or.inl h.symm⟩),
      fun h ↦ hi'.2.2 (hadj.2 ⟨hi'.1, hi'.2.1, Or.inr h.symm⟩)⟩
  have hdis : Disjoint ({x, y} : Finset ι) {f} := by
    simp [hxf.ne.symm, hyf.ne.symm]
  obtain ⟨hrunA, hrunxy, -⟩ := (hTwo ι T.α {x, y} {f} T.nodup
    (isCycArc_pair T.nodup hrα (by omega))).2 (isCycArc_singleton hfα (by omega)) hdis hnb
  rw [hX'] at hrunA hrunxy
  rw [hf, hX]
  -- the bits
  have hbal : T.S10Balanced {x, y, f} := by
    refine ⟨fun i ↦ decide (i = f) && !T.bitR f, ?_⟩
    have hfxA : ¬ T.AAdj f x := fun h ↦ hxfA (Strip.CycAdj.symm h)
    have hfyA : ¬ T.AAdj f y := fun h ↦ hyfA (Strip.CycAdj.symm h)
    have hyxB : ¬ T.BAdj y x := fun h ↦ hxyB (Strip.CycAdj.symm h)
    have hself : ∀ i, ¬ T.AAdj i i ∧ ¬ T.BAdj i i := fun i ↦ ⟨fun h ↦ h.ne rfl, fun h ↦ h.ne rfl⟩
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [hself, hxfA, hyfA, hfxA, hfyA, hyxB, hxyB, hRx, hRy, hxf.ne, hyf.ne]
  exact
    { sub := hsub
      two := by omega
      compl := by rw [hcard]; exact h5
      bd := by rw [(hBd ι T _ hsub).1, hrunA, hrunB]
      bal := hbal
      three := hcard.ge
      x_mem := by simp
      y_mem := by simp [hyd]
      propII := fun _ _ ↦ ⟨hrunB, hrunA, hyd.symm ▸ hrunxy⟩ }

end S10Cfl
end SignedPermutationSnarks
end GraphPuzzles
