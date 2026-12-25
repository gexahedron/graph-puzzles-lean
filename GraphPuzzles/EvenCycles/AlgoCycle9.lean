module

public import GraphPuzzles.EvenCycles.AlgoCycle8

@[expose] public section

/-!
# Lemma 7.1, part 9: step (iv), pendant paths and the enlargement `B'`

For a leaf `ℓ` of the bridge-block tree `Θ` of `O`, the union of the bridge-blocks of the
pendant path `Π(ℓ)` (from `ℓ` up to, not including, the nearest vertex `b(ℓ)` of degree at
least `3`) is the largest side of a bridge containing `ℓ` that contains no two disjoint sides.
`pendV` computes it: among the members `Y ⊇ ℓ` of the family of sides with no two disjoint
members inside (`noTwoV`), one with the most vertices (starting from `ℓ` itself).

`chooseV` returns the first leaf `ℓ*` whose pendant path avoids `B` (the paper: avoids `U_B`;
since `B` is connected and bridgeless, it lies in one bridge-block, so the two conditions
agree). The correctness proofs use only that `pendV` returns a side containing `ℓ` without two
disjoint sides inside (`pendV_spec`); with `Frame.pend_disj` this gives the paper's statement
that the pendant paths of distinct leaves are disjoint, so a leaf `ℓ*` exists
(`chooseV_ne_none`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles Frame

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

/-! ### The programs -/

/-- No two disjoint members of `fam` inside `Y`. -/
def noTwoV (fam : List ℕ) (Y : ℕ) : Bool :=
  fam.all fun A => !subB A Y || fam.all fun B => !subB B Y || (A &&& B != 0)

/-- The number of elements of a bit vector. -/
def popc (n S : ℕ) : ℕ := (bitsV n S).length

/-- One step of `pendV`. -/
def pendStep (n l best Y : ℕ) : ℕ :=
  if subB l Y && decide (popc n best < popc n Y) then Y else best

/-- **The pendant path of the leaf `l`**: a largest member of `nt` containing `l` (or `l`). -/
def pendV (n : ℕ) (nt : List ℕ) (l : ℕ) : ℕ := nt.foldl (pendStep n l) l

/-- The test of `chooseV`. -/
def chooseTest (n W : ℕ) (nt : List ℕ) (l : ℕ) : Option (ℕ × ℕ) :=
  if pendV n nt l &&& W == 0 then some (l, pendV n nt l) else none

/-- **A leaf whose pendant path avoids `W`**, with the pendant path. -/
def chooseV (n W : ℕ) (nt L : List ℕ) : Option (ℕ × ℕ) := L.findSome? (chooseTest n W nt)

/-! ### Folds -/

theorem foldl_inv {α β : Type} (f : β → α → β) (P : β → Prop) :
    ∀ (l : List α) (b : β), P b → (∀ b, P b → ∀ a ∈ l, P (f b a)) → P (l.foldl f b)
  | [], _, h0, _ => h0
  | a :: l, b, h0, h => foldl_inv f P l (f b a) (h b h0 a List.mem_cons_self)
      fun b' hb' a' ha' => h b' hb' a' (List.mem_cons_of_mem a ha')

/-! ### Specifications -/

section Pend

variable (he : AdjEnc F n adj) (hs : F.Simple) {O : ℕ} (hO : F.RConn (dec n O))
include he hs hO

theorem noTwoV_spec {Y : ℕ} (hY : noTwoV (famV n adj O) Y = true) :
    F.NoTwo (dec n O) (dec n Y) := by
  intro A B hA hB hAY hBY hd
  obtain ⟨A', hA', rfl⟩ := side_famV he hs hO hA
  obtain ⟨B', hB', rfl⟩ := side_famV he hs hO hB
  have h1 := List.all_eq_true.mp hY A' hA'
  rw [(subB_iff (famV_lt he hs hA')).mpr hAY, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 B' hB'
  rw [(subB_iff (famV_lt he hs hB')).mpr hBY, Bool.not_true, Bool.false_or, bne_iff_ne] at h2
  exact h2 ((disjoint_dec_iff (famV_lt he hs hA')).mp hd)

/-- The pendant path of a leaf is a side containing it, without two disjoint sides inside. -/
theorem pendV_spec {l : ℕ} (hl : l ∈ leavesV (famV n adj O)) :
    pendV n ((famV n adj O).filter (noTwoV (famV n adj O))) l ∈ famV n adj O ∧
      dec n l ⊆ dec n (pendV n ((famV n adj O).filter (noTwoV (famV n adj O))) l) ∧
      F.NoTwo (dec n O) (dec n (pendV n ((famV n adj O).filter (noTwoV (famV n adj O))) l)) := by
  have hlf : l ∈ famV n adj O := List.mem_of_mem_filter hl
  have hll := leavesV_leaf he hs hO hl
  refine foldl_inv _ (fun best => best ∈ famV n adj O ∧ dec n l ⊆ dec n best ∧
    F.NoTwo (dec n O) (dec n best)) _ l ⟨hlf, subset_rfl, hll.noTwo⟩ ?_
  intro best hb Y hY
  obtain ⟨hYf, hYn⟩ := List.mem_filter.mp hY
  unfold pendStep
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨hYf, (subB_iff (famV_lt he hs hlf)).mp h.1, noTwoV_spec he hs hO hYn⟩
  · exact hb

theorem chooseV_some {W : ℕ} {l P : ℕ}
    (h : chooseV n W ((famV n adj O).filter (noTwoV (famV n adj O))) (leavesV (famV n adj O)) =
      some (l, P)) :
    l ∈ leavesV (famV n adj O) ∧ P ∈ famV n adj O ∧ dec n l ⊆ dec n P ∧
      Disjoint (dec n P) (dec n W) := by
  obtain ⟨l', hl', h'⟩ := List.exists_of_findSome?_eq_some h
  unfold chooseTest at h'
  split at h'
  · next hW =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    obtain ⟨h1, h2, -⟩ := pendV_spec he hs hO hl'
    refine ⟨hl', h1, h2, (disjoint_dec_iff (famV_lt he hs h1)).mpr ?_⟩
    simpa using hW
  · exact absurd h' (by simp)

/-- **A leaf whose pendant path avoids `B` exists** when there are three distinct leaves. -/
theorem chooseV_ne_none {W : ℕ} (hWt : F.TEC (dec n W)) (hWne : (dec n W).Nonempty)
    (hWO : dec n W ⊆ dec n O) {a b c : ℕ} (ha : a ∈ leavesV (famV n adj O))
    (hb : b ∈ leavesV (famV n adj O)) (hc : c ∈ leavesV (famV n adj O))
    (dab : Disjoint (dec n a) (dec n b)) (dac : Disjoint (dec n a) (dec n c))
    (dbc : Disjoint (dec n b) (dec n c)) :
    chooseV n W ((famV n adj O).filter (noTwoV (famV n adj O))) (leavesV (famV n adj O)) ≠
      none := by
  intro hnone
  have hall := List.findSome?_eq_none_iff.mp hnone
  set nt := (famV n adj O).filter (noTwoV (famV n adj O))
  have hin : ∀ l ∈ leavesV (famV n adj O), dec n W ⊆ dec n (pendV n nt l) := by
    intro l hl
    have h1 := hall l hl
    unfold chooseTest at h1
    split at h1
    · exact absurd h1 (by simp)
    · next hW =>
      obtain ⟨hPf, -, -⟩ := pendV_spec he hs hO hl
      rcases tec_side hWt (famV_side he hs hPf) hWO with h | h
      · exact h
      · exfalso; apply hW
        simpa using (disjoint_dec_iff (famV_lt he hs hPf)).mp h.symm
  have la := leavesV_leaf he hs hO ha
  have lb := leavesV_leaf he hs hO hb
  have lc := leavesV_leaf he hs hO hc
  obtain ⟨pa1, pa2, pa3⟩ := pendV_spec he hs hO ha
  obtain ⟨pb1, pb2, pb3⟩ := pendV_spec he hs hO hb
  have hd := pend_disj hO la.1 lb.1 lc.1 dab dac dbc (famV_side he hs pa1) (famV_side he hs pb1)
    pa2 pb2 pa3 pb3
  obtain ⟨w, hw⟩ := hWne
  exact Finset.disjoint_left.mp hd (hin a ha hw) (hin b hb hw)

end Pend

end GraphPuzzles.EvenCycles.Algo
