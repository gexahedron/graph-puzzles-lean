module

public import GraphPuzzles.SignedPermutationSnarks.OddTGain
public import GraphPuzzles.SignedPermutationSnarks.OddTInc

@[expose] public section

/-!
# Lemma 5.4

`oddThroughStatement`: over a strip of odd length `m ≥ 3` with all ratios `1` the quadruple
`(a, a; a, a)` extends for every non-zero `a`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace OddT

variable {ι : Type} [DecidableEq ι]

/-- The segment problem of the proof. -/
def prob (A L R : List ι) (a : ℤ) : SegProblem ι where
  row1 := [Seg.mk 4 A 2]
  row2 := [Seg.mk 2 L (2 - a), Seg.mk (4 - a) R 2]

theorem prob_valid (A L R : List ι) (a : ℤ) (ha : a = (L.length % 2 : ℕ))
    (hA : A.Nodup) (hp : A.Perm (L ++ R)) (hE : Even A.length) (hR : R ≠ []) :
    (prob A L R a).Valid A.toFinset := by
  have hlen : A.length = L.length + R.length := by simpa using hp.length_eq
  have hRl : 0 < R.length := List.length_pos_iff.mpr hR
  have hA0 : A ≠ [] := by
    intro h
    rw [h] at hlen
    simp only [List.length_nil] at hlen
    omega
  obtain ⟨k, hk⟩ := hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [prob, List.mem_singleton] at hs
    subst hs
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, fun h ↦ absurd h hA0⟩
    simp only
    omega
  · intro s hs
    simp only [prob, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · simp only; omega
      · simp only; omega
      · simp only; omega
      · intro h
        simp only at h
        simp only [ha, h, List.length_nil]
        norm_num
    · refine ⟨?_, ?_, by norm_num, by norm_num, ?_, fun h ↦ absurd h hR⟩ <;> simp only <;> omega
  · simpa [prob] using hA
  · simp [prob]
  · simpa [prob] using hp.nodup_iff.mp hA
  · simpa [prob] using (List.toFinset_eq_of_perm _ _ hp).symm
  · simp only [prob, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- The segment problem has a solution. -/
theorem prob_solvable (hN : NetStatement) (A L R : List ι) (a : ℤ)
    (ha : a = (L.length % 2 : ℕ)) (hA : A.Nodup) (hp : A.Perm (L ++ R)) (hE : Even A.length)
    (hR : R ≠ []) : ∃ ε, (prob A L R a).IsSolution ε := by
  by_contra hno
  obtain ⟨X, Y, -, hYI, h⟩ := hN ι _ _ (prob_valid A L R a ha hA hp hE hR) hno
  have ha' : a = 0 ∨ a = 1 := by omega
  have hm : (prob A L R a).m Y =
      (Seg.mk 2 L (2 - a)).minGain Y + (Seg.mk (4 - a) R 2).minGain Y := by
    simp [SegProblem.m, prob]
  have hM : (prob A L R a).M X = (Seg.mk 4 A 2).maxGain X := by simp [SegProblem.M, prob]
  rw [hm, hM] at h
  have h1 := minGain_left L a ha' Y
  obtain ⟨h2, h3⟩ := minGain_right R a ha' Y
  obtain ⟨h4, h5⟩ := maxGain_first A X
  by_cases hX : ∀ i ∈ A, i ∈ X
  · have hcard : ((X \ Y) ∪ (Y \ X)).card = 0 := by omega
    have hXY : X \ Y = ∅ := (Finset.union_eq_empty.mp (Finset.card_eq_zero.mp hcard)).1
    have hRY : ∀ i ∈ R, i ∈ Y := fun i hi ↦
      Finset.sdiff_eq_empty_iff_subset.mp hXY
        (hX i (hp.mem_iff.mpr (List.mem_append_right _ hi)))
    have := h3 hR hRY
    omega
  · have := h5 hX
    omega

/-- The case in which the first label `r` of the first row is not the last label of the
second row. -/
theorem main_case (hN : NetStatement) (T : Strip ι) (hodd : Odd T.len)
    (hρ : ∀ i ∈ T.α, T.ρ i = 1) (r : ι) (A L R : List ι) (hα : T.α = r :: A)
    (hβ : T.β = L ++ r :: R) (hR : R ≠ []) : T.Extends 2 2 2 2 := by
  have hnd := T.nodup
  rw [hα, List.nodup_cons] at hnd
  obtain ⟨hrA, hA⟩ := hnd
  have hp : A.Perm (L ++ R) := by
    have h := T.perm
    rw [hα, hβ] at h
    exact (h.trans List.perm_middle).cons_inv
  have hE : Even A.length := by
    unfold Strip.len at hodd
    rw [hα, List.length_cons] at hodd
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (L.length % 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨ε, hε, h1, h2⟩ := prob_solvable hN A L R a ha hA hp hE hR
  have hs1 := h1 (Seg.mk 4 A 2) (by simp [prob])
  have hsL := h2 (Seg.mk 2 L (2 - a)) (by simp [prob])
  have hsR := h2 (Seg.mk (4 - a) R 2) (by simp [prob])
  simp only [Seg.Solved] at hs1 hsL hsR
  let inc : ι → ZMod 5 := fun i ↦ if i = r then 2 else (ε i : ZMod 5)
  have hincr : inc r = 2 := by simp [inc]
  have hinc : ∀ i, i ≠ r → inc i = (ε i : ZMod 5) := fun i hi ↦ by simp [inc, hi]
  have hiA : ∀ i ∈ A, inc i = (ε i : ZMod 5) := fun i hi ↦
    hinc i fun h ↦ hrA (h ▸ hi)
  have hiL : ∀ i ∈ L, inc i = (ε i : ZMod 5) := fun i hi ↦
    hiA i (hp.mem_iff.mpr (List.mem_append_left _ hi))
  have hiR : ∀ i ∈ R, inc i = (ε i : ZMod 5) := fun i hi ↦
    hiA i (hp.mem_iff.mpr (List.mem_append_right _ hi))
  have h24 : (2 : ZMod 5) + inc r = ((4 : ℤ) : ZMod 5) := by rw [hincr]; decide
  have h2c : (2 : ZMod 5) = ((2 : ℤ) : ZMod 5) := by decide
  have hx : ∀ j, j ≤ A.length → cur inc T.α 2 (j + 1) =
      ((4 + ((A.take j).map ε).sum : ℤ) : ZMod 5) := fun j _ ↦ by
    rw [hα, cur_cons, h24, cur_cast ε inc A 4 j hiA]
  have hyL : ∀ j, j ≤ L.length → cur inc T.β 2 j =
      ((2 + ((L.take j).map ε).sum : ℤ) : ZMod 5) := fun j hj ↦ by
    rw [hβ, cur_append_left _ _ _ _ _ hj, h2c, cur_cast ε inc L 2 j hiL]
  have hyR : ∀ j, cur inc T.β 2 (L.length + (j + 1)) =
      ((4 - a + ((R.take j).map ε).sum : ℤ) : ZMod 5) := fun j ↦ by
    have hend : cur inc L 2 L.length = ((2 - a : ℤ) : ZMod 5) := by
      rw [h2c, cur_cast ε inc L 2 _ hiL, (hsL L.length le_rfl).2.2 rfl]
    have h4a : ((2 - a : ℤ) : ZMod 5) + inc r = ((4 - a : ℤ) : ZMod 5) := by
      rw [hincr, h2c, ← Int.cast_add]
      congr 1
      ring
    rw [hβ, cur_append_right, hend, cur_cons, h4a, cur_cast ε inc R _ j hiR]
  have hsum : (2 : ZMod 5) + (T.α.map inc).sum = 2 := by
    have h := hx A.length le_rfl
    rw [(hs1 A.length le_rfl).2.2 rfl] at h
    simp only [cur, hα] at h
    rw [List.take_of_length_le (by simp)] at h
    rw [hα, h]
    decide
  have key := extends_of_inc T hρ inc 2 2 ?_ ?_ ?_
  · rwa [hsum] at key
  · intro i _
    by_cases hi : i = r
    · rw [hi, hincr]; decide
    · rw [hinc i hi]
      rcases hε i with h | h <;> rw [h] <;> decide
  · intro j hj
    rcases j with _ | j
    · simp only [cur, List.take_zero, List.map_nil, List.sum_nil]; decide
    · have hj' : j ≤ A.length := by
        rw [hα, List.length_cons] at hj
        omega
      rw [hx j hj']
      exact cast_ne (hs1 j hj').1 (hs1 j hj').2.1
  · intro j hj
    by_cases hjL : j ≤ L.length
    · rw [hyL j hjL]
      exact cast_ne (hsL j hjL).1 (hsL j hjL).2.1
    · obtain ⟨k, rfl⟩ : ∃ k, j = L.length + (k + 1) := ⟨j - L.length - 1, by omega⟩
      have hk : k ≤ R.length := by
        rw [hβ, List.length_append, List.length_cons] at hj
        omega
      rw [hyR k]
      exact cast_ne (hsR k hk).1 (hsR k hk).2.1

/-- The case `α = (r, A, s)`, `β = (s, B, r)`. -/
theorem block_case (hEA : EasyAStatement) (T : Strip ι) (hodd : Odd T.len)
    (hρ : ∀ i ∈ T.α, T.ρ i = 1) (r s : ι) (A B : List ι) (hα : T.α = r :: (A ++ [s]))
    (hβ : T.β = s :: (B ++ [r])) : T.Extends 2 2 2 2 := by
  have hnd := T.nodup
  rw [hα, List.nodup_cons, List.nodup_append] at hnd
  obtain ⟨hrA, hA, -, hAs⟩ := hnd
  have hrs : r ≠ s := fun h ↦ hrA (by simp [h])
  have hrA' : r ∉ A := fun h ↦ hrA (List.mem_append_left _ h)
  have hsA : s ∉ A := fun h ↦ hAs s h s (by simp) rfl
  have hp : A.Perm B := by
    have h := T.perm
    rw [hα, hβ] at h
    have h' : (r :: s :: A).Perm (r :: s :: B) :=
      ((List.perm_append_singleton s A).symm.cons r).trans
        (h.trans (((List.perm_append_singleton r B).cons s).trans (List.Perm.swap r s B)))
    exact h'.cons_inv.cons_inv
  have hB : B.Nodup := hp.nodup_iff.mp hA
  let U := T.restrict A.toFinset
  have hUα : U.α = A := by
    have : A.filter (· ∈ A.toFinset) = A := List.filter_eq_self.mpr (by simp)
    simp only [U, Strip.restrict, hα, List.filter_cons, List.filter_append, this]
    simp [hrA', hsA]
  have hUβ : U.β = B := by
    have : B.filter (· ∈ A.toFinset) = B :=
      List.filter_eq_self.mpr fun i hi ↦ by simp [hp.mem_iff, hi]
    simp only [U, Strip.restrict, hβ, List.filter_cons, List.filter_append, this]
    simp [hrA', hsA]
  have hAα : ∀ i ∈ A, i ∈ T.α := fun i hi ↦ by simp [hα, hi]
  have hUρ : ∀ i ∈ U.α, U.ρ i = 1 := fun i hi ↦ hρ i (hAα i (hUα ▸ hi))
  have hUodd : Odd U.len := by
    unfold Strip.len at hodd ⊢
    rw [hα] at hodd
    simp only [List.length_cons, List.length_append, List.length_nil] at hodd
    rw [hUα]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by omega⟩
  have hcl : (U.ratioClass 1).card = U.len := by
    have : U.ratioClass 1 = U.labels :=
      Finset.filter_true_of_mem fun i hi ↦ hUρ i (List.mem_toFinset.mp hi)
    rw [this]
    exact List.toFinset_card_of_nodup U.nodup
  obtain ⟨x, y, hcs, hx0, hx1, hy0, hy1⟩ := hEA ι U 1 hUodd (Or.inr ⟨1, hUρ⟩) (hcl ▸ hUodd)
    3 1 3 1 (by unfold IsJump; decide)
  have hlA : U.len = A.length := by rw [Strip.len, hUα]
  have hlB : U.len = B.length := hlA.trans hp.length_eq
  let inc : ι → ZMod 5 := fun i ↦ if i ∈ A then x (A.idxOf i + 1) - x (A.idxOf i) else 1
  have hincA : ∀ i ∈ A, x (A.idxOf i + 1) - x (A.idxOf i) = inc i := fun i hi ↦ by
    simp [inc, hi]
  have hincB : ∀ i ∈ B, y (B.idxOf i + 1) - y (B.idxOf i) = inc i := fun i hi ↦ by
    have hiA := hp.mem_iff.mpr hi
    have h := hcs.ratio i (hUα.symm ▸ hiA)
    have h1 : sg 1 = 1 := by decide
    rw [hUρ i (hUα.symm ▸ hiA), h1, one_mul] at h
    simp only [Strip.rkA, Strip.rkB, hUα, hUβ] at h
    rw [h, hincA i hiA]
  have hr : inc r = 1 := by simp [inc, hrA']
  have hs : inc s = 1 := by simp [inc, hsA]
  have h23 : (2 : ZMod 5) + 1 = 3 := by decide
  have hcx : ∀ j, j ≤ A.length → cur inc A 3 j = x j := by
    rw [← hx0]; exact cur_of_steps inc A hA x hincA
  have hcy : ∀ j, j ≤ B.length → cur inc B 3 j = y j := by
    rw [← hy0]; exact cur_of_steps inc B hB y hincB
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have hsum : (2 : ZMod 5) + (T.α.map inc).sum = 2 := by
    have h := hcx A.length le_rfl
    rw [← hlA, hx1, hlA, cur, List.take_length] at h
    have h' : (2 : ZMod 5) + (T.α.map inc).sum = 3 + (A.map inc).sum + 1 := by
      simp only [hα, List.map_cons, List.map_append, List.sum_cons, List.sum_append, hr, hs,
        List.map_nil, List.sum_nil, ← h23]
      ring
    rw [h', h]
    decide
  have aux : ∀ (l : List ι) (p q : ι) (z : ℕ → ZMod 5), inc p = 1 → inc q = 1 →
      (∀ j, j ≤ l.length → cur inc l 3 j = z j) → (∀ j, j ≤ l.length → z j ≠ 0) →
      z l.length = 1 →
      ∀ j, j ≤ (p :: (l ++ [q])).length → cur inc (p :: (l ++ [q])) 2 j ≠ 0 := by
    intro l p q z hp' hq' hz hz0 hz1 j hj
    rcases j with _ | j
    · simpa [cur] using h2ne
    · rw [cur_cons, hp', h23]
      by_cases hjl : j ≤ l.length
      · rw [cur_append_left _ _ _ _ _ hjl, hz j hjl]
        exact hz0 j hjl
      · have : j = l.length + (0 + 1) := by
          simp only [List.length_cons, List.length_append, List.length_nil] at hj
          omega
        rw [this, cur_append_right, cur_cons, hz _ le_rfl, hz1, hq']
        simp only [cur, List.take_zero, List.map_nil, List.sum_nil]
        decide
  have key := extends_of_inc T hρ inc 2 2 ?_ ?_ ?_
  · rwa [hsum] at key
  · intro i _
    by_cases hi : i ∈ A
    · have h := hcs.step i (hUα.symm ▸ hi)
      simp only [Strip.rkA, hUα] at h
      rw [← hincA i hi]
      exact sub_ne_zero.mpr h
    · simp only [inc, hi, ↓reduceIte]
      decide
  · rw [hα]
    exact aux A r s x hr hs hcx (fun j hj ↦ hcs.x_ne j (hlA ▸ hj)) (hlA ▸ hx1)
  · rw [hβ]
    exact aux B s r y hs hr hcy (fun j hj ↦ hcs.y_ne j (hlB ▸ hj)) (hlB ▸ hy1)

/-- `(2, 2; 2, 2)` extends. -/
theorem two_case (hN : NetStatement) (hEA : EasyAStatement) (hSym : SymmetryStatement)
    (T : Strip ι) (hodd : Odd T.len) (h3 : 3 ≤ T.len) (hρ : ∀ i ∈ T.α, T.ρ i = 1) :
    T.Extends 2 2 2 2 := by
  have hlen : T.len = T.β.length := T.perm.length_eq
  obtain ⟨r, A, hα⟩ : ∃ r A, T.α = r :: A :=
    List.exists_cons_of_length_pos (by unfold Strip.len at h3; omega)
  obtain ⟨s, B, hβ⟩ : ∃ s B, T.β = s :: B :=
    List.exists_cons_of_length_pos (by omega)
  obtain ⟨L, R, hLR⟩ : ∃ L R, T.β = L ++ r :: R :=
    List.append_of_mem (T.perm.mem_iff.mp (by simp [hα]))
  by_cases hR : R = []
  swap
  · exact main_case hN T hodd hρ r A L R hα hLR hR
  obtain ⟨L', R', hLR'⟩ : ∃ L' R', T.α = L' ++ s :: R' :=
    List.append_of_mem (T.perm.mem_iff.mpr (by simp [hβ]))
  by_cases hR' : R' = []
  swap
  · have hsw : T.swap.Extends 2 2 2 2 :=
      main_case hN T.swap (by rw [hlen] at hodd; exact hodd)
        (fun i hi ↦ hρ i (T.perm.mem_iff.mpr hi)) s B L' R' hβ hLR' hR'
    exact (hSym ι T.swap 2 2 2 2 hsw).2.2.2.2
  subst hR hR'
  rcases L with _ | ⟨s', L⟩
  · rw [hlen, hLR] at h3
    simp at h3
  rcases L' with _ | ⟨r', L'⟩
  · unfold Strip.len at h3
    rw [hLR'] at h3
    simp at h3
  have e1 : s' = s := by
    rw [hβ, List.cons_append] at hLR
    exact (List.cons.inj hLR).1.symm
  have e2 : r' = r := by
    rw [hα, List.cons_append] at hLR'
    exact (List.cons.inj hLR').1.symm
  subst e1 e2
  exact block_case hEA T hodd hρ r' s' L' L hLR' hLR

/-- **Lemma 5.4.** -/
theorem oddThroughStatement (hN : NetStatement) (hEA : EasyAStatement)
    (hSym : SymmetryStatement) : OddThroughStatement := by
  intro ι _ T hodd h3 hρ a ha
  have e0 : ∀ c : ZMod 5, c ≠ 0 → 3 * c ≠ 0 := by decide
  have e1 : ∀ c : ZMod 5, 3 * c * 2 = c := by decide
  have h := (hSym ι T 2 2 2 2 (two_case hN hEA hSym T hodd h3 hρ)).1 (3 * a) (e0 a ha)
  rwa [e1] at h

end OddT
end SignedPermutationSnarks
end GraphPuzzles
