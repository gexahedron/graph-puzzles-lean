module

public import GraphPuzzles.SignedPermutationSnarks.S6Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

/-!
# Lemma 6.6, first half: the two sides of `H - D` and Hall's theorem

The sizes of the two colour classes are compared by summing the sign `sgn c = ±1` of the colour.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S6HalA

open Finset

/-- The sign of a colour. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-! ### Hall's theorem for two classes of the same size -/

lemma exists_pm {V : Type} [DecidableEq V] (R : Finset V) (c : V → Bool) (r : V → V → Prop)
    (hsymm : ∀ a b, r a b → r b a) (hc : ∀ a b, r a b → c a ≠ c b)
    (hcard : ∑ a ∈ R, sgn (c a) = 0)
    (N : Finset V → Finset V) (hN : ∀ Y b, b ∈ N Y ↔ b ∈ R ∧ ∃ y ∈ Y, r y b)
    (hall : ∀ Y ⊆ R, (∀ y ∈ Y, c y = true) → Y.card ≤ (N Y).card) :
    ∃ g : V → V, ∀ a ∈ R, g a ∈ R ∧ r a (g a) ∧ g (g a) = a := by
  classical
  set A := R.filter fun a ↦ c a = true with hA
  set B := R.filter fun a ↦ ¬ c a = true with hB
  have hAB : A.card = B.card := by
    have h : ∑ a ∈ A, sgn (c a) + ∑ a ∈ B, sgn (c a) = ∑ a ∈ R, sgn (c a) := by
      rw [hA, hB]
      exact Finset.sum_filter_add_sum_filter_not R (fun a ↦ c a = true) fun a ↦ sgn (c a)
    rw [hcard, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) (by
      intro a ha; simp [sgn, (Finset.mem_filter.1 ha).2]),
      Finset.sum_congr (s₁ := B) rfl (g := fun _ ↦ (-1 : ℤ)) (by
      intro a ha; have := (Finset.mem_filter.1 ha).2; simp_all [sgn])] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h
    omega
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun a : A ↦ N {a.1})).1 (by
      intro S
      have h1 := hall (S.map (Function.Embedding.subtype _)) (by
        intro y hy
        obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hy
        exact (Finset.mem_filter.1 z.2).1) (by
        intro y hy
        obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hy
        exact (Finset.mem_filter.1 z.2).2)
      rw [Finset.card_map] at h1
      refine h1.trans (Finset.card_le_card ?_)
      intro b hb
      obtain ⟨hbR, y, hy, hr⟩ := (hN _ _).1 hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
      exact Finset.mem_biUnion.2 ⟨z, hz, (hN _ _).2 ⟨hbR, z.1, Finset.mem_singleton_self _, hr⟩⟩)
  have hr : ∀ a : A, r a.1 (f a) := by
    intro a
    obtain ⟨-, y, hy, h⟩ := (hN _ _).1 (hfN a)
    rwa [Finset.mem_singleton.1 hy] at h
  have hfB : ∀ a : A, f a ∈ B := by
    intro a
    have h1 := hc _ _ (hr a)
    rw [(Finset.mem_filter.1 a.2).2] at h1
    exact Finset.mem_filter.2 ⟨((hN _ _).1 (hfN a)).1, fun h ↦ h1 h.symm⟩
  have himg : (Finset.univ.image f) = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
      exact hfB a
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe, hAB]
  have hsurj : ∀ b ∈ B, ∃ a, f a = b := by
    intro b hb
    rw [← himg] at hb
    obtain ⟨a, -, h⟩ := Finset.mem_image.1 hb
    exact ⟨a, h⟩
  refine ⟨fun a ↦ if h : a ∈ A then f ⟨a, h⟩ else
    if h : a ∈ B then (Classical.choose (hsurj a h)).1 else a, ?_⟩
  intro a ha
  by_cases h : a ∈ A
  · have hb := hfB ⟨a, h⟩
    have hnA : f ⟨a, h⟩ ∉ A := fun h' ↦
      (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 h').2
    have hch := hf (Classical.choose_spec (hsurj _ hb))
    simp only [h, hnA, hb, ↓reduceDIte]
    exact ⟨(Finset.mem_filter.1 hb).1, hr ⟨a, h⟩, congrArg Subtype.val hch⟩
  · have hb : a ∈ B := Finset.mem_filter.2 ⟨ha, fun h' ↦ h (Finset.mem_filter.2 ⟨ha, h'⟩)⟩
    have hch := Classical.choose_spec (hsurj a hb)
    set z := Classical.choose (hsurj a hb) with hz
    simp only [h, hb, ↓reduceDIte, ← hz, z.2, Subtype.coe_eta, hch, and_true]
    refine ⟨(Finset.mem_filter.1 z.2).1, hsymm _ _ ?_⟩
    have := hr z
    rwa [hch] at this

/-! ### One row -/

section Row

variable {ι : Type} [DecidableEq ι] (R : S6Row ι)

lemma ord_len {g : ℕ} (h : R.l.length ≤ g) : R.ord g = false := by
  simp [S6Row.ord, List.getElem?_eq_none h]

lemma col_succ {j : ℕ} (h : R.ord j = true) : R.col (j + 1) = !R.col j := by
  have : R.idx (j + 1) = R.idx j + 1 := by
    unfold S6Row.idx
    rw [Finset.range_add_one, Finset.filter_insert]
    simp [h]
  unfold S6Row.col
  rw [this]
  by_cases h : Odd (R.idx j + 1 + R.d.toNat)
  · have h' : ¬ Odd (R.idx j + 1 + 1 + R.d.toNat) := by
      rw [Nat.odd_iff] at *; omega
    simp [h, h']
  · have h' : Odd (R.idx j + 1 + 1 + R.d.toNat) := by
      rw [Nat.odd_iff] at *; omega
    simp [h, h']

lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]

/-- The two sides of a gap. -/
lemma gap_sum (g : ℕ) :
    (if 0 < g ∧ R.ord (g - 1) = true then sgn (R.col (g - 1)) else 0) +
      (if R.ord g = true then sgn (R.col g) else 0) =
    if R.isTip g = true then sgn (R.tipCol g) else 0 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · cases h : R.ord 0 <;>
      simp [S6Row.isTip, S6Row.isInit, S6Row.isFin, S6Row.tipCol, S6Row.tipRank, h]
  · obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    cases h : R.ord k <;> cases h' : R.ord (k + 1) <;>
      simp [S6Row.isTip, S6Row.isInit, S6Row.isFin, S6Row.tipCol, S6Row.tipRank, h, h',
        col_succ, sgn_not]

lemma row_sum : 2 * ∑ j ∈ range R.l.length, (if R.ord j = true then sgn (R.col j) else 0) =
    2 * (R.f1 : ℤ) - R.f := by
  have h1 := Finset.sum_congr (rfl : range (R.l.length + 1) = _) fun g _ ↦ gap_sum R g
  rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ _ R.l.length] at h1
  simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, lt_irrefl, false_and, ↓reduceIte,
    ord_len R le_rfl, Bool.false_eq_true, add_zero] at h1
  rw [two_mul, h1]
  unfold S6Row.f1 S6Row.f S6Row.count
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rcases Bool.eq_false_or_eq_true (R.isTip g) with h | h <;>
    rcases Bool.eq_false_or_eq_true (R.tipCol g) with h' | h' <;> simp [sgn, h, h']

lemma sel_sum : (∑ j ∈ range R.l.length,
      (if (R.isInit j && R.bit j) = true then sgn (R.col j) else 0)) +
    (∑ j ∈ range R.l.length,
      (if (R.isFin (j + 1) && R.bit (j + 1)) = true then sgn (R.col j) else 0)) =
    (R.q1 : ℤ) - R.q0 := by
  have e1 : (∑ j ∈ range R.l.length,
      (if (R.isInit j && R.bit j) = true then sgn (R.col j) else 0)) =
      ∑ g ∈ range (R.l.length + 1),
        (if (R.isInit g && R.bit g) = true then sgn (R.col g) else 0) := by
    rw [Finset.sum_range_succ]
    simp [S6Row.isInit, ord_len R le_rfl]
  have e2 : (∑ j ∈ range R.l.length,
      (if (R.isFin (j + 1) && R.bit (j + 1)) = true then sgn (R.col j) else 0)) =
      ∑ g ∈ range (R.l.length + 1),
        (if (R.isFin g && R.bit g) = true then sgn (R.col (g - 1)) else 0) := by
    rw [Finset.sum_range_succ']
    simp [S6Row.isFin]
  rw [e1, e2, ← Finset.sum_add_distrib]
  unfold S6Row.q1 S6Row.q0 S6Row.count
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hex : ¬ (R.isInit g = true ∧ R.isFin g = true) := by
    simp only [S6Row.isInit, S6Row.isFin]
    cases R.ord g <;> simp
  unfold S6Row.isTip S6Row.tipCol S6Row.tipRank
  cases h1 : R.isInit g <;> cases h2 : R.isFin g <;> cases h3 : R.bit g <;>
    cases h4 : R.col g <;> cases h5 : R.col (g - 1) <;> simp_all [sgn]

lemma d_sum (hl : R.l.Nodup) {s : ι} (hs : s ∈ R.l) (hso : s ∉ R.om) (hV : R.Valid s) :
    ∑ j ∈ range R.l.length, (if R.ord j = true ∧ R.dAt s j = true then sgn (R.col j) else 0) =
    (R.q1 : ℤ) - R.q0 + (if R.col (R.l.idxOf s) = true then 1 else 0) := by
  have e3 : (if R.col (R.l.idxOf s) = true then (1 : ℤ) else 0) =
      ∑ j ∈ range R.l.length, if j = R.l.idxOf s then
        (if R.col j = true then (1 : ℤ) else 0) else 0 := by
    rw [Finset.sum_ite_eq']
    simp [List.idxOf_lt_length_iff.2 hs]
  rw [← sel_sum, e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : R.isInit j = true → R.ord j = true := by
    simp only [S6Row.isInit, Bool.and_eq_true]; exact fun h ↦ h.1
  have h2 : R.isFin (j + 1) = true → R.ord j = true := by
    simp only [S6Row.isFin, Bool.and_eq_true, Nat.add_sub_cancel]; exact fun h ↦ h.1.2
  have h3 : R.l[j]? = some s ↔ j = R.l.idxOf s := by
    rw [getElem?_eq_some_iff_idxOf hl]
    exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hs, h.symm⟩⟩
  have h4 : R.l[j]? = some s → R.ord j = true := by
    intro h; simp [S6Row.ord, h, hso]
  have h5 := hV.two j
  have h6 := hV.atS j
  have hd : decide (R.l[j]? = some s) = decide (j = R.l.idxOf s) := by simp only [h3]
  unfold S6Row.dAt
  rw [hd]
  rw [h3] at h4 h6
  clear h3 hd e3
  unfold S6Row.selAt at *
  by_cases h7 : j = R.l.idxOf s <;> simp only [h7, true_imp_iff, false_imp_iff, decide_true,
    decide_false, ↓reduceIte] at h4 h6 ⊢ <;> (try rw [← h7] at h4 h6 ⊢) <;> cases h8 : R.isInit j <;> cases h9 : R.isFin (j + 1) <;>
    cases h10 : R.bit j <;> cases h11 : R.bit (j + 1) <;> cases h12 : R.col j <;>
    cases h13 : R.ord j <;> simp_all [sgn]

/-- Sums over ranks and sums over labels. -/
lemma sum_rank (hl : R.l.Nodup) (F : ℕ → ℤ) :
    ∑ j ∈ range R.l.length, (if R.ord j = true then F j else 0) =
      ∑ i ∈ R.l.toFinset \ R.om, F (R.l.idxOf i) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ ↦ R.l.idxOf i) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    rw [List.mem_toFinset] at h1
    simp [S6Row.ord, List.idxOf_lt_length_iff.2 h1, h2]
  · intro i hi i' hi' h
    exact idxOf_injOn R.l (List.mem_toFinset.1 (Finset.mem_sdiff.1 hi).1)
      (List.mem_toFinset.1 (Finset.mem_sdiff.1 hi').1) h
  · intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    have h1 := Finset.mem_range.1 h1
    have h3 : R.l[j]? = some R.l[j] := List.getElem?_eq_getElem h1
    have h4 := (getElem?_eq_some_iff_idxOf hl).1 h3
    refine ⟨R.l[j], Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 h4.1, ?_⟩, h4.2⟩
    simpa [S6Row.ord, h3] using h2

end Row

/-! ### The graph of a test -/

section Test

variable {ι : Type} [DecidableEq ι] {T : Strip ι} {s : ι} {E : S6Test ι}

lemma vcol_arc {a b : MV ι} (h : E.Arc T s a b) : E.vcol T a ≠ E.vcol T b := by
  cases h with
  | rowA j h _ => simp [S6Test.vcol, col_succ _ h]
  | rowB j h _ => simp [S6Test.vcol, col_succ _ h]
  | spoke i _ _ _ h => simpa [S6Test.vcol, S6Test.same] using h
  | spokeA i _ _ _ h => simp [S6Test.vcol]
  | spokeB i _ _ _ h =>
    simp only [S6Test.same, beq_iff_eq] at h
    simp [S6Test.vcol, h]

lemma vcol_adj {a b : MV ι} (h : E.Adj T s a b) : E.vcol T a ≠ E.vcol T b :=
  h.elim vcol_arc fun h ↦ (vcol_arc h).symm

/-- A sum over the vertices of `H`. -/
lemma sum_verts (F : MV ι → ℤ) : ∑ a ∈ E.verts T s, F a =
    ∑ j ∈ range T.len, (if (E.rowA T).ord j = true then F (.u j) else 0) +
    ∑ k ∈ range T.len, (if (E.rowB T).ord k = true then F (.v k) else 0) +
    ∑ i ∈ T.labels \ E.om, (if i ≠ s ∧ E.same T i = true then F (.w i) else 0) := by
  unfold S6Test.verts
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_image,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  · intro a _ b _ h; simpa using h
  · intro a _ b _ h; simpa using h
  · intro a _ b _ h; simpa using h
  · rw [Finset.disjoint_left]; intro a h h'
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h
    simp at h'
  · rw [Finset.disjoint_left]; intro a h h'
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h'
    simp at h

/-- The two sides of `H - D` have the same size. -/
lemma sum_rest (hs : s ∈ T.α) (hV : E.Valid T s) (hB : E.Balanced T) :
    ∑ a ∈ E.rest T s, sgn (E.vcol T a) = 0 := by
  have hsB : s ∈ T.β := T.perm.mem_iff.1 hs
  have hnB : T.β.Nodup := T.perm.nodup_iff.1 T.nodup
  have hlB : T.β.length = T.len := T.perm.length_eq.symm
  have hlab : T.β.toFinset = T.α.toFinset := by
    ext i; simp [T.perm.mem_iff]
  -- the rows
  have a1 := row_sum (E.rowA T)
  have b1 := row_sum (E.rowB T)
  have a2 := d_sum (E.rowA T) T.nodup hs hV.s_ord hV.rA
  have b2 := d_sum (E.rowB T) hnB hsB hV.s_ord hV.rB
  have a3 := sum_rank (E.rowA T) T.nodup fun j ↦ sgn ((E.rowA T).col j)
  have b3 := sum_rank (E.rowB T) hnB fun j ↦ sgn ((E.rowB T).col j)
  change _ = ∑ i ∈ T.α.toFinset \ E.om, sgn ((E.rowA T).col (T.rkA i)) at a3
  change _ = ∑ i ∈ T.β.toFinset \ E.om, sgn ((E.rowB T).col (T.rkB i)) at b3
  rw [hlab] at b3
  change ∑ j ∈ range T.β.length, _ = _ at b2
  change ∑ j ∈ range T.β.length, _ = _ at b3
  change 2 * ∑ j ∈ range T.β.length, _ = _ at b1
  rw [hlB] at b1 b2 b3
  change ∑ j ∈ range T.len, _ = _ at a2
  change ∑ j ∈ range T.len, _ = _ at a3
  change 2 * ∑ j ∈ range T.len, _ = _ at a1
  change _ = _ + (if (E.rowA T).col (T.rkA s) = true then (1 : ℤ) else 0) at a2
  change _ = _ + (if (E.rowB T).col (T.rkB s) = true then (1 : ℤ) else 0) at b2
  -- the spoke paths
  have w : 2 * ∑ i ∈ T.labels \ E.om,
        (if i ≠ s ∧ E.same T i = true then sgn (!(E.rowA T).col (T.rkA i)) else 0) =
      -(∑ i ∈ T.α.toFinset \ E.om, sgn ((E.rowA T).col (T.rkA i))) -
        (∑ i ∈ T.α.toFinset \ E.om, sgn ((E.rowB T).col (T.rkB i))) +
        (sgn ((E.rowA T).col (T.rkA s)) + sgn ((E.rowB T).col (T.rkB s))) := by
    have e : sgn ((E.rowA T).col (T.rkA s)) + sgn ((E.rowB T).col (T.rkB s)) =
        ∑ i ∈ T.α.toFinset \ E.om, if i = s then
          sgn ((E.rowA T).col (T.rkA i)) + sgn ((E.rowB T).col (T.rkB i)) else 0 := by
      rw [Finset.sum_ite_eq']
      simp [hs, hV.s_ord]
    rw [e, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold S6Test.same
    by_cases h : i = s <;> cases (E.rowA T).col (T.rkA i) <;>
      cases (E.rowB T).col (T.rkB i) <;> simp [h, sgn]
  -- the vertices outside `D`
  have r : ∑ a ∈ E.rest T s, sgn (E.vcol T a) = ∑ a ∈ E.verts T s, sgn (E.vcol T a) -
      ∑ a ∈ E.verts T s, if E.inD T s a = true then sgn (E.vcol T a) else 0 := by
    unfold S6Test.rest
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    cases E.inD T s a <;> simp
  rw [r, sum_verts, sum_verts]
  simp only [S6Test.vcol, S6Test.inD, Bool.false_eq_true, ↓reduceIte, ite_self,
    Finset.sum_const_zero, add_zero]
  simp only [ite_and] at a2 b2
  unfold S6Test.Balanced at hB
  push_cast at hB
  have t : ∀ b : Bool, sgn b = 2 * (if b = true then 1 else 0) - 1 := by
    intro b; cases b <;> simp [sgn]
  rw [t ((E.rowA T).col (T.rkA s)), t ((E.rowB T).col (T.rkB s))] at w
  refine Eq.trans (congrArg₂ (· - ·) rfl (congrArg₂ (· + ·) a2 b2)) ?_
  linarith

end Test

/-- **Lemma 6.6**, first half. -/
theorem s6HallSetStatement : S6HallSetStatement := by
  intro ι _ T s E hs hV hB hPM
  by_contra hcon
  apply hPM
  refine exists_pm (E.rest T s) (E.vcol T) (E.Adj T s) (fun a b h ↦ h.symm)
    (fun a b h ↦ vcol_adj h) (sum_rest ?_ hV hB) (E.nbrs T s) ?_ ?_
  · exact hs.1
  · intro Y b
    simp [S6Test.nbrs]
  · intro Y hY hc
    by_contra h
    exact hcon ⟨Y, hY, hc, by omega⟩

end S6HalA
end SignedPermutationSnarks
end GraphPuzzles
