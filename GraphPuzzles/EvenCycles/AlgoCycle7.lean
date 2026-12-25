module

public import GraphPuzzles.EvenCycles.AlgoCycle5
public import GraphPuzzles.EvenCycles.AlgoCycle6

@[expose] public section

/-!
# Lemma 7.1, part 7: bridges, the bridge-block tree and its leaves

Step (ii) of the paper. For `O = G - V(C)` (a bit vector), `famV n adj O` lists, for every
edge `ab` of `G[O]` (as an ordered pair) that is a bridge, the side containing `a`: the
component of `a` in `G[O] - ab`. An edge is a bridge iff its ends are not connected after
deleting it (`sideOf`). The edges of the bridge-block tree `Θ` are the bridges, and its leaves
are the minimal sides (`leavesV`).

* `famV_side`, `side_famV`: the members of `famV` are exactly the sides of bridges of `O`
  (for connected `O`);
* `leavesV_leaf`: the members of `leavesV` are the leaves;
* `tripleV`: three distinct leaves, if there are any. `Θ` is a path iff there are none, and
  then `G - V(C)` has no three pairwise disjoint sides (`no_three`);
* `singleV`: a single-vertex leaf `{x}` with `x ∉ B` (step (iii)).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles Frame

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

/-! ### The programs -/

/-- The elements of a bit vector, in increasing order. -/
def bitsV (n S : ℕ) : List ℕ := (List.range n).filter fun k => S.testBit k

/-- The side containing `a` of the edge `ab` of `G[O]`, if `ab` is a bridge. -/
def sideOf (n : ℕ) (adj : List ℕ) (O a b : ℕ) : Option ℕ :=
  if (cyCompV n adj O a b a).testBit b then none else some (cyCompV n adj O a b a)

/-- **The bridges of `G[O]`**, as the list of their sides. -/
def famV (n : ℕ) (adj : List ℕ) (O : ℕ) : List ℕ :=
  (bitsV n O).flatMap fun a => (bitsV n (nb adj a &&& O)).filterMap (sideOf n adj O a)

/-- `S ⊆ T`. -/
def subB (S T : ℕ) : Bool := S &&& T == S

/-- No member of `fam` is a proper subset of `X`. -/
def cyIsMinV (fam : List ℕ) (X : ℕ) : Bool := fam.all fun Y => !(subB Y X && Y != X)

/-- **The leaves of the bridge-block tree**: the minimal sides. -/
def leavesV (fam : List ℕ) : List ℕ := fam.filter (cyIsMinV fam)

/-- Three distinct members of a list, if there are any. -/
def tripleV : List ℕ → Option (ℕ × ℕ × ℕ)
  | [] => none
  | a :: L =>
    match (a :: L).find? (fun x => x != a) with
    | none => none
    | some b =>
      match (a :: L).find? (fun x => x != a && x != b) with
      | none => none
      | some c => some (a, b, c)

/-- A single-vertex leaf `{x}` with `x ∉ W`. -/
def singleV (W : ℕ) (L : List ℕ) : Option ℕ :=
  L.find? fun l => l == 2 ^ l.log2 && l &&& W == 0

/-! ### Bit lists -/

theorem mem_bitsV {S k : ℕ} : k ∈ bitsV n S ↔ k ∈ dec n S := by
  simp [bitsV, mem_dec]

theorem nodup_bitsV (n S : ℕ) : (bitsV n S).Nodup := List.nodup_range.filter _

theorem length_bitsV (n S : ℕ) : (bitsV n S).length = (dec n S).card := by
  rw [← List.toFinset_card_of_nodup (nodup_bitsV n S)]
  congr 1; ext k; rw [List.mem_toFinset, mem_bitsV]

theorem subB_iff {S T : ℕ} (hS : S < 2 ^ n) : subB S T = true ↔ dec n S ⊆ dec n T := by
  rw [subB, beq_iff_eq, dec_subset_iff hS]

theorem mem_famV {O X : ℕ} : X ∈ famV n adj O ↔
    ∃ a ∈ dec n O, ∃ b ∈ dec n (nb adj a &&& O), sideOf n adj O a b = some X := by
  simp only [famV, List.mem_flatMap, List.mem_filterMap, mem_bitsV]

/-! ### The family of sides -/

section Fam

variable (he : AdjEnc F n adj) (hs : F.Simple) {O : ℕ}
include he hs

theorem famV_lt {X : ℕ} (hX : X ∈ famV n adj O) : X < 2 ^ n := by
  obtain ⟨a, ha, b, -, h⟩ := mem_famV.mp hX
  unfold sideOf at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h; subst h; exact cyCompV_lt he ha

/-- Every member of `famV` is a side of a bridge. -/
theorem famV_side {X : ℕ} (hX : X ∈ famV n adj O) : F.IsSide (dec n O) (dec n X) := by
  classical
  obtain ⟨a, ha, b, hb, h⟩ := mem_famV.mp hX
  have han : a < n := (mem_dec.mp ha).1
  rw [dec_and] at hb
  obtain ⟨hb1, hbO⟩ := Finset.mem_inter.mp hb
  have hab : fadj F a b := (mem_dec_nb he han).mp hb1
  unfold sideOf at h
  split at h
  · exact absurd h (by simp)
  · next hbX =>
    simp only [Option.some.injEq] at h; subst h
    have hbX' : b ∉ dec n (cyCompV n adj O a b a) := fun h => hbX (mem_dec.mp h).2
    refine ⟨comp_sub he ha, ⟨a, comp_mem he ha⟩, ?_⟩
    obtain ⟨i, hi⟩ := hab
    rw [Finset.card_eq_one]
    refine ⟨(a, i), Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun d hd => ?_⟩⟩
    · refine Frame.mem_drt.mpr ⟨comp_mem he ha, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · rw [hi]; exact hbO
      · rw [hi]; exact hbX'
    · obtain ⟨hd1, hd2⟩ := Frame.mem_drt.mp hd
      obtain ⟨hd3, hd4⟩ := Finset.mem_sdiff.mp hd2
      have hx : ¬ exAdj F a b d.1 (F.mate d).1 := fun hxy => hd4 (comp_closed he ha hd1 hd3 hxy)
      have hf : fadj F d.1 (F.mate d).1 := ⟨d.2, rfl⟩
      by_cases h1 : d.1 = a ∧ (F.mate d).1 = b
      · obtain ⟨hd1', hm2⟩ := h1
        have hm : (F.mate (a, d.2)).1 = (F.mate (a, i)).1 := by
          rw [hi, ← hd1']; exact hm2
        have hav : a ∈ F.vs := (mem_vs he).mpr han
        have : d.2 = i := by
          by_contra hne; exact hs a hav _ _ hne hm
        exact Prod.ext hd1' this
      · by_cases h2 : d.1 = b ∧ (F.mate d).1 = a
        · exact absurd (h2.1 ▸ hd1) hbX'
        · exact absurd ⟨hf, h1, h2⟩ hx

/-- Every side of a bridge of a connected `O` is a member of `famV`. -/
theorem side_famV (hO : F.RConn (dec n O)) {Y : Finset ℕ} (hY : F.IsSide (dec n O) Y) :
    ∃ X ∈ famV n adj O, dec n X = Y := by
  classical
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hY.2.2
  have hdm : d ∈ F.drt Y (dec n O \ Y) := by rw [hd]; exact Finset.mem_singleton_self d
  obtain ⟨hd1, hd2⟩ := Frame.mem_drt.mp hdm
  obtain ⟨hbO, hbY⟩ := Finset.mem_sdiff.mp hd2
  set a := d.1
  set b := (F.mate d).1
  have ha : a ∈ dec n O := hY.1 hd1
  have han : a < n := (mem_dec.mp ha).1
  have hab : fadj F a b := ⟨d.2, rfl⟩
  have hYc : F.RConn Y := side_rconn hO hY
  -- the only edge of `G[O]` leaving `Y` is `ab`
  have hexit : ∀ x ∈ Y, ∀ y ∈ dec n O, y ∉ Y → fadj F x y → x = a ∧ y = b := by
    intro x hx y hy hyY hxy
    obtain ⟨j, hj⟩ := hxy
    have : (x, j) ∈ F.drt Y (dec n O \ Y) :=
      Frame.mem_drt.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨by rw [hj]; exact hy, by rw [hj]; exact hyY⟩⟩
    rw [hd, Finset.mem_singleton] at this
    refine ⟨show x = d.1 by rw [← this], show y = (F.mate d).1 by rw [← this]; exact hj.symm⟩
  have hsub : dec n (cyCompV n adj O a b a) ⊆ Y := by
    refine comp_min he ha hd1 fun x hx y hy hxy => ?_
    by_contra hyY
    obtain ⟨h1, h2⟩ := hexit x hx y hy hyY hxy.1
    exact hxy.2.1 ⟨h1, h2⟩
  have hsup : Y ⊆ dec n (cyCompV n adj O a b a) := by
    refine comp_max he ha hY.1 hd1 hYc fun x hx y hy hxy => ⟨hxy, ?_, ?_⟩
    · rintro ⟨-, rfl⟩; exact hbY hy
    · rintro ⟨rfl, -⟩; exact hbY hx
  have heq := Finset.Subset.antisymm hsub hsup
  refine ⟨cyCompV n adj O a b a, mem_famV.mpr ⟨a, ha, b, ?_, ?_⟩, heq⟩
  · rw [dec_and]; exact Finset.mem_inter.mpr ⟨(mem_dec_nb he han).mpr hab, hbO⟩
  · unfold sideOf
    rw [ite_eq_right]
    intro h
    exact hbY (heq ▸ mem_dec.mpr ⟨(mem_dec.mp hbO).1, h⟩)

/-! ### Leaves -/

theorem mem_leavesV {X : ℕ} :
    X ∈ leavesV (famV n adj O) ↔ X ∈ famV n adj O ∧ ∀ Y ∈ famV n adj O,
      dec n Y ⊆ dec n X → Y = X := by
  unfold leavesV cyIsMinV
  rw [List.mem_filter, List.all_eq_true]
  refine and_congr_right fun hX => forall₂_congr fun Y hY => ?_
  rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
  rw [show ((Y != X) ≠ true) ↔ Y = X by simp, show (subB Y X ≠ true) ↔ ¬ subB Y X = true from Iff.rfl,
    subB_iff (famV_lt he hs hY)]
  tauto

/-- The members of `leavesV` are the leaves of the bridge-block tree. -/
theorem leavesV_leaf (hO : F.RConn (dec n O)) {X : ℕ} (hX : X ∈ leavesV (famV n adj O)) :
    F.IsLeaf (dec n O) (dec n X) := by
  obtain ⟨hXf, hmin⟩ := (mem_leavesV he hs).mp hX
  refine ⟨famV_side he hs hXf, fun Y hY hYs => ?_⟩
  obtain ⟨X', hX', rfl⟩ := side_famV he hs hO hYs
  rw [hmin X' hX' hY]

/-- Every leaf is a member of `leavesV`. -/
theorem leaf_leavesV (hO : F.RConn (dec n O)) {ℓ : Finset ℕ} (hℓ : F.IsLeaf (dec n O) ℓ) :
    ∃ X ∈ leavesV (famV n adj O), dec n X = ℓ := by
  obtain ⟨X, hX, rfl⟩ := side_famV he hs hO hℓ.1
  refine ⟨X, (mem_leavesV he hs).mpr ⟨hX, fun Y hY hYX => ?_⟩, rfl⟩
  exact eq_of_dec_eq (famV_lt he hs hY) (famV_lt he hs hX) (hℓ.2 _ hYX (famV_side he hs hY))

end Fam

/-! ### Three distinct leaves -/

theorem tripleV_some {L : List ℕ} {a b c : ℕ} (h : tripleV L = some (a, b, c)) :
    a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  match L, h with
  | x :: L', h =>
    simp only [tripleV] at h
    split at h
    · exact absurd h (by simp)
    · next b' hb =>
      split at h
      · exact absurd h (by simp)
      · next c' hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hb1 := List.mem_of_find?_eq_some hb
        have hb2 := List.find?_some hb
        have hc1 := List.mem_of_find?_eq_some hc
        have hc2 := List.find?_some hc
        simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at hb2 hc2
        exact ⟨List.mem_cons_self, hb1, hc1, fun h => hb2 h.symm, fun h => hc2.1 h.symm,
          fun h => hc2.2 h.symm⟩

theorem tripleV_none {L : List ℕ} (h : tripleV L = none) {a b c : ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (hc : c ∈ L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  match L, h with
  | [], _ => simp at ha
  | x :: L', h =>
    simp only [tripleV] at h
    split at h
    · next hb' =>
      have hall := List.find?_eq_none.mp hb'
      have e1 : a = x := by simpa using hall a ha
      have e2 : b = x := by simpa using hall b hb
      exact hab (e1.trans e2.symm)
    · next b' hb' =>
      split at h
      · next hc' =>
        have hall := List.find?_eq_none.mp hc'
        have k : ∀ y ∈ x :: L', y = x ∨ y = b' := by
          intro y hy
          have := hall y hy
          simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, not_and, not_not] at this
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr (this hyx)
        rcases k a ha with h1 | h1 <;> rcases k b hb with h2 | h2 <;> rcases k c hc with h3 | h3 <;>
          simp_all
      · exact absurd h (by simp)

/-! ### Single-vertex leaves -/

theorem singleV_some {W : ℕ} {L : List ℕ} {l : ℕ} (h : singleV W L = some l)
    (hlt : ∀ y ∈ L, y < 2 ^ n) :
    l ∈ L ∧ l.log2 < n ∧ dec n l = {l.log2} ∧ l.log2 ∉ dec n W := by
  have hl := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨h1, h2⟩ := hp
  have hxn : l.log2 < n := by
    have := hlt l hl; rw [h1] at this; exact (Nat.pow_lt_pow_iff_right (by omega)).mp this
  refine ⟨hl, hxn, by rw [h1, Nat.log2_two_pow, dec_single hxn], fun hW => ?_⟩
  have : l.log2 ∈ dec n (l &&& W) := by
    rw [dec_and]; refine Finset.mem_inter.mpr ⟨?_, hW⟩
    rw [h1, Nat.log2_two_pow, dec_single hxn]; exact Finset.mem_singleton_self _
  rw [h2, dec_zero] at this; simp at this

theorem singleV_none {W : ℕ} {L : List ℕ} (h : singleV W L = none) (hlt : ∀ y ∈ L, y < 2 ^ n)
    {l : ℕ} (hl : l ∈ L) {x : ℕ} (hx : dec n l = {x}) : x ∈ dec n W := by
  have hxn : x < n := (mem_dec.mp (hx ▸ Finset.mem_singleton_self x)).1
  have hl2 : l = 2 ^ x := eq_of_dec_eq (hlt l hl) (single_lt hxn) (by rw [hx, dec_single hxn])
  have := List.find?_eq_none.mp h l hl
  rw [hl2, Nat.log2_two_pow] at this
  simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq] at this
  by_contra hxW
  apply this
  apply eq_zero_of_dec (and_lt (single_lt hxn))
  rw [dec_and, dec_single hxn]
  exact Finset.singleton_inter_of_notMem hxW

end GraphPuzzles.EvenCycles.Algo
