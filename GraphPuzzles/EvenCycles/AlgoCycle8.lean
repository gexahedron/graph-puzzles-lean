module

public import GraphPuzzles.EvenCycles.AlgoCycle7

@[expose] public section

/-!
# Lemma 7.1, part 8: step (iii), the cycle `C'` through a single-vertex leaf

If a leaf of the bridge-block tree of `O = G - V(C)` is a single vertex `x`, then `x` has two
neighbours `u ≠ v` on `C`; `cutV` returns `C' = A₁ + ux + xv`, where `A₁` is the shorter of the
two `u`–`v` arcs of `C`. By the proof of Lemma 5.1, `C'` is induced, has connected
complement, avoids `B`, and `|V(C')| ≤ |V(C)|/2 + 2 < |V(C)|` (`cutV_spec`).

The proof that `C'` is induced counts edges: `A₁` is a proper subset of the induced cycle `C`,
so it spans a forest (`Frame.ein_sub_icyc`), and `C'` has as many edges as vertices
(`Frame.icyc_of_ein`).
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles Frame

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

/-- The two arcs between positions `i < j`: the shorter one, by length. -/
def shortArc (c : List ℕ) (i j : ℕ) : List ℕ :=
  if j - i + 1 ≤ c.length - j + (i + 1) then arcIn c i j else arcOut c i j

/-- **Step (iii)**: the cycle `C' = A₁ + ux + xv` through `x`. -/
def cutV (adj c : List ℕ) (x : ℕ) : List ℕ :=
  x :: shortArc c
    (min (c.idxOf (nb adj x &&& cmask c).log2)
      (c.idxOf (sd (nb adj x &&& cmask c) (2 ^ (nb adj x &&& cmask c).log2)).log2))
    (max (c.idxOf (nb adj x &&& cmask c).log2)
      (c.idxOf (sd (nb adj x &&& cmask c) (2 ^ (nb adj x &&& cmask c).log2)).log2))

section Cut

variable (he : AdjEnc F n adj) (hs : F.Simple) {W : ℕ} {c : List ℕ}
  (hcW : ∀ y ∈ c, y < n ∧ y ∉ dec n W) (hc : CycL F c) (hZ : F.ICyc c.toFinset)
  (hO : F.RConn (F.vs \ c.toFinset))
include he hs hcW hc hZ hO

/-- **Step (iii)** (the claim in the proof of Lemma 5.1). -/
theorem cutV_spec {x : ℕ} (hx : F.IsSide (F.vs \ c.toFinset) {x}) (hxW : x ∉ dec n W)
    (h6 : 6 ≤ c.length) :
    CycL F (cutV adj c x) ∧ (∀ y ∈ cutV adj c x, y < n ∧ y ∉ dec n W) ∧
      F.ICyc (cutV adj c x).toFinset ∧ F.RConn (F.vs \ (cutV adj c x).toFinset) ∧
      (cutV adj c x).length < c.length ∧ 2 * (cutV adj c x).length ≤ c.length + 4 := by
  classical
  have hcub := he.cub
  set Z := c.toFinset with hZdef
  set O := F.vs \ Z with hOdef
  have hZv : Z ⊆ F.vs := fun y hy => (mem_vs he).mpr (hcW y (List.mem_toFinset.mp hy)).1
  have hnd := hc.1
  have hL : c.length = Z.card := (List.toFinset_card_of_nodup hnd).symm
  have hxO : x ∈ O := hx.1 (Finset.mem_singleton_self x)
  have hxv : x ∈ F.vs := (Finset.mem_sdiff.mp hxO).1
  have hxZ : x ∉ Z := (Finset.mem_sdiff.mp hxO).2
  have hxn : x < n := (mem_vs he).mp hxv
  have hxc : x ∉ c := fun h => hxZ (List.mem_toFinset.mpr h)
  -- `x` has exactly two neighbours on `C`
  have hdO : F.dg (O \ {x}) x = 1 := by rw [← card_drt_singleton]; exact hx.2.2
  have hdO' : F.dg O x = 1 := by
    have := dg_union (F := F) (Finset.disjoint_sdiff (s := {x}) (t := O)) x
    rw [Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxO),
      dg_self hcub hxv] at this
    omega
  have hdZ : F.dg Z x = 2 := by have := dg_compl hZv hxv; rw [← hOdef] at this; omega
  set N := nb adj x &&& cmask c with hNdef
  have hNlt : N < 2 ^ n := and_lt (nb_lt he x)
  have hmemN : ∀ y, y ∈ dec n N ↔ y ∈ Z ∧ fadj F x y := by
    intro y
    rw [hNdef, dec_and, Finset.mem_inter, mem_dec_nb he hxn, dec_cmask fun y hy => (hcW y hy).1]
    tauto
  have hNc : (dec n N).card = 2 := by
    refine le_antisymm ?_ ?_
    · rw [← hdZ]
      exact card_le_dg (fun y hy => ((hmemN y).mp hy).1) fun y hy => ((hmemN y).mp hy).2
    · rw [← hdZ]
      exact dg_le_card hs hxv fun y hy hxy => (hmemN y).mpr ⟨hy, hxy⟩
  have hN0 : N ≠ 0 := by
    intro h; rw [h, dec_zero] at hNc; simp at hNc
  set u := N.log2 with hudef
  have hu : u ∈ dec n N := testBit_log2_mem hNlt hN0
  have hun : u < n := (mem_dec.mp hu).1
  set N' := sd N (2 ^ u) with hN'def
  have hN'lt : N' < 2 ^ n := sd_lt hNlt
  have hdN' : dec n N' = dec n N \ {u} := by rw [hN'def, dec_sd, dec_single hun]
  have hN'0 : N' ≠ 0 := by
    intro h
    have : (dec n N \ {u}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu), hNc]; rfl
    rw [← hdN', h, dec_zero] at this; simp at this
  set v := N'.log2 with hvdef
  have hv' : v ∈ dec n N' := testBit_log2_mem hN'lt hN'0
  rw [hdN', Finset.mem_sdiff, Finset.mem_singleton] at hv'
  obtain ⟨hv, huv⟩ := hv'
  have hNuv : ∀ y ∈ Z, fadj F x y → y = u ∨ y = v := by
    intro y hy hxy
    have hyN := (hmemN y).mpr ⟨hy, hxy⟩
    by_contra hne
    push Not at hne
    have : ({u, v, y} : Finset ℕ) ⊆ dec n N := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm huv, hne.1.symm]),
      Finset.card_pair (Ne.symm hne.2), hNc] at this
    omega
  obtain ⟨huZ, hxu⟩ := (hmemN u).mp hu
  obtain ⟨hvZ, hxv'⟩ := (hmemN v).mp hv
  have huc := List.mem_toFinset.mp huZ
  have hvc := List.mem_toFinset.mp hvZ
  -- positions
  have hiu : c.idxOf u < c.length := List.idxOf_lt_length_of_mem huc
  have hiv : c.idxOf v < c.length := List.idxOf_lt_length_of_mem hvc
  have hcu : c[c.idxOf u] = u := List.getElem_idxOf hiu
  have hcv : c[c.idxOf v] = v := List.getElem_idxOf hiv
  have hne : c.idxOf u ≠ c.idxOf v := by
    intro h
    apply huv
    rw [← hcu, ← hcv]; simp only [h]
  set i := min (c.idxOf u) (c.idxOf v) with hidef
  set j := max (c.idxOf u) (c.idxOf v) with hjdef
  have hij : i < j := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [hidef, hjdef, min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [hidef, hjdef, min_eq_right h.le, max_eq_left h.le]; exact h
  have hj : j < c.length := max_lt hiu hiv
  have hi : i < c.length := by omega
  have hends : (c[i] = u ∧ c[j] = v) ∨ (c[i] = v ∧ c[j] = u) := by
    rcases le_total (c.idxOf u) (c.idxOf v) with h | h
    · left
      have e1 : i = c.idxOf u := min_eq_left h
      have e2 : j = c.idxOf v := max_eq_right h
      exact ⟨by simp only [e1, hcu], by simp only [e2, hcv]⟩
    · right
      have e1 : i = c.idxOf v := min_eq_right h
      have e2 : j = c.idxOf u := max_eq_left h
      exact ⟨by simp only [e1, hcv], by simp only [e2, hcu]⟩
  have hxi : fadj F x c[i] := by rcases hends with h | h <;> rw [h.1] <;> assumption
  have hxj : fadj F x c[j] := by rcases hends with h | h <;> rw [h.2] <;> assumption
  have hcutE : cutV adj c x = x :: shortArc c i j := rfl
  rw [hcutE]
  -- the arc
  set A := shortArc c i j with hAdef
  have hAsub : ∀ y ∈ A, y ∈ c := by
    intro y hy; rw [hAdef, shortArc] at hy
    split at hy
    · exact arcIn_sub hy
    · exact arcOut_sub hy
  have hAnd : A.Nodup := by
    rw [hAdef, shortArc]; split
    · exact nodup_arcIn hnd
    · exact nodup_arcOut hnd hij
  have hAch : A.IsChain (fadj F) := by
    rw [hAdef, shortArc]; split
    · exact chain_arcIn hc
    · exact chain_arcOut hc hj
  have hAlen : 2 ≤ A.length ∧ 2 * A.length ≤ c.length + 2 := by
    rw [hAdef, shortArc]; split
    · next h => rw [length_arcIn hij.le hj]; omega
    · next h => rw [length_arcOut hij hj]; omega
  have hAends : ∃ a b, A.head? = some a ∧ A.getLast? = some b ∧ fadj F x a ∧ fadj F b x ∧
      c[i] ∈ A ∧ c[j] ∈ A := by
    rw [hAdef, shortArc]; split
    · refine ⟨c[i], c[j], head?_arcIn hi, getLast?_arcIn hij.le hj, hxi, fadj_symm hxj,
        List.mem_of_mem_head? (head?_arcIn hi), List.mem_of_mem_getLast? (getLast?_arcIn hij.le hj)⟩
    · refine ⟨c[j], c[i], head?_arcOut hj, getLast?_arcOut hi, hxj, fadj_symm hxi,
        List.mem_of_mem_getLast? (getLast?_arcOut hi), List.mem_of_mem_head? (head?_arcOut hj)⟩
  obtain ⟨a, b, ha, hb, hxa, hbx, hiA, hjA⟩ := hAends
  have huA : u ∈ A := by rcases hends with h | h <;> [rw [← h.1]; rw [← h.2]] <;> assumption
  have hvA : v ∈ A := by rcases hends with h | h <;> [rw [← h.2]; rw [← h.1]] <;> assumption
  have hxA : x ∉ A := fun h => hxc (hAsub x h)
  -- `C'` is a cycle
  have hC : CycL F (x :: A) := by
    have := cycL_append (F := F) (l := [x]) (l' := A)
      (by rw [List.singleton_append]; exact List.nodup_cons.mpr ⟨hxA, hAnd⟩)
      (by simp only [List.length_singleton]; omega) (List.isChain_singleton x) hAch rfl rfl ha hb
      hxa hbx
    simpa only [List.singleton_append] using this
  have hCW : ∀ y ∈ x :: A, y < n ∧ y ∉ dec n W := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hxn, hxW⟩
    · exact hcW y (hAsub y hy)
  -- the vertex sets
  set A' := A.toFinset with hA'def
  have hA'Z : A' ⊆ Z := fun y hy => List.mem_toFinset.mpr (hAsub y (List.mem_toFinset.mp hy))
  have hA'card : A'.card = A.length := List.toFinset_card_of_nodup hAnd
  have hA'ne : A'.Nonempty := ⟨u, List.mem_toFinset.mpr huA⟩
  have hA'Zne : A' ≠ Z := by intro h; rw [h] at hA'card; omega
  have hS : (x :: A).toFinset = insert x A' := List.toFinset_cons
  have hxA' : x ∉ A' := fun h => hxA (List.mem_toFinset.mp h)
  -- `C'` is induced
  have hIC : F.ICyc (x :: A).toFinset := by
    refine icyc_of_ein ⟨x, by simp⟩ hC.rconn (fun y hy => hC.two_le_dg (List.mem_toFinset.mp hy)) ?_
    rw [hS, ein_insert hcub hxv hxA', Finset.card_insert_of_notMem hxA']
    have h1 := ein_sub_icyc hcub hZv hZ hA'Z hA'ne hA'Zne
    have h2 : F.dg A' x ≤ 2 := hdZ ▸ dg_mono hA'Z x
    omega
  -- its complement is connected
  have hOx : F.RConn (O \ {x}) := hO.sdiff_side (Finset.singleton_subset_iff.mpr hxO) hx.2.2
  have hcompl : F.vs \ (x :: A).toFinset = (O \ {x}) ∪ (Z \ A') := by
    rw [hS]
    ext y
    simp only [hOdef, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
      not_or]
    constructor
    · rintro ⟨hy, hyx, hyA⟩
      by_cases hyZ : y ∈ Z
      · exact Or.inr ⟨hyZ, hyA⟩
      · exact Or.inl ⟨⟨hy, hyZ⟩, hyx⟩
    · rintro (⟨⟨hy, hyZ⟩, hyx⟩ | ⟨hyZ, hyA⟩)
      · exact ⟨hy, hyx, fun h => hyZ (hA'Z h)⟩
      · exact ⟨hZv hyZ, fun h => hxZ (h ▸ hyZ), hyA⟩
  have hRC : F.RConn (F.vs \ (x :: A).toFinset) := by
    rw [hcompl]
    refine hOx.union fun y hy => ?_
    obtain ⟨hyZ, hyA⟩ := Finset.mem_sdiff.mp hy
    have hyv := hZv hyZ
    have h1 : 0 < F.dg (F.vs \ Z) y := by
      have := dg_compl hZv hyv; have := hZ.2.2 y hyZ; omega
    obtain ⟨m, hm⟩ := Frame.dg_pos.mp h1
    refine Frame.dg_pos.mpr ⟨m, Finset.mem_sdiff.mpr ⟨hm, fun h => ?_⟩⟩
    rw [Finset.mem_singleton] at h
    have hxy : fadj F x y := fadj_symm ⟨m, h⟩
    rcases hNuv y hyZ hxy with rfl | rfl
    · exact hyA (List.mem_toFinset.mpr huA)
    · exact hyA (List.mem_toFinset.mpr hvA)
  refine ⟨hC, hCW, hIC, hRC, ?_, ?_⟩
  · rw [List.length_cons]; omega
  · rw [List.length_cons]; omega

end Cut

end GraphPuzzles.EvenCycles.Algo
