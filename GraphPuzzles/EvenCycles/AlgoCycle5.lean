module

public import GraphPuzzles.EvenCycles.AlgoCycle4

@[expose] public section

/-!
# Lemma 7.1, part 5: step (i), the second exchange and the loop

`compStep_spec`: if the cycle `C` is induced and `G - V(C)` has a component `R'` other than the
component `R` of `0`, then `C₀' = A₂ ∪ P` is a cycle avoiding `W`, and the component of `0`
grows. `step1V_some`, `step1V_none`, `loop1V_spec`: step (i) of the paper.
-/

namespace GraphPuzzles.EvenCycles.Algo

open GraphPuzzles.EvenCycles

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} {F : Frame ℕ} {adj : List ℕ}

/-- The test "`v` has a neighbour in `S`". -/
theorem nbr_pred_iff (he : AdjEnc F n adj) (S v : ℕ) :
    (nb adj v &&& S != 0) = true ↔ ∃ u ∈ dec n S, fadj F v u := by
  rw [bne_iff_ne, ne_eq]
  constructor
  · intro h
    by_cases hv : v < n
    · have hm := testBit_log2_mem (and_lt (nb_lt he v)) h
      rw [dec_and] at hm
      exact ⟨_, (Finset.mem_inter.mp hm).2, (mem_dec_nb he hv).mp (Finset.mem_inter.mp hm).1⟩
    · exfalso; apply h
      have : nb adj v = 0 := by
        unfold nb; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [he.len]; omega)]
        rfl
      rw [this, Nat.zero_and]
  · rintro ⟨r, hr, hvr⟩ h0
    have hv : v < n := fadj_lt he (mem_dec.mp hr).1 (fadj_symm hvr)
    have : r ∈ dec n (nb adj v &&& S) := by
      rw [dec_and]; exact Finset.mem_inter.mpr ⟨(mem_dec_nb he hv).mpr hvr, hr⟩
    rw [h0, dec_zero] at this; simp at this

/-- The neighbour `log₂ (N(v) ∩ S)` of `v` in `S`. -/
theorem log2_nbr_mem (he : AdjEnc F n adj) {S v : ℕ} (hv : v < n) (h : nb adj v &&& S ≠ 0) :
    (nb adj v &&& S).log2 ∈ dec n S ∧ fadj F v (nb adj v &&& S).log2 := by
  have hm := testBit_log2_mem (and_lt (nb_lt he v)) h
  rw [dec_and] at hm
  exact ⟨(Finset.mem_inter.mp hm).2, (mem_dec_nb he hv).mp (Finset.mem_inter.mp hm).1⟩

/-- A connected set meeting a closed set lies in it. -/
theorem rconn_sub_closed {Y X A : Finset ℕ} (hY : F.RConn Y) (hYA : Y ⊆ A)
    (hX : F.drt X (A \ X) = ∅) (hne : (Y ∩ X).Nonempty) : Y ⊆ X := by
  by_contra hc
  have hT : Y ∩ X ⊆ Y := Finset.inter_subset_left
  have hTY : Y ∩ X ≠ Y := fun h => hc (h ▸ Finset.inter_subset_right)
  obtain ⟨d, hd⟩ := hY _ hT hne hTY
  obtain ⟨hd1, hd2⟩ := Frame.mem_drt.mp hd
  obtain ⟨hd3, hd4⟩ := Finset.mem_sdiff.mp hd2
  have : d ∈ F.drt X (A \ X) := Frame.mem_drt.mpr ⟨(Finset.mem_inter.mp hd1).2,
    Finset.mem_sdiff.mpr ⟨hYA hd3, fun h => hd4 (Finset.mem_inter.mpr ⟨hd3, h⟩)⟩⟩
  rw [hX] at this; simp at this

section Comp2

variable (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) {W : ℕ} (hW0 : 0 ∈ dec n W)
  (hWt : F.TEC (dec n W)) {c : List ℕ} (hcW : ∀ y ∈ c, y < n ∧ y ∉ dec n W) (hc : CycL F c)
include he hs h3 hW0 hWt hcW hc

theorem compStep_spec (hnone : findChordV adj c (cmask c) = none) (hRO : Rv n adj c ≠ outV n c) :
    CycL F (compStep n adj c (outV n c) (Rv n adj c) (firstPos adj c (Rv n adj c))) ∧
      (∀ y ∈ compStep n adj c (outV n c) (Rv n adj c) (firstPos adj c (Rv n adj c)),
        y < n ∧ y ∉ dec n W) ∧
      (dec n (Rv n adj c)).card <
        (dec n (Rv n adj (compStep n adj c (outV n c) (Rv n adj c)
          (firstPos adj c (Rv n adj c))))).card := by
  classical
  have hcub := he.cub
  have hL : 0 < c.length := by have := hc.2.1; omega
  have hnd := hc.1
  have hind := induced_of_noChord he hW0 hcW hs hc hnone
  set Z := c.toFinset with hZdef
  have hZv : Z ⊆ F.vs := fun y hy => (mem_vs he).mpr (hcW y (List.mem_toFinset.mp hy)).1
  have hout1 : ∀ z ∈ Z, F.dg (F.vs \ Z) z = 1 := by
    intro z hz
    have := Frame.dg_compl hZv (hZv hz); have := hind.2.2 z hz; omega
  set Om := outV n c
  set Rm := Rv n adj c
  have hO : dec n Om = F.vs \ Z := dec_outV he hW0 hcW
  have h0O : 0 ∈ dec n Om := zero_mem_outV he hW0 hcW
  have hRO' : dec n Rm ⊆ dec n Om := comp_sub he h0O
  have hRcl := Rv_closed he hW0 hcW (adj := adj)
  -- the second component `R'`
  have hsd : sd Om Rm ≠ 0 := by
    intro h0
    apply hRO
    apply eq_of_dec_eq (cyCompV_lt he h0O) (sd_lt full_lt)
    refine Finset.Subset.antisymm hRO' fun y hy => ?_
    by_contra hyR
    have : y ∈ dec n (sd Om Rm) := by rw [dec_sd]; exact Finset.mem_sdiff.mpr ⟨hy, hyR⟩
    rw [h0, dec_zero] at this; simp at this
  set r := (sd Om Rm).log2
  have hr : r ∈ dec n Om \ dec n Rm := by
    have := testBit_log2_mem (sd_lt (sd_lt full_lt)) hsd; rwa [dec_sd] at this
  have hrO := (Finset.mem_sdiff.mp hr).1
  set R'm := cyCompV n adj Om n n r
  set R' := dec n R'm
  have hR'O : R' ⊆ dec n Om := comp_sub he hrO
  have hR'c : F.RConn R' := comp_rconn he hrO
  have hR'cl : F.drt R' (dec n Om \ R') = ∅ := comp_drt_empty he hrO
  have hrR' : r ∈ R' := comp_mem he hrO
  have hdisj : ∀ y ∈ dec n Rm, y ∉ R' := by
    intro y hy hy'
    have := rconn_sub_closed hR'c hR'O hRcl ⟨y, Finset.mem_inter.mpr ⟨hy', hy⟩⟩
    exact (Finset.mem_sdiff.mp hr).2 (this hrR')
  have hR'Z : ∀ y ∈ R', y ∉ Z := fun y hy h => (Finset.mem_sdiff.mp (hO ▸ hR'O hy)).2 h
  have hexit : ∀ d : Dart ℕ, d ∈ F.drt R' (F.vs \ R') → (F.mate d).1 ∈ Z := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Frame.mem_drt.mp hd
    by_contra hnz
    have hmO : (F.mate d).1 ∈ dec n Om := by
      rw [hO]; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hd2).1, hnz⟩
    have : d ∈ F.drt R' (dec n Om \ R') :=
      Frame.mem_drt.mpr ⟨hd1, Finset.mem_sdiff.mpr ⟨hmO, (Finset.mem_sdiff.mp hd2).2⟩⟩
    rw [hR'cl] at this; simp at this
  -- at least three vertices of `C` have a neighbour in `R'`
  set Zr := Z.filter fun z => ∃ u ∈ R', fadj F z u
  have hZr : 3 ≤ Zr.card := by
    have hR'v : R' ⊆ F.vs := hR'O.trans (by rw [hO]; exact Finset.sdiff_subset)
    have hR'vs : R' ≠ F.vs := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos hL
      intro h
      exact hR'Z z (h ▸ hZv (List.mem_toFinset.mpr hz)) (List.mem_toFinset.mpr hz)
    have h3' := Frame.three_le_drt hcub h3 hR'v ⟨r, hrR'⟩ hR'vs
    refine h3'.trans (Finset.card_le_card_of_injOn (fun d => (F.mate d).1) ?_ ?_)
    · intro d hd
      exact Finset.mem_filter.mpr ⟨hexit d hd, d.1, (Frame.mem_drt.mp hd).1,
        fadj_symm ⟨d.2, rfl⟩⟩
    · intro d hd d' hd' h
      exact Frame.out_inj hZv hind.2.2 (hR'Z _ (Frame.mem_drt.mp hd).1)
        (hR'Z _ (Frame.mem_drt.mp hd').1) (hexit d hd) h
  have hP : ∀ v, (nb adj v &&& R'm != 0) = true ↔ ∃ u ∈ R', fadj F v u := nbr_pred_iff he R'm
  -- the positions `p < q`
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < Zr.card)
  have hex : ∃ x ∈ c, (nb adj x &&& R'm != 0) = true := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz₀
    exact ⟨z₀, List.mem_toFinset.mp h1, (hP z₀).mpr h2⟩
  have hp : firstPos adj c R'm < c.length := List.findIdx_lt_length_of_exists hex
  set p := firstPos adj c R'm with hpdef
  have hPp : (nb adj c[p] &&& R'm != 0) = true := List.findIdx_getElem (w := hp)
  obtain ⟨z₁, hz₁, hz₁p⟩ : ∃ z ∈ Zr, z ≠ c[p] := by
    by_contra hcon
    push Not at hcon
    have : Zr ⊆ {c[p]} := fun z hz => Finset.mem_singleton.mpr (hcon z hz)
    have := Finset.card_le_card this
    simp at this; omega
  obtain ⟨hz₁Z, hz₁R'⟩ := Finset.mem_filter.mp hz₁
  obtain ⟨q₀, hq₀, hq₀e⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz₁Z)
  have hq₀p : p < q₀ := by
    rcases Nat.lt_trichotomy p q₀ with h | h | h
    · exact h
    · exact absurd (by simp only [← hq₀e, h]) hz₁p
    · have h1 : (nb adj c[q₀] &&& R'm != 0) = false := List.not_of_lt_findIdx h
      rw [hq₀e, (hP z₁).mpr hz₁R'] at h1
      exact absurd h1 (by decide)
  have hex2 : ∃ x ∈ c.drop (p + 1), (nb adj x &&& R'm != 0) = true :=
    ⟨z₁, by rw [← hq₀e]; exact List.mem_iff_getElem.mpr ⟨q₀ - (p + 1), by simp; omega,
      by simp [show p + 1 + (q₀ - (p + 1)) = q₀ by omega]⟩, (hP z₁).mpr hz₁R'⟩
  have hq' := List.findIdx_lt_length_of_exists hex2
  have hq : secondPos adj c R'm p < c.length := by
    unfold secondPos firstPos; simp only [List.length_drop] at hq'; omega
  set q := secondPos adj c R'm p with hqdef
  have hPq : (nb adj c[q] &&& R'm != 0) = true := by
    have := List.findIdx_getElem (w := hq')
    simp only [List.getElem_drop] at this
    simpa [hqdef, secondPos, firstPos] using this
  have hpq : p < q := by unfold q secondPos; omega
  -- the ends `a, b` of the path in `R'`
  have hgp : c.getD p 0 = c[p] := getD_of_lt hp 0
  have hgq : c.getD q 0 = c[q] := getD_of_lt hq 0
  have hxn : c.getD p 0 < n := hgp ▸ (hcW _ (List.getElem_mem hp)).1
  have hyn : c.getD q 0 < n := hgq ▸ (hcW _ (List.getElem_mem hq)).1
  obtain ⟨ha, hxa0⟩ := log2_nbr_mem he hxn (by rw [hgp]; simpa using hPp)
  obtain ⟨hb, hyb0⟩ := log2_nbr_mem he hyn (by rw [hgq]; simpa using hPq)
  set a := (nb adj (c.getD p 0) &&& R'm).log2
  set b := (nb adj (c.getD q 0) &&& R'm).log2
  have hxa : fadj F c[p] a := hgp ▸ hxa0
  have hyb : fadj F c[q] b := hgq ▸ hyb0
  -- `x = c[p]` and `y = c[q]` have no neighbour in `R`
  have hnoR : ∀ (k : ℕ) (hk : k < c.length) (u : ℕ), u ∈ R' → fadj F c[k] u →
      ∀ y ∈ dec n Rm, ¬ fadj F c[k] y := by
    intro k hk u hu hku y hy hky
    have hyu : y ≠ u := fun h => hdisj y hy (h ▸ hu)
    have := card_le_dg (F := F) (A := F.vs \ Z) (S := {y, u}) (v := c[k])
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hO ▸ hRO' hy
        · exact hO ▸ hR'O hu)
      (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair hyu, hout1 _ (List.mem_toFinset.mpr (List.getElem_mem hk))] at this
    omega
  obtain ⟨ht, w', hw', htw⟩ := firstPos_spec he hW0 hcW h3 hc
  set t := firstPos adj c Rm with htdef
  have htp : t ≠ p := fun h => hnoR p hp a ha hxa w' hw' (by simp only [← h]; exact htw)
  have htq : t ≠ q := fun h => hnoR q hq b hb hyb w' hw' (by simp only [← h]; exact htw)
  -- the path
  have hbc : b ∈ dec n (cyCompV n adj R'm n n a) := comp_max' he ha subset_rfl ha hR'c hb
  obtain ⟨l, hPe, hPpath, hPR', hPlast⟩ := pathV_spec he ha hbc
  have hPZ : ∀ y ∈ pathV n adj R'm a b, y ∉ Z := fun y hy => hR'Z y (hPR' y (hPe ▸ hy))
  have hPW : ∀ y ∈ pathV n adj R'm a b, y < n ∧ y ∉ dec n W := by
    intro y hy
    have hyR' := hPR' y (hPe ▸ hy)
    exact ⟨(mem_dec.mp hyR').1, fun h => hdisj y (W_sub_Rv he hW0 hcW hWt h) hyR'⟩
  have hRP : ∀ y ∈ dec n Rm, y ∉ pathV n adj R'm a b := fun y hy h => hdisj y hy (hPR' y (hPe ▸ h))
  have hwP : c[t] ∉ pathV n adj R'm a b := fun h => hPZ _ h (List.mem_toFinset.mpr (List.getElem_mem ht))
  have hPlen : 1 ≤ (pathV n adj R'm a b).length := by rw [hPe]; simp
  have hPhead : (pathV n adj R'm a b).head? = some a := by rw [hPe]; rfl
  have hPlast' : (pathV n adj R'm a b).getLast? = some b := by rw [hPe]; exact hPlast
  have hPch : (pathV n adj R'm a b).IsChain (fadj F) := hPe ▸ hPpath.2
  have hPnd : (pathV n adj R'm a b).Nodup := hPe ▸ hPpath.1
  have hcs : compStep n adj c Om Rm t = if p < t ∧ t < q then arcOut c p q ++ pathV n adj R'm a b
      else arcIn c p q ++ (pathV n adj R'm a b).reverse := rfl
  rw [hcs]
  split
  · next hin =>
    have hnd' : (arcOut c p q ++ pathV n adj R'm a b).Nodup :=
      List.nodup_append.mpr ⟨nodup_arcOut hnd hpq, hPnd, fun x hx y hy hxy =>
        hPZ y hy (hxy ▸ List.mem_toFinset.mpr (arcOut_sub hx))⟩
    have hC := cycL_append hnd' (by rw [length_arcOut hpq hq]; omega) (chain_arcOut hc hq) hPch
      (head?_arcOut hq) (getLast?_arcOut hp) hPhead hPlast' hxa (fadj_symm hyb)
    have hW' : ∀ y ∈ arcOut c p q ++ pathV n adj R'm a b, y < n ∧ y ∉ dec n W := by
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hcW y (arcOut_sub h)
      · exact hPW y h
    refine ⟨hC, hW', card_Rv_lt he hW0 hcW hW' (fun y hy h => ?_) (List.getElem_mem ht) ?_ hw' htw⟩
    · rcases List.mem_append.mp h with h | h
      · exact Rv_disj he hW0 hcW hy (arcOut_sub h)
      · exact hRP y hy h
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact not_mem_arcOut hnd ht hin h
      · exact hwP h
  · next hin =>
    have hnd' : (arcIn c p q ++ (pathV n adj R'm a b).reverse).Nodup :=
      List.nodup_append.mpr ⟨nodup_arcIn hnd, List.nodup_reverse.mpr hPnd, fun x hx y hy hxy =>
        hPZ y (List.mem_reverse.mp hy) (hxy ▸ List.mem_toFinset.mpr (arcIn_sub hx))⟩
    have hch' : (pathV n adj R'm a b).reverse.IsChain (fadj F) :=
      List.isChain_reverse.mpr (hPch.imp fun _ _ h => fadj_symm h)
    have hC := cycL_append hnd' (by rw [length_arcIn hpq.le hq, List.length_reverse]; omega)
      (chain_arcIn hc) hch' (head?_arcIn hp) (getLast?_arcIn hpq.le hq)
      (by rw [List.head?_reverse, hPlast']) (by rw [List.getLast?_reverse, hPhead]) hyb
      (fadj_symm hxa)
    have hW' : ∀ y ∈ arcIn c p q ++ (pathV n adj R'm a b).reverse, y < n ∧ y ∉ dec n W := by
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hcW y (arcIn_sub h)
      · exact hPW y (List.mem_reverse.mp h)
    have hout : t < p ∨ q < t := by omega
    refine ⟨hC, hW', card_Rv_lt he hW0 hcW hW' (fun y hy h => ?_) (List.getElem_mem ht) ?_ hw' htw⟩
    · rcases List.mem_append.mp h with h | h
      · exact Rv_disj he hW0 hcW hy (arcIn_sub h)
      · exact hRP y hy (List.mem_reverse.mp h)
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact not_mem_arcIn hnd hpq.le ht hout h
      · exact hwP (List.mem_reverse.mp h)

/-- **Step (i), one exchange.** -/
theorem step1V_some {c' : List ℕ} (h : step1V n adj c = some c') :
    CycL F c' ∧ (∀ y ∈ c', y < n ∧ y ∉ dec n W) ∧
      (dec n (Rv n adj c)).card < (dec n (Rv n adj c')).card := by
  unfold step1V at h
  split at h
  · next i hi =>
    simp only [Option.some.injEq] at h
    subst h
    exact chordStep_spec he hW0 hcW h3 hc hi
  · next hi =>
    split at h
    · exact absurd h (by simp)
    · next hRO =>
      simp only [Option.some.injEq] at h
      subst h
      exact compStep_spec he hs h3 hW0 hWt hcW hc hi hRO

/-- **Step (i), the end**: `C` is induced and `G - V(C)` is connected. -/
theorem step1V_none (h : step1V n adj c = none) :
    F.ICyc c.toFinset ∧ F.RConn (F.vs \ c.toFinset) := by
  unfold step1V at h
  split at h
  · exact absurd h (by simp)
  · next hi =>
    split at h
    · next hRO =>
      refine ⟨induced_of_noChord he hW0 hcW hs hc hi, ?_⟩
      rw [← dec_outV he hW0 hcW, ← hRO]
      exact comp_rconn he (zero_mem_outV he hW0 hcW)
    · exact absurd h (by simp)

end Comp2

/-- **Step (i)**, the loop: with enough fuel it ends with an induced cycle avoiding `W` whose
complement is connected. -/
theorem loop1V_spec (he : AdjEnc F n adj) (hs : F.Simple) (h3 : F.ThreeEC) {W : ℕ}
    (hW0 : 0 ∈ dec n W) (hWt : F.TEC (dec n W)) :
    ∀ (f : ℕ) (c : List ℕ), CycL F c → (∀ y ∈ c, y < n ∧ y ∉ dec n W) →
      n + 1 ≤ f + (dec n (Rv n adj c)).card →
      CycL F (loop1V n adj f c) ∧ (∀ y ∈ loop1V n adj f c, y < n ∧ y ∉ dec n W) ∧
        F.ICyc (loop1V n adj f c).toFinset ∧ F.RConn (F.vs \ (loop1V n adj f c).toFinset)
  | 0, c, _, _, hf => by
    have := card_dec_le (n := n) (Rv n adj c); omega
  | f + 1, c, hc, hcW, hf => by
    unfold loop1V
    split
    · next h =>
      exact ⟨hc, hcW, step1V_none he hs h3 hW0 hWt hcW hc h⟩
    · next c' h =>
      obtain ⟨hc', hc'W, hlt⟩ := step1V_some he hs h3 hW0 hWt hcW hc h
      exact loop1V_spec he hs h3 hW0 hWt f c' hc' hc'W (by omega)

end GraphPuzzles.EvenCycles.Algo
