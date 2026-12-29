module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# Signed permutation snarks: reversing the rows of a configuration (Lemma 8.11)

`s8BackStatement` is Lemma 8.11 (`lem:blk:back`), `s8FlipBStatement` is the reversal of the second
row at the beginning of Case 3 of the proof of Lemma 8.6.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Bck

variable {ι : Type} [DecidableEq ι]

/-! ## Common intervals behind an initial block -/

/-- An arc that does not contain the first element of the list is a segment of the list. -/
theorem arc_bounds {l : List ι} (hl : l.Nodup) {J : Finset ι} (h : Strip.IsCycArc l J) {x : ι}
    (hx : x ∈ l) (h0 : l.idxOf x = 0) (hxJ : x ∉ J) :
    ∃ r, ∀ i ∈ J, r ≤ l.idxOf i ∧ l.idxOf i < r + J.card := by
  have hpos := h.1.card_pos
  obtain ⟨r, hr, hmem⟩ := h.exists_rank hl
  have hx' : ¬ (l.idxOf x + l.length - r) % l.length < J.card :=
    fun h' ↦ hxJ ((hmem x).mpr ⟨hx, h'⟩)
  rw [h0, Nat.zero_add] at hx'
  have hr0 : 0 < r := by
    by_contra h'
    have : r = 0 := by omega
    rw [this, Nat.sub_zero, Nat.mod_self] at hx'
    exact hx' hpos
  rw [Nat.mod_eq_of_lt (by omega)] at hx'
  refine ⟨r, fun i hi ↦ ?_⟩
  obtain ⟨hil, hlt⟩ := (hmem i).mp hi
  have hi' := List.idxOf_lt_length_iff.mpr hil
  by_cases hc : l.idxOf i < r
  · rw [Nat.mod_eq_of_lt (by omega)] at hlt
    omega
  · have e : l.idxOf i + l.length - r = (l.idxOf i - r) + l.length := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hlt
    omega

/-- A common interval disjoint from a block at the first places of both rows is a block. -/
theorem isBlock_of_disjoint {U : Strip ι} {E J : Finset ι} (hE : U.IsBlockAt E 0 0)
    (hJ : U.IsCommonInterval J) (hd : Disjoint J E) : U.IsBlock J := by
  obtain ⟨x, hxE, hx⟩ := hE.exists_rkA hE.card_pos
  obtain ⟨y, hyE, hy⟩ := hE.exists_rkB hE.card_pos
  obtain ⟨p, hp⟩ := arc_bounds U.nodup_α hJ.1 (hE.mem_α hxE) hx
    fun h ↦ Finset.disjoint_left.mp hd h hxE
  obtain ⟨q, hq⟩ := arc_bounds U.nodup_β hJ.2 (U.mem_β_iff.mpr (hE.mem_α hyE)) hy
    fun h ↦ Finset.disjoint_left.mp hd h hyE
  exact ⟨p, q, Strip.isBlockAt_of_bounds hJ.nonempty hJ.subset hp hq⟩

/-! ## A strip with exactly one break -/

/-- Labels at consecutive places without breaks have the same ratio. -/
theorem const_of_noBreak {W : Strip ι} {a b : ℕ} (hb : b ≤ W.len)
    (h : ∀ k, a ≤ k → k + 1 < b → ¬ W.IsBreakAt k) :
    ∀ (d : ℕ) (i j : ι), i ∈ W.α → j ∈ W.α → a ≤ W.rkB i → W.rkB j = W.rkB i + d →
      W.rkB j < b → W.ρ i = W.ρ j := by
  intro d
  induction d with
  | zero =>
    intro i j hi hj _ hd _
    rw [(W.rkB_inj hj hi).mp hd]
  | succ d ih =>
    intro i j hi hj ha hd hlt
    obtain ⟨m, hm, hmr⟩ := W.exists_rkB_eq (k := W.rkB i + d) (by omega)
    rw [ih i m hi hm ha hmr (by omega)]
    by_contra hne
    refine h (W.rkB m) (by omega) (by omega) ⟨m, j, W.getElem?_rkB hm, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt (by omega), show W.rkB m + 1 = W.rkB j by omega]
      exact W.getElem?_rkB hj
    · have hk : W.rkB m + 1 ≠ W.len := by omega
      simp only [hk, ↓reduceIte]
      exact hne

/-- If there is exactly one break and the labels at the first `m` places of the second row do not
have the same ratio, then the other labels have the same ratio. -/
theorem const_tail {W : Strip ι} {m : ℕ} (hm : m ≤ W.len) (h1 : W.breaks = 1) {a b : ι}
    (ha : a ∈ W.α) (hb : b ∈ W.α) (ham : W.rkB a < m) (hbm : W.rkB b < m)
    (hab : W.ρ a ≠ W.ρ b) :
    ∀ i j, i ∈ W.α → j ∈ W.α → m ≤ W.rkB i → m ≤ W.rkB j → W.ρ i = W.ρ j := by
  classical
  have huniq : ∀ k k', k < W.len → k' < W.len → W.IsBreakAt k → W.IsBreakAt k' → k = k' := by
    intro k k' hk hk' hB hB'
    unfold Strip.breaks at h1
    exact Finset.card_le_one.mp h1.le k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hB⟩) k'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk', hB'⟩)
  obtain ⟨k, hk, hkB⟩ : ∃ k, k + 1 < m ∧ W.IsBreakAt k := by
    by_contra hno
    have hno' : ∀ k, 0 ≤ k → k + 1 < m → ¬ W.IsBreakAt k := fun k _ hk hB ↦ hno ⟨k, hk, hB⟩
    rcases le_total (W.rkB a) (W.rkB b) with h | h
    · exact hab (const_of_noBreak hm hno' _ a b ha hb (Nat.zero_le _)
        (Nat.add_sub_of_le h).symm hbm)
    · exact hab (const_of_noBreak hm hno' _ b a hb ha (Nat.zero_le _)
        (Nat.add_sub_of_le h).symm ham).symm
  have hhigh : ∀ k', m ≤ k' → k' + 1 < W.len → ¬ W.IsBreakAt k' := by
    intro k' h2 h3 hB
    have := huniq k k' (by omega) (by omega) hkB hB
    omega
  intro i j hi hj him hjm
  rcases le_total (W.rkB i) (W.rkB j) with h | h
  · exact const_of_noBreak le_rfl hhigh _ i j hi hj him (Nat.add_sub_of_le h).symm (W.rkB_lt hj)
  · exact (const_of_noBreak le_rfl hhigh _ j i hj hi hjm (Nat.add_sub_of_le h).symm
      (W.rkB_lt hi)).symm

/-- If the deletion of a block `I` behind the initial block `E` leaves one break and `E` is not
constant, then the labels outside `E` and `I` have the same ratio. -/
theorem const_of_erase {U : Strip ι} {E I : Finset ι} (hE : U.IsBlockAt E 0 0)
    (hI : U.IsBlock I) (hd : Disjoint I E) (h1 : (U.erase I).breaks = 1) {a b : ι} (ha : a ∈ E)
    (hb : b ∈ E) (hab : U.ρ a ≠ U.ρ b) :
    ∀ i j, i ∈ U.α → j ∈ U.α → i ∉ E → j ∉ E → i ∉ I → j ∉ I → U.ρ i = U.ρ j := by
  obtain ⟨p, q, hI⟩ := hI
  have hpos := hE.card_pos
  have hIpos := hI.card_pos
  have hq : E.card ≤ q := by
    have := hE.disjoint_B hI hd.symm
    omega
  have hlow : ∀ x ∈ E, x ∈ (U.erase I).α ∧ (U.erase I).rkB x < E.card := by
    intro x hx
    have hr := hE.rkB_lt hx
    refine ⟨U.mem_erase_α.mpr ⟨hE.mem_α hx, fun h ↦ Finset.disjoint_left.mp hd h hx⟩, ?_⟩
    rw [hI.rkB_erase_of_lt (hE.mem_α hx) (by omega)]
    omega
  have hhigh : ∀ x ∈ U.α, x ∉ E → x ∉ I →
      x ∈ (U.erase I).α ∧ E.card ≤ (U.erase I).rkB x := by
    intro x hx hxE hxI
    refine ⟨U.mem_erase_α.mpr ⟨hx, hxI⟩, ?_⟩
    have hr := (hE.rkB_of_notMem hx hxE).resolve_left (by omega)
    rcases hI.rkB_of_notMem hx hxI with h | h
    · rw [hI.rkB_erase_of_lt hx h]; omega
    · rw [hI.rkB_erase_of_le hx h]; omega
  have hlen : E.card ≤ (U.erase I).len := by
    have := hI.len_erase
    have := hI.leB
    omega
  intro i j hi hj hiE hjE hiI hjI
  exact const_tail hlen h1 (hlow a ha).1 (hlow b hb).1 (hlow a ha).2 (hlow b hb).2 hab i j
    (hhigh i hi hiE hiI).1 (hhigh j hj hjE hjI).1 (hhigh i hi hiE hiI).2 (hhigh j hj hjE hjI).2

/-! ## Ratio classes and bits -/

/-- The ratio classes of `T|J` as subsets of `J`. -/
theorem ratioClass_restrict_eq {T : Strip ι} {J : Finset ι} (hJ : J ⊆ T.labels) (τ : ℤˣ) :
    (T.restrict J).ratioClass τ = J.filter fun i ↦ T.ρ i = τ := by
  ext i
  rw [Strip.mem_ratioClass, Strip.mem_restrict_α, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨T.mem_labels.mp (hJ h.1), h.1⟩, h.2⟩⟩

/-- Erasability of a block does not depend on the cut form. -/
theorem isErasable_of_sameDisplay (hRatio : S7RatioStatement) {T U : Strip ι} {I : Finset ι}
    (hTU : T.SameDisplay U) (hT : T.IsBlock I) (hU : U.IsBlock I) (hlt : I.card < T.len)
    (h : T.IsErasable I) : U.IsErasable I := by
  obtain ⟨⟨s, hs⟩, -, -, hP, hC⟩ := hRatio ι T U I hTU hT hU hlt
  obtain ⟨hev, h1, hor⟩ := h
  refine ⟨hev, ?_, hor.imp hP.mpr hC.mpr⟩
  have hlen := T.len_restrict_of_subset hT.subset
  have e : (U.restrict I).ratioClass 1 = (T.restrict I).ratioClass s := by
    rw [ratioClass_restrict_eq hU.subset, ratioClass_restrict_eq hT.subset]
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [hs i hi]
    rcases unit_cases s with rfl | rfl <;> rcases unit_cases (T.ρ i) with h | h <;> rw [h] <;>
      decide
  rw [e]
  rcases unit_cases s with rfl | rfl
  · exact h1
  · exact ((T.restrict I).even_card_ratioClass_neg_iff 1 (hlen ▸ hev)).mpr h1

omit [DecidableEq ι] in
theorem tOdd_congr {t t' : ι → Bool} {L : Finset ι} (h : ∀ i ∈ L, t' i = t i) :
    Strip.tOdd t' L ↔ Strip.tOdd t L := by
  unfold Strip.tOdd
  rw [Finset.filter_congr fun i hi ↦ by rw [h i hi]]

/-! ## Configurations -/

/-- The parts of a configuration consist of labels outside `R`. -/
theorem part_mem {T : Strip ι} {E R K : Finset ι} {𝓛 : Finset (Finset ι)}
    (h : T.IsConfig E R 𝓛 K) {L : Finset ι} (hL : L ∈ 𝓛) {i : ι} (hi : i ∈ L) :
    i ∈ (T.erase R).α :=
  (T.erase R).mem_labels.mp ((h.regular.part.block L hL).subset hi)

/-- By (K5) the set `K` is disjoint from `E`. -/
theorem disjoint_K_E {T : Strip ι} {E R K : Finset ι} {𝓛 : Finset (Finset ι)}
    (h : T.IsConfig E R 𝓛 K) : Disjoint K E := by
  refine Finset.disjoint_left.mpr fun x hK hE ↦ ?_
  rcases Finset.mem_union.mp (h.K5.1 hE) with hR | hV
  · exact (T.mem_erase_α.mp (part_mem h h.mem hK)).2 hR
  · exact lt_irrefl _ ((Finset.mem_filter.mp hV).2 x hK)

/-- **Lemma 8.11.** -/
theorem s8BackStatement (hSame : S7SameStatement) (hRatio : S7RatioStatement)
    (hDO : S7DoublyOddStatement) (hRepl : S7ReplStatement) (hHyp : S7HypStatement)
    (hAda : S8AdaptedStatement) (hRev : S8ReverseStatement) (hPos : S8PosStatement)
    (hC : S8ConstCStatement) : S8BackStatement := by
  intro ι _ T E R K I 𝓛 h1 h3 hE hcfg hI hIK her
  have hodd := h1.odd
  have hEd := hE.1
  obtain ⟨U, hTU, hUad⟩ := (hAda ι T E hodd hEd).1
  obtain ⟨-, -, hUlen, hUlab, -, -, hUCI, -⟩ := hSame ι T U hTU
  have hUE := hUad.1
  have hKE := disjoint_K_E hcfg
  have hIE : Disjoint I E := Finset.disjoint_of_subset_left hIK.1 hKE
  obtain ⟨-, hR2, -, hRlen, -, -, -, -⟩ := (hAda ι T R hodd hcfg.dodd).2 hcfg.adapted
  have hKR : ∀ i ∈ K, i ∉ R := fun i hi ↦ (T.mem_erase_α.mp (part_mem hcfg hcfg.mem hi)).2
  -- the block `I` is a nontrivial common interval and a block of `U`
  have hIlt : I.card + 2 ≤ T.len := by
    have := (hcfg.regular.part.block K hcfg.mem).card_le
    have := Finset.card_lt_card hIK
    omega
  have hI2 : 2 ≤ I.card := by
    have := hI.nonempty.card_pos
    obtain ⟨a, ha⟩ := her.1
    omega
  have hUI : U.IsBlock I :=
    isBlock_of_disjoint hUE ((hUCI I).mpr (hI.isCommonInterval (by omega))) hIE
  have hUer := isErasable_of_sameDisplay hRatio hTU hI hUI (by omega) her
  have hone : (U.erase I).breaks = 1 :=
    (hRepl ι T U _ I hTU hUI hI2 hIlt (.inr ⟨hUer, rfl⟩)).2 h3
  -- the labels outside `E` and `I` have the same ratio in `U`
  have hodds : ∀ X : Finset ι, T.DoublyOdd X → U.IsBlock X →
      ∃ a ∈ X, ∃ b ∈ X, U.ρ a ≠ U.ρ b := by
    intro X hX hUX
    obtain ⟨h1', h2'⟩ := (hDO ι T U X hTU hUX hX.1.2.1 hX.1.2.2).mp hX
    rw [ratioClass_restrict_eq hUX.subset] at h1' h2'
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h1'.pos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp h2'.pos
    rw [Finset.mem_filter] at ha hb
    exact ⟨a, ha.1, b, hb.1, by rw [ha.2, hb.2]; decide⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hodds E hEd hUE.isBlock
  have hconst := const_of_erase hUE hUI hIE hone ha hb hab
  have hmemU : ∀ i, i ∈ U.α ↔ i ∈ T.α := fun i ↦ by
    rw [← U.mem_labels, hUlab, T.mem_labels]
  -- `R = E`
  have hRE : R = E := by
    refine hcfg.K1.resolve_right fun hd ↦ ?_
    have hUR : U.IsBlock R := isBlock_of_disjoint hUE ((hUCI R).mpr hcfg.dodd.1.1) hd
    obtain ⟨x, hx, y, hy, hxy⟩ := hodds R hcfg.dodd hUR
    have hE' : ∀ z ∈ R, z ∉ E := fun z hz ↦ Finset.disjoint_left.mp hd hz
    have hI' : ∀ z ∈ R, z ∉ I := fun z hz h ↦ hKR z (hIK.1 h) hz
    exact hxy (hconst x y (U.mem_labels.mp (hUR.subset hx)) (U.mem_labels.mp (hUR.subset hy))
      (hE' x hx) (hE' y hy) (hI' x hx) (hI' y hy))
  subst hRE
  -- the labels outside `R` and `I` have the same ratio in `T`
  have hτ : ∃ τ : ℤˣ, ∀ i ∈ T.α, i ∉ R → i ∉ I → T.ρ i = τ := by
    have hO := hEd.1.1.compl
    have hdO : Disjoint (T.labels \ R) R := Finset.sdiff_disjoint
    obtain ⟨⟨s, hs⟩, -⟩ := hRatio ι T U (T.labels \ R) hTU
      (isBlock_of_disjoint hcfg.adapted.1 hO hdO)
      (isBlock_of_disjoint hUE ((hUCI _).mpr hO) hdO) hO.card_lt
    have key : ∀ i ∈ T.α, i ∉ R → T.ρ i = s * U.ρ i := fun i hi hiR ↦ by
      rw [hs i (Finset.mem_sdiff.mpr ⟨T.mem_labels.mpr hi, hiR⟩), ← mul_assoc, unit_mul_self,
        one_mul]
    by_cases hex : ∃ x ∈ T.α, x ∉ R ∧ x ∉ I
    · obtain ⟨x, hx, hxR, hxI⟩ := hex
      refine ⟨T.ρ x, fun i hi hiR hiI ↦ ?_⟩
      rw [key i hi hiR, key x hx hxR, hconst i x ((hmemU i).mpr hi) ((hmemU x).mpr hx) hiR hxR
        hiI hxI]
    · exact ⟨1, fun i hi hiR hiI ↦ (hex ⟨i, hi, hiR, hiI⟩).elim⟩
  refine ⟨rfl, hτ, ?_⟩
  obtain ⟨τ, hτ⟩ := hτ
  -- the parts other than `K` are constant and have odd size
  have hgood : ∀ L ∈ 𝓛, L ≠ K → T.ConstOn L ∧ Odd L.card := by
    intro L hL hLK
    have hLc : T.ConstOn L := ⟨τ, fun i hi ↦ by
      obtain ⟨hiT, hiR⟩ := T.mem_erase_α.mp (part_mem hcfg hL hi)
      exact hτ i hiT hiR fun h ↦
        Finset.disjoint_left.mp (hcfg.regular.part.disj L hL K hcfg.mem hLK) hi (hIK.1 h)⟩
    refine ⟨hLc, ?_⟩
    by_contra hno
    have hnt := (hC ι (T.erase R) 1 L (hcfg.regular.part.block L hL) hLc).2
      (Nat.not_odd_iff_even.mp hno)
    rcases hcfg.K2 L hL with h | h
    · exact hno h.2
    · exact hnt h
  -- the reversed strip
  obtain ⟨⟨hsd, had, -, -, -, hbits, -, hreg⟩, -⟩ := hRev ι T R hodd hcfg.dodd hcfg.adapted
  obtain ⟨hreg, hposn⟩ := hreg 𝓛 hcfg.regular
  have hdodd := (hHyp ι T _ hsd).2.2.2.2 R hcfg.dodd
  have hlen := (hSame ι T _ hsd).2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hrk, -⟩ :=
    (hAda ι (T.flipA R.card) R (hlen ▸ hodd) hdodd).2 had
  obtain ⟨hKodd, hKc, hKa, hKb⟩ := hcfg.K3
  have hKp := hposn K hcfg.mem
  have hcard := hcfg.regular.odd
  refine ⟨hdodd, had, hreg, hcfg.mem, .inl rfl, fun L hL ↦ ?_, ⟨hKodd, hKc, ?_, ?_⟩,
    fun L hL hlt ↦ hgood L hL fun h ↦ lt_irrefl _ (h ▸ hlt), ?_⟩
  · by_cases hLK : L = K
    · subst hLK
      refine .inr ((tOdd_congr fun i hi ↦ hbits i (part_mem hcfg hL hi)).mpr ?_)
      exact (hcfg.K2 L hL).resolve_left fun h ↦ hKc h.1
    · exact .inl (hgood L hL hLK)
  · rw [Nat.odd_iff] at *; omega
  · rw [hKp.2]; exact hKb
  · -- a part before `K` in the first row of `T` follows `K` in the reversed row
    have h0 : 0 ∈ 𝓛.image ((T.erase R).posA 𝓛) := by
      rw [(hPos ι (T.erase R) 𝓛 hcfg.regular.part).1.1, Finset.mem_range]
      exact hcard.pos
    obtain ⟨M, hM, hM0⟩ := Finset.mem_image.mp h0
    have hMp := (hposn M hM).1
    have hlt : ((T.flipA R.card).erase R).posA 𝓛 K < ((T.flipA R.card).erase R).posA 𝓛 M := by
      have := hKa.pos
      omega
    have hord := ((hPos ι _ 𝓛 hreg.part).2.1 K hcfg.mem M hM).1.mp hlt
    obtain ⟨x, hx⟩ := (hreg.part.block M hM).nonempty
    have hxm : x ∈ ((T.flipA R.card).erase R).α :=
      Strip.mem_labels _ |>.mp ((hreg.part.block M hM).subset hx)
    obtain ⟨hx1, hx2⟩ := Strip.mem_erase_α _ |>.mp hxm
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ hx2 ?_⟩
    rw [h]
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Strip.mem_labels _ |>.mpr hx1,
      fun y hy ↦ ?_⟩)
    have hym : y ∈ ((T.flipA R.card).erase R).α :=
      Strip.mem_labels _ |>.mp ((hreg.part.block K hcfg.mem).subset hy)
    have := hord y hy x hx
    rw [(hrk y hym).1, (hrk x hxm).1]
    omega

/-- Reversing the second row of a configuration gives a configuration with the same `λ`. -/
theorem s8FlipBStatement (hHyp : S7HypStatement) (hAda : S8AdaptedStatement)
    (hRev : S8ReverseStatement) : S8FlipBStatement := by
  intro ι _ T E R K 𝓛 hodd _ hcfg
  obtain ⟨-, hsd, had, -, -, hρ, hbits, hblk, hreg⟩ := hRev ι T R hodd hcfg.dodd hcfg.adapted
  obtain ⟨hreg, hposn⟩ := hreg 𝓛 hcfg.regular
  obtain ⟨-, -, -, -, hPodd, -⟩ := (hAda ι T R hodd hcfg.dodd).2 hcfg.adapted
  obtain ⟨hKodd, hKc, hKa, hKb⟩ := hcfg.K3
  have hKp := hposn K hcfg.mem
  have hcard := hcfg.regular.odd
  have hconst : ∀ L ∈ 𝓛, ((T.flipB R.card).ConstOn L ↔ T.ConstOn L) := by
    intro L hL
    refine exists_congr fun τ ↦ forall₂_congr fun i hi ↦ ?_
    have := hρ i (part_mem hcfg hL hi)
    rw [Strip.erase_ρ, Strip.erase_ρ] at this
    rw [this]
  refine ⟨⟨(hHyp ι T _ hsd).2.2.2.2 R hcfg.dodd, had, hreg, hcfg.mem, hcfg.K1, fun L hL ↦ ?_,
    ⟨hKodd, fun h ↦ hKc ((hconst K hcfg.mem).mp h), ?_, ?_⟩, fun L hL hlt ↦ ?_, hcfg.K5⟩, ?_⟩
  · refine (hcfg.K2 L hL).imp (fun h ↦ ⟨(hconst L hL).mpr h.1, h.2⟩) fun h ↦ ?_
    exact (tOdd_congr fun i hi ↦ hbits i (part_mem hcfg hL hi)).mpr h
  · rw [hKp.1]; exact hKa
  · rw [Nat.odd_iff] at *; omega
  · rw [(hposn L hL).1, hKp.1] at hlt
    exact ⟨(hconst L hL).mpr (hcfg.K4 L hL hlt).1, (hcfg.K4 L hL hlt).2⟩
  · intro p q hK
    refine ⟨_, ?_, hblk K p q hK⟩
    have hle := hK.leB
    refine neg_one_pow_congr ?_
    rw [Nat.odd_iff] at hPodd hKodd
    rw [Nat.even_iff, Nat.even_iff]
    omega

end S8Bck
end SignedPermutationSnarks
end GraphPuzzles
