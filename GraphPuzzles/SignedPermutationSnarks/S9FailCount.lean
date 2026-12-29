module

public import GraphPuzzles.SignedPermutationSnarks.S9Statements

@[expose] public section

/-!
# Counting the components of a failed test

Components of `Θ - S`, the prescribed bits of the ends, and the paragraph *The components* of the
proof of Lemma 9.11: `components` is the common form of (67) and (68) for both kinds of tests.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Fail

open TestGraph

variable {ι : Type} [DecidableEq ι] (Θ : TestGraph ι)

/-! ## Components -/

theorem adj_symm {x y : TV ι} (h : Θ.Adj x y) : Θ.Adj y x := Or.symm h

theorem mem_comps {S K : Finset (TV ι)} : K ∈ Θ.comps S ↔ Θ.IsComp S K := by
  classical
  simp only [comps, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun h ↦ h.2.1

theorem comp_eq_of_mem {S K K' : Finset (TV ι)} (h : Θ.IsComp S K) (h' : Θ.IsComp S K')
    {x : TV ι} (hx : x ∈ K) (hx' : x ∈ K') : K = K' := by
  have h1 : K ∩ K' = K := h.2.2.2 _ Finset.inter_subset_left ⟨x, by simp [hx, hx']⟩
    fun a ha b hb hab ↦ Finset.mem_inter.2
      ⟨hb, h'.2.2.1 a (Finset.mem_inter.1 ha).2 b (h.2.1 hb) hab⟩
  have h2 : K ∩ K' = K' := h'.2.2.2 _ Finset.inter_subset_right ⟨x, by simp [hx, hx']⟩
    fun a ha b hb hab ↦ Finset.mem_inter.2
      ⟨h.2.2.1 a (Finset.mem_inter.1 ha).1 b (h'.2.1 hb) hab, hb⟩
  exact h1.symm.trans h2

theorem exists_comp {S : Finset (TV ι)} {x : TV ι} (hx : x ∈ Θ.verts \ S) :
    ∃ K, Θ.IsComp S K ∧ x ∈ K := by
  classical
  let P : Finset (TV ι) → Prop := fun L ↦ x ∈ L ∧ L ⊆ Θ.verts \ S ∧
    ∀ a ∈ L, ∀ b ∈ Θ.verts \ S, Θ.Adj a b → b ∈ L
  have hP : ∃ L, P L := ⟨Θ.verts \ S, hx, subset_rfl, fun _ _ b hb _ ↦ hb⟩
  obtain ⟨K, hK, hmin⟩ : ∃ K, P K ∧ ∀ L, P L → K.card ≤ L.card := by
    have he : ∃ n, ∃ L, P L ∧ L.card = n := hP.elim fun L h ↦ ⟨_, L, h, rfl⟩
    obtain ⟨K, hK, hc⟩ := Nat.find_spec he
    exact ⟨K, hK, fun L hL ↦ hc ▸ Nat.find_min' he ⟨L, hL, rfl⟩⟩
  refine ⟨K, ⟨⟨x, hK.1⟩, hK.2.1, hK.2.2, fun L hL hne hcl ↦ ?_⟩, hK.1⟩
  by_cases hxL : x ∈ L
  · exact Finset.eq_of_subset_of_card_le hL (hmin L ⟨hxL, hL.trans hK.2.1,
      fun a ha b hb hab ↦ hcl a ha b (hK.2.2 a (hL ha) b hb hab) hab⟩)
  · exfalso
    have h := hmin (K \ L) ⟨Finset.mem_sdiff.2 ⟨hK.1, hxL⟩, Finset.sdiff_subset.trans hK.2.1,
      fun a ha b hb hab ↦ by
        have ha' := Finset.mem_sdiff.1 ha
        exact Finset.mem_sdiff.2 ⟨hK.2.2 a ha'.1 b hb hab, fun hbL ↦
          ha'.2 (hcl b hbL a ha'.1 (adj_symm Θ hab))⟩⟩
    have h2 := Finset.card_lt_card (Finset.sdiff_ssubset hL hne)
    omega

variable {Θ}

omit [DecidableEq ι] in
theorem not_consec_self {l : List ι} (hl : l.Nodup) (i : ι) : ¬ Consec l i i := by
  rintro ⟨j, h1, h2⟩
  exact List.nodup_iff_getElem?_ne_getElem?.mp hl j (j + 1) (Nat.lt_succ_self j)
    (List.getElem?_eq_some_iff.mp h2).1 (h1.trans h2.symm)

omit [DecidableEq ι] in
theorem nodup_EF (hV : Θ.Valid) : Θ.E.Nodup ∧ Θ.F.Nodup :=
  have h := List.nodup_append.mp (hV.perm.nodup_iff.mpr hV.nodup)
  ⟨h.1, h.2.1⟩

omit [DecidableEq ι] in
theorem mem_EF (hV : Θ.Valid) {i : ι} : i ∈ Θ.A ↔ i ∈ Θ.E ∨ i ∈ Θ.F := by
  rw [← hV.perm.mem_iff, List.mem_append]

theorem arcW_self (hV : Θ.Valid) (x : TV ι) : Θ.arcW x x = 0 := by
  cases x with
  | u i => simp [arcW, not_consec_self hV.nodup i]
  | v i => simp [arcW, not_consec_self (nodup_EF hV).1 i, not_consec_self (nodup_EF hV).2 i]
  | w i => simp [arcW]
  | z => simp [arcW]

theorem adj_ne (hV : Θ.Valid) {x y : TV ι} (h : Θ.Adj x y) : x ≠ y := by
  rintro rfl
  simp [Adj, arcW_self hV] at h

theorem u_mem {i : ι} : TV.u i ∈ Θ.verts ↔ i ∈ Θ.A := by
  unfold verts; split_ifs <;> simp

theorem v_mem {i : ι} : TV.v i ∈ Θ.verts ↔ i ∈ Θ.A := by
  unfold verts; split_ifs <;> simp

theorem w_mem {i : ι} : TV.w i ∈ Θ.verts ↔ i ∈ Θ.A ∧ Θ.t i = true := by
  unfold verts; split_ifs <;> simp

theorem z_mem : (TV.z : TV ι) ∈ Θ.verts ↔ Θ.hasZ = true := by
  unfold verts; split_ifs with h <;> simp [h]

theorem not_adj_of_wIn {S : Finset (TV ι)} (h : Θ.wIn S = 0) {x y : TV ι} (hx : x ∈ S)
    (hy : y ∈ S) : ¬ Θ.Adj x y := by
  have h1 : ∀ x ∈ S, ∀ y ∈ S, Θ.arcW x y = 0 := by
    simpa only [wIn, Finset.sum_eq_zero_iff] using h
  simp [Adj, h1 x hx y hy, h1 y hy x hx]

/-! ## The ends -/

omit [DecidableEq ι] in
theorem endPair_eq (mk : ι → TV ι) {l : List ι} {i i' : ι} (h : l.head? = some i)
    (h' : l.getLast? = some i') (g g' : Bool) : endPair mk l g g' = [(mk i, g), (mk i', g')] := by
  simp only [endPair, h, h']

omit [DecidableEq ι] in
theorem exists_ends {l : List ι} (h : l ≠ []) :
    ∃ i i', l.head? = some i ∧ l.getLast? = some i' :=
  ⟨_, _, List.head?_eq_some_head h, List.getLast?_eq_some_getLast h⟩

/-- If `S` contains `Q` and carries no `0`-end, an end lies in `S` exactly if its bit is `1`. -/
theorem end_iff {S : Finset (TV ι)} (hQ : Θ.Q ⊆ S) (h0 : Θ.zerosIn S = 0) {p : TV ι × Bool}
    (hp : p ∈ Θ.ends) : p.1 ∈ S ↔ p.2 = true := by
  constructor
  · intro h
    by_contra hb
    have h1 := List.length_eq_zero_iff.mp h0
    rw [List.filter_eq_nil_iff] at h1
    exact h1 p hp (by simp [h, hb])
  · intro h
    refine hQ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩))
    simpa using h

/-- The two ends of a path whose pair of ends is part of `Θ.ends`. -/
theorem endPair_iff {S : Finset (TV ι)} (hQ : Θ.Q ⊆ S) (h0 : Θ.zerosIn S = 0) {mk : ι → TV ι}
    {l : List ι} {g g' : Bool} (hsub : ∀ p ∈ endPair mk l g g', p ∈ Θ.ends) :
    (∀ i, l.head? = some i → (mk i ∈ S ↔ g = true)) ∧
      ∀ i, l.getLast? = some i → (mk i ∈ S ↔ g' = true) := by
  by_cases hl : l = []
  · simp [hl]
  obtain ⟨i, i', h, h'⟩ := exists_ends hl
  rw [endPair_eq mk h h'] at hsub
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain rfl : i = k := Option.some_inj.mp (h.symm.trans hk)
    exact end_iff hQ h0 (hsub (mk i, g) (by simp))
  · obtain rfl : i' = k := Option.some_inj.mp (h'.symm.trans hk)
    exact end_iff hQ h0 (hsub (mk i', g') (by simp))

/-- In a test graph of the second kind `a' = 1`. -/
theorem a'_true (hG : Θ.Good) (hz : Θ.hasZ = true) : Θ.a' = true := by
  have h1 := hG.oddA
  have h2 := hG.evenE
  have h3 := hG.oddF hz
  have h4 := hG.ones_length
  have h5 := hG.perm.length_eq
  obtain ⟨i, i', h, h'⟩ := exists_ends hG.E_ne
  obtain ⟨k, k', g, g'⟩ := exists_ends (hG.F_ne hz).1
  rw [List.length_append] at h5
  rw [hG.a_true] at h1
  simp only [ones, ends, hz, ↓reduceIte, endPair_eq TV.v h h', endPair_eq TV.v g g'] at h4
  rw [Nat.odd_iff] at h1 h3
  rw [Nat.even_iff] at h2
  cases ha : Θ.a'
  · exfalso
    rw [ha] at h1
    cases he : Θ.e <;> cases he' : Θ.e' <;> cases hf : Θ.f <;> cases hf' : Θ.f' <;>
      simp [he, he', hf, hf'] at h1 h2 h3 h4 <;> omega
  · rfl

/-! ## Counting -/

open Classical in
/-- The excess `c(K) - 4` of a component, and `0` for `{z}`. -/
noncomputable def ex (Θ : TestGraph ι) (K : Finset (TV ι)) : ℕ :=
  Θ.cost K + (if K = {TV.z} then 2 else 0) - 4

theorem cost_z (hCount : S9CountStatement) (hV : Θ.Valid) (hz : Θ.hasZ = true) :
    Θ.cost {TV.z} = 2 := by
  have h := (hCount ι Θ hV).1 {TV.z} (by simpa using z_mem.mpr hz)
  simp [wIn, arcW_self hV] at h
  omega

open Classical in
/-- **(67)**, **(68)** in a common form: all components are odd, `z ∉ S`, and the sum of the
excesses plus `2 (a(S) + w(S))` is `2`, or `0` if `z` is present and `{z}` is not a component. -/
theorem components (hCount : S9CountStatement) (hBound : S9CostBoundStatement) (hG : Θ.Good)
    (hQc : Θ.Q.card = if Θ.hasZ then 2 else 3) {S : Finset (TV ι)} (hQ : Θ.Q ⊆ S)
    (hS : S ⊆ Θ.verts)
    (hT : S.card + 2 ≤ ((Θ.comps S).filter fun K ↦ Odd K.card).card + Θ.Q.card) :
    TV.z ∉ S ∧ (∀ K, Θ.IsComp S K → Odd K.card) ∧
      ∑ K ∈ Θ.comps S, ex Θ K + 2 * (Θ.zerosIn S + Θ.wIn S) =
        if Θ.hasZ = true ∧ ¬ Θ.IsComp S {TV.z} then 0 else 2 := by
  have hV := hG.toValid
  obtain ⟨-, h2, h3⟩ := hCount ι Θ hV
  have h2 := h2 S hS
  have h3 := h3 S
  have hones : (Θ.ones.filter fun x ↦ decide (x ∈ S)) = Θ.ones :=
    List.filter_eq_self.mpr fun x hx ↦ by simpa using hQ (List.mem_toFinset.mpr hx)
  rw [hones, hG.ones_length] at h3
  have hc : ∀ K ∈ Θ.comps S, Θ.cost K + (if K = {TV.z} then 2 else 0) = 4 + ex Θ K := by
    intro K hK
    have hK := (mem_comps Θ).mp hK
    have hKv : K ⊆ Θ.verts := hK.2.1.trans Finset.sdiff_subset
    unfold ex
    by_cases hKz : K = {TV.z}
    · have := cost_z hCount hV (z_mem.mp (hKv (by simp [hKz])))
      subst hKz
      simp [this]
    · have := (hBound ι Θ hG K hKv hK.1 hKz).1
      simp only [hKz, ↓reduceIte]
      omega
  have hsum := Finset.sum_congr (rfl : Θ.comps S = Θ.comps S) hc
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const,
    smul_eq_mul] at hsum
  simp only [mem_comps] at hsum
  have hle := Finset.card_filter_le (Θ.comps S) fun K ↦ Odd K.card
  have hzS : Θ.IsComp S {TV.z} → TV.z ∉ S := fun h ↦
    (Finset.mem_sdiff.mp (h.2.1 (Finset.mem_singleton_self _))).2
  have hzV : TV.z ∈ S → Θ.hasZ = true := fun h ↦ z_mem.mp (hS h)
  have hzC : Θ.IsComp S {TV.z} → Θ.hasZ = true := fun h ↦
    z_mem.mp (Finset.mem_sdiff.mp (h.2.1 (Finset.mem_singleton_self _))).1
  have key : TV.z ∉ S ∧
      ((Θ.comps S).filter fun K ↦ Odd K.card).card = (Θ.comps S).card ∧
      ∑ K ∈ Θ.comps S, ex Θ K + 2 * (Θ.zerosIn S + Θ.wIn S) =
        if Θ.hasZ = true ∧ ¬ Θ.IsComp S {TV.z} then 0 else 2 := by
    clear hc hones hBound hCount hG hV
    generalize ∑ K ∈ Θ.comps S, ex Θ K = X at hsum ⊢
    generalize ∑ K ∈ Θ.comps S, Θ.cost K = Y at hsum h2
    by_cases hz : Θ.hasZ = true <;> by_cases hC : Θ.IsComp S {TV.z} <;>
      by_cases hs : TV.z ∈ S <;>
      simp only [hz, hC, hs, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true,
        and_false, true_and, false_and, reduceCtorEq, forall_const, imp_false] at *
    all_goals omega
  refine ⟨key.1, fun K hK ↦ ?_, key.2.2⟩
  exact Finset.card_filter_eq_iff.mp key.2.1 K ((mem_comps Θ).mpr hK)

end S9Fail
end SignedPermutationSnarks
end GraphPuzzles
