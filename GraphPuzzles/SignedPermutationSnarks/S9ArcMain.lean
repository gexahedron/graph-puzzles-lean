module

public import GraphPuzzles.SignedPermutationSnarks.S9ArcList

@[expose] public section

/-!
# The choice of `E` and `F`, and the parities of the tests

Equations (57), (58), (60), (61) of the paper: `s9ArcStatement`, `s9TestGoodStatement`,
`s9EvenStatement`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S9Arc

variable {ι : Type} [DecidableEq ι]

/-! ## The two paths of `C_B` from `b_x` to `b_y` -/

theorem row_split (T : Strip ι) {x y : ι} (hx : x ∈ T.α) (hy : y ∈ T.α) (hxy : x ≠ y) :
    labelsAfter T.β x = T.arcFwd x y ++ y :: (T.arcBwd x y).reverse := by
  have hm : y ∈ labelsAfter T.β x := by
    have := (cons_labelsAfter_perm (T.mem_β_iff.mpr hx)).mem_iff.mpr (T.mem_β_iff.mpr hy)
    simpa [hxy.symm] using this
  have hk := List.idxOf_lt_length_iff.mpr hm
  rw [Strip.arcFwd, Strip.arcBwd, List.reverse_reverse]
  conv_lhs => rw [← List.take_append_drop ((labelsAfter T.β x).idxOf y) (labelsAfter T.β x),
    List.drop_eq_getElem_cons hk, List.getElem_idxOf hk]

/-- **(58)** and the choice of `E` and `F`. -/
theorem s9ArcStatement (hBit : S9BreakBitStatement) : S9ArcStatement := by
  intro ι _ T x y hn hx hy hxy hadj
  have hxβ : x ∈ T.β := T.mem_β_iff.mpr hx
  have hnd : T.β.Nodup := T.perm.nodup_iff.mp T.nodup
  have hL := row_split T hx hy hxy
  have hlen := length_labelsAfter hxβ
  rw [T.length_β, hL] at hlen
  simp only [List.length_append, List.length_cons, List.length_reverse] at hlen
  have hP : T.arcFwd x y ≠ [] := by
    intro h
    rw [h, List.nil_append] at hL
    exact hadj (cycAdj_of_head hnd hxβ hL)
  have hS : T.arcBwd x y ≠ [] := by
    intro h
    rw [h, List.reverse_nil] at hL
    exact hadj (cycAdj_of_last hnd hxβ hL)
  have hD : T.breaks = eqCount T.bitR (x :: T.arcFwd x y ++ [y]) +
      eqCount T.bitR (x :: T.arcBwd x y ++ [y]) := by
    rw [(hBit ι T hn).2 x hx, hL, ← eqCount_reverse T.bitR (x :: T.arcBwd x y ++ [y])]
    have := eqCount_glue T.bitR y ((T.arcBwd x y).reverse ++ [x]) (x :: T.arcFwd x y)
    simpa using this
  have m1 := eqCount_mod T.bitR y (T.arcFwd x y) x
  have m2 := eqCount_mod T.bitR y (T.arcBwd x y) x
  have hn' := Nat.odd_iff.mp hn
  by_cases h : Odd (eqCount T.bitR (x :: T.arcFwd x y ++ [y]))
  · have hf : T.fwdOdd x y = true := by simpa [Strip.fwdOdd] using h
    have h' := Nat.odd_iff.mp h
    have hE : T.arcE x y = T.arcFwd x y := by simp [Strip.arcE, hf]
    have hF : T.arcF x y = T.arcBwd x y := by simp [Strip.arcF, hf]
    rw [hE, hF]
    refine ⟨hP, hS, Or.inl hL, h, Nat.even_iff.mpr ?_, hD, Nat.even_iff.mpr ?_,
      Nat.odd_iff.mpr ?_⟩ <;> omega
  · have hf : T.fwdOdd x y = false := by simpa [Strip.fwdOdd] using h
    have h' := Nat.not_odd_iff.mp h
    have hE : T.arcE x y = T.arcBwd x y := by simp [Strip.arcE, hf]
    have hF : T.arcF x y = T.arcFwd x y := by simp [Strip.arcF, hf]
    rw [hE, hF]
    refine ⟨hS, hP, Or.inr hL, Nat.odd_iff.mpr ?_, Nat.even_iff.mpr ?_, by omega,
      Nat.even_iff.mpr ?_, Nat.odd_iff.mpr ?_⟩ <;> omega

/-! ## Ends -/

omit [DecidableEq ι] in
theorem endPair_eq (mk : ι → TV ι) {l : List ι} (h : l ≠ []) (g g' : Bool) :
    endPair mk l g g' = [(mk (l.head h), g), (mk (l.getLast h), g')] := by
  simp [endPair, List.head?_eq_some_head h, List.getLast?_eq_some_getLast h]

omit [DecidableEq ι] in
theorem head_ne_getLast {l : List ι} (hl : l.Nodup) (h : l ≠ []) (h2 : 2 ≤ l.length) :
    l.head h ≠ l.getLast h := by
  rw [List.head_eq_getElem, List.getLast_eq_getElem]
  intro e
  have := (hl.getElem_inj_iff).mp e
  omega

omit [DecidableEq ι] in
theorem head_eq_getLast {l : List ι} (h : l ≠ []) (h1 : l.length = 1) :
    l.head h = l.getLast h := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
  rfl

/-! ## The parity of the sum of the bits `t` -/

/-- The sum of the bits `R` over all labels, as a sum of numbers. -/
theorem sum_bitR (hNorm : S9NormaliseStatement) (T : Strip ι) (hn : Odd T.len) :
    (∑ i ∈ T.labels, (T.bitR i).toNat) % 2 = (T.len / 2) % 2 := by
  rw [sum_toNat]; exact hNorm ι T hn

theorem sum_cons {x : ι} {l : List ι} {s : Finset ι} (hnd : (x :: l).Nodup)
    (hs : (x :: l).toFinset = s) (g : ι → ℕ) :
    ∑ i ∈ s, g i = g x + ∑ i ∈ l.toFinset, g i := by
  rw [← hs, List.toFinset_cons, Finset.sum_insert]
  simpa using (List.nodup_cons.mp hnd).1

theorem card_t_mod (s : Finset ι) (t : ι → Bool) (g : ι → ℕ)
    (ht : ∀ i, t i = decide (Odd (g i))) :
    (s.filter fun i ↦ t i = true).card % 2 = (∑ i ∈ s, g i) % 2 := by
  obtain rfl : t = fun i ↦ decide (Odd (g i)) := funext ht
  exact card_odd_mod s g

/-- The number of labels of `F` among those of `A`. -/
theorem sum_mem {A F : List ι} (hF : F.Nodup) (h : ∀ i ∈ F, i ∈ A) :
    (∑ i ∈ A.toFinset, if i ∈ F then 1 else 0) = F.length := by
  rw [← Finset.card_filter, ← toFinset_card_of_nodup' hF]
  congr 1
  ext i
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun hi ↦ ⟨h i hi, hi⟩⟩

/-- `m (m + 1) / 2` modulo `2`. -/
theorem half_mod {s m : ℕ} (h : 2 * s = m * (m + 1)) (q : ℕ) :
    (m = 2 * q → s % 2 = q % 2) ∧ (m + 1 = 2 * q → s % 2 = q % 2) := by
  constructor
  · rintro rfl
    have h1 : s = 2 * (q * q) + q := by nlinarith
    omega
  · intro hq
    have h1 : s = m * q := by
      rw [hq] at h; nlinarith
    have hm : m % 2 = 1 := by omega
    rw [h1, Nat.mul_mod, hm]; simp

/-! ## The test at a label -/

theorem testR_good (hNorm : S9NormaliseStatement) (T : Strip ι) (hn : Odd T.len)
    (h5 : 5 ≤ T.len) (d : Bool) {r : ι} (hr : r ∈ T.α) (hb : T.bitR r = true) :
    (T.testR d r).Good ∧ ¬ (T.testR d r).Conflict := by
  have hrA : r ∈ dirRow d T.α := mem_dirRow.mpr hr
  have hrB : r ∈ T.β := T.mem_β_iff.mpr hr
  have pA := (cons_labelsAfter_perm hrA).trans (dirRow_perm d T.α)
  have pB := (cons_labelsAfter_perm hrB).trans T.perm.symm
  have nA : (r :: labelsAfter (dirRow d T.α) r).Nodup := pA.nodup_iff.mpr T.nodup
  have nB : (r :: labelsAfter T.β r).Nodup := pB.nodup_iff.mpr T.nodup
  have lA : (labelsAfter (dirRow d T.α) r).length + 1 = T.len := by
    rw [← T.length_α, ← pA.length_eq]; rfl
  have lB : (labelsAfter T.β r).length + 1 = T.len := by
    rw [← T.length_α, ← pB.length_eq]; rfl
  have hn' := Nat.odd_iff.mp hn
  have eA : labelsAfter (dirRow d T.α) r ≠ [] := by
    intro h; rw [h] at lA; simp at lA; omega
  have eB : labelsAfter T.β r ≠ [] := by
    intro h; rw [h] at lB; simp at lB; omega
  have hones : (T.testR d r).ones = [.u ((labelsAfter (dirRow d T.α) r).head eA),
      .v ((labelsAfter T.β r).head eB), .v ((labelsAfter T.β r).getLast eB)] := by
    have h0 : endPair TV.v ([] : List ι) false false = [] := rfl
    simp [TestGraph.ones, TestGraph.ends, Strip.testR, endPair_eq _ eA, endPair_eq _ eB, h0]
  refine ⟨{ nodup := (List.nodup_cons.mp nA).2
            perm := ?_
            two := ?_
            E_ne := eB
            F_nil := fun _ ↦ rfl
            F_ne := fun h ↦ by simp [Strip.testR] at h
            a_true := rfl
            oddA := ?_
            evenE := ?_
            oddF := fun h ↦ by simp [Strip.testR] at h
            oddT := ?_
            ones_length := by rw [hones]; simp [Strip.testR] }, ?_⟩
  · simpa [Strip.testR] using List.Perm.cons_inv (pB.trans pA.symm)
  · simp only [Strip.testR]; omega
  · simp only [Strip.testR, Bool.toNat_true, Bool.toNat_false]
    exact Nat.odd_iff.mpr (by omega)
  · simp only [Strip.testR, Bool.toNat_true]
    exact Nat.even_iff.mpr (by omega)
  · refine Nat.odd_iff.mpr ?_
    rw [card_t_mod _ (T.testR d r).t (fun i ↦ (labelsAfter (dirRow d T.α) r).idxOf i + 1 + (T.bitR i).toNat)
      fun _ ↦ rfl, Finset.sum_add_distrib]
    change (∑ i ∈ (labelsAfter (dirRow d T.α) r).toFinset, _ +
      ∑ i ∈ (labelsAfter (dirRow d T.α) r).toFinset, _) % 2 = 1
    have h1 := (half_mod (sum_ranks (List.nodup_cons.mp nA).2) (T.len / 2)).1 (by omega)
    have h2 := sum_cons nA (s := T.labels) (List.toFinset_eq_of_perm _ _ pA)
      fun i ↦ (T.bitR i).toNat
    have h3 := sum_bitR hNorm T hn
    rw [hb, Bool.toNat_true] at h2
    omega
  · have := head_ne_getLast (List.nodup_cons.mp nB).2 eB (by omega)
    rw [TestGraph.Conflict, hones]
    simpa using this

/-! ## The test at an edge -/

theorem testE_good (hBit : S9BreakBitStatement) (hNorm : S9NormaliseStatement) (T : Strip ι)
    (hn : Odd T.len) (h5 : 5 ≤ T.len) {x : ι} (hx : x ∈ T.α)
    (hadj : ¬ T.BAdj x (cycNext T.α x)) :
    (T.testE x).Good ∧ ((T.testE x).Conflict ↔ (T.arcF x (cycNext T.α x)).length = 1 ∧
      T.bitR x = false ∧ T.bitR (cycNext T.α x) = false) := by
  have hA := labelsAfter_eq_cons hx (by rw [T.length_α]; omega)
  have pA := cons_labelsAfter_perm hx
  have pB := (cons_labelsAfter_perm (T.mem_β_iff.mpr hx)).trans T.perm.symm
  obtain ⟨y, hy⟩ : ∃ y, y = cycNext T.α x := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = (labelsAfter T.α x).tail := ⟨_, rfl⟩
  rw [← hy, ← hAd] at hA
  rw [← hy] at hadj ⊢
  rw [hA] at pA
  have nA : (x :: y :: A).Nodup := pA.nodup_iff.mpr T.nodup
  have hyα : y ∈ T.α := pA.mem_iff.mp (by simp)
  have hxy : x ≠ y := by rintro rfl; simp at nA
  obtain ⟨eE, eF, hL, -, -, -, hE, hF⟩ := s9ArcStatement hBit ι T x y hn hx hyα hxy hadj
  have pEF : (T.arcE x y ++ T.arcF x y).Perm A := by
    have key : ∀ P S : List ι, (P ++ y :: S.reverse).Perm (y :: (P ++ S)) := fun P S ↦
      List.perm_middle.trans (((List.reverse_perm S).append_left P).cons y)
    have h1 := pB.trans pA.symm
    rcases hL with hL | hL
    · rw [hL] at h1
      exact (((key _ _).symm.trans h1.cons_inv)).cons_inv
    · rw [hL] at h1
      exact List.perm_append_comm.trans ((key _ _).symm.trans h1.cons_inv).cons_inv
  have nA2 : (y :: A).Nodup := (List.nodup_cons.mp nA).2
  have nA3 : A.Nodup := (List.nodup_cons.mp nA2).2
  have nEF := pEF.nodup_iff.mpr nA3
  obtain ⟨nE, nF, dEF⟩ := List.nodup_append.mp nEF
  have lA : A.length + 2 = T.len := by rw [← T.length_α, ← pA.length_eq]; rfl
  have hn' := Nat.odd_iff.mp hn
  have hE' := Nat.even_iff.mp hE
  have hF' := Nat.odd_iff.mp hF
  have hΘ : T.testE x =
      { A := A, E := T.arcE x y, F := T.arcF x y
        t := fun i ↦ decide (Odd (A.idxOf i + 1 + (T.bitR i).toNat +
          if i ∈ T.arcF x y then 1 else 0))
        hasZ := true, a := true, a' := true, e := T.bitR x, e' := T.bitR y
        f := !T.bitR x, f' := !T.bitR y } := by
    rw [hAd, hy]; rfl
  have hends : (T.testE x).ends = [(.v ((T.arcE x y).head eE), T.bitR x),
      (.v ((T.arcE x y).getLast eE), T.bitR y), (.v ((T.arcF x y).head eF), !T.bitR x),
      (.v ((T.arcF x y).getLast eF), !T.bitR y)] := by
    rw [hΘ]
    simp [TestGraph.ends, endPair_eq _ eE, endPair_eq _ eF]
  have posE := List.length_pos_iff.mpr eE
  have posF := List.length_pos_iff.mpr eF
  have hT : ((T.testE x).A.toFinset.filter fun i ↦ (T.testE x).t i = true).card % 2 = 1 := by
    rw [card_t_mod _ _ (fun i ↦ A.idxOf i + 1 + (T.bitR i).toNat +
      if i ∈ T.arcF x y then 1 else 0) fun i ↦ by rw [hΘ], show (T.testE x).A = A by rw [hΘ],
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_mem nF fun i hi ↦ pEF.mem_iff.mp (List.mem_append_right _ hi)]
    have h1 := (half_mod (sum_ranks nA3) (T.len / 2)).2 (by omega)
    have h2 := sum_cons nA (s := T.labels) (List.toFinset_eq_of_perm _ _ pA)
      fun i ↦ (T.bitR i).toNat
    have h2' := sum_cons nA2 rfl fun i ↦ (T.bitR i).toNat
    have h3 := sum_bitR hNorm T hn
    omega
  refine ⟨{ nodup := by rw [hΘ]; exact nA3
            perm := by rw [hΘ]; exact pEF
            two := by rw [hΘ]; change 2 ≤ A.length; omega
            E_ne := by rw [hΘ]; exact eE
            F_nil := fun h ↦ by rw [hΘ] at h; simp at h
            F_ne := fun _ ↦ by rw [hΘ]; exact ⟨eF, by change 3 ≤ A.length; omega⟩
            a_true := by rw [hΘ]
            oddA := by
              rw [hΘ]; change Odd (A.length + 1 + 1); exact Nat.odd_iff.mpr (by omega)
            evenE := by rw [hΘ]; exact hE
            oddF := fun _ ↦ by
              rw [hΘ]; refine Nat.odd_iff.mpr ?_
              change ((T.arcF x y).length + (!T.bitR x).toNat + (!T.bitR y).toNat) % 2 = 1
              cases hbx : T.bitR x <;> cases hby : T.bitR y <;> simp [hbx, hby] at hF' ⊢ <;>
                omega
            oddT := Nat.odd_iff.mpr hT
            ones_length := by
              rw [TestGraph.ones, hends, hΘ]
              cases hbx : T.bitR x <;> cases hby : T.bitR y <;> simp }, ?_⟩
  · rw [TestGraph.Conflict, TestGraph.ones, hends]
    have d1 := dEF _ (List.head_mem eE) _ (List.getLast_mem eF)
    have d2 := dEF _ (List.getLast_mem eE) _ (List.head_mem eF)
    cases hbx : T.bitR x <;> cases hby : T.bitR y <;> simp [hbx, hby] at hE' hF' ⊢
    · constructor
      · intro h
        by_contra h1
        exact head_ne_getLast nF eF (by omega) h
      · exact head_eq_getLast eF
    · exact d2
    · exact d1
    · exact head_ne_getLast nE eE (by omega)

/-- **(57)**, **(60)**, **(61)**. -/
theorem s9TestGoodStatement (hBit : S9BreakBitStatement) (hNorm : S9NormaliseStatement) :
    S9TestGoodStatement := by
  intro ι _ T hn h5
  exact ⟨fun d r hr hb ↦ testR_good hNorm T hn h5 d hr hb,
    fun x hx hadj ↦ testE_good hBit hNorm T hn h5 hx hadj⟩

/-! ## The number of vertices of `Θ - Q` -/

omit [DecidableEq ι] in
theorem mem_of_endPair {mk : ι → TV ι} {l : List ι} {g g' : Bool} {p : TV ι × Bool}
    (h : p ∈ endPair mk l g g') : ∃ i ∈ l, p.1 = mk i := by
  by_cases hl : l = []
  · subst hl; simp [endPair] at h
  · rw [endPair_eq mk hl] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨_, List.head_mem hl, rfl⟩
    · exact ⟨_, List.getLast_mem hl, rfl⟩

theorem Q_subset {Θ : TestGraph ι} (h : Θ.Valid) : Θ.Q ⊆ Θ.verts := by
  intro a ha
  simp only [TestGraph.Q, TestGraph.ones, List.mem_toFinset, List.mem_map, List.mem_filter] at ha
  obtain ⟨p, ⟨hp, -⟩, rfl⟩ := ha
  have hEF := fun i ↦ h.perm.mem_iff (a := i)
  simp only [List.mem_append] at hEF
  simp only [TestGraph.ends, List.mem_append] at hp
  simp only [TestGraph.verts, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
  rcases hp with (hp | hp) | hp
  · split_ifs at hp with hz
    · simp at hp
    · obtain ⟨i, hi, e⟩ := mem_of_endPair hp
      exact Or.inl (Or.inl (Or.inl ⟨i, hi, e.symm⟩))
  · obtain ⟨i, hi, e⟩ := mem_of_endPair hp
    exact Or.inl (Or.inl (Or.inr ⟨i, (hEF i).mp (Or.inl hi), e.symm⟩))
  · obtain ⟨i, hi, e⟩ := mem_of_endPair hp
    exact Or.inl (Or.inl (Or.inr ⟨i, (hEF i).mp (Or.inr hi), e.symm⟩))

theorem card_verts {Θ : TestGraph ι} (h : Θ.Valid) :
    Θ.verts.card = 2 * Θ.A.length + (Θ.A.toFinset.filter fun i ↦ Θ.t i = true).card +
      if Θ.hasZ then 1 else 0 := by
  have hA := toFinset_card_of_nodup' h.nodup
  rw [TestGraph.verts, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_image_of_injective _ fun _ _ e ↦ TV.u.inj e,
    Finset.card_image_of_injective _ fun _ _ e ↦ TV.v.inj e,
    Finset.card_image_of_injective _ fun _ _ e ↦ TV.w.inj e, hA]
  · split_ifs <;> simp <;> omega
  all_goals
    rw [Finset.disjoint_left]
    intro a h1 h2
    try split_ifs at h2
    all_goals cases a <;> simp at h1 h2

/-- The parity of `Θ - Q`. -/
theorem s9EvenStatement : S9EvenStatement := by
  intro ι _ Θ h hc
  have hQ : Θ.Q.card = if Θ.hasZ then 2 else 3 := by
    rw [← h.ones_length]
    exact List.toFinset_card_of_nodup (not_not.mp hc)
  refine ⟨Q_subset h.toValid, hQ, Nat.even_iff.mpr ?_⟩
  have h1 := card_verts h.toValid
  have h2 := Finset.card_sdiff_add_card_eq_card (Q_subset h.toValid)
  have h3 := Nat.odd_iff.mp h.oddT
  split_ifs at h1 hQ <;> omega

end S9Arc
end SignedPermutationSnarks
end GraphPuzzles
