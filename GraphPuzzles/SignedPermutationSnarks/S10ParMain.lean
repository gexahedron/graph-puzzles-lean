module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements

@[expose] public section

/-!
# Signed permutation snarks: the parity count of Section 10

`s10ParityStatement`: if `K` has two `A`-runs and `κ` gives bits for `I = L_A = L_B`, then the
`A`-runs are odd and `κ` is constant on `I` (Lemma 10.2 (d), with the equations (74) and (75)).
All counts are made in `ZMod 2`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Par

/-! ## Sums modulo 2 -/

/-- An alternating sequence of even length `2q` has the sum `q`. -/
theorem sum_alt (g : ℕ → ZMod 2) (q : ℕ) (h : ∀ j, j + 1 < 2 * q → g (j + 1) = g j + 1) :
    ∑ j ∈ Finset.range (2 * q), g j = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih fun j hj ↦ h j (by omega), h (2 * q) (by omega)]
    push_cast
    generalize g (2 * q) = a
    generalize (q : ZMod 2) = b
    revert a b
    decide

/-- The sum of `2q` consecutive integers. -/
theorem sum_even (p q : ℕ) : ∑ j ∈ Finset.range (2 * q), ((p + j : ℕ) : ZMod 2) = q :=
  sum_alt _ q fun j _ ↦ by push_cast; ring

/-- The sum of `2q + 1` consecutive integers of which the first is `p`. -/
theorem sum_odd (p q : ℕ) :
    ∑ j ∈ Finset.range (2 * q + 1), ((p + j : ℕ) : ZMod 2) = q + p := by
  rw [Finset.sum_range_succ, sum_even]
  have h2 : (2 : ZMod 2) = 0 := by decide
  push_cast
  rw [h2]
  ring

theorem toNat_odd (k : ℕ) : ((decide (Odd k)).toNat : ZMod 2) = k := by
  by_cases h : Odd k
  · simp [h, (ZMod.natCast_eq_one_iff_odd).2 h]
  · simp [h, (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)]

/-! ## Sums over runs -/

section Lists

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem getD_eq (l : List ι) (d : ι) {j : ℕ} (h : j < l.length) : l.getD j d = l[j] := by
  simp [List.getD, List.getElem?_eq_getElem h]

/-- A sum over the labels at the positions `p, …, p + ℓ - 1`. -/
theorem sum_block {M : Type} [AddCommMonoid M] {l : List ι} (hl : l.Nodup) (f : ι → M) (d : ι)
    {p ℓ : ℕ} (hp : p + ℓ ≤ l.length) :
    ∑ i ∈ l.toFinset.filter (fun i ↦ p ≤ l.idxOf i ∧ l.idxOf i < p + ℓ), f i =
      ∑ j ∈ Finset.range ℓ, f (l.getD (p + j) d) := by
  symm
  refine Finset.sum_nbij' (fun j ↦ l.getD (p + j) d) (fun i ↦ l.idxOf i - p) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have hj := Finset.mem_range.1 hj
    have h : p + j < l.length := by omega
    simp only [getD_eq _ _ h, Finset.mem_filter, List.mem_toFinset, List.getElem_mem,
      List.Nodup.idxOf_getElem hl, true_and]
    omega
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    have hj := Finset.mem_range.1 hj
    have h : p + j < l.length := by omega
    simp only [getD_eq _ _ h, List.Nodup.idxOf_getElem hl]
    omega
  · intro i hi
    simp only [Finset.mem_filter, List.mem_toFinset] at hi
    have h := List.idxOf_lt_length_iff.2 hi.1
    simp only [show p + (l.idxOf i - p) = l.idxOf i by omega, getD_eq _ _ h,
      List.getElem_idxOf]
  · intro j _
    rfl

theorem sum_oneRun {M : Type} [AddCommMonoid M] {l : List ι} (hl : l.Nodup) (f : ι → M) (d : ι)
    {mk : ι → TV ι} {K : Finset (TV ι)} {p ℓ : ℕ} (h : TestGraph.OneRun mk l K p ℓ) :
    ∑ i ∈ l.toFinset.filter (fun i ↦ mk i ∈ K), f i =
      ∑ j ∈ Finset.range ℓ, f (l.getD (p + j) d) := by
  rw [← sum_block hl f d h.2.1]
  refine Finset.sum_congr (Finset.filter_congr fun i hi ↦ ?_) fun _ _ ↦ rfl
  exact h.2.2 _ i (List.getElem?_idxOf (List.mem_toFinset.1 hi))

theorem sum_twoRuns {M : Type} [AddCommMonoid M] {l : List ι} (hl : l.Nodup) (f : ι → M) (d : ι)
    {mk : ι → TV ι} {K : Finset (TV ι)} {p ℓ p' ℓ' : ℕ}
    (h : TestGraph.TwoRuns mk l K p ℓ p' ℓ') :
    ∑ i ∈ l.toFinset.filter (fun i ↦ mk i ∈ K), f i =
      ∑ j ∈ Finset.range ℓ, f (l.getD (p + j) d) +
        ∑ j ∈ Finset.range ℓ', f (l.getD (p' + j) d) := by
  obtain ⟨_, h2, _, h4, h5⟩ := h
  rw [← sum_block hl f d (show p + ℓ ≤ l.length by omega), ← sum_block hl f d h4,
    ← Finset.sum_union]
  · rw [← Finset.filter_or]
    refine Finset.sum_congr (Finset.filter_congr fun i hi ↦ ?_) fun _ _ ↦ rfl
    exact h5 _ i (List.getElem?_idxOf (List.mem_toFinset.1 hi))
  · rw [Finset.disjoint_filter]
    intro i _ h
    omega

/-! ## Consecutive labels of a row -/

omit [DecidableEq ι] in
theorem infix_getD {l : List ι} {j : ℕ} (h : j + 1 < l.length) (d : ι) :
    [l.getD j d, l.getD (j + 1) d] <:+: l := by
  refine ⟨l.take j, l.drop (j + 2), ?_⟩
  rw [getD_eq _ _ h, getD_eq _ _ (show j < l.length by omega)]
  conv_rhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons (show j < l.length by omega),
    List.drop_eq_getElem_cons h]
  simp

theorem cycAdj_of_infix {l : List ι} (hl : l.Nodup) {i i' : ι} (h : [i, i'] <:+: l) :
    Strip.CycAdj l i i' := by
  obtain ⟨s, t, rfl⟩ := h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hl ⊢
  have hd := List.nodup_append.1 hl
  have h1 : i ∉ s := fun h ↦ hd.2.2 i h i (by simp) rfl
  have h2 : i' ∉ s := fun h ↦ hd.2.2 i' h i' (by simp) rfl
  have h3 : i ≠ i' := by
    have := hd.2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.1
  refine ⟨by simp, by simp, h3, Or.inl ?_⟩
  rw [List.idxOf_append_of_notMem h1, List.idxOf_append_of_notMem h2, List.idxOf_cons_self,
    List.idxOf_cons_ne _ h3, List.idxOf_cons_self]
  exact Nat.mod_eq_of_lt (by simp)

theorem cycAdj_rotate {l : List ι} (hl : l.Nodup) (k : ℕ) {i j : ι} :
    Strip.CycAdj (l.rotate k) i j ↔ Strip.CycAdj l i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate, Strip.cycAdj_rotate_one (List.nodup_rotate.2 hl), ih]

theorem cycAdj_labelsAfter {l : List ι} (hl : l.Nodup) {r i i' : ι}
    (h : [i, i'] <:+: labelsAfter l r) : Strip.CycAdj l i i' :=
  (cycAdj_rotate hl _).1 (cycAdj_of_infix (List.nodup_rotate.2 hl)
    (h.trans (List.tail_suffix _).isInfix))

theorem cycNext_mem_ne {l : List ι} (hl : l.Nodup) (h2 : 2 ≤ l.length) {x : ι} (hx : x ∈ l) :
    cycNext l x ∈ l ∧ x ≠ cycNext l x := by
  have h0 := List.idxOf_lt_length_iff.2 hx
  have h : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  unfold cycNext
  rw [getD_eq _ _ h]
  refine ⟨List.getElem_mem _, fun he ↦ ?_⟩
  have h3 := congrArg l.idxOf he
  rw [List.Nodup.idxOf_getElem hl] at h3
  rcases Nat.lt_or_ge (l.idxOf x + 1) l.length with h4 | h4
  · rw [Nat.mod_eq_of_lt h4] at h3
    omega
  · rw [show l.idxOf x + 1 = l.length by omega, Nat.mod_self] at h3
    omega

end Lists

/-! ## The rows and the bits of a test -/

section Tests

variable {ι : Type} [DecidableEq ι]

/-- What the count needs from a test: (56), (59) for labels outside `F`, and consecutive labels of
`A` and `E` are neighbours in the display. -/
theorem test_facts (harc : S9ArcStatement) {T : Strip ι} {Θ : TestGraph ι} (ho : Odd T.len)
    (h5 : 5 ≤ T.len) (h : T.S10Test Θ) :
    (∀ i, i ∉ Θ.F → ((Θ.t i).toNat : ZMod 2) = (Θ.A.idxOf i : ZMod 2) + 1 + (T.bitR i).toNat) ∧
    (∀ i i', [i, i'] <:+: Θ.A → T.AAdj i i') ∧ ∀ i i', [i, i'] <:+: Θ.E → T.BAdj i i' := by
  rcases h with ⟨d, r, _, _, rfl⟩ | ⟨x, hx, hb, rfl⟩
  · refine ⟨fun i _ ↦ ?_, fun i i' h ↦ ?_, fun i i' h ↦ cycAdj_labelsAfter T.nodup_β h⟩
    · simp only [Strip.testR, toNat_odd]
      push_cast
      ring
    · cases d
      · exact (Strip.cycAdj_reverse T.nodup).1
          (cycAdj_labelsAfter (List.nodup_reverse.2 T.nodup) h)
      · exact cycAdj_labelsAfter T.nodup h
  · obtain ⟨hy, hne⟩ := cycNext_mem_ne T.nodup (show 2 ≤ T.α.length from by
      have : T.len = T.α.length := rfl
      omega) hx
    obtain ⟨_, _, hrow, _⟩ := harc ι T x _ ho hx hy hne hb
    refine ⟨fun i hi ↦ ?_, fun i i' h ↦ ?_, fun i i' h ↦ ?_⟩
    · have hi : i ∉ T.arcF x (cycNext T.α x) := hi
      simp only [Strip.testE, toNat_odd, hi, ↓reduceIte]
      push_cast
      ring
    · exact cycAdj_labelsAfter T.nodup (h.trans (List.tail_suffix _).isInfix)
    · have h : [i, i'] <:+: T.arcE x (cycNext T.α x) := h
      rcases hrow with hr | hr
      · refine cycAdj_labelsAfter (r := x) T.nodup_β ?_
        rw [hr]
        exact h.trans (List.prefix_append _ _).isInfix
      · refine Strip.BAdj.symm (cycAdj_labelsAfter (r := x) T.nodup_β ?_)
        rw [hr]
        have h' : [i', i] <:+: (T.arcE x (cycNext T.α x)).reverse := by
          simpa using List.reverse_infix.2 h
        exact h'.trans ((List.suffix_cons _ _).trans (List.suffix_append _ _)).isInfix

/-- `|K| = 2 |I| + ∑ t_i` for a set `K` without `z` that consists of whole spoke paths. -/
theorem card_K {Θ : TestGraph ι} {K : Finset (TV ι)} (hK : K ⊆ Θ.verts) (hz : TV.z ∉ K)
    (hf : Θ.FullSpokes K) :
    K.card = 2 * (Θ.S10LB K).card + ∑ i ∈ Θ.S10LB K, (Θ.t i).toNat := by
  have hc : ∑ i ∈ Θ.S10LB K, (Θ.t i).toNat = ((Θ.S10LB K).filter fun i ↦ Θ.t i = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by cases Θ.t i <;> rfl
  have hKe : K = ((Θ.S10LB K).image TV.u ∪ (Θ.S10LB K).image TV.v) ∪
      ((Θ.S10LB K).filter fun i ↦ Θ.t i = true).image TV.w := by
    ext y
    have hy : y ∈ K → y ∈ Θ.verts := fun h ↦ hK h
    cases y with
    | u i =>
      simp only [TestGraph.verts, TestGraph.S10LB, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, List.mem_toFinset] at hy ⊢
      constructor
      · intro h
        have hi : i ∈ Θ.A := by
          have := hy h
          split_ifs at this <;> simpa using this
        simpa using ⟨hi, (hf i hi).1.1 h⟩
      · intro h
        have h : i ∈ Θ.A ∧ TV.v i ∈ K := by simpa using h
        exact (hf i h.1).1.2 h.2
    | v i =>
      simp only [TestGraph.verts, TestGraph.S10LB, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, List.mem_toFinset] at hy ⊢
      constructor
      · intro h
        have hi : i ∈ Θ.A := by
          have := hy h
          split_ifs at this <;> simpa using this
        simpa using ⟨hi, h⟩
      · intro h
        have h : i ∈ Θ.A ∧ TV.v i ∈ K := by simpa using h
        exact h.2
    | w i =>
      simp only [TestGraph.verts, TestGraph.S10LB, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, List.mem_toFinset] at hy ⊢
      constructor
      · intro h
        have hi : i ∈ Θ.A ∧ Θ.t i = true := by
          have := hy h
          split_ifs at this <;> simpa using this
        simpa using ⟨⟨hi.1, (hf i hi.1).1.1 (((hf i hi.1).2 hi.2).1 h)⟩, hi.2⟩
      · intro h
        have h : (i ∈ Θ.A ∧ TV.v i ∈ K) ∧ Θ.t i = true := by simpa using h
        exact ((hf i h.1.1).2 h.2).2 ((hf i h.1.1).1.2 h.1.2)
    | z => simp [hz]
  have h1 : Disjoint ((Θ.S10LB K).image TV.u) ((Θ.S10LB K).image TV.v) := by
    simp [Finset.disjoint_left]
  have h2 : Disjoint ((Θ.S10LB K).image TV.u ∪ (Θ.S10LB K).image TV.v)
      (((Θ.S10LB K).filter fun i ↦ Θ.t i = true).image TV.w) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy'
    simp at hy
  have hu : Function.Injective (TV.u : ι → TV ι) := fun _ _ h ↦ TV.u.inj h
  have hv : Function.Injective (TV.v : ι → TV ι) := fun _ _ h ↦ TV.v.inj h
  have hw : Function.Injective (TV.w : ι → TV ι) := fun _ _ h ↦ TV.w.inj h
  rw [hc]
  conv_lhs => rw [hKe]
  rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    Finset.card_image_of_injective _ hu, Finset.card_image_of_injective _ hv,
    Finset.card_image_of_injective _ hw]
  ring

omit [DecidableEq ι] in
/-- A function that does not change between consecutive labels is constant on a block. -/
theorem const_block {β : Type} {l : List ι} {p ℓ : ℕ} (d : ι) (κ : ι → β)
    (h : ∀ j, j + 1 < ℓ → κ (l.getD (p + j) d) = κ (l.getD (p + j + 1) d)) :
    ∀ j < ℓ, κ (l.getD (p + j) d) = κ (l.getD p d) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih => intro hj; rw [← ih (by omega), h j hj, Nat.add_assoc]

end Tests

theorem bits_step : ∀ a b c d : Bool, (a = b ↔ c ≠ d) →
    ((b.toNat : ZMod 2) + d.toNat) = (a.toNat + c.toNat) + 1 := by
  decide

theorem bits_eq : ∀ c d : Bool, (c.toNat : ZMod 2) = d.toNat → c = d := by
  decide

/-! ## The theorem -/

/-- The parity count of Proposition 10.3 and of Lemma 10.6, Case 3 (ii). -/
theorem s10ParityStatement (harc : S9ArcStatement) (harcs : S10ArcsStatement) :
    S10ParityStatement := by
  intro ι _ T Θ S K κ p ℓ p' ℓ' k m hF hz hAA hκ
  obtain ⟨hA, hpar, hE, hm, hNF, hfull⟩ := hAA
  obtain ⟨ht, hadjA, hadjB⟩ := test_facts harc hF.odd hF.five hF.test
  have hV := hF.good.toValid
  have hEFA := hV.perm
  have hEn : Θ.E.Nodup := (List.nodup_append.1 (hEFA.nodup_iff.2 hV.nodup)).1
  have hp := harcs ι T Θ S K hF hz
  obtain ⟨hpo, hpo'⟩ := hp.2.2.2 p ℓ p' ℓ' hA hpar
  -- a default label
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hV.E_ne
  -- `I` on the path `A` and on the path `E`
  have hIA : Θ.S10LB K = Θ.A.toFinset.filter fun i ↦ TV.u i ∈ K :=
    Finset.filter_congr fun i hi ↦ (hfull i (List.mem_toFinset.1 hi)).1.symm
  have hIE : Θ.S10LB K = Θ.E.toFinset.filter fun i ↦ TV.v i ∈ K := by
    ext i
    simp only [TestGraph.S10LB, Finset.mem_filter, List.mem_toFinset, ← hEFA.mem_iff,
      List.mem_append]
    exact ⟨fun h ↦ ⟨h.1.resolve_right fun hi ↦ hNF i hi h.2, h.2⟩, fun h ↦ ⟨Or.inl h.1, h.2⟩⟩
  have sA := fun (f : ι → ZMod 2) ↦ sum_twoRuns hV.nodup f d hA
  have sE := fun (f : ι → ZMod 2) ↦ sum_oneRun hEn f d hE
  rw [← hIA] at sA
  rw [← hIE] at sE
  have cA : (Θ.S10LB K).card = ℓ + ℓ' := by
    have := sum_twoRuns hV.nodup (fun _ ↦ 1) d hA
    rw [← hIA] at this
    simpa using this
  have cE : (Θ.S10LB K).card = m := by
    have := sum_oneRun hEn (fun _ ↦ 1) d hE
    rw [← hIE] at this
    simpa using this
  obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := hA
  obtain ⟨_, hm2, hm3⟩ := hE
  -- membership of the positions
  have memA : ∀ j, (p ≤ j ∧ j < p + ℓ) ∨ (p' ≤ j ∧ j < p' + ℓ') → Θ.A.getD j d ∈ Θ.S10LB K := by
    intro j hj
    have hjl : j < Θ.A.length := by omega
    rw [hIA, getD_eq _ _ hjl]
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem _),
      (hl5 j _ (List.getElem?_eq_getElem hjl)).2 hj⟩
  have memE : ∀ j, k ≤ j ∧ j < k + m → Θ.E.getD j d ∈ Θ.S10LB K := by
    intro j hj
    have hjl : j < Θ.E.length := by omega
    rw [hIE, getD_eq _ _ hjl]
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem _),
      (hm3 j _ (List.getElem?_eq_getElem hjl)).2 hj⟩
  -- `κ` is constant on the `A`-runs
  have c1 := const_block (l := Θ.A) (p := p) (ℓ := ℓ) d κ fun j hj ↦
    (hκ _ (memA (p + j) (by omega)) _ (memA (p + j + 1) (by omega))).1
      (hadjA _ _ (infix_getD (by omega) d))
  have c2 := const_block (l := Θ.A) (p := p') (ℓ := ℓ') d κ fun j hj ↦
    (hκ _ (memA (p' + j) (by omega)) _ (memA (p' + j + 1) (by omega))).1
      (hadjA _ _ (infix_getD (by omega) d))
  -- the three sums
  obtain ⟨q, hq⟩ := hm
  have hq : m = 2 * q := by omega
  have sRκ : ∑ i ∈ Θ.S10LB K, (((T.bitR i).toNat : ZMod 2) + (κ i).toNat) = q := by
    rw [sE, hq]
    refine sum_alt _ q fun j hj ↦ bits_step _ _ _ _ ?_
    exact (hκ _ (memE (k + j) (by omega)) _ (memE (k + (j + 1)) (by omega))).2
      (hadjB _ _ (infix_getD (by omega) d))
  have sκ : ∑ i ∈ Θ.S10LB K, ((κ i).toNat : ZMod 2) =
      ℓ * (κ (Θ.A.getD p d)).toNat + ℓ' * (κ (Θ.A.getD p' d)).toNat := by
    rw [sA, Finset.sum_congr rfl fun j hj ↦ by rw [c1 j (Finset.mem_range.1 hj)],
      Finset.sum_congr (s₁ := Finset.range ℓ') rfl fun j hj ↦ by
        rw [c2 j (Finset.mem_range.1 hj)]]
    simp
  have sP : ∑ i ∈ Θ.S10LB K, (Θ.A.idxOf i : ZMod 2) =
      ∑ j ∈ Finset.range ℓ, ((p + j : ℕ) : ZMod 2) +
        ∑ j ∈ Finset.range ℓ', ((p' + j : ℕ) : ZMod 2) := by
    rw [sA]
    congr 1 <;> refine Finset.sum_congr rfl fun j hj ↦ ?_ <;> have hj := Finset.mem_range.1 hj
    · rw [getD_eq _ _ (show p + j < Θ.A.length by omega),
        List.Nodup.idxOf_getElem hV.nodup]
    · rw [getD_eq _ _ (show p' + j < Θ.A.length by omega),
        List.Nodup.idxOf_getElem hV.nodup]
  have h2 : (2 : ZMod 2) = 0 := by decide
  -- (75)
  have sT : (1 : ZMod 2) = ∑ i ∈ Θ.S10LB K, (Θ.A.idxOf i : ZMod 2) +
      ∑ i ∈ Θ.S10LB K, ((T.bitR i).toNat : ZMod 2) := by
    have h1 := (ZMod.natCast_eq_one_iff_odd).2 hF.bar.odd
    rw [card_K (hF.bar.comp.2.1.trans Finset.sdiff_subset) hz hfull] at h1
    push_cast at h1
    rw [h2, zero_mul, zero_add] at h1
    have h3 : ∑ i ∈ Θ.S10LB K, ((Θ.t i).toNat : ZMod 2) =
        ∑ i ∈ Θ.S10LB K, ((Θ.A.idxOf i : ZMod 2) + 1 + (T.bitR i).toNat) :=
      Finset.sum_congr rfl fun i hi ↦ ht i fun hiF ↦ hNF i hiF (Finset.mem_filter.1 hi).2
    rw [← h1, h3, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [cE, hq, h2]
  rw [Finset.sum_add_distrib, sκ] at sRκ
  rw [sP] at sT
  rcases Nat.even_or_odd' ℓ with ⟨a, ha | ha⟩
  · -- even runs
    exfalso
    obtain ⟨b, hb⟩ := hpar.1 ⟨a, by omega⟩
    have hb : ℓ' = 2 * b := by omega
    have hqab : q = a + b := by omega
    rw [ha, hb, sum_even, sum_even] at sT
    rw [ha, hb, hqab] at sRκ
    push_cast at sRκ
    rw [h2, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at sRκ
    rw [sRκ] at sT
    generalize (a : ZMod 2) = a at sT
    generalize (b : ZMod 2) = b at sT
    revert a b
    decide
  · -- odd runs
    have hlo : Odd ℓ := ⟨a, ha⟩
    have hlo' : Odd ℓ' := by
      rw [← Nat.not_even_iff_odd, ← hpar, Nat.not_even_iff_odd]
      exact hlo
    refine ⟨hlo, ?_⟩
    obtain ⟨b, hb⟩ := hlo'
    have hqab : q = a + b + 1 := by omega
    have hp'o : Odd p' := by
      obtain ⟨x, hx⟩ := hpo
      obtain ⟨y, hy⟩ := hpo'
      exact ⟨x + a + y + 1, by omega⟩
    rw [ha, hb, sum_odd, sum_odd, (ZMod.natCast_eq_one_iff_odd).2 hpo,
      (ZMod.natCast_eq_one_iff_odd).2 hp'o] at sT
    rw [ha, hb, hqab] at sRκ
    push_cast at sRκ
    rw [h2, zero_mul, zero_mul, zero_add, one_mul, one_mul] at sRκ
    have hg : κ (Θ.A.getD p d) = κ (Θ.A.getD p' d) := by
      apply bits_eq
      generalize ∑ i ∈ Θ.S10LB K, ((T.bitR i).toNat : ZMod 2) = r at sT sRκ
      generalize ((κ (Θ.A.getD p d)).toNat : ZMod 2) = g at sRκ ⊢
      generalize ((κ (Θ.A.getD p' d)).toNat : ZMod 2) = g' at sRκ ⊢
      generalize (a : ZMod 2) = a at sT sRκ
      generalize (b : ZMod 2) = b at sT sRκ
      revert a b r g g'
      decide
    have hall : ∀ i ∈ Θ.S10LB K, κ i = κ (Θ.A.getD p d) := by
      intro i hi
      rw [hIA] at hi
      obtain ⟨hiA, hiK⟩ := Finset.mem_filter.1 hi
      have hiA := List.mem_toFinset.1 hiA
      have hlt := List.idxOf_lt_length_iff.2 hiA
      have hi' : Θ.A.getD (Θ.A.idxOf i) d = i := by
        rw [getD_eq _ _ hlt, List.getElem_idxOf]
      rcases (hl5 _ i (List.getElem?_idxOf hiA)).1 hiK with h | h
      · have := c1 (Θ.A.idxOf i - p) (by omega)
        rwa [show p + (Θ.A.idxOf i - p) = Θ.A.idxOf i by omega, hi'] at this
      · have := c2 (Θ.A.idxOf i - p') (by omega)
        rw [show p' + (Θ.A.idxOf i - p') = Θ.A.idxOf i by omega, hi'] at this
        rw [this, hg]
    intro i hi j hj
    rw [hall i hi, hall j hj]

end S10Par
end SignedPermutationSnarks
end GraphPuzzles
