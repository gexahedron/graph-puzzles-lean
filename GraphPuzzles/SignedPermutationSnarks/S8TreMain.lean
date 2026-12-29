module

public import GraphPuzzles.SignedPermutationSnarks.S8Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Signed permutation snarks: Case 3 of the proof of Lemma 8.6

The display of `T|K` is exceptional. For the rows (45) (`eq:blk:pent`) with `j ≠ 0` both rims are
cut so that the labels outside `K` come first, and Lemma 7.4 (b) applies. The case `j = 0` is
reduced to `j = 2` by reversing both rows.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S8Tre

variable {ι : Type} [DecidableEq ι] {T : Strip ι}

/-! ## Tools -/

/-- Multiplying all ratios by a sign multiplies the second row of an extended quadruple. -/
theorem extends_scale {S S' : Strip ι} {a a' b b' : ZMod 5} (μ : ℤˣ) (h : S.Extends a a' b b')
    (hα : S'.α = S.α) (hβ : S'.β = S.β) (hρ : ∀ i ∈ S.α, S'.ρ i = μ * S.ρ i) :
    S'.Extends a a' (sg μ * b) (sg μ * b') := by
  obtain ⟨x, y, hc, rfl, rfl, rfl, rfl⟩ := h
  have hl : S'.len = S.len := by simp only [Strip.len, hα]
  have hμ : sg μ ≠ 0 := by
    rcases Int.units_eq_one_or μ with rfl | rfl <;> decide
  have hm : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
  refine ⟨x, fun k ↦ sg μ * y k, ⟨fun j hj ↦ hc.x_ne j (hl ▸ hj),
    fun k hk ↦ hm _ _ hμ (hc.y_ne k (hl ▸ hk)), fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    rfl, by rw [hl], rfl, by rw [hl]⟩
  · rw [hα] at hi
    have := hc.ratio i hi
    simp only [Strip.rkA, Strip.rkB, hα, hβ] at this ⊢
    rw [← mul_sub, this, hρ i hi, sg_mul, mul_assoc]
  · rw [hα] at hi
    have := hc.step i hi
    simpa only [Strip.rkA, hα] using this

/-- Multiplying all ratios by a sign gives a cut form of the same display. -/
theorem sameDisplay_scale (hMoves : S7MovesStatement) (T : Strip ι) (μ : ℤˣ) :
    T.SameDisplay (T.scaleRho μ) := by
  rcases Int.units_eq_one_or μ with rfl | rfl
  · exact .agree .refl ⟨rfl, rfl, fun i _ ↦ by simp [Strip.scaleRho]⟩
  · exact (hMoves ι T).2.2.2.1 _ rfl rfl fun i _ ↦ by simp [Strip.scaleRho]

/-- The number of labels of `K` of ratio `τ`, read from the second row. -/
theorem card_filter_eq {K : Finset ι} (hK : K ⊆ T.labels) (τ : ℤˣ) :
    (K.filter fun i ↦ T.ρ i = τ).card =
      ((T.restrict K).β.filter fun i ↦ T.ρ i = τ).length := by
  have hn : (T.restrict K).β.Nodup := (T.restrict K).perm.nodup_iff.mp (T.restrict K).nodup
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext i
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_filter, ← (T.restrict K).perm.mem_iff,
    Strip.mem_restrict_α, decide_eq_true_iff]
  exact ⟨fun h ↦ ⟨⟨T.mem_labels.mp (hK h.1), h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩

/-- The rows when a block at the first places is moved to the ends of both rows. -/
theorem cutAt_rows {U : Strip ι} {K : Finset ι} (h : U.IsBlockAt K 0 0) :
    (U.cutAt K.card K.card).α = (U.erase K).α ++ (U.restrict K).α ∧
      (U.cutAt K.card K.card).β = (U.erase K).β ++ (U.restrict K).β := by
  have h1 : K.card ≤ U.α.length := h.card_le
  have h2 : K.card ≤ U.β.length := U.perm.length_eq ▸ h1
  rw [h.erase_α, h.erase_β, h.restrict_α, h.restrict_β]
  simp only [Strip.cutAt, Strip.segA, Strip.segB, List.take_zero, List.nil_append, Nat.zero_add,
    List.drop_zero]
  exact ⟨List.rotate_eq_drop_append_take h1, List.rotate_eq_drop_append_take h2⟩

/-- The part `K` of a configuration lies in `V \ R`. -/
theorem subset_of_config {E R K : Finset ι} {𝓛 : Finset (Finset ι)} (h : T.IsConfig E R 𝓛 K) :
    K ⊆ T.labels \ R := by
  rw [← T.labels_erase]
  exact (h.regular.part.block K h.mem).subset

/-- `T|K` is the restriction of `T|(V \ R)`. -/
theorem restrict_erase {R K : Finset ι} (h : K ⊆ T.labels \ R) :
    (T.erase R).restrict K = T.restrict K :=
  T.restrict_restrict_of_subset h

/-! ## The case `j ≠ 0` -/

/-- Case 3 of the proof of Lemma 8.6 for the rows (45) (`eq:blk:pent`) with `j ≠ 0`. -/
theorem s8CaseThreeRotStatement (hSame : S7SameStatement) (hMoves : S7MovesStatement)
    (hPent : S7PentEvenStatement) (hCut : S8CutStatement) (hBits : S8BitsStatement)
    (hJumps : S8JumpsStatement) : S8CaseThreeRotStatement := by
  intro ι _ T E R K 𝓛 c j s hodd hE hcfg hα hβ hj h0 h1 h2 h3 h4
  obtain ⟨p, q, hpq⟩ := hcfg.regular.part.block K hcfg.mem
  obtain ⟨-, -, hlt, hpar, hrot⟩ := hBits ι T E R K 𝓛 p q hodd hE hcfg hpq
  obtain ⟨hsd, hblk, hag, -, -, -, -⟩ :=
    hCut ι T R K p q hodd hcfg.dodd hcfg.adapted hpq hlt
  have hJ := (hJumps ι _ _ _ _ hrot).1
  have hKR := subset_of_config hcfg
  have hK : K ⊆ T.labels := hKR.trans Finset.sdiff_subset
  -- the ratio `s` is `-λ`
  have hs : s = -s8Lam q := by
    rw [card_filter_eq hK, hβ] at hpar
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [List.filter_cons, List.filter_nil, h0, h1, h2, h3, h4, hne, decide_true,
        decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] at hpar
      have : Odd (q + 1) := hpar.mp (by decide)
      rw [s8Lam, this.neg_one_pow, neg_neg]
    · simp only [List.filter_cons, List.filter_nil, h0, h1, h2, h3, h4, hne, neg_neg, decide_true,
        decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] at hpar
      have : ¬ Odd (q + 1) := fun h ↦ absurd (hpar.mpr h) (by decide)
      rw [s8Lam, (Nat.not_odd_iff_even.mp this).neg_one_pow]
  generalize s8Lam q = lam at hs hrot hJ
  generalize T.cutOff R p q = U at hsd hblk hag hrot hJ
  subst hs
  obtain ⟨ra, rb⟩ := cutAt_rows hblk
  have hUlen : K.card ≤ U.len := hblk.card_le
  have hsd2 : U.SameDisplay (U.cutAt K.card K.card) := ((hMoves ι U).2.2.2.2 _ _ hUlen).2
  have hsd3 := sameDisplay_scale hMoves (U.cutAt K.card K.card) lam
  have hcl : ((U.cutAt K.card K.card).scaleRho lam).Closed 1 (-1) ↔ T.Closed 1 (-1) :=
    ((hSame ι _ _ hsd3).2.2.2.2.1.trans (hSame ι _ _ hsd2).2.2.2.2.1).trans
      (hSame ι _ _ hsd).2.2.2.2.1
  refine hcl.mp ?_
  -- the ratios of the new strip
  have hll : lam * lam = 1 := Int.units_mul_self lam
  have rK : ∀ i, i ∈ (T.restrict K).α →
      ((U.cutAt K.card K.card).scaleRho lam).ρ i = lam * -T.ρ i := by
    intro i hi
    have hiK : i ∈ K := (T.mem_restrict_α.mp hi).2
    have : U.rkB i < K.card := by simpa using hblk.rkB_lt hiK
    have e : U.ρ i = T.ρ i := hag.2.2 i hi
    simp only [Strip.scaleRho, Strip.cutAt, this, ↓reduceIte, e]
  have rC : ∀ i ∈ (U.erase K).α,
      ((U.cutAt K.card K.card).scaleRho lam).ρ i = lam * (U.erase K).ρ i := by
    intro i hi
    obtain ⟨hiU, hiK⟩ := U.mem_erase_α.mp hi
    have : ¬ U.rkB i < K.card := by
      have := (hblk.rkB_of_notMem hiU hiK).resolve_left (by omega)
      omega
    simp only [Strip.scaleRho, Strip.cutAt, this, ↓reduceIte, Strip.erase_ρ]
  have mem : ∀ a, a ∈ (T.restrict K).β → a ∈ (T.restrict K).α :=
    fun a h ↦ (T.restrict K).perm.mem_iff.mpr h
  rw [hβ] at mem
  have hAB : (U.erase K).α.toFinset = (U.erase K).β.toFinset :=
    List.toFinset_eq_of_perm _ _ (U.erase K).perm
  have hα' : ((U.cutAt K.card K.card).scaleRho lam).α =
      (U.erase K).α ++ [c 0, c 1, c 2, c 3, c 4] := by
    rw [← hα, ← hag.1]; exact ra
  have hβ' : ((U.cutAt K.card K.card).scaleRho lam).β =
      (U.erase K).β ++ [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j] := by
    rw [← hβ, ← hag.2.1]; exact rb
  -- the restriction to the labels outside `K`
  have hKno : ∀ i ∈ (U.restrict K).α, i ∉ (U.erase K).α := fun i hi hi' ↦
    (U.mem_erase_α.mp hi').2 (U.mem_restrict_α.mp hi).2
  have ea : (((U.cutAt K.card K.card).scaleRho lam).restrict (U.erase K).α.toFinset).α =
      (U.erase K).α := by
    rw [Strip.restrict_α]
    change (U.cutAt K.card K.card).α.filter _ = _
    rw [ra, List.filter_append, List.filter_eq_self.mpr (by simp),
      List.filter_eq_nil_iff.mpr (by simpa using hKno), List.append_nil]
  have eb : (((U.cutAt K.card K.card).scaleRho lam).restrict (U.erase K).α.toFinset).β =
      (U.erase K).β := by
    rw [Strip.restrict_β]
    change (U.cutAt K.card K.card).β.filter _ = _
    rw [rb, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr,
      List.append_nil]
    · intro i hi
      simpa using hKno i ((U.restrict K).perm.mem_iff.mpr hi)
    · intro i hi
      simpa using (U.erase K).perm.mem_iff.mpr hi
  have hext := extends_scale lam hJ ea eb rC
  have e1 : sg lam * sg lam = 1 := by rw [← sg_mul, hll, sg_one]
  rw [mul_left_comm, e1, mul_one] at hext
  refine hPent ι _ (U.erase K).α (U.erase K).β c j hAB hα' hβ' ?_ ?_ ?_ ?_ ?_ (.inl ?_)
  · rw [rK _ (mem _ (by simp)), h0, neg_neg, hll]
  · rw [rK _ (mem _ (by simp)), h1, neg_neg, hll]
  · rw [rK _ (mem _ (by simp)), h2, neg_neg, hll]
  · rw [rK _ (mem _ (by simp)), h3, neg_neg, mul_neg, hll]
  · rw [rK _ (mem _ (by simp)), h4, neg_neg, mul_neg, hll]
  · have hq : ∀ j : Fin 5, j ≠ 0 →
        s7QPlus j 0 = 1 ∧ s7QPlus j 1 = 2 ∧ s7QPlus j 2 = 1 ∧ s7QPlus j 3 = 2 := by decide
    obtain ⟨q0, q1, q2, q3⟩ := hq j hj
    rw [q0, q1, q2, q3]
    exact hext

/-! ## The case `j = 0` -/

/-- The set `{1, 2, 3, 4}` in the rows `(0, 1, 2, 3, 4)` and `(2, 4, 1, 3, 0)` is a block. -/
theorem block_four {S : Strip ι} {c : Fin 5 → ι} (hc : Function.Injective c)
    (hα : S.α = [c 0, c 1, c 2, c 3, c 4]) (hβ : S.β = [c 2, c 4, c 1, c 3, c 0]) :
    S.IsBlockAt (({1, 2, 3, 4} : Finset (Fin 5)).image c) 1 0 := by
  have hcard : (({1, 2, 3, 4} : Finset (Fin 5)).image c).card = 4 := by
    rw [Finset.card_image_of_injective _ hc]; rfl
  refine ⟨⟨c 1, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcard]; simp [Strip.len, hα]
  · rw [hcard]; simp [Strip.len, hα]
  · rw [hcard]; ext i; simp [Strip.segA, hα]
  · rw [hcard]; ext i; simp [Strip.segB, hβ]; tauto

/-- A strip with the rows `(1, 2, 3, 4)` and `(2, 4, 1, 3)` is primitive. -/
theorem primitive_four {S : Strip ι} {c : Fin 5 → ι} (hc : Function.Injective c)
    (hα : S.α = [c 1, c 2, c 3, c 4]) (hβ : S.β = [c 2, c 4, c 1, c 3]) : S.IsPrimitive := by
  rintro J ⟨p, q, -, hp, hq, hA, hB⟩
  have hl : S.len = 4 := by simp [Strip.len, hα]
  rw [hl] at hp hq ⊢
  have a : S.α = ([1, 2, 3, 4] : List (Fin 5)).map c := hα
  have b : S.β = ([2, 4, 1, 3] : List (Fin 5)).map c := hβ
  have key : ((([1, 2, 3, 4] : List (Fin 5)).drop p).take J.card).toFinset =
      ((([2, 4, 1, 3] : List (Fin 5)).drop q).take J.card).toFinset := by
    apply Finset.image_injective hc
    rw [← List.toFinset_map, ← List.toFinset_map, List.map_take, List.map_drop, List.map_take,
      List.map_drop, ← a, ← b]
    exact hA.trans hB.symm
  have fin : ∀ l p q : Fin 5, p.val + l.val ≤ 4 → q.val + l.val ≤ 4 →
      ((([1, 2, 3, 4] : List (Fin 5)).drop p.val).take l.val).toFinset =
        ((([2, 4, 1, 3] : List (Fin 5)).drop q.val).take l.val).toFinset →
      l.val ≤ 1 ∨ l.val = 4 := by
    decide +kernel
  exact fin ⟨J.card, by omega⟩ ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq key

/-- For `j = 0` the set `{1, 2, 3, 4}` is an erasable block and a proper subset of `K`. -/
theorem erasable_four {K : Finset ι} {c : Fin 5 → ι} {s : ℤˣ} (hKb : T.IsBlock K)
    (hc : Function.Injective c)
    (hα : (T.restrict K).α = [c 0, c 1, c 2, c 3, c 4])
    (hβ : (T.restrict K).β = [c 2, c 4, c 1, c 3, c 0])
    (h1 : T.ρ (c 1) = s) (h2 : T.ρ (c 2) = s) (h3 : T.ρ (c 3) = -s) (h4 : T.ρ (c 4) = -s) :
    ∃ I, T.IsBlock I ∧ I ⊂ K ∧ T.IsErasable I := by
  obtain ⟨p, q, hK⟩ := hKb
  have hI := block_four hc hα hβ
  have hIT := hK.of_restrict hI
  have hIK : (({1, 2, 3, 4} : Finset (Fin 5)).image c) ⊆ K := by
    have := hI.subset
    rwa [hK.labels_restrict] at this
  have h0K : c 0 ∈ K := hK.mem_restrict.mp (by simp [hα])
  have n : ∀ i j : Fin 5, i ≠ j → c i ≠ c j := fun i j h e ↦ h (hc e)
  have h0I : c 0 ∉ (({1, 2, 3, 4} : Finset (Fin 5)).image c) := by
    rw [hc.mem_finset_image]; decide
  have m : ∀ i : Fin 5, i ≠ 0 → c i ∈ (({1, 2, 3, 4} : Finset (Fin 5)).image c) := by
    intro i; rw [hc.mem_finset_image]; revert i; decide
  have ra : (T.restrict (({1, 2, 3, 4} : Finset (Fin 5)).image c)).α = [c 1, c 2, c 3, c 4] := by
    rw [← T.restrict_restrict_of_subset hIK, Strip.restrict_α, hα]
    simp only [List.filter_cons, List.filter_nil, h0I, m 1 (by decide), m 2 (by decide),
      m 3 (by decide), m 4 (by decide), decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true]
  have rb : (T.restrict (({1, 2, 3, 4} : Finset (Fin 5)).image c)).β = [c 2, c 4, c 1, c 3] := by
    rw [← T.restrict_restrict_of_subset hIK, Strip.restrict_β, hβ]
    simp only [List.filter_cons, List.filter_nil, h0I, m 1 (by decide), m 2 (by decide),
      m 3 (by decide), m 4 (by decide), decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true]
  refine ⟨_, ⟨_, _, hIT⟩, ⟨hIK, fun h ↦ h0I (h h0K)⟩, ?_, ?_, .inl (primitive_four hc ra rb)⟩
  · rw [Finset.card_image_of_injective _ hc]; decide
  · have e : (T.restrict (({1, 2, 3, 4} : Finset (Fin 5)).image c)).ratioClass 1 =
        (({1, 2, 3, 4} : Finset (Fin 5)).image c).filter fun i ↦ T.ρ i = 1 := by
      rw [Strip.ratioClass, hIT.labels_restrict]; rfl
    rw [e, card_filter_eq hIT.subset, rb]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [h1, h2, h3, h4, hne]

/-! ## Reversing the rows -/

/-- Reversing `α` keeps the second row and the ratios on `K` and reverses the first row. -/
theorem flipA_rows (hSame : S7SameStatement) (hRev : S8ReverseStatement) {E R K : Finset ι}
    {𝓛 : Finset (Finset ι)} (hodd : Odd T.len) (h : T.IsConfig E R 𝓛 K) :
    T.SameDisplay (T.flipA R.card) ∧
      ((T.flipA R.card).restrict K).α = (T.restrict K).α.reverse ∧
      ((T.flipA R.card).restrict K).β = (T.restrict K).β ∧
      ∀ i ∈ (T.restrict K).α, (T.flipA R.card).ρ i = T.ρ i := by
  obtain ⟨hs, -, ha, hb, -⟩ := (hRev ι T R hodd h.dodd h.adapted).1
  have hK := subset_of_config h
  have hK' : K ⊆ (T.flipA R.card).labels \ R := by rwa [(hSame ι _ _ hs).2.2.2.1]
  refine ⟨hs, ?_, ?_, fun _ _ ↦ rfl⟩
  · rw [← restrict_erase hK, ← restrict_erase hK', Strip.restrict_α, ha, Strip.restrict_α,
      List.filter_reverse]
  · rw [← restrict_erase hK, ← restrict_erase hK', Strip.restrict_β, hb, Strip.restrict_β]

/-- Reversing `β` keeps the first row and the ratios on `K` and reverses the second row. -/
theorem flipB_rows (hSame : S7SameStatement) (hRev : S8ReverseStatement) {E R K : Finset ι}
    {𝓛 : Finset (Finset ι)} (hodd : Odd T.len) (h : T.IsConfig E R 𝓛 K) :
    T.SameDisplay (T.flipB R.card) ∧
      ((T.flipB R.card).restrict K).α = (T.restrict K).α ∧
      ((T.flipB R.card).restrict K).β = (T.restrict K).β.reverse ∧
      ∀ i ∈ (T.restrict K).α, (T.flipB R.card).ρ i = T.ρ i := by
  obtain ⟨hs, -, ha, hb, hr, -⟩ := (hRev ι T R hodd h.dodd h.adapted).2
  have hK := subset_of_config h
  have hK' : K ⊆ (T.flipB R.card).labels \ R := by rwa [(hSame ι _ _ hs).2.2.2.1]
  refine ⟨hs, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [← restrict_erase hK, ← restrict_erase hK', Strip.restrict_α, ha, Strip.restrict_α]
  · rw [← restrict_erase hK, ← restrict_erase hK', Strip.restrict_β, hb, Strip.restrict_β,
      List.filter_reverse]
  · rw [← restrict_erase hK] at hi
    exact hr i ((T.erase R).mem_restrict_α.mp hi).1

/-! ## Case 3 -/

/-- Case 3 for the rows (45) (`eq:blk:pent`) and any `j`. -/
theorem closed_of_rows (hSame : S7SameStatement) (hRot : S8CaseThreeRotStatement)
    (hMax : S8MaxStatement) (hAd : S8AdaptedStatement) (hRev : S8ReverseStatement)
    (hBack : S8BackStatement) (hFlip : S8FlipBStatement) {E R K : Finset ι} {𝓛 : Finset (Finset ι)}
    {c : Fin 5 → ι} {j : Fin 5} {s : ℤˣ} (hH1 : T.H1) (hH3 : T.H3) (hE : T.MaxDoublyOdd E)
    (hcfg : T.IsConfig E R 𝓛 K) (hc : Function.Injective c)
    (hα : (T.restrict K).α = [c 0, c 1, c 2, c 3, c 4])
    (hβ : (T.restrict K).β = [c (j + 2), c (j + 4), c (j + 1), c (j + 3), c j])
    (h0 : T.ρ (c j) = s) (h1 : T.ρ (c (j + 1)) = s) (h2 : T.ρ (c (j + 2)) = s)
    (h3 : T.ρ (c (j + 3)) = -s) (h4 : T.ρ (c (j + 4)) = -s) : T.Closed 1 (-1) := by
  by_cases hj : j = 0
  swap
  · exact hRot ι T E R K 𝓛 c j s hH1.odd hE hcfg hα hβ hj h0 h1 h2 h3 h4
  subst hj
  simp only [zero_add] at hβ h1 h2 h3 h4
  obtain ⟨p, q, hpq⟩ := hcfg.regular.part.block K hcfg.mem
  have hKb : T.IsBlock K :=
    ⟨_, _, ((hAd ι T R hH1.odd hcfg.dodd).2 hcfg.adapted).2.2.2.2.2.2.2.2.2.2.1 K p q hpq⟩
  obtain ⟨I, hI, hIK, hIe⟩ := erasable_four hKb hc hα hβ h1 h2 h3 h4
  obtain ⟨-, -, hcA⟩ := hBack ι T E R K I 𝓛 hH1 hH3 hE hcfg hI hIK hIe
  obtain ⟨sA, aA, bA, rA⟩ := flipA_rows hSame hRev hH1.odd hcfg
  have oddA : Odd (T.flipA R.card).len := by rw [(hSame ι _ _ sA).2.2.1]; exact hH1.odd
  have hEA := (hMax ι T E hE).1 _ sA
  have hcB := (hFlip ι _ E R K 𝓛 oddA hEA hcA).1
  obtain ⟨sB, aB, bB, rB⟩ := flipB_rows hSame hRev oddA hcA
  have oddB : Odd ((T.flipA R.card).flipB R.card).len := by
    rw [(hSame ι _ _ sB).2.2.1]; exact oddA
  have hEB := (hMax ι _ E hEA).1 _ sB
  rw [aA, hα] at aB
  rw [bA, hβ] at bB
  have r : ∀ i ∈ (T.restrict K).α, ((T.flipA R.card).flipB R.card).ρ i = T.ρ i := fun i hi ↦
    (rB i (by rw [aA]; exact List.mem_reverse.mpr hi)).trans (rA i hi)
  rw [hα] at r
  obtain ⟨a0, a1, a2, a3, a4, b1, b2, b3, b4⟩ : (4 : Fin 5) - 0 = 4 ∧ (4 : Fin 5) - 1 = 3 ∧
      (4 : Fin 5) - 2 = 2 ∧ (4 : Fin 5) - 3 = 1 ∧ (4 : Fin 5) - 4 = 0 ∧ (2 : Fin 5) + 1 = 3 ∧
      (2 : Fin 5) + 2 = 4 ∧ (2 : Fin 5) + 3 = 0 ∧ (2 : Fin 5) + 4 = 1 := by decide
  have := hRot ι _ E R K 𝓛 (fun i ↦ c (4 - i)) 2 s oddB hEB hcB
    (by simp only [a0, a1, a2, a3, a4]; exact aB)
    (by simp only [b1, b2, b3, b4, a0, a1, a2, a3, a4]; exact bB) (by decide)
    (by simp only [a2]; exact (r _ (by simp)).trans h2)
    (by simp only [b1, a3]; exact (r _ (by simp)).trans h1)
    (by simp only [b2, a4]; exact (r _ (by simp)).trans h0)
    (by simp only [b3, a0]; exact (r _ (by simp)).trans h4)
    (by simp only [b4, a1]; exact (r _ (by simp)).trans h3)
  exact (hSame ι _ _ sA).2.2.2.2.1.mp ((hSame ι _ _ sB).2.2.2.2.1.mp this)

/-- Case 3 of the proof of Lemma 8.6. -/
theorem s8CaseThreeStatement (hSame : S7SameStatement) (hMoves : S7MovesStatement)
    (hHyp : S7HypStatement) (hPent : S7PentEvenStatement) (hRows : S7PentRowsStatement)
    (hMax : S8MaxStatement) (hAd : S8AdaptedStatement) (hRev : S8ReverseStatement)
    (hCut : S8CutStatement) (hBits : S8BitsStatement) (hJumps : S8JumpsStatement)
    (hBack : S8BackStatement) (hFlip : S8FlipBStatement) : S8CaseThreeStatement := by
  intro ι _ T E R K 𝓛 hH1 hH3 hE hcfg hex
  have hRot := s8CaseThreeRotStatement hSame hMoves hPent hCut hBits hJumps
  obtain ⟨c, j, s, hc, hα, ⟨hβ, h0, h1, h2, h3, h4⟩ | ⟨hβ, h0, h1, h2, h3, h4⟩⟩ :=
    hRows ι (T.restrict K) hex
  · exact closed_of_rows hSame hRot hMax hAd hRev hBack hFlip hH1 hH3 hE hcfg hc hα hβ
      h0 h1 h2 h3 h4
  · -- the differences are `-2`: the second row is reversed
    obtain ⟨sB, aB, bB, rB⟩ := flipB_rows hSame hRev hH1.odd hcfg
    have hy := hHyp ι _ _ sB
    have e : ∀ j : Fin 5, j - 2 + 2 = j ∧ j - 2 + 4 = j - 3 ∧ j - 2 + 1 = j - 1 ∧
        j - 2 + 3 = j - 4 := by decide
    obtain ⟨e2, e4, e1, e3⟩ := e j
    have mem : ∀ a, a ∈ (T.restrict K).β → a ∈ (T.restrict K).α :=
      fun a h ↦ (T.restrict K).perm.mem_iff.mpr h
    rw [hβ] at bB mem
    refine (hSame ι _ _ sB).2.2.2.2.1.mp
      (closed_of_rows (j := j - 2) (s := s) hSame hRot hMax hAd hRev hBack hFlip (hy.1 hH1)
        (hy.2.2.1 hH3) ((hMax ι T E hE).1 _ sB) (hFlip ι T E R K 𝓛 hH1.odd hE hcfg).1 hc
        (aB.trans hα) ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [e1, e2, e3, e4]; exact bB
    · exact (rB _ (mem _ (by simp))).trans h2
    · rw [e1]; exact (rB _ (mem _ (by simp))).trans h1
    · rw [e2]; exact (rB _ (mem _ (by simp))).trans h0
    · rw [e3]; exact (rB _ (mem _ (by simp))).trans h4
    · rw [e4]; exact (rB _ (mem _ (by simp))).trans h3

end S8Tre
end SignedPermutationSnarks
end GraphPuzzles
