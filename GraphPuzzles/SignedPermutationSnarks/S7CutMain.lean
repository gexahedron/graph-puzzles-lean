module

public import GraphPuzzles.SignedPermutationSnarks.S7Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Cut forms of a signed display (Lemma 7.1, the moves (M1)–(M4), blocks)
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S7Cut

open Strip

variable {ι : Type} [DecidableEq ι] {T U V : Strip ι}

/-! ## Strips that agree on their labels -/

theorem agree_symm (h : T.Agree U) : U.Agree T :=
  ⟨h.1.symm, h.2.1.symm, fun i hi ↦ (h.2.2 i (h.1 ▸ hi)).symm⟩

theorem agree_len (h : T.Agree U) : U.len = T.len := by simp only [Strip.len, h.1]

theorem agree_labels (h : T.Agree U) : U.labels = T.labels := by simp only [Strip.labels, h.1]

theorem agree_closed_imp {εA εB : ℤˣ} (h : T.Agree U) (hc : T.Closed εA εB) :
    U.Closed εA εB := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hc
  have hl := agree_len h
  refine ⟨x, y, ⟨fun j hj ↦ hxy.x_ne j (hl ▸ hj), fun k hk ↦ hxy.y_ne k (hl ▸ hk), ?_, ?_⟩,
    by rw [hl]; exact hx, by rw [hl]; exact hy⟩
  · intro i hi
    rw [h.1] at hi
    have := hxy.ratio i hi
    simpa only [Strip.rkA, Strip.rkB, h.1, h.2.1, h.2.2 i hi] using this
  · intro i hi
    rw [h.1] at hi
    simpa only [Strip.rkA, h.1] using hxy.step i hi

theorem agree_isBreakAt_imp {k : ℕ} (h : T.Agree U) (hk : T.IsBreakAt k) : U.IsBreakAt k := by
  obtain ⟨i, i', hi, hi', hb⟩ := hk
  refine ⟨i, i', by rw [h.2.1]; exact hi, by rw [h.2.1, agree_len h]; exact hi', ?_⟩
  rw [agree_len h, h.2.2 i (T.mem_of_getElem?_β hi), h.2.2 i' (T.mem_of_getElem?_β hi')]
  exact hb

theorem agree_breaks (h : T.Agree U) : U.breaks = T.breaks := by
  classical
  unfold Strip.breaks
  rw [agree_len h]
  congr 1
  ext k
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨agree_isBreakAt_imp (agree_symm h), agree_isBreakAt_imp h⟩

theorem agree_isCommonInterval (h : T.Agree U) (J : Finset ι) :
    U.IsCommonInterval J ↔ T.IsCommonInterval J := by
  simp only [Strip.IsCommonInterval, h.1, h.2.1]

theorem agree_noCommonAdj (h : T.Agree U) : U.NoCommonAdj ↔ T.NoCommonAdj := by
  simp only [Strip.NoCommonAdj, Strip.AAdj, Strip.BAdj, h.1, h.2.1]

/-! ## Iterated moves of the closing edges -/

theorem rotA_iterate_ρ (T : Strip ι) (p : ℕ) :
    ((fun U : Strip ι ↦ U.rotA 1)^[p] T).ρ = T.ρ := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', Strip.rotA_one_ρ, ih]

theorem rotB_iterate_ρ (T : Strip ι) {q : ℕ} (hq : q ≤ T.len) (i : ι) :
    ((fun U : Strip ι ↦ U.rotB (-1))^[q] T).ρ i = if T.rkB i < q then -T.ρ i else T.ρ i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', Strip.rotB_ρ, Strip.rotB_iterate_β,
      List.head?_rotate (by rw [T.length_β]; omega), ih (by omega)]
    simp only [Strip.getElem?_β_iff]
    by_cases h : i ∈ T.α ∧ T.rkB i = q
    · have h1 : ¬ T.rkB i < q := by omega
      simp only [h, and_self, ↓reduceIte, lt_irrefl, Nat.lt_succ_self, neg_mul, one_mul]
    · have h1 : T.rkB i < q + 1 ↔ T.rkB i < q := by
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ by omega⟩
        have hi : i ∈ T.α := T.rkB_lt_iff.mp (by omega)
        have : T.rkB i ≠ q := fun he ↦ h ⟨hi, he⟩
        omega
      simp only [h, h1, ↓reduceIte]

theorem same_rotA_iterate (h : T.SameDisplay U) (p : ℕ) :
    T.SameDisplay ((fun U : Strip ι ↦ U.rotA 1)^[p] U) := by
  induction p with
  | zero => exact h
  | succ p ih => rw [Function.iterate_succ_apply']; exact ih.rotA

theorem same_rotB_iterate (h : T.SameDisplay U) (q : ℕ) :
    T.SameDisplay ((fun U : Strip ι ↦ U.rotB (-1))^[q] U) := by
  induction q with
  | zero => exact h
  | succ q ih => rw [Function.iterate_succ_apply']; exact ih.rotB

theorem same_shiftPN (T : Strip ι) (p q : ℕ) : T.SameDisplay (T.shiftPN p q) :=
  same_rotB_iterate (same_rotA_iterate .refl p) q

theorem shiftPN_eq_cutAt (T : Strip ι) (p : ℕ) {q : ℕ} (hq : q ≤ T.len) :
    T.shiftPN p q = T.cutAt p q := by
  refine Strip.ext' ?_ ?_ ?_
  · simp only [Strip.shiftPN, Strip.cutAt, Strip.rotB_iterate_α, Strip.rotA_iterate_α]
  · simp only [Strip.shiftPN, Strip.cutAt, Strip.rotB_iterate_β, Strip.rotA_iterate_β]
  · funext i
    unfold Strip.shiftPN
    rw [rotB_iterate_ρ _ (by rw [Strip.rotA_iterate_len]; exact hq), rotA_iterate_ρ]
    simp only [Strip.cutAt, Strip.rkB, Strip.rotA_iterate_β]
    rfl

theorem same_cutAt (T : Strip ι) (p : ℕ) {q : ℕ} (hq : q ≤ T.len) :
    T.SameDisplay (T.cutAt p q) :=
  shiftPN_eq_cutAt T p hq ▸ same_shiftPN T p q

/-! ## `SameDisplay` is an equivalence relation -/

theorem same_trans (h : T.SameDisplay U) (h' : U.SameDisplay V) : T.SameDisplay V := by
  induction h' with
  | refl => exact h
  | rotA _ ih => exact ih.rotA
  | rotB _ ih => exact ih.rotB
  | revA _ ih => exact ih.revA
  | revB _ ih => exact ih.revB
  | negRho _ ih => exact ih.negRho
  | agree _ ha ih => exact ih.agree ha

theorem rotA_same (T : Strip ι) : (T.rotA 1).SameDisplay T := by
  rcases Nat.eq_zero_or_pos T.len with h0 | h0
  · have hα := T.len_eq_zero_iff.mp h0
    refine .agree .refl ⟨by simp [hα], rfl, fun i _ ↦ by simp⟩
  · have h := same_rotA_iterate (T := T.rotA 1) .refl (T.len - 1)
    rw [← Function.iterate_succ_apply (fun U : Strip ι ↦ U.rotA 1),
      show (T.len - 1).succ = T.len by omega] at h
    refine h.agree ⟨?_, ?_, fun i _ ↦ by rw [rotA_iterate_ρ]⟩
    · rw [Strip.rotA_iterate_α]; exact (List.rotate_length T.α).symm
    · rw [Strip.rotA_iterate_β]

theorem rotB_same (T : Strip ι) : (T.rotB (-1)).SameDisplay T := by
  rcases Nat.eq_zero_or_pos T.len with h0 | h0
  · have hα := T.len_eq_zero_iff.mp h0
    have hβ : T.β = [] := List.length_eq_zero_iff.mp (by rw [T.length_β, h0])
    refine .agree .refl ⟨rfl, by simp [hβ], fun i hi ↦ ?_⟩
    rw [Strip.rotB_α, hα] at hi
    exact absurd hi List.not_mem_nil
  · have h := same_rotB_iterate (T := T.rotB (-1)) .refl (T.len - 1)
    rw [← Function.iterate_succ_apply (fun U : Strip ι ↦ U.rotB (-1)),
      show (T.len - 1).succ = T.len by omega] at h
    refine h.negRho.agree ⟨?_, ?_, fun i hi ↦ ?_⟩
    · rw [Strip.negRho_α, Strip.rotB_iterate_α]
    · rw [Strip.negRho_β, Strip.rotB_iterate_β, ← T.length_β, List.rotate_length]
    · rw [Strip.negRho_α, Strip.rotB_iterate_α] at hi
      rw [Strip.negRho_ρ, rotB_iterate_ρ T le_rfl]
      simp only [T.rkB_lt hi, ↓reduceIte, neg_neg]

theorem same_symm (h : T.SameDisplay U) : U.SameDisplay T := by
  induction h with
  | refl => exact .refl
  | rotA _ ih => exact same_trans (rotA_same _) ih
  | rotB _ ih => exact same_trans (rotB_same _) ih
  | @revA U _ ih =>
    exact same_trans (by simpa using (SameDisplay.refl (T := U.revA)).revA) ih
  | @revB U _ ih =>
    exact same_trans (by simpa using (SameDisplay.refl (T := U.revB)).revB) ih
  | @negRho U _ ih =>
    exact same_trans (by simpa using (SameDisplay.refl (T := U.negRho)).negRho) ih
  | agree _ ha ih => exact same_trans (.agree .refl (agree_symm ha)) ih

/-! ## Invariants -/

theorem same_len (h : T.SameDisplay U) : U.len = T.len := by
  induction h with
  | refl => rfl
  | agree _ ha ih => rw [agree_len ha, ih]
  | _ _ ih => simpa using ih

theorem same_labels (h : T.SameDisplay U) : U.labels = T.labels := by
  induction h with
  | refl => rfl
  | agree _ ha ih => rw [agree_labels ha, ih]
  | _ _ ih => simpa using ih

theorem same_isCommonInterval (h : T.SameDisplay U) (J : Finset ι) :
    U.IsCommonInterval J ↔ T.IsCommonInterval J := by
  induction h with
  | refl => rfl
  | agree _ ha ih => rw [agree_isCommonInterval ha, ih]
  | _ _ ih => simpa using ih

theorem same_noCommonAdj (h : T.SameDisplay U) : U.NoCommonAdj ↔ T.NoCommonAdj := by
  induction h with
  | refl => rfl
  | rotA _ ih => exact (noCommonAdj_rotA _ _).trans ih
  | rotB _ ih => exact (noCommonAdj_rotB _ _).trans ih
  | revA _ ih => exact (noCommonAdj_revA _).trans ih
  | revB _ ih => exact (noCommonAdj_revB _).trans ih
  | negRho _ ih => exact (noCommonAdj_negRho _).trans ih
  | agree _ ha ih => exact (agree_noCommonAdj ha).trans ih

theorem same_closed (hC : ClosedSymStatement) (h : T.SameDisplay U) :
    U.Closed 1 (-1) ↔ T.Closed 1 (-1) := by
  induction h with
  | refl => rfl
  | @rotA U _ ih => exact (hC ι U 1 (-1)).1.trans ih
  | @rotB U _ ih => exact (hC ι U 1 (-1)).2.1.trans ih
  | @revA U _ ih => exact (hC ι U 1 (-1)).2.2.1.trans ih
  | @revB U _ ih => exact (hC ι U 1 (-1)).2.2.2.1.trans ih
  | @negRho U _ ih => exact (hC ι U 1 (-1)).2.2.2.2.1.trans ih
  | agree _ ha ih =>
    exact Iff.trans ⟨agree_closed_imp (agree_symm ha), agree_closed_imp ha⟩ ih

theorem breaks_of_len_zero (h : T.len = 0) : T.breaks = 0 := by
  unfold Strip.breaks
  rw [h]
  simp

theorem same_breaks (hB : BreaksSymStatement) (h : T.SameDisplay U) : U.breaks = T.breaks := by
  rcases Nat.eq_zero_or_pos T.len with h0 | h0
  · rw [breaks_of_len_zero h0, breaks_of_len_zero ((same_len h).trans h0)]
  · induction h with
    | refl => rfl
    | @rotA U h ih => exact (hB ι U (same_len h ▸ h0)).1.trans ih
    | @rotB U h ih => exact (hB ι U (same_len h ▸ h0)).2.1.trans ih
    | @revA U h ih => exact (hB ι U (same_len h ▸ h0)).2.2.1.trans ih
    | @revB U h ih => exact (hB ι U (same_len h ▸ h0)).2.2.2.1.trans ih
    | @negRho U h ih => exact (hB ι U (same_len h ▸ h0)).2.2.2.2.1.trans ih
    | agree _ ha ih => exact (agree_breaks ha).trans ih

/-- **Lemma 7.1**: notions that do not depend on the cut form. -/
theorem s7SameStatement (hC : ClosedSymStatement) (hB : BreaksSymStatement) :
    S7SameStatement := fun _ _ _ _ h ↦
  ⟨same_symm h, fun _ h' ↦ same_trans h h', same_len h, same_labels h, same_closed hC h,
    same_breaks hB h, same_isCommonInterval h, same_noCommonAdj h⟩

/-! ## The moves -/

theorem same_of_isRotated (h : T.SameDisplay V) (hα : U.α ~r V.α) (hβ : U.β = V.β)
    (hρ : ∀ i ∈ V.α, U.ρ i = V.ρ i) : T.SameDisplay U := by
  obtain ⟨p, hp⟩ := hα.symm
  refine (same_rotA_iterate h p).agree ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [Strip.rotA_iterate_α, hp]
  · rw [Strip.rotA_iterate_β, hβ]
  · rw [Strip.rotA_iterate_α, List.mem_rotate] at hi
    rw [rotA_iterate_ρ, hρ i hi]

theorem same_of_append {B B' : List ι} (hα : U.α = T.α) (hT : T.β = B ++ B')
    (hU : U.β = B' ++ B) (hB : ∀ i ∈ B, U.ρ i = -T.ρ i) (hB' : ∀ i ∈ B', U.ρ i = T.ρ i) :
    T.SameDisplay U := by
  have hq : B.length ≤ T.len := by rw [← T.length_β, hT, List.length_append]; omega
  refine (same_rotB_iterate .refl B.length).agree ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [Strip.rotB_iterate_α, hα]
  · rw [Strip.rotB_iterate_β, hT, List.rotate_append_length_eq, hU]
  · rw [Strip.rotB_iterate_α] at hi
    have hmem : i ∈ B ↔ T.rkB i < B.length := by
      have := mem_take_iff_idxOf T.nodup_β B.length i
      rw [hT, List.take_left, ← hT] at this
      exact this.trans (and_iff_right (T.mem_β_iff.mpr hi))
    rw [rotB_iterate_ρ T hq]
    by_cases h : i ∈ B
    · simp only [hmem.mp h, ↓reduceIte, hB i h]
    · have h' : i ∈ B' := by
        have := T.mem_β_iff.mpr hi
        rw [hT, List.mem_append] at this
        exact this.resolve_left h
      simp only [mt hmem.mpr h, ↓reduceIte, hB' i h']

/-- The moves (M1)–(M4) and the move of both closing edges. -/
theorem s7MovesStatement : S7MovesStatement := by
  intro ι _ T
  refine ⟨fun U hα hβ hρ ↦ ?_, fun U hα hβ hρ ↦ ?_, fun U B B' hα hT hU hB hB' ↦ ?_,
    fun U hα hβ hρ ↦ ?_, fun p q hq ↦ ⟨shiftPN_eq_cutAt T p hq, same_cutAt T p hq⟩⟩
  · rcases hα with hα | hα
    · exact same_of_isRotated .refl hα hβ hρ
    · exact same_of_isRotated (V := T.revA) (.revA .refl) hα hβ
        fun i hi ↦ hρ i (T.mem_revA_α.mp hi)
  · exact (SameDisplay.revB .refl).agree ⟨hα, hβ, hρ⟩
  · exact same_of_append hα hT hU hB hB'
  · exact (SameDisplay.negRho .refl).agree ⟨hα, hβ, hρ⟩

/-! ## Blocks and common intervals -/

/-- A set of labels whose cyclic ranks from `p` in the first row and from `q` in the second row
are less than its size is the front block of `T.cutAt p q`. -/
theorem cutAt_isBlockAt {J : Finset ι} {p q : ℕ} (hne : J.Nonempty) (hJ : J ⊆ T.labels)
    (hp : p ≤ T.len) (hq : q ≤ T.len)
    (hA : ∀ i ∈ J, (T.rkA i + T.len - p) % T.len < J.card)
    (hB : ∀ i ∈ J, (T.rkB i + T.len - q) % T.len < J.card) :
    (T.cutAt p q).IsBlockAt J 0 0 := by
  refine Strip.isBlockAt_of_bounds hne (fun i hi ↦ ?_) (fun i hi ↦ ⟨Nat.zero_le _, ?_⟩)
    (fun i hi ↦ ⟨Nat.zero_le _, ?_⟩)
  · have := T.mem_labels.mp (hJ hi)
    exact (Strip.mem_labels _).mpr (List.mem_rotate.mpr this)
  · have := T.mem_labels.mp (hJ hi)
    have e : (T.cutAt p q).rkA i = (T.rkA i + T.len - p) % T.len :=
      idxOf_rotate T.nodup_α this hp
    rw [e, zero_add]
    exact hA i hi
  · have := T.mem_β_iff.mpr (T.mem_labels.mp (hJ hi))
    have e : (T.cutAt p q).rkB i = (T.rkB i + T.len - q) % T.len := by
      have := idxOf_rotate T.nodup_β this (r := q) (by rw [T.length_β]; exact hq)
      rw [T.length_β] at this
      exact this
    rw [e, zero_add]
    exact hB i hi

theorem frontForm_cutAt {J : Finset ι} {p q : ℕ} (hq : q ≤ T.len)
    (h : (T.cutAt p q).IsBlockAt J 0 0) : T.FrontForm J (T.cutAt p q) :=
  ⟨p, q, (shiftPN_eq_cutAt T p hq).symm, h⟩

theorem mod_lt_of_window {r n p c : ℕ} (h1 : p ≤ r) (h2 : r < p + c) (h3 : r < n) :
    (r + n - p) % n < c := by
  rw [show r + n - p = (r - p) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem isBlockAt_cutAt {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) :
    (T.cutAt p q).IsBlockAt J 0 0 :=
  cutAt_isBlockAt h.nonempty h.subset (by have := h.leA; omega) (by have := h.leB; omega)
    (fun _ hi ↦ mod_lt_of_window (h.le_rkA hi) (h.rkA_lt hi) (T.rkA_lt (h.mem_α hi)))
    (fun _ hi ↦ mod_lt_of_window (h.le_rkB hi) (h.rkB_lt hi) (T.rkB_lt (h.mem_α hi)))

theorem exists_frontForm {J : Finset ι} (h : T.IsCommonInterval J) :
    ∃ p q, p < T.len ∧ q < T.len ∧ T.FrontForm J (T.cutAt p q) := by
  obtain ⟨p, hp, hA⟩ := h.1.exists_rank T.nodup_α
  obtain ⟨q, hq, hB⟩ := h.2.exists_rank T.nodup_β
  rw [T.length_β] at hq hB
  exact ⟨p, q, hp, hq, frontForm_cutAt hq.le (cutAt_isBlockAt h.nonempty h.subset hp.le hq.le
    (fun i hi ↦ ((hA i).mp hi).2) (fun i hi ↦ ((hB i).mp hi).2))⟩

/-- Common intervals are the proper blocks of the cut forms. -/
theorem s7BlockStatement : S7BlockStatement := fun _ _ _ J ↦
  ⟨fun _ hU hJ hlt ↦ (same_isCommonInterval hU J).mp
      (hJ.isCommonInterval (by rw [same_len hU]; exact hlt)),
    fun _ _ h ↦ ⟨isBlockAt_cutAt h,
      frontForm_cutAt (by have := h.leB; omega) (isBlockAt_cutAt h)⟩,
    fun h ↦ ⟨h.compl, exists_frontForm h⟩⟩

end S7Cut
end SignedPermutationSnarks
end GraphPuzzles
