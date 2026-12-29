module

public import GraphPuzzles.SignedPermutationSnarks.CompRows

@[expose] public section

/-!
# Lemma 5.2, the matching of one block

For a block `J` the graph `H_J = H(T|J, t|J)` is the part of `H(T, t)` on the vertices `Reg`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace Comp

variable {ι : Type} [DecidableEq ι]

/-! ### A segment of a row -/

theorem seg_mem {l : List ι} (hl : l.Nodup) {J : Finset ι} {p k : ℕ}
    (h : ((l.drop p).take k).toFinset = J) (x : ι) :
    x ∈ J ↔ x ∈ l ∧ p ≤ l.idxOf x ∧ l.idxOf x < p + k := by
  rw [← h, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' := hn
    simp only [List.length_take, List.length_drop] at hn'
    rw [List.getElem_take, List.getElem_drop]
    refine ⟨List.getElem_mem _, ?_⟩
    rw [hl.idxOf_getElem]
    omega
  · rintro ⟨hx, h1, h2⟩
    have h3 := List.idxOf_lt_length_iff.mpr hx
    refine ⟨l.idxOf x - p, by simp only [List.length_take, List.length_drop]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have : p + (l.idxOf x - p) = l.idxOf x := by omega
    simp only [this, List.getElem_idxOf]

theorem seg_filter {l : List ι} (hl : l.Nodup) {J : Finset ι} {p k : ℕ}
    (h : ((l.drop p).take k).toFinset = J) :
    l.filter (· ∈ J) = (l.drop p).take k := by
  have e : l = l.take p ++ ((l.drop p).take k ++ (l.drop p).drop k) := by
    rw [List.take_append_drop, List.take_append_drop]
  have hn := hl
  rw [e, List.nodup_append, List.nodup_append] at hn
  obtain ⟨-, ⟨-, -, h2⟩, h3⟩ := hn
  conv_lhs => rw [e]
  rw [List.filter_append, List.filter_append]
  have hJ : ∀ x, x ∈ J ↔ x ∈ (l.drop p).take k := fun x ↦ by rw [← h, List.mem_toFinset]
  have e1 : (l.take p).filter (· ∈ J) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hxJ
    exact h3 x hx x (List.mem_append_left _ ((hJ x).mp (by simpa using hxJ))) rfl
  have e2 : ((l.drop p).drop k).filter (· ∈ J) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hxJ
    exact h2 x ((hJ x).mp (by simpa using hxJ)) x hx rfl
  have e3 : ((l.drop p).take k).filter (· ∈ J) = (l.drop p).take k := by
    rw [List.filter_eq_self]
    intro x hx
    simpa using (hJ x).mpr hx
  rw [e1, e2, e3, List.nil_append, List.append_nil]

theorem seg_idxOf {l : List ι} (hl : l.Nodup) {J : Finset ι} {p k : ℕ}
    (h : ((l.drop p).take k).toFinset = J) {x : ι} (hx : x ∈ J) :
    l.idxOf x = p + (l.filter (· ∈ J)).idxOf x := by
  rw [seg_filter hl h]
  have hx' : x ∈ (l.drop p).take k := by rw [← List.mem_toFinset, h]; exact hx
  have h1 := List.idxOf_lt_length_iff.mpr hx'
  have h2 := List.getElem_idxOf h1
  rw [List.getElem_take, List.getElem_drop] at h2
  conv_lhs => rw [← h2]
  exact hl.idxOf_getElem _ _

omit [DecidableEq ι] in
/-- A segment of a segment. -/
theorem seg_seg {l : List ι} {p k p' k' : ℕ} (h : p' + k' ≤ k) :
    (((l.drop p).take k).drop p').take k' = (l.drop (p + p')).take k' := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

variable (T : Strip ι)

theorem restrict_len {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) :
    (T.restrict J).len = J.card := by
  obtain ⟨-, h1, -, h3, -⟩ := h
  have h1' : p + J.card ≤ T.α.length := h1
  change (T.α.filter (· ∈ J)).length = _
  rw [seg_filter T.nodup h3, List.length_take, List.length_drop]
  omega

theorem beta_nodup : T.β.Nodup := T.perm.nodup_iff.mp T.nodup

theorem beta_length : T.β.length = T.len := T.perm.length_eq.symm

/-- The blocks of `T|J` are blocks of `T`. -/
theorem isBlock_of_restrict {J J' : Finset ι} (h : T.IsBlock J) (h' : (T.restrict J).IsBlock J') :
    J' ⊆ J ∧ T.IsBlock J' := by
  obtain ⟨p, q, hb⟩ := h
  obtain ⟨p', q', hn, h1, h2, h3, h4⟩ := h'
  rw [restrict_len T hb] at h1 h2
  obtain ⟨-, g1, g2, g3, g4⟩ := hb
  constructor
  · intro x hx
    rw [← h3, List.mem_toFinset] at hx
    have := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    exact of_decide_eq_true (List.mem_filter.mp this).2
  · refine ⟨p + p', q + q', hn, by omega, by omega, ?_, ?_⟩
    · have : (((T.α.filter (· ∈ J)).drop p').take J'.card).toFinset = J' := h3
      rw [seg_filter T.nodup g3, seg_seg h1] at this
      exact this
    · have : (((T.β.filter (· ∈ J)).drop q').take J'.card).toFinset = J' := h4
      rw [seg_filter (beta_nodup T) g4, seg_seg h2] at this
      exact this

/-! ### The local matching -/

/-- The vertices of `H_J`. -/
def Reg (t : ι → Bool) (J : Finset ι) (p q : ℕ) : Set (MV ι) :=
  {a | match a with
    | .u j => p ≤ j ∧ j < p + J.card
    | .v k => q ≤ k ∧ k < q + J.card
    | .w i => i ∈ J ∧ t i = true}

/-- The set `Q_J` of ends of `H_J`. -/
def BQ (n p q : ℕ) (a a' b b' : Bool) : Set (MV ι) :=
  {x | match x with
    | .u j => (a = true ∧ j = p) ∨ (a' = true ∧ j + 1 = p + n)
    | .v k => (b = true ∧ k = q) ∨ (b' = true ∧ k + 1 = q + n)
    | .w _ => False}

/-- `H_J - Q_J` has a perfect matching. -/
def LocPM (t : ι → Bool) (J : Finset ι) (p q : ℕ) (Q : Set (MV ι)) : Prop :=
  ∃ f : MV ι → MV ι, ∀ x ∈ Reg t J p q \ Q,
    f x ∈ Reg t J p q \ Q ∧ T.MAdj t x (f x) ∧ f (f x) = x

/-- The embedding of `H(T|J, t|J)` into `H(T, t)`. -/
def shift (p q : ℕ) : MV ι → MV ι
  | .u j => .u (p + j)
  | .v k => .v (q + k)
  | .w i => .w i

/-- Its inverse. -/
def unshift (p q : ℕ) : MV ι → MV ι
  | .u j => .u (j - p)
  | .v k => .v (k - q)
  | .w i => .w i

omit [DecidableEq ι] in
theorem unshift_shift (p q : ℕ) (x : MV ι) : unshift p q (shift p q x) = x := by
  cases x <;> simp [shift, unshift]

variable {T}

theorem mem_alpha_restrict {J : Finset ι} {i : ι} :
    i ∈ (T.restrict J).α ↔ i ∈ T.α ∧ i ∈ J := by
  simp [Strip.restrict]

theorem marc_shift {t : ι → Bool} {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) {x y : MV ι}
    (hxy : (T.restrict J).MArc t x y) : T.MArc t (shift p q x) (shift p q y) := by
  have hl := restrict_len T h
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  have hA : ∀ i ∈ J, T.rkA i = p + (T.restrict J).rkA i := fun i hi ↦ seg_idxOf T.nodup h3 hi
  have hB : ∀ i ∈ J, T.rkB i = q + (T.restrict J).rkB i :=
    fun i hi ↦ seg_idxOf (beta_nodup T) h4 hi
  cases hxy with
  | rowA j hj => exact .rowA (p + j) (by omega)
  | rowB k hk => exact .rowB (q + k) (by omega)
  | spoke i hi ht =>
    obtain ⟨hi, hJ⟩ := mem_alpha_restrict.mp hi
    simp only [shift, ← hA i hJ, ← hB i hJ]
    exact .spoke i hi ht
  | spokeA i hi ht =>
    obtain ⟨hi, hJ⟩ := mem_alpha_restrict.mp hi
    simp only [shift, ← hA i hJ]
    exact .spokeA i hi ht
  | spokeB i hi ht =>
    obtain ⟨hi, hJ⟩ := mem_alpha_restrict.mp hi
    simp only [shift, ← hB i hJ]
    exact .spokeB i hi ht

/-- A perfect matching of `H(T|J, t|J) - Q_J`, seen in `H(T, t)`. -/
theorem locPM_of_hasPM {t : ι → Bool} {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q)
    {a a' b b' : Bool}
    (hpm : (T.restrict J).HasPM t ((T.restrict J).endSet a a' b b')) :
    LocPM T t J p q (BQ J.card p q a a' b b') := by
  have hl := restrict_len T h
  have hpos : 0 < J.card := h.1.card_pos
  have hJ : ∀ i ∈ J, i ∈ T.α := fun i hi ↦ ((seg_mem T.nodup h.2.2.2.1 i).mp hi).1
  obtain ⟨f, hf⟩ := hpm
  have m1 : ∀ x ∈ Reg t J p q \ BQ J.card p q a a' b b',
      unshift p q x ∈ (T.restrict J).mverts t \ (T.restrict J).endSet a a' b b' ∧
        shift p q (unshift p q x) = x := by
    rintro (j | k | i) ⟨hx, hq⟩
    · simp only [Reg, BQ, Set.mem_ofPred_eq] at hx hq
      refine ⟨⟨by simp only [unshift, Strip.mverts, Set.mem_ofPred_eq]; omega, fun hh ↦ hq ?_⟩,
        by simp only [shift, unshift, MV.u.injEq]; omega⟩
      simp only [unshift, Strip.endSet, Set.mem_ofPred_eq, MV.u.injEq, reduceCtorEq, false_and,
        or_false] at hh
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h2, by omega⟩
      · exact .inr ⟨h2, by omega⟩
    · simp only [Reg, BQ, Set.mem_ofPred_eq] at hx hq
      refine ⟨⟨by simp only [unshift, Strip.mverts, Set.mem_ofPred_eq]; omega, fun hh ↦ hq ?_⟩,
        by simp only [shift, unshift, MV.v.injEq]; omega⟩
      simp only [unshift, Strip.endSet, Set.mem_ofPred_eq, MV.v.injEq, reduceCtorEq, false_and,
        false_or] at hh
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h2, by omega⟩
      · exact .inr ⟨h2, by omega⟩
    · refine ⟨⟨⟨mem_alpha_restrict.mpr ⟨hJ i hx.1, hx.1⟩, hx.2⟩, ?_⟩, rfl⟩
      simp [unshift, Strip.endSet]
  have m2 : ∀ x ∈ (T.restrict J).mverts t \ (T.restrict J).endSet a a' b b',
      shift p q x ∈ Reg t J p q \ BQ J.card p q a a' b b' := by
    rintro (j | k | i) ⟨hx, hq⟩
    · have hx' : j < (T.restrict J).len := hx
      refine ⟨⟨by omega, by omega⟩, fun hh ↦ hq ?_⟩
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨by rw [show j = 0 by omega], h1⟩
      · exact .inr (.inl ⟨by rw [show j = (T.restrict J).len - 1 by omega], h1⟩)
    · have hx' : k < (T.restrict J).len := hx
      refine ⟨⟨by omega, by omega⟩, fun hh ↦ hq ?_⟩
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr (.inr (.inl ⟨by rw [show k = 0 by omega], h1⟩))
      · exact .inr (.inr (.inr ⟨by rw [show k = (T.restrict J).len - 1 by omega], h1⟩))
    · exact ⟨⟨(mem_alpha_restrict.mp hx.1).2, hx.2⟩, fun hh ↦ hh⟩
  refine ⟨fun x ↦ shift p q (f (unshift p q x)), fun x hx ↦ ?_⟩
  obtain ⟨g1, g2⟩ := m1 x hx
  obtain ⟨g3, g4, g5⟩ := hf _ g1
  refine ⟨m2 _ g3, ?_, ?_⟩
  · have := g4.imp (marc_shift h) (marc_shift h)
    rwa [g2] at this
  · simp only [unshift_shift, g5, g2]

theorem toFinset_restrict {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q) :
    (T.restrict J).labels = J := by
  ext i
  rw [Strip.labels, List.mem_toFinset, mem_alpha_restrict]
  exact ⟨fun h ↦ h.2, fun hi ↦ ⟨((seg_mem T.nodup h.2.2.2.1 i).mp hi).1, hi⟩⟩

/-- The matching of a block with at least two labels. -/
theorem locPM_block (hA : FourAStatement) (hB : FourBStatement) (hAlt : AltStatement)
    (hPos : PosStatement) {t : ι → Bool} {J : Finset ι} {p q : ℕ} (h : T.IsBlockAt J p q)
    (h2 : 2 ≤ J.card)
    (hC : Strip.tOdd t J ∨
      (Odd J.card ∧ ∀ J', J' ⊆ J → T.IsBlock J' → Even J'.card → ¬ Strip.tOdd t J'))
    {a a' b b' : Bool} (ha : ¬ (a = true ∧ a' = true)) (hb : ¬ (b = true ∧ b' = true))
    (hpar : Strip.tOdd t J ↔ (a || a') ≠ (b || b')) :
    LocPM T t J p q (BQ J.card p q a a' b b') := by
  apply locPM_of_hasPM h
  have hl := restrict_len T h
  have hlab := toFinset_restrict h
  by_cases h1 : bcount a a' b b' ≤ 1
  · refine hA ι _ t a a' b b' (by omega) h1 ?_
    rw [hlab, hpar]
    revert h1 ha hb
    clear hpar
    revert a a' b b'
    decide
  · have h1' : bcount a a' b b' = 2 ∧ (a || a') = (b || b') ∧ a ≠ a' := by
      revert h1 ha hb
      clear hpar
      revert a a' b b'
      decide
    obtain ⟨hb2, hab, haa⟩ := h1'
    have ht : ¬ Strip.tOdd t J := fun ho ↦ hpar.mp ho hab
    obtain ⟨hodd, hC2⟩ := hC.resolve_left ht
    by_contra hno
    obtain ⟨𝒥, sα, sβ, hO⟩ := hB ι _ t a a' b b' (by omega) hb2 (by rwa [hlab]) hno
    obtain ⟨-, -, hAn, -⟩ := hAlt ι _ t a a' b b' 𝒥 sα sβ (by omega) hO
    obtain ⟨-, hPn, -⟩ := hPos ι (T.restrict J) 𝒥 (fun J' hJ' ↦ (hO.blocks J' hJ').1) hO.disjoint
    have hz : (𝒥.filter fun J ↦ Even J.card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro J' hJ' he
      obtain ⟨g1, g2⟩ := isBlock_of_restrict T ⟨p, q, h⟩ (hO.blocks J' hJ').1
      exact hC2 J' g1 g2 he (hO.O1 J' hJ').1
    rw [hz, Finset.card_empty, hl, Nat.odd_iff.mp hodd] at hPn
    exact haa (hAn.mp (Nat.odd_iff.mpr hPn))

/-- The matching of a single label. -/
theorem locPM_single {t : ι → Bool} {i : ι} {p q : ℕ} (hi : i ∈ T.α) (hp : T.rkA i = p)
    (hq : T.rkB i = q) {a a' b b' : Bool} (hpar : t i = true ↔ (a || a') ≠ (b || b')) :
    LocPM T t {i} p q (BQ (Finset.card {i}) p q a a' b b') := by
  subst hp hq
  have e1 : ∀ j, MV.u j ∈ Reg t {i} (T.rkA i) (T.rkB i) \
      BQ (Finset.card {i}) (T.rkA i) (T.rkB i) a a' b b' ↔ j = T.rkA i ∧ (a || a') = false := by
    intro j
    simp only [Reg, BQ, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.card_singleton]
    cases a <;> cases a' <;> simp <;> omega
  have e2 : ∀ j, MV.v j ∈ Reg t {i} (T.rkA i) (T.rkB i) \
      BQ (Finset.card {i}) (T.rkA i) (T.rkB i) a a' b b' ↔ j = T.rkB i ∧ (b || b') = false := by
    intro j
    simp only [Reg, BQ, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.card_singleton]
    cases b <;> cases b' <;> simp <;> omega
  have e3 : ∀ x, MV.w x ∈ Reg t {i} (T.rkA i) (T.rkB i) \
      BQ (Finset.card {i}) (T.rkA i) (T.rkB i) a a' b b' ↔ x = i ∧ t x = true := by
    intro x
    simp [Reg, BQ]
  unfold LocPM
  generalize Reg t {i} (T.rkA i) (T.rkB i) \
    BQ (Finset.card {i}) (T.rkA i) (T.rkB i) a a' b b' = S at e1 e2 e3 ⊢
  cases ht : t i with
  | false =>
    rw [ht] at hpar
    have hab : (a || a') = (b || b') := by
      by_contra hc
      exact Bool.false_ne_true (hpar.mpr hc)
    refine ⟨fun x ↦ match x with
      | .u _ => .v (T.rkB i)
      | .v _ => .u (T.rkA i)
      | .w x => .w x, ?_⟩
    rintro (j | k | x) hx
    · obtain ⟨rfl, h1⟩ := (e1 j).mp hx
      exact ⟨(e2 _).mpr ⟨rfl, hab ▸ h1⟩, .inl (.spoke i hi ht), rfl⟩
    · obtain ⟨rfl, h1⟩ := (e2 k).mp hx
      exact ⟨(e1 _).mpr ⟨rfl, hab ▸ h1⟩, .inr (.spoke i hi ht), rfl⟩
    · obtain ⟨rfl, h1⟩ := (e3 x).mp hx
      simp [ht] at h1
  | true =>
    have hab := hpar.mp ht
    cases hA : (a || a') with
    | false =>
      have hB : (b || b') = true := by
        cases hB : (b || b')
        · exact absurd (hA.trans hB.symm) hab
        · rfl
      refine ⟨fun x ↦ match x with
        | .u _ => .w i
        | .v k => .v k
        | .w _ => .u (T.rkA i), ?_⟩
      rintro (j | k | x) hx
      · obtain ⟨rfl, h1⟩ := (e1 j).mp hx
        exact ⟨(e3 _).mpr ⟨rfl, ht⟩, .inl (.spokeA i hi ht), rfl⟩
      · have := ((e2 k).mp hx).2
        simp [hB] at this
      · obtain ⟨rfl, h1⟩ := (e3 x).mp hx
        exact ⟨(e1 _).mpr ⟨rfl, hA⟩, .inr (.spokeA x hi ht), rfl⟩
    | true =>
      have hB : (b || b') = false := by
        cases hB : (b || b')
        · rfl
        · exact absurd (hA.trans hB.symm) hab
      refine ⟨fun x ↦ match x with
        | .u j => .u j
        | .v _ => .w i
        | .w _ => .v (T.rkB i), ?_⟩
      rintro (j | k | x) hx
      · have := ((e1 j).mp hx).2
        simp [hA] at this
      · obtain ⟨rfl, h1⟩ := (e2 k).mp hx
        exact ⟨(e3 _).mpr ⟨rfl, ht⟩, .inr (.spokeB i hi ht), rfl⟩
      · obtain ⟨rfl, h1⟩ := (e3 x).mp hx
        exact ⟨(e2 _).mpr ⟨rfl, hB⟩, .inl (.spokeB x hi ht), rfl⟩

end Comp
end SignedPermutationSnarks
end GraphPuzzles
