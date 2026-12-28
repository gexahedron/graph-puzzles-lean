module

public import GraphPuzzles.FrankPermutation.FMoveMark
public import GraphPuzzles.RemovableCircuits.PathCover

@[expose] public section

/-!
# Two marks, blocked roots and the parity lemma

The contract theorems of the lane: `rootSetsStatement`, `oddStatement`, `twoMarksStatement`,
`blockStatement`, `parityStatement`, `hamiltonParityStatement`, that is, the facts at the beginning
of Section 3 and Lemmas 3.1 to 3.4 of *Graph Puzzles IV.9*.
-/

namespace GraphPuzzles
namespace FrankPermutation
namespace FMove

open LoopMultigraph RemovableCircuits Frank FiveFlowOddness BergeFulkersonPermutation
open BergeFulkersonPermutation.Cover

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {r : Fin n}

/-- The facts at the beginning of Section 3. -/
theorem rootSetsStatement : RootSetsStatement := fun _ _ _ hn _ ↦
  ⟨K_eq, degree_J hn, degree_K hn, degree_Q hn, degree_P hn, degree_S⟩

/-- Lemma 3.1 (`fr:odd`). -/
theorem oddStatement : OddStatement := by
  intro n π r hn h3
  constructor
  · intro h
    have hev : ∀ v, ¬ Odd (comp (permGraph π) (KSet π r) v).card := by
      intro v
      rw [comp_parity, not_not]
      exact ⟨fun h1 ↦ h1.trans h, fun h1 ↦ h1.trans (fconn_symm h)⟩
    refine ⟨?_, colourable_of_even hn h3 hev⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro X hX
    simp only [oddComponents, comps, Finset.mem_filter, Finset.mem_image] at hX
    obtain ⟨⟨v, -, rfl⟩, hv⟩ := hX
    exact hev v hv
  · intro h
    ext X
    simp only [oddComponents, comps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨v, rfl⟩, hv⟩
      rw [comp_parity] at hv
      by_cases h1 : FConn (permGraph π) (KSet π r) v (false, r)
      · exact .inl (comp_eq h1)
      · refine .inr (comp_eq ?_)
        by_contra h2
        exact hv ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
    · have hr : ∀ v, FConn (permGraph π) (KSet π r) v v := fun _ ↦ .refl
      rintro (rfl | rfl)
      · exact ⟨⟨_, rfl⟩, (comp_parity _).2 fun h1 ↦ h (h1.1 (hr _))⟩
      · exact ⟨⟨_, rfl⟩, (comp_parity _).2 fun h1 ↦ h (fconn_symm (h1.2 (hr _)))⟩

/-- Lemma 3.2 (`fr:marks`). -/
theorem twoMarksStatement (h : TwoMarksQStatement) : TwoMarksStatement := by
  rintro n π r hn h5 hr T a b U hm ⟨⟨y, ⟨e, he, hj⟩, t, ht, hl⟩, z, ⟨d, hd, hdz⟩, s, hs, hz⟩
  have hab := marks_apart hm.ne hr hm.sub hm.cover
  have hbz : FConn (permGraph π) (KSet π r) b z := fconn_joins hd hdz
  obtain ⟨T₁, a₁, U₁, hm₁, ⟨y₁, ⟨e₁, he₁, hj₁⟩, t₁, ht₁, hl₁⟩, ha₁, hk₁⟩ :=
    move_first hn hm he hj ht hl
  obtain ⟨hs₁, hz₁⟩ := (hk₁ z (fun h1 ↦ hab (h1.trans (fconn_symm hbz))) s hs).2 hz
  obtain ⟨T₂, b₂, U₂, hm₂, ⟨z₂, ⟨d₂, hd₂, hj₂⟩, s₂, hs₂, hl₂⟩, -, hk₂⟩ :=
    move_first hn (marked_symm hm₁) hd (joins_symm hdz) hs₁ (leaves_neg.2 hz₁)
  have hay : FConn (permGraph π) (KSet π r) a y₁ :=
    ha₁.trans (fconn_joins (Finset.mem_union_left _ he₁) (joins_symm hj₁))
  obtain ⟨ht₂, hy₂⟩ := (hk₂ y₁ (fun h1 ↦ hab (hay.trans (fconn_symm h1))) t₁ ht₁).2
    (enters_neg.2 hl₁)
  exact h n π r hn h5 hr T₂ a₁ b₂ _ (marked_symm hm₂)
    ⟨⟨y₁, ⟨e₁, he₁, hj₁⟩, t₁, ht₂, leaves_neg.2 hy₂⟩,
      z₂, ⟨d₂, hd₂, joins_symm hj₂⟩, s₂, hs₂, enters_neg.2 hl₂⟩

/-- The second case of Lemma 3.1: if the ends of the root spoke are on one circuit of `K`, there
is a Frank pair. -/
theorem pair_of_conn (hC : ColourStatement.{0, 0}) (hM : ModelCutsStatement) (hn : n % 2 = 1)
    (h3 : 3 ≤ n) (h : FConn (permGraph π) (KSet π r) (false, r) (true, π r)) :
    HasPair (permGraph π) := by
  obtain ⟨c, hc⟩ := ((oddStatement n π r hn h3).1 h).2
  obtain ⟨⟨F, U, hF, hU, hF0, hU0⟩, h2⟩ := hC _ _ (permGraph π)
    (fun v ↦ Path.degree_perm v) (hM n π h3).2.1 c hc
  exact ⟨_, _, (h2 F U hF hU hF0 hU0).1⟩

/-- Only the edges with a nonzero value contribute to the divergence. -/
theorem div_support {S : Finset (PEdge n)} {U : PEdge n → ℤ} (h : ∀ e, e ∉ S → U e = 0)
    (v : Bool × Fin n) :
    divergence (permGraph π) U v = ∑ e ∈ S, con (permGraph π) e (U e) v := by
  rw [div_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
  rw [h e he, con_zero]

/-! ### The parity lemma -/

/-- Lemma 3.4 (`fr:parity`) with a parity function. -/
theorem parityStatement (hQ : TwoMarksQStatement) (hC : ColourStatement.{0, 0})
    (hM : ModelCutsStatement) : ParityStatement := by
  rintro n π r hn h5 T a b χ hT hc hχ ha hb ⟨y, hy, e, he, hj⟩ ⟨z, hz, d, hd, hdz⟩
  by_cases hr : FConn (permGraph π) (KSet π r) (false, r) (true, π r)
  · exact pair_of_conn hC hM hn (by omega) hr
  have hab : a ≠ b := by rintro rfl; simp [ha] at hb
  have hap := marks_apart hab hr hT hc
  have hdis : Disjoint (JSet π r) T := disjoint_JK.mono_right hT
  have hχJ := fun e (he : e ∈ JSet π r) ↦ hχ e (Finset.mem_union_left _ he)
  have hχT := fun e (he : e ∈ T) ↦ hχ e (Finset.mem_union_right _ he)
  let U : PEdge n → ℤ := fun e ↦
    if e ∈ JSet π r then (if χ ((permGraph π).endAt e 0) = false then 1 else -1)
    else if e ∈ T then (if χ ((permGraph π).endAt e 0) = true then 1 else -1) else 0
  have hUJ : ∀ e ∈ JSet π r, U e = if χ ((permGraph π).endAt e 0) = false then 1 else -1 :=
    fun e he ↦ by simp only [U, he, ↓reduceIte]
  have hUT : ∀ e ∈ T, U e = if χ ((permGraph π).endAt e 0) = true then 1 else -1 :=
    fun e he ↦ by
      have h1 := Finset.disjoint_right.1 hdis he
      simp only [U, he, h1, ↓reduceIte]
  have hU0 : ∀ e, e ∉ JSet π r ∪ T → U e = 0 := by
    intro e he
    simp only [Finset.mem_union, not_or] at he
    simp only [U, he.1, he.2, ↓reduceIte]
  have hm : IsMarked π r T a b U := by
    refine ⟨hab, hT, hc, ⟨hU0, fun e he ↦ ?_⟩, fun v ↦ ?_⟩
    · rcases Finset.mem_union.1 he with he | he
      · rw [hUJ e he]; split_ifs <;> simp
      · rw [hUT e he]; split_ifs <;> simp
    · have h1 : divergence (permGraph π) U v =
          ∑ e ∈ JSet π r ∪ T, con (permGraph π) e (U e) v :=
        div_support hU0 v
      rw [h1, Finset.sum_union hdis, Finset.sum_congr rfl fun e he ↦ by rw [hUJ e he],
        Finset.sum_congr (s₁ := T) rfl fun e he ↦ by rw [hUT e he], div_colour false hχJ,
        div_colour true hχT, degree_J hn, hc]
      by_cases h2 : v = a
      · subst h2; simp [ha]
      · by_cases h3 : v = b
        · subst h3; simp [hb, h2]
        · cases h4 : χ v <;> simp [h2, h3]
  -- the edges of `T` at the two neighbours
  have hedge : ∀ x, x ≠ a → x ≠ b → ∃ t ∈ T, (permGraph π).endAt t 0 = x ∨
      (permGraph π).endAt t 1 = x := fun x h1 h2 ↦
    exists_edge (by rw [hc]; simp [h1, h2])
  have hay : FConn (permGraph π) (KSet π r) a y := fconn_joins he (joins_symm hj)
  have hbz : FConn (permGraph π) (KSet π r) b z := fconn_joins hd hdz
  refine twoMarksStatement hQ n π r hn h5 hr T a b U hm ⟨⟨y, ⟨e, he, hj⟩, ?_⟩,
    z, ⟨d, hd, hdz⟩, ?_⟩
  · obtain ⟨t, ht, h1⟩ := hedge y (fun h ↦ by simp [h, ha] at hy) fun h ↦ hap (h ▸ hay)
    refine ⟨t, ht, ?_⟩
    have h2 := hχT t ht
    unfold Leaves
    rw [hUT t ht]
    rcases h1 with h1 | h1
    · exact .inl ⟨h1, by simp [h1, hy]⟩
    · rw [h1, hy] at h2
      exact .inr ⟨h1, by simp [h2]⟩
  · obtain ⟨t, ht, h1⟩ := hedge z (fun h ↦ hap (fconn_symm (h ▸ hbz))) fun h ↦ by
      simp [h, hb] at hz
    refine ⟨t, ht, ?_⟩
    have h2 := hχT t ht
    unfold Enters
    rw [hUT t ht]
    rcases h1 with h1 | h1
    · exact .inr ⟨h1, by simp [h1, hz]⟩
    · rw [h1, hz] at h2
      exact .inl ⟨h1, by simp [h2]⟩

/-- Lemma 3.4 (`fr:parity`) as printed. -/
theorem hamiltonParityStatement (hQ : TwoMarksQStatement) (hC : ColourStatement.{0, 0})
    (hM : ModelCutsStatement) : HamiltonParityStatement := by
  rintro n π r hn h5 T a b pos hT hc - ha hb - hpos ⟨y, hy, he⟩ ⟨z, hz, hd⟩
  refine parityStatement hQ hC hM n π r hn h5 T a b (fun v ↦ decide (pos v % 2 = 1)) hT hc
    (fun e he ↦ ?_) (by simp [ha]) (by simp; omega) ⟨y, by simpa using hy, he⟩
    ⟨z, by simpa using hz, hd⟩
  have h := hpos e he
  rw [ne_eq, decide_eq_decide]
  omega

/-! ### Blocked roots -/

/-- The sum of the contributions at a vertex of degree one. -/
theorem sum_one {N : Finset (PEdge n)} {U : PEdge n → ℤ} {v : Bool × Fin n} {e : PEdge n}
    (hd : (permGraph π).degreeIn N v = 1) (he : e ∈ N) (hU : U e = 1 ∨ U e = -1) :
    (Leaves (permGraph π) U e v → ∑ d ∈ N, con (permGraph π) d (U d) v = 1) ∧
    (Enters (permGraph π) U e v → ∑ d ∈ N, con (permGraph π) d (U d) v = -1) := by
  have h1 := inc_le (G := permGraph π) he v
  have h2 : 0 < inc (permGraph π) e v →
      ∑ d ∈ N, con (permGraph π) d (U d) v = con (permGraph π) e (U e) v := by
    intro hp
    refine Finset.sum_eq_single_of_mem e he fun d hdN hde ↦ ?_
    have h3 : ¬ 0 < inc (permGraph π) d v := fun h ↦ hde (eq_of_degree hd.le hdN he h hp)
    have h4 : (permGraph π).endAt d 0 ≠ v := fun h ↦ h3 (inc_pos (.inl h))
    have h5 : (permGraph π).endAt d 1 ≠ v := fun h ↦ h3 (inc_pos (.inr h))
    simp [con, h4, h5]
  rw [hd] at h1
  constructor
  · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · have h5 : (permGraph π).endAt e 1 ≠ v := fun h ↦ by simp [inc, h3, h] at h1
      rw [h2 (inc_pos (.inl h3))]
      simp only [con, h3, h5, ↓reduceIte]
      omega
    · have h5 : (permGraph π).endAt e 0 ≠ v := fun h ↦ by simp [inc, h3, h] at h1
      rw [h2 (inc_pos (.inr h3))]
      simp only [con, h3, h5, ↓reduceIte]
      omega
  · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · have h5 : (permGraph π).endAt e 0 ≠ v := fun h ↦ by simp [inc, h3, h] at h1
      rw [h2 (inc_pos (.inr h3))]
      simp only [con, h3, h5, ↓reduceIte]
      omega
    · have h5 : (permGraph π).endAt e 1 ≠ v := fun h ↦ by simp [inc, h3, h] at h1
      rw [h2 (inc_pos (.inl h3))]
      simp only [con, h3, h5, ↓reduceIte]
      omega

/-- A cyclic direction of the circuits of `P ∪ S`. -/
def IsCyc (π : Equiv.Perm (Fin n)) (r : Fin n) (U : PEdge n → ℤ) : Prop :=
  IsSigns (PSet π r ∪ SSet r) U ∧ ∀ v, divergence (permGraph π) U v = 0

/-- The spoke at `v` leaves `v`. -/
def Out (π : Equiv.Perm (Fin n)) (r : Fin n) (U : PEdge n → ℤ) (v : Bool × Fin n) : Prop :=
  ∃ s ∈ SSet r, Leaves (permGraph π) U s v

theorem out_or {U : PEdge n → ℤ} (h : IsCyc π r U) {v : Bool × Fin n} (hv : lab π v ≠ r) :
    Out π r U v ∨ Out π r (fun e ↦ -U e) v := by
  obtain ⟨s, hs, h1⟩ := exists_edge (G := permGraph π) (N := SSet r) (x := v)
    (by rw [degree_S]; simp [hv])
  rcases leaves_or_enters h.1 (Finset.mem_union_right _ hs) h1 with h2 | h2
  · exact .inl ⟨s, hs, h2⟩
  · exact .inr ⟨s, hs, leaves_neg.2 h2⟩

/-- If the edge of `P` at `v` does not leave `v`, then the spoke does. -/
theorem out_of_not (hn : n % 2 = 1) {U : PEdge n → ℤ} (h : IsCyc π r U) {v : Bool × Fin n}
    (hv : lab π v ≠ r) (hP : ¬ ∃ e ∈ PSet π r, Leaves (permGraph π) U e v) : Out π r U v := by
  have hdS : (permGraph π).degreeIn (SSet r) v = 1 := by rw [degree_S]; simp [hv]
  have hdP : (permGraph π).degreeIn (PSet π r) v = 1 := by rw [degree_P hn]; simp [hv]
  obtain ⟨s, hs, h1⟩ := exists_edge (G := permGraph π) (N := SSet r) (x := v) (by omega)
  obtain ⟨p, hp, h2⟩ := exists_edge (G := permGraph π) (N := PSet π r) (x := v) (by omega)
  have hs' := Finset.mem_union_right (PSet π r) hs
  have hp' := Finset.mem_union_left (SSet r) hp
  have h3 := (leaves_or_enters h.1 hp' h2).resolve_left fun h4 ↦ hP ⟨p, hp, h4⟩
  refine ⟨s, hs, (leaves_or_enters h.1 hs' h1).resolve_right fun h4 ↦ ?_⟩
  have h5 : divergence (permGraph π) U v =
      ∑ e ∈ PSet π r ∪ SSet r, con (permGraph π) e (U e) v :=
    div_support h.1.1 v
  rw [Finset.sum_union disjoint_PS, (sum_one hdP hp (h.1.2 p hp')).2 h3,
    (sum_one hdS hs (h.1.2 s hs')).2 h4, h.2 v] at h5
  omega

theorem cyc_neg {U : PEdge n → ℤ} (h : IsCyc π r U) : IsCyc π r fun e ↦ -U e :=
  ⟨signs_neg h.1, fun v ↦ by rw [div_neg, h.2, neg_zero]⟩

/-- The two rim neighbours of the end of the root spoke on the rim `b`. -/
theorem nbr (hn : n % 2 = 1) (h3 : 3 ≤ n) (b : Bool) {q : Fin n}
    (hq : q = sh (if b then π r else r) 1 ∨ q = sh (if b then π r else r) (n - 1)) :
    lab π (b, q) ≠ r ∧
      ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e (b, q) (b, if b then π r else r) := by
  have hrank : ∀ k < n, rank π r (b, sh (if b then π r else r) k) = k := fun k hk ↦ off_sh _ hk
  rcases hq with rfl | rfl
  · refine ⟨fun h ↦ ?_, .inl (b, if b then π r else r), ?_, .inr ⟨rfl, ?_⟩⟩
    · rw [lab_eq, hrank 1 (by omega)] at h
      omega
    · refine Finset.mem_union_left _ (inl_mem_Q.2 ?_)
      have h := hrank 0 (by omega)
      rw [sh_zero] at h
      rw [h]
    · exact congrArg (Prod.mk b) (finRotate_eq_sh _)
  · refine ⟨fun h ↦ ?_, .inl (b, sh (if b then π r else r) (n - 1)), ?_, .inl ⟨rfl, ?_⟩⟩
    · rw [lab_eq, hrank _ (by omega)] at h
      omega
    · refine Finset.mem_union_left _ (inl_mem_Q.2 ?_)
      rw [hrank _ (by omega)]
      omega
    · refine congrArg (Prod.mk b) ((finRotate_eq_sh _).trans ?_)
      rw [sh_sh]
      apply Fin.ext
      simp only [sh, Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt (Fin.isLt _)]

/-- The first application of Lemma 3.2, `T = S`: a neighbour of `A_r` left by its spoke and a
neighbour of `B_r` entered by its spoke. -/
theorem pair_of_nbrs (hT : TwoMarksStatement) (hn : n % 2 = 1) (h5 : 5 ≤ n)
    (hr : ¬ FConn (permGraph π) (KSet π r) (false, r) (true, π r)) {U : PEdge n → ℤ}
    (hU : IsCyc π r U) {y z : Bool × Fin n}
    (hy : ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e y (false, r))
    (hz : ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e z (true, π r))
    (h1 : Out π r U y) (h2 : Out π r (fun e ↦ -U e) z) : HasPair (permGraph π) := by
  have hne : ∀ s ∈ SSet r, Function.update U (.inr r) 1 s = U s := by
    intro s hs
    refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact absurd rfl (inr_mem_S.1 hs)
  have hU0 : U (.inr r) = 0 := hU.1.1 _ (by simp [inr_mem_P, inr_mem_S])
  have hJ : JSet π r ∪ SSet r = insert (.inr r) (PSet π r ∪ SSet r) := by
    rw [JSet, Finset.insert_union]
  refine hT n π r hn h5 hr (SSet r) (false, r) (true, π r) (Function.update U (.inr r) 1)
    ⟨by simp, Finset.subset_union_right, fun v ↦ ?_, ?_, fun v ↦ ?_⟩ ⟨⟨y, hy, ?_⟩, z, ?_, ?_⟩
  · simp only [degree_S, lab_root_iff]
  · rw [hJ]
    constructor
    · intro e he
      simp only [Finset.mem_insert, not_or] at he
      rw [Function.update_of_ne he.1, hU.1.1 e he.2]
    · intro e he
      by_cases h : e = .inr r
      · rw [h, Function.update_self]; exact .inl rfl
      · rw [Function.update_of_ne h]
        exact hU.1.2 e ((Finset.mem_insert.1 he).resolve_left h)
  · rw [div_update, hU.2, hU0, con_zero]
    simp only [con, permGraph, Matrix.cons_val_zero, Matrix.cons_val_one, @eq_comm _ _ v]
    by_cases h : v = (false, r)
    · simp [h]
    · by_cases h' : v = (true, π r) <;> simp [h, h']
  · obtain ⟨s, hs, h⟩ := h1
    refine ⟨s, hs, ?_⟩
    unfold Leaves at h ⊢
    rwa [hne s hs]
  · obtain ⟨e, he, h⟩ := hz
    exact ⟨e, he, joins_symm h⟩
  · obtain ⟨s, hs, h⟩ := h2
    refine ⟨s, hs, ?_⟩
    rw [leaves_neg] at h
    unfold Enters at h ⊢
    rwa [hne s hs]

/-- Reversal of the circuit of `x`, if necessary, so that the spoke at `x` leaves `x`; the spokes
at the vertices of the other circuits are kept. -/
theorem exists_out {U : PEdge n → ℤ} (hU : IsCyc π r U) {x : Bool × Fin n} (hx : lab π x ≠ r) :
    ∃ U', IsCyc π r U' ∧ Out π r U' x ∧
      ∀ v, ¬ FConn (permGraph π) (PSet π r ∪ SSet r) x v → Out π r (fun e ↦ -U e) v →
        Out π r (fun e ↦ -U' e) v := by
  rcases out_or hU hx with h | ⟨s, hs, h⟩
  · exact ⟨U, hU, h, fun _ _ h ↦ h⟩
  have hcl := comp_closed (G := permGraph π) (PSet π r ∪ SSet r) x
  refine ⟨flip (permGraph π) (comp (permGraph π) (PSet π r ∪ SSet r) x) U,
    ⟨flip_signs hU.1 _, flip_div hU.1 hcl hU.2⟩, ⟨s, hs, ?_⟩, fun v hv ↦ ?_⟩
  · exact (((flip_leaves hcl (Finset.mem_union_right _ hs) x).1 (mem_comp.2 .refl)).1).2
      (leaves_neg.1 h)
  · rintro ⟨t, ht, h1⟩
    refine ⟨t, ht, leaves_neg.2 ?_⟩
    exact (((flip_leaves hcl (Finset.mem_union_right _ ht) v).2
      fun h ↦ hv (mem_comp.1 h)).2).2 (leaves_neg.1 h1)

/-- Lemma 3.3 (`fr:block`). -/
theorem blockStatement (hQ : TwoMarksQStatement) (hC : ColourStatement.{0, 0})
    (hD : DirectionStatement.{0, 0}) (hM : ModelCutsStatement) : BlockStatement := by
  intro n π r hn h5 hbl
  by_cases hr : FConn (permGraph π) (KSet π r) (false, r) (true, π r)
  · exact pair_of_conn hC hM hn (by omega) hr
  by_contra hno
  let Y : Bool → Bool × Fin n → Prop := fun b v ↦
    v = (b, sh (if b then π r else r) 1) ∨ v = (b, sh (if b then π r else r) (n - 1))
  have hY : ∀ b v, Y b v → lab π v ≠ r ∧
      ∃ e ∈ KSet π r, Bridge.Joins (permGraph π) e v (b, if b then π r else r) := by
    rintro b v (rfl | rfl)
    exacts [nbr hn (by omega) b (.inl rfl), nbr hn (by omega) b (.inr rfl)]
  have hroot : ∀ v, v ∈ rootNbrs π r ↔ Y false v ∨ Y true v := by
    intro v
    simp only [rootNbrs, Finset.mem_insert, Finset.mem_singleton, Y, Bool.false_eq_true,
      ↓reduceIte, or_assoc]
  -- no neighbours with different spokes
  have hdiff : ∀ U, IsCyc π r U → ∀ y z, Y false y → Y true z → Out π r U y →
      ¬ Out π r (fun e ↦ -U e) z := fun U hU y z hy hz h1 h2 ↦
    hno (pair_of_nbrs (twoMarksStatement hQ) hn h5 hr hU (hY _ y hy).2 (hY _ z hz).2 h1 h2)
  have hdiff' : ∀ U, IsCyc π r U → ∀ y z, Y false y → Y true z →
      Out π r (fun e ↦ -U e) y → ¬ Out π r U z := fun U hU y z hy hz h1 h2 ↦
    hdiff _ (cyc_neg hU) y z hy hz h1 (by simpa only [neg_neg] using h2)
  obtain ⟨U, hU, -, hU0⟩ := hD _ _ (permGraph π) (PSet π r ∪ SSet r)
  have hcyc : IsCyc π r U := ⟨hU, fun v ↦ hU0 v (by
    rw [degreeIn_union disjoint_PS, degree_P hn, degree_S]; split_ifs <;> rfl)⟩
  -- the neighbours lie on one circuit
  have hconn : ∀ y z, Y false y → Y true z →
      FConn (permGraph π) (PSet π r ∪ SSet r) y z := by
    intro y z hy hz
    by_contra hyz
    obtain ⟨U₁, hU₁, h1, -⟩ := exists_out (cyc_neg hcyc) (hY _ z hz).1
    obtain ⟨U₂, hU₂, h2, h3⟩ := exists_out (cyc_neg hU₁) (hY _ y hy).1
    exact hdiff U₂ hU₂ y z hy hz h2 (h3 z hyz (by simpa only [neg_neg] using h1))
  have hz₀ : Y true (true, sh (π r) 1) := .inl rfl
  have hy₀ : Y false (false, sh r 1) := .inl rfl
  have hall : ∀ v ∈ rootNbrs π r,
      FConn (permGraph π) (PSet π r ∪ SSet r) v (true, sh (π r) 1) := by
    intro v hv
    rcases (hroot v).1 hv with h | h
    · exact hconn v _ h hz₀
    · exact (fconn_symm (hconn _ v hy₀ h)).trans (hconn _ _ hy₀ hz₀)
  -- the directions of this circuit
  have hdir : ∀ U, IsCyc π r U → ∃ v, (Y false v ∨ Y true v) ∧ Out π r U v := by
    intro U hU
    by_contra h
    refine hbl ⟨fun v hv w hw ↦ (hall v hv).trans (fconn_symm (hall w hw)),
      U, hU.1, hU.2, fun v hv ↦ ?_⟩
    have hv' := (hroot v).1 hv
    by_contra hP
    exact h ⟨v, hv', out_of_not hn hU (hv'.elim (fun h ↦ (hY _ v h).1) fun h ↦ (hY _ v h).1) hP⟩
  obtain ⟨v, hv, h1⟩ := hdir U hcyc
  obtain ⟨w, hw, h2⟩ := hdir _ (cyc_neg hcyc)
  rcases hv with hv | hv
  · have h3 := (out_or hcyc (hY _ _ hz₀).1).resolve_right (hdiff U hcyc v _ hv hz₀ h1)
    rcases hw with hw | hw
    · exact hdiff' U hcyc w _ hw hz₀ h2 h3
    · exact hdiff U hcyc v w hv hw h1 h2
  · have h3 := (out_or hcyc (hY _ _ hy₀).1).resolve_right fun h ↦
      hdiff' U hcyc _ v hy₀ hv h h1
    rcases hw with hw | hw
    · exact hdiff' U hcyc w v hw hv h2 h1
    · exact hdiff U hcyc _ w hy₀ hw h3 h2

end FMove
end FrankPermutation
end GraphPuzzles
