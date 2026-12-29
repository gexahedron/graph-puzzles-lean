module

public import GraphPuzzles.SignedPermutationSnarks.ApiMain
public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.Core.Tactics

@[expose] public section

/-!
# Section 10: the `A`-runs of `K` as arcs of `C_A`

The `A`-path of a test is what remains of a rotation of the row `α`, read in one of the two
directions, when a non-empty initial part `c` (the label `r`, or the labels `x`, `y`) is removed.
The labels at the positions `a, …, b - 1` of the `A`-path form an arc `seg A a b`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S10Age

variable {ι : Type} [DecidableEq ι]

/-! ## Segments of a list -/

/-- The labels at the positions `a, …, b - 1`. -/
def seg (l : List ι) (a b : ℕ) : Finset ι := ((l.drop a).take (b - a)).toFinset

theorem mem_seg {l : List ι} (hl : l.Nodup) {a b : ℕ} (hab : a ≤ b) {i : ι} :
    i ∈ seg l a b ↔ i ∈ l ∧ a ≤ l.idxOf i ∧ l.idxOf i < b := by
  rw [seg, List.mem_toFinset, mem_take_drop_iff hl, Nat.add_sub_cancel' hab]

theorem card_seg {l : List ι} (hl : l.Nodup) {a b : ℕ} (hb : b ≤ l.length) :
    (seg l a b).card = b - a := by
  rw [seg, List.toFinset_card_of_nodup ((hl.sublist (List.drop_sublist _ _)).sublist
    (List.take_sublist _ _)), List.length_take, List.length_drop]
  omega

theorem isCycArc_seg {c A : List ι} (hc : c ≠ []) (hA : A.Nodup) {a b : ℕ} (hab : a < b)
    (hb : b ≤ A.length) : Strip.IsCycArc (c ++ A) (seg A a b) := by
  have hc' := List.length_pos_iff.mpr hc
  have hcard := card_seg hA (a := a) hb
  refine ⟨Finset.card_pos.mp (by omega), by rw [hcard, List.length_append]; omega,
    c.length + a, ?_⟩
  rw [hcard, List.rotate_eq_drop_append_take (by rw [List.length_append]; omega),
    ← List.drop_drop, List.drop_left, List.take_append_of_le_length (by
      rw [List.length_drop]; omega)]
  rfl

theorem cycAdj_rotate {l : List ι} (hl : l.Nodup) (s : ℕ) {i j : ι} :
    Strip.CycAdj (l.rotate s) i j ↔ Strip.CycAdj l i j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← List.rotate_rotate, Strip.cycAdj_rotate_one (List.nodup_rotate.mpr hl), ih]

/-- A label strictly inside the positions `a - 1, …, b` of `A` is not next to a label outside
these positions. -/
theorem not_cycAdj {c A : List ι} (hc : c ≠ []) (hn : (c ++ A).Nodup) {a b : ℕ} {i j : ι}
    (hi : i ∈ A) (h1 : a < A.idxOf i) (h2 : A.idxOf i + 1 < b) (hb : b ≤ A.length)
    (hj : j ∈ A → A.idxOf j < a ∨ b ≤ A.idxOf j) : ¬ Strip.CycAdj (c ++ A) i j := by
  have hc' := List.length_pos_iff.mpr hc
  have hd : ∀ k ∈ A, (c ++ A).idxOf k = c.length + A.idxOf k := fun k hk ↦
    List.idxOf_append_of_notMem fun h ↦ (List.nodup_append.mp hn).2.2 k h k hk rfl
  rintro ⟨-, hjL, -, h⟩
  have hjl := List.idxOf_lt_length_iff.mpr hjL
  have hpos : (c ++ A).idxOf j < c.length + a ∨ c.length + b ≤ (c ++ A).idxOf j := by
    by_cases hjA : j ∈ A
    · rw [hd j hjA]; have := hj hjA; omega
    · have hjc : j ∈ c := (List.mem_append.mp hjL).resolve_right hjA
      rw [List.idxOf_append_of_mem hjc]
      have := List.idxOf_lt_length_iff.mpr hjc
      omega
  rw [hd i hi] at h
  rw [List.length_append] at h hjl
  generalize (c ++ A).idxOf j = q at *
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rcases Nat.lt_or_ge (q + 1) (c.length + A.length) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h; omega
    · rw [show q + 1 = c.length + A.length by omega, Nat.mod_self] at h; omega

/-! ## The `A`-path in the row -/

omit [DecidableEq ι] in
theorem dirRow_nodup {d : Bool} {l : List ι} (hl : l.Nodup) : (dirRow d l).Nodup := by
  cases d
  · simpa [dirRow] using hl
  · simpa [dirRow] using hl

theorem isCycArc_dirRow {d : Bool} {l : List ι} {P : Finset ι} :
    Strip.IsCycArc (dirRow d l) P ↔ Strip.IsCycArc l P := by
  cases d
  · simpa [dirRow] using Strip.isCycArc_reverse
  · simp [dirRow]

theorem cycAdj_dirRow {d : Bool} {l : List ι} (hl : l.Nodup) {i j : ι} :
    Strip.CycAdj (dirRow d l) i j ↔ Strip.CycAdj l i j := by
  cases d
  · simpa [dirRow] using Strip.cycAdj_reverse hl
  · simp [dirRow]

theorem cons_labelsAfter {l : List ι} {r : ι} (h : r ∈ l) :
    r :: labelsAfter l r = l.rotate (l.idxOf r) := by
  have hk : l.idxOf r < l.length := List.idxOf_lt_length_iff.mpr h
  have h2 : l.rotate (l.idxOf r) = r :: (l.drop (l.idxOf r + 1) ++ l.take (l.idxOf r)) := by
    rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk]
    simp
  rw [labelsAfter, h2, List.tail_cons]

/-- The first label after `r` is the next label. -/
theorem labelsAfter_eq_cons {l : List ι} {r : ι} (h : r ∈ l) (h2 : 2 ≤ l.length) :
    labelsAfter l r = cycNext l r :: (labelsAfter l r).tail := by
  have h1 : (r :: labelsAfter l r)[1]? = l[(1 + l.idxOf r) % l.length]? := by
    rw [cons_labelsAfter h, List.getElem?_rotate (by omega)]
  have hlen := congrArg List.length (cons_labelsAfter h)
  rw [cycNext, List.getD_eq_getElem?_getD, Nat.add_comm (l.idxOf r) 1, ← h1]
  cases hL : labelsAfter l r with
  | nil => simp [hL] at hlen; omega
  | cons a L => simp

/-- `c ++ A` is a rotation of the row `α`, read in one of the two directions. -/
def Frame (T : Strip ι) (c A : List ι) : Prop :=
  c ≠ [] ∧ ∃ d s, c ++ A = (dirRow d T.α).rotate s

theorem frame_testE {T : Strip ι} {x : ι} (hx : x ∈ T.α) (h2 : 2 ≤ T.len) :
    Frame T [x, cycNext T.α x] (T.testE x).A := by
  refine ⟨by simp, true, T.α.idxOf x, ?_⟩
  change x :: cycNext T.α x :: (labelsAfter T.α x).tail = _
  rw [← labelsAfter_eq_cons hx h2, cons_labelsAfter hx]
  rfl

theorem frame_testR {T : Strip ι} {d : Bool} {r : ι} (hr : r ∈ T.α) :
    Frame T [r] (T.testR d r).A := by
  refine ⟨by simp, d, (dirRow d T.α).idxOf r, ?_⟩
  exact cons_labelsAfter (by cases d <;> simpa [dirRow] using hr)

theorem exists_frame {T : Strip ι} {Θ : TestGraph ι} {S K : Finset (TV ι)}
    (h : T.S10Fail Θ S K) : ∃ c, Frame T c Θ.A := by
  have h5 := h.five
  rcases h.test with ⟨d, r, hr, -, rfl⟩ | ⟨x, hx, -, rfl⟩
  · exact ⟨_, frame_testR hr⟩
  · exact ⟨_, frame_testE hx (by omega)⟩

namespace Frame

variable {T : Strip ι} {c A : List ι} (h : Frame T c A)
include h

theorem nodup : (c ++ A).Nodup := by
  obtain ⟨-, d, s, h⟩ := h
  rw [h]; exact List.nodup_rotate.mpr (dirRow_nodup T.nodup)

theorem nodupA : A.Nodup := (List.nodup_append.mp h.nodup).2.1

theorem labels_eq : T.labels = c.toFinset ∪ A.toFinset := by
  obtain ⟨-, d, s, h⟩ := h
  rw [← List.toFinset_append, h]
  ext i
  cases d <;> simp [Strip.labels, dirRow]

theorem notMem {i : ι} (hi : i ∈ c) : i ∉ A := fun hA ↦
  (List.nodup_append.mp h.nodup).2.2 i hi i hA rfl

theorem isCycArc {P : Finset ι} : Strip.IsCycArc (c ++ A) P ↔ Strip.IsCycArc T.α P := by
  obtain ⟨-, d, s, h⟩ := h
  rw [h, Strip.isCycArc_rotate, isCycArc_dirRow]

theorem cycAdj {i j : ι} : Strip.CycAdj (c ++ A) i j ↔ Strip.CycAdj T.α i j := by
  obtain ⟨-, d, s, h⟩ := h
  rw [h, cycAdj_rotate (dirRow_nodup T.nodup), cycAdj_dirRow T.nodup]

theorem arc {a b : ℕ} (hab : a < b) (hb : b ≤ A.length) : Strip.IsCycArc T.α (seg A a b) :=
  h.isCycArc.mp (isCycArc_seg h.1 h.nodupA hab hb)

end Frame

/-! ## The sets `L_A`, `W`, `X` -/

section Sets

variable {T : Strip ι} {Θ : TestGraph ι} {K : Finset (TV ι)} {c : List ι}

theorem mem_LA {i : ι} : i ∈ Θ.S10LA K ↔ i ∈ Θ.A ∧ TV.u i ∈ K := by
  simp [TestGraph.S10LA]

theorem oneRun_LA (hA : Θ.A.Nodup) {p ℓ : ℕ} (h : TestGraph.OneRun .u Θ.A K p ℓ) :
    Θ.S10LA K = seg Θ.A p (p + ℓ) := by
  ext i
  rw [mem_LA, mem_seg hA (by omega)]
  exact and_congr_right fun hi ↦ h.2.2 _ i (getElem?_idxOf_of_mem hi)

theorem oneRun_W {p ℓ : ℕ} (h : TestGraph.OneRun .u Θ.A K p ℓ) : Θ.S10W K = ∅ := by
  have hK := fun i (hi : i ∈ Θ.A) ↦ h.2.2 _ i (getElem?_idxOf_of_mem hi)
  refine Finset.filter_eq_empty_iff.mpr ?_
  rintro i hi ⟨h1, ⟨a, ha, h2, h3⟩, b, hb, h4, h5⟩
  rw [hK i (List.mem_toFinset.mp hi)] at h1
  rw [hK a ha] at h3
  rw [hK b hb] at h5
  omega

theorem twoRuns_LA (hA : Θ.A.Nodup) {p ℓ p' ℓ' : ℕ}
    (h : TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ') :
    Θ.S10LA K = seg Θ.A p (p + ℓ) ∪ seg Θ.A p' (p' + ℓ') := by
  ext i
  rw [mem_LA, Finset.mem_union, mem_seg hA (by omega), mem_seg hA (by omega), ← and_or_left]
  exact and_congr_right fun hi ↦ h.2.2.2.2 _ i (getElem?_idxOf_of_mem hi)

theorem twoRuns_W (hA : Θ.A.Nodup) {p ℓ p' ℓ' : ℕ}
    (h : TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ') : Θ.S10W K = seg Θ.A (p + ℓ) p' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hK := fun i (hi : i ∈ Θ.A) ↦ h5 _ i (getElem?_idxOf_of_mem hi)
  ext i
  rw [mem_seg hA (by omega), TestGraph.S10W, Finset.mem_filter, List.mem_toFinset]
  refine and_congr_right fun hi ↦ ⟨?_, fun hij ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨h6, ⟨a, ha, h7, h8⟩, b, hb, h9, h10⟩
    rw [hK i hi] at h6
    rw [hK a ha] at h8
    rw [hK b hb] at h10
    omega
  · rw [hK i hi]; omega
  · have hp : p < Θ.A.length := by omega
    refine ⟨Θ.A[p], List.getElem_mem hp, ?_, ?_⟩
    · rw [hA.idxOf_getElem p hp]; omega
    · rw [hK _ (List.getElem_mem hp), hA.idxOf_getElem p hp]; omega
  · have hp : p' < Θ.A.length := by omega
    refine ⟨Θ.A[p'], List.getElem_mem hp, ?_, ?_⟩
    · rw [hA.idxOf_getElem p' hp]; omega
    · rw [hK _ (List.getElem_mem hp), hA.idxOf_getElem p' hp]; omega

theorem twoRuns_X (hA : Θ.A.Nodup) {p ℓ p' ℓ' : ℕ}
    (h : TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ') :
    T.S10X Θ K = T.labels \ seg Θ.A p (p' + ℓ') := by
  rw [Strip.S10X, twoRuns_LA hA h, twoRuns_W hA h]
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  congr 1
  ext i
  simp only [Finset.mem_union]
  rw [mem_seg hA (by omega), mem_seg hA (by omega), mem_seg hA (by omega), mem_seg hA (by omega),
    ← and_or_left, ← and_or_left]
  exact and_congr_right fun _ ↦ by omega

omit [DecidableEq ι] in
/-- If `z ∈ K`, the two parts of the `A`-run through `z` are two runs on the `A`-path. -/
theorem shapeZ_twoRuns {p q k ℓ : ℕ} (h : Θ.ShapeZ K p q k ℓ) :
    TestGraph.TwoRuns .u Θ.A K 0 p q (Θ.A.length - q) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  refine ⟨h1, by omega, by omega, by omega, fun j i hj ↦ ?_⟩
  have := (List.getElem?_eq_some_iff.mp hj).1
  rw [h4 j i hj]
  omega

theorem twoRuns_geo (hRev : S10RevStatement) (hTwo : S10TwoArcsStatement) (hF : Frame T c Θ.A)
    {p ℓ p' ℓ' : ℕ} (h : TestGraph.TwoRuns .u Θ.A K p ℓ p' ℓ') :
    Strip.IsCycArc T.α (Θ.S10W K) ∧ Strip.IsCycArc T.α (T.S10X Θ K) ∧
      Disjoint (T.S10X Θ K) (Θ.S10W K) ∧ T.labels \ Θ.S10LA K = T.S10X Θ K ∪ Θ.S10W K ∧
      S10runs T.α (T.labels \ Θ.S10LA K) = 2 ∧
      S10IsRun T.α (T.labels \ Θ.S10LA K) (T.S10X Θ K) ∧
      S10IsRun T.α (T.labels \ Θ.S10LA K) (Θ.S10W K) := by
  have hA := hF.nodupA
  have hW := twoRuns_W hA h
  have hX := twoRuns_X (T := T) hA h
  have hL := twoRuns_LA hA h
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have aW : Strip.IsCycArc T.α (Θ.S10W K) := by rw [hW]; exact hF.arc h2 (by omega)
  have aX : Strip.IsCycArc T.α (T.S10X Θ K) := by
    rw [hX]; exact (hF.arc (by omega) h4).compl T.nodup
  have hdis : Disjoint (T.S10X Θ K) (Θ.S10W K) := by
    rw [Strip.S10X]
    exact Finset.disjoint_left.mpr fun i hi hi' ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hi')
  have hun : T.labels \ Θ.S10LA K = T.S10X Θ K ∪ Θ.S10W K := by
    ext i
    have hWl : i ∈ Θ.S10W K → i ∈ T.labels ∧ i ∉ Θ.S10LA K := by
      intro hi
      have hi := Finset.mem_filter.mp hi
      refine ⟨?_, fun h ↦ hi.2.1 (mem_LA.mp h).2⟩
      rw [hF.labels_eq]; exact Finset.mem_union_right _ hi.1
    simp only [Strip.S10X, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hadj : ∀ i ∈ T.S10X Θ K, ∀ j ∈ Θ.S10W K, ¬ Strip.CycAdj T.α i j := by
    intro i hi j hj hij
    rw [hX, Finset.mem_sdiff, mem_seg hA (by omega)] at hi
    rw [hW, mem_seg hA (by omega)] at hj
    refine not_cycAdj hF.1 hF.nodup (a := p) (b := p' + ℓ') hj.1 (by omega) (by omega) h4
      (fun hiA ↦ ?_) (hF.cycAdj.mpr hij.symm)
    by_contra hcon
    exact hi.2 ⟨hiA, by omega, by omega⟩
  have hR := hRev ι T.α T.nodup
  obtain ⟨r1, r2, r3, -⟩ := (hTwo ι T.α (T.S10X Θ K) (Θ.S10W K) T.nodup aX).2 aW hdis
    fun i hi ↦ by
      have hiα : i ∈ T.α := by
        have := (Finset.mem_sdiff.mp hi).1
        exact List.mem_toFinset.mp this
      refine ⟨fun hn ↦ hadj i hi _ hn ((hR.2.2.2 _ _).mpr ⟨hiα, ?_, Or.inl rfl⟩),
        fun hn ↦ hadj i hi _ hn ((hR.2.2.2 _ _).mpr ⟨hiα, ?_, Or.inr rfl⟩)⟩
      · exact fun he ↦ Finset.disjoint_left.mp hdis hi (he ▸ hn)
      · exact fun he ↦ Finset.disjoint_left.mp hdis hi (he ▸ hn)
  rw [hun]
  exact ⟨aW, aX, hdis, rfl, r1, r2, r3⟩

end Sets

/-- The positions of the labels of the `A`-runs, translated into arcs of `C_A`. -/
theorem s10AGeoStatement (hRev : S10RevStatement) (hTwo : S10TwoArcsStatement) :
    S10AGeoStatement := by
  intro ι _ T Θ S K hfail
  obtain ⟨c, hF⟩ := exists_frame hfail
  have hA := hF.nodupA
  refine ⟨fun p ℓ h ↦ ?_, fun p ℓ p' ℓ' h ↦ ?_, ?_, ?_⟩
  · have hW := oneRun_W h
    have hL := oneRun_LA hA h
    have aL : Strip.IsCycArc T.α (Θ.S10LA K) := by
      rw [hL]; exact hF.arc (by have := h.1; omega) h.2.1
    have hX : T.S10X Θ K = T.labels \ Θ.S10LA K := by
      rw [Strip.S10X, hW, Finset.union_empty]
    refine ⟨hW, aL, ?_, hX, ?_⟩
    · rw [hL, card_seg hA h.2.1]; omega
    · rw [hX]; exact aL.compl T.nodup
  · rw [twoRuns_LA hA h, twoRuns_W hA h]
    obtain ⟨h1, h2, h3, h4, -⟩ := h
    refine ⟨?_, card_seg hA (by omega)⟩
    rw [Finset.card_union_of_disjoint, card_seg hA (by omega), card_seg hA h4]
    · omega
    · refine Finset.disjoint_left.mpr fun i hi hi' ↦ ?_
      rw [mem_seg hA (by omega)] at hi hi'
      omega
  · rintro (⟨p, ℓ, p', ℓ', h⟩ | ⟨p, q, k, ℓ, h⟩)
    · exact twoRuns_geo hRev hTwo hF h
    · exact twoRuns_geo hRev hTwo hF (shapeZ_twoRuns h)
  · rintro x hx rfl ⟨p, q, k, ℓ, h⟩
    have h5 := hfail.five
    have hE := frame_testE hx (by omega : 2 ≤ T.len)
    rw [twoRuns_X hA (shapeZ_twoRuns h), hE.labels_eq]
    have hq := h.2.2.1
    ext i
    have hn := fun hi ↦ hE.notMem (i := i) hi
    have hlt : i ∈ (T.testE x).A → (T.testE x).A.idxOf i < (T.testE x).A.length :=
      List.idxOf_lt_length_iff.mpr
    rw [Finset.mem_sdiff, mem_seg hA (by omega), Finset.mem_union, List.mem_toFinset,
      List.mem_toFinset, Nat.add_sub_cancel' hq.le]
    have hc : i ∈ ({x, cycNext T.α x} : Finset ι) ↔ i ∈ [x, cycNext T.α x] := by simp
    rw [hc]
    have := Nat.zero_le ((T.testE x).A.idxOf i)
    tauto

end S10Age
end SignedPermutationSnarks
end GraphPuzzles
