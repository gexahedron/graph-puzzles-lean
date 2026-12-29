module

public import GraphPuzzles.SignedPermutationSnarks.S10Statements
public import GraphPuzzles.SignedPermutationSnarks.S11Statements
public import GraphPuzzles.SignedPermutationSnarks.ApiMain

@[expose] public section

/-!
# From Section 10 to Section 11

The five statements `S11Need…Statement`, obtained from Lemmas 10.5 and 10.6 in the form of
Section 10. In Section 10 the edges of `H` are adjacent pairs of labels, in Section 11 they are
the pairs `(b, i)`. The lemmas on neighbours in a cyclic list are those of `S11GraMain.lean`.
-/

namespace GraphPuzzles
namespace SignedPermutationSnarks
namespace S11Nee

variable {ι : Type} [DecidableEq ι]

/-! ## Next and previous labels in a cyclic list -/

theorem succ_mod {n a : ℕ} (ha : a < n) : (a + 1) % n = if a + 1 = n then 0 else a + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem pred_mod {n a : ℕ} (ha : a < n) : (a + n - 1) % n = if a = 0 then n - 1 else a - 1 := by
  split_ifs with h
  · rw [h, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show a + n - 1 = a - 1 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

theorem getD_spec {l : List ι} (hl : l.Nodup) {k : ℕ} (hk : k < l.length) (i : ι) :
    l.getD k i ∈ l ∧ l.idxOf (l.getD k i) = k := by
  have h : l.getD k i = l[k] := by simp [hk]
  rw [h]
  exact ⟨List.getElem_mem hk, hl.idxOf_getElem k hk⟩

theorem cycNext_spec {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycNext l i ∈ l ∧
      (l.idxOf i + 1 = l.length ∧ l.idxOf (cycNext l i) = 0 ∨
        l.idxOf i + 1 < l.length ∧ l.idxOf (cycNext l i) = l.idxOf i + 1) := by
  have ha := List.idxOf_lt_length_iff.2 hi
  have h := getD_spec hl (Nat.mod_lt (l.idxOf i + 1) (by omega : 0 < l.length)) i
  refine ⟨h.1, ?_⟩
  have h2 : l.idxOf (cycNext l i) = _ := h.2.trans (succ_mod ha)
  rw [h2]
  split_ifs <;> omega

theorem cycPrev_spec {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) :
    cycPrev l i ∈ l ∧
      (l.idxOf i = 0 ∧ l.idxOf (cycPrev l i) + 1 = l.length ∨
        l.idxOf (cycPrev l i) + 1 = l.idxOf i) := by
  have ha := List.idxOf_lt_length_iff.2 hi
  have h := getD_spec hl (Nat.mod_lt (l.idxOf i + l.length - 1) (by omega : 0 < l.length)) i
  refine ⟨h.1, ?_⟩
  have h2 : l.idxOf (cycPrev l i) = _ := h.2.trans (pred_mod ha)
  rw [h2]
  split_ifs <;> omega

/-- Labels of a list are equal if and only if their positions are. -/
theorem eq_iff_idxOf {l : List ι} {i j : ι} (hi : i ∈ l) : i = j ↔ l.idxOf i = l.idxOf j :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ (List.idxOf_inj hi).1 h⟩

/-- The facts on the two neighbours of a label in a cyclic list with at least three entries. -/
theorem cyc_facts {l : List ι} (hl : l.Nodup) (h3 : 3 ≤ l.length) {i : ι} (hi : i ∈ l) :
    cycNext l i ∈ l ∧ cycPrev l i ∈ l ∧ cycNext l (cycPrev l i) = i ∧
      cycPrev l (cycNext l i) = i ∧ cycNext l i ≠ i ∧ cycPrev l i ≠ i ∧
      cycNext l i ≠ cycPrev l i ∧
      ∀ j, Strip.CycAdj l i j ↔ j = cycNext l i ∨ j = cycPrev l i := by
  have ha := List.idxOf_lt_length_iff.2 hi
  obtain ⟨n1, n2⟩ := cycNext_spec hl hi
  obtain ⟨p1, p2⟩ := cycPrev_spec hl hi
  obtain ⟨m1, m2⟩ := cycNext_spec hl p1
  obtain ⟨q1, q2⟩ := cycPrev_spec hl n1
  refine ⟨n1, p1, ?_, ?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [eq_iff_idxOf m1]
    omega
  · rw [eq_iff_idxOf q1]
    omega
  · rw [Ne, eq_iff_idxOf n1]
    omega
  · rw [Ne, eq_iff_idxOf p1]
    omega
  · rw [Ne, eq_iff_idxOf n1]
    omega
  · rw [@eq_comm _ j, eq_iff_idxOf n1, @eq_comm _ j, eq_iff_idxOf p1]
    constructor
    · rintro ⟨-, hj, -, h⟩
      have hb := List.idxOf_lt_length_iff.2 hj
      rw [succ_mod ha, succ_mod hb] at h
      split_ifs at h <;> omega
    · intro h
      have hb : l.idxOf j < l.length := by omega
      refine ⟨hi, List.idxOf_lt_length_iff.1 hb, ?_, ?_⟩
      · rw [Ne, eq_iff_idxOf hi]
        omega
      · rw [succ_mod ha, succ_mod hb]
        split_ifs <;> omega

/-! ## The rows of a strip -/

theorem row_perm (T : Strip ι) (b : Bool) : (T.S11row b).Perm T.α := by
  cases b
  · exact List.Perm.refl _
  · exact T.perm.symm

theorem row_nodup (T : Strip ι) (b : Bool) : (T.S11row b).Nodup :=
  (row_perm T b).nodup_iff.2 T.nodup

theorem mem_edges (T : Strip ι) (e : Bool × ι) : e ∈ T.S11edges ↔ e.2 ∈ T.α := by
  simp [Strip.S11edges, Strip.labels]

/-- The facts on the two neighbours of a label along one rim. -/
theorem rim_facts (T : Strip ι) (h3 : 3 ≤ T.len) {i : ι} (hi : i ∈ T.α) (b : Bool) :
    T.S11nxt b i ∈ T.α ∧ T.S11prv b i ∈ T.α ∧ T.S11nxt b (T.S11prv b i) = i ∧
      T.S11prv b (T.S11nxt b i) = i ∧ T.S11nxt b i ≠ i ∧ T.S11prv b i ≠ i ∧
      T.S11nxt b i ≠ T.S11prv b i ∧
      ∀ j, Strip.CycAdj (T.S11row b) i j ↔ j = T.S11nxt b i ∨ j = T.S11prv b i := by
  have hp := row_perm T b
  have h := cyc_facts (row_nodup T b) (by rw [hp.length_eq]; exact h3) (hp.mem_iff.2 hi)
  rw [hp.mem_iff, hp.mem_iff] at h
  exact h

/-! ## Edges as pairs of labels -/

variable {T : Strip ι}

theorem mem_labels {i : ι} : i ∈ T.labels ↔ i ∈ T.α := List.mem_toFinset

/-- Five breaks need five labels. -/
theorem five_le (h : 5 ≤ T.breaks) : 5 ≤ T.len := by
  classical
  refine h.trans ?_
  unfold Strip.breaks
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- Every edge joins adjacent labels. -/
theorem adj_nxt (h3 : 3 ≤ T.len) (b : Bool) {i : ι} (hi : i ∈ T.α) :
    Strip.CycAdj (T.S11row b) i (T.S11nxt b i) :=
  ((rim_facts T h3 hi b).2.2.2.2.2.2.2 _).2 (Or.inl rfl)

/-- Adjacent labels are joined by an edge. -/
theorem edge_of_adj (h3 : 3 ≤ T.len) (b : Bool) {i j : ι} (h : Strip.CycAdj (T.S11row b) i j) :
    i ∈ T.α ∧ j ∈ T.α ∧ (j = T.S11nxt b i ∨ i = T.S11nxt b j) := by
  have hi := (row_perm T b).mem_iff.1 h.1
  have hf := rim_facts T h3 hi b
  refine ⟨hi, (row_perm T b).mem_iff.1 h.2.1, ?_⟩
  rcases (hf.2.2.2.2.2.2.2 j).1 h with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h, hf.2.2.1])

theorem neg_A (γ : ι → Bool) (i : ι) :
    T.S11neg γ (false, i) = true ↔ γ i ≠ γ (T.S11nxt false i) := by
  simp [Strip.S11neg]

theorem neg_B (γ : ι → Bool) (i : ι) : T.S11neg γ (true, i) = true ↔
    ¬ (T.bitR i = T.bitR (T.S11nxt true i) ↔ γ i ≠ γ (T.S11nxt true i)) := by
  unfold Strip.S11neg
  dsimp only
  generalize T.bitR i = p
  generalize T.bitR (T.S11nxt true i) = q
  generalize γ i = r
  generalize γ (T.S11nxt true i) = s
  revert p q r s
  decide

/-! ## Boundaries, bits and switchings -/

theorem card_bd (X : Finset ι) : (T.S11bd X).card = T.S10bd X := by
  have hb : ∀ b, ((T.S11bd X).filter fun e ↦ e.1 = b).card =
      (T.labels.filter fun i ↦ ¬ (i ∈ X ↔ T.S11nxt b i ∈ X)).card := by
    intro b
    rw [← Finset.card_map ⟨fun i : ι ↦ (b, i), fun _ _ e ↦ (Prod.mk.inj e).2⟩]
    congr 1
    ext ⟨c, i⟩
    simp only [Strip.S11bd, Strip.S11edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_map]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨i, h, rfl⟩
    · rintro ⟨j, h, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨h, rfl⟩
  have h2 := Finset.card_filter_add_card_filter_not (s := T.S11bd X) (fun e ↦ e.1 = false)
  have e2 : (T.S11bd X).filter (fun e ↦ ¬ e.1 = false) = (T.S11bd X).filter fun e ↦ e.1 = true := by
    simp only [Bool.not_eq_false]
  rw [e2, hb, hb] at h2
  exact h2.symm

theorem card_nbrs (X : Finset ι) (v : ι) : (T.S11nbrs X v).card = T.S10deg X v := by
  classical
  unfold Strip.S11nbrs Strip.S10deg
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

theorem tight_iff (X : Finset ι) : T.S11Tight X ↔ T.S10Tight X := by
  unfold Strip.S11Tight
  rw [card_bd]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h ↦ ⟨h.sub, h.two, h.compl, h.bd⟩⟩

theorem bits_iff (h3 : 3 ≤ T.len) {X : Finset ι} (hX : X ⊆ T.labels) (κ : ι → Bool) :
    T.S11BitsFor X κ ↔ T.S10IsBits X κ := by
  constructor
  · intro h
    have hA : ∀ i ∈ X, T.S11nxt false i ∈ X → κ i = κ (T.S11nxt false i) := by
      intro i hi hj
      have := h (false, i) ((mem_edges T _).2 (mem_labels.1 (hX hi))) ⟨hi, hj⟩
      rw [neg_A] at this
      by_contra hne
      exact this.2 hne rfl
    have hB : ∀ i ∈ X, T.S11nxt true i ∈ X →
        (T.bitR i = T.bitR (T.S11nxt true i) ↔ κ i ≠ κ (T.S11nxt true i)) := by
      intro i hi hj
      have := h (true, i) ((mem_edges T _).2 (mem_labels.1 (hX hi))) ⟨hi, hj⟩
      rw [neg_B] at this
      simpa using this
    refine fun i hi j hj ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩
    · rcases (edge_of_adj h3 false hij).2.2 with rfl | rfl
      · exact hA i hi hj
      · exact (hA j hj hi).symm
    · rcases (edge_of_adj h3 true hij).2.2 with rfl | rfl
      · exact hB i hi hj
      · rw [eq_comm, ne_comm]
        exact hB j hj hi
  · rintro h ⟨b, i⟩ he ⟨hi, hj⟩
    have hij := adj_nxt h3 b ((mem_edges T _).1 he)
    have := h i hi _ hj
    cases b
    · rw [neg_A]
      have := this.1 hij
      simpa using this
    · rw [neg_B]
      have := this.2 hij
      simpa using this

theorem balanced_iff (h3 : 3 ≤ T.len) {X : Finset ι} (hX : X ⊆ T.labels) :
    T.S11Balanced X ↔ T.S10Balanced X :=
  exists_congr fun κ ↦ bits_iff h3 hX κ

theorem putsInside (h3 : 3 ≤ T.len) {X : Finset ι} (h : T.S11PutsInside X) :
    ∃ κ, T.S10PutsInside κ X := by
  obtain ⟨γ, h⟩ := h
  have hA : ∀ i ∈ T.α, ¬ (i ∈ X ∧ T.S11nxt false i ∈ X) → γ i = γ (T.S11nxt false i) := by
    intro i hi hX
    by_contra hne
    exact hX (h (false, i) ((mem_edges T _).2 hi) ((neg_A γ i).2 hne))
  have hB : ∀ i ∈ T.α, ¬ (i ∈ X ∧ T.S11nxt true i ∈ X) →
      (T.bitR i = T.bitR (T.S11nxt true i) ↔ γ i ≠ γ (T.S11nxt true i)) := by
    intro i hi hX
    by_contra hne
    exact hX (h (true, i) ((mem_edges T _).2 hi) ((neg_B γ i).2 hne))
  refine ⟨γ, fun i j hX ↦ ⟨fun hij ↦ ?_, fun hij ↦ ?_⟩⟩
  · obtain ⟨hi, hj, rfl | rfl⟩ := edge_of_adj h3 false hij
    · exact hA i hi hX
    · exact (hA j hj fun h ↦ hX h.symm).symm
  · obtain ⟨hi, hj, rfl | rfl⟩ := edge_of_adj h3 true hij
    · exact hB i hi hX
    · rw [eq_comm, ne_comm]
      exact hB j hj fun h ↦ hX h.symm

/-! ## The rows in both directions -/

/-- The facts on the two neighbours along `C_A` in the direction `d`. -/
theorem dir_facts (h3 : 3 ≤ T.len) (d : Bool) {v : ι} (hv : v ∈ T.α) :
    cycNext (dirRow d T.α) v ≠ cycPrev (dirRow d T.α) v ∧
      ∀ j, T.AAdj v j ↔ j = cycNext (dirRow d T.α) v ∨ j = cycPrev (dirRow d T.α) v := by
  have hp : (dirRow d T.α).Perm T.α := by
    cases d
    · exact List.reverse_perm _
    · exact List.Perm.refl _
  have h := cyc_facts (hp.nodup_iff.2 T.nodup) (by rw [hp.length_eq]; exact h3) (hp.mem_iff.2 hv)
  refine ⟨h.2.2.2.2.2.2.1, fun j ↦ ?_⟩
  rw [← h.2.2.2.2.2.2.2 j]
  cases d
  · exact (Strip.cycAdj_reverse T.nodup).symm
  · exact Iff.rfl

/-! ## The five statements -/

/-- **Lemma 10.5 (a)** in the form of Section 11. -/
theorem s11NeedBoundaryStatement (hS : S10SetsStatement) : S11NeedBoundaryStatement := by
  intro ι _ T h1 _ h3 h4 hD X hX
  have h := (hS ι T h1 h3 h4 hD).1 X hX
  rw [card_bd]
  refine ⟨fun hne hn ↦ (h hne hn).1, fun h2 hc ↦ (h ?_ ?_).2 h2 hc⟩
  · exact Finset.card_pos.1 (by omega)
  · rintro rfl
    have : T.labels.card = T.len := List.toFinset_card_of_nodup T.nodup
    omega

/-- **Lemma 10.5 (b)** in the form of Section 11. -/
theorem s11NeedTightStatement (hS : S10SetsStatement) : S11NeedTightStatement := by
  intro ι _ T h1 _ h3 h4 hD X hX
  obtain ⟨hr, hc, hd⟩ := (hS ι T h1 h3 h4 hD).2.1 X ((tight_iff X).1 hX)
  exact ⟨hr, hc, fun h v hv ↦ (hd h v hv).trans_eq (card_nbrs X v).symm⟩

/-- **Lemma 10.5 (c)** in the form of Section 11. -/
theorem s11NeedBitsStatement (hS : S10SetsStatement) : S11NeedBitsStatement := by
  intro ι _ T h1 _ h3 h4 hD X hX hc κ κ' hκ hκ'
  have h5 := five_le hD
  rcases (hS ι T h1 h3 h4 hD).2.2 X κ κ' hc ((bits_iff (by omega) hX κ).1 hκ)
    ((bits_iff (by omega) hX κ').1 hκ') with h | h
  · exact Or.inl fun i hi ↦ (h i hi).symm
  · refine Or.inr fun i hi ↦ ?_
    rw [h i hi]
    cases κ i <;> decide

/-- **Lemma 10.6** for the test at a label, in the form of Section 11. -/
theorem s11NeedShoreRStatement (hS : S10ShoreStatement) : S11NeedShoreRStatement := by
  classical
  intro ι _ T h1 _ h3 h4 hD d r hr hbit hfail
  have h5 := five_le hD
  obtain ⟨X, hX⟩ := (hS ι T h1 h3 h4 hD).1 d r hr hbit hfail
  refine ⟨X, (tight_iff X).2 hX.toS10Tight, (balanced_iff (by omega) hX.sub).2 hX.bal, hX.three,
    hX.r_mem, hX.nextB, hX.prevB, hX.nextA, fun h ↦ hX.propII (putsInside (by omega) h), ?_⟩
  intro v p hrv hv hp hq d' hd'
  have hvα : v ∈ T.α := (edge_of_adj (by omega) true hrv).2.1
  obtain ⟨hne, hadj⟩ := dir_facts (by omega) d' hvα
  have hmem : ∀ j, j ∈ X ∧ T.AAdj v j ↔ j = p := by
    intro j
    rw [← Finset.mem_singleton, ← hp, Strip.S11nbrsOn, Finset.mem_filter]
    exact Iff.rfl
  refine hX.propIII d' v hrv hv ?_ (fun h ↦ ?_) fun q hqX hvq ↦ ?_
  · rw [← hd']
    exact ((hmem p).2 rfl).1
  · exact hne (hd'.symm.trans ((hmem _).1 ⟨h, (hadj _).2 (Or.inr rfl)⟩).symm)
  · refine Finset.card_le_one.1 hq.le q ?_ r ?_
    · exact Finset.mem_filter.2 ⟨hqX, hvq⟩
    · exact Finset.mem_filter.2 ⟨hX.r_mem, hrv.symm⟩

/-- **Lemma 10.6** for the test at an edge of `C_A`, in the form of Section 11. -/
theorem s11NeedShoreEStatement (hS : S10ShoreStatement) : S11NeedShoreEStatement := by
  intro ι _ T h1 _ h3 h4 hD x hx hfail
  have h5 := five_le hD
  obtain ⟨X, hX⟩ := (hS ι T h1 h3 h4 hD).2 x hx hfail
  refine ⟨X, (tight_iff X).2 hX.toS10Tight, (balanced_iff (by omega) hX.sub).2 hX.bal, hX.three,
    hX.x_mem, hX.y_mem, fun h ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := putsInside (by omega) h
  obtain ⟨hB, hA, -, -, hrun⟩ := hX.propII κ hκ
  obtain ⟨n1, -, -, n4, -, n6, n7, -⟩ := rim_facts T (by omega) hx false
  obtain ⟨-, -, -, -, m5, -, m7, -⟩ := rim_facts T (by omega) n1 false
  refine ⟨hB, hA, fun hp ↦ ?_, fun hn ↦ ?_⟩
  · have := (hrun x (by simp)).2 hp
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim n6 fun h ↦ n7 h.symm
  · have := (hrun (cycNext T.α x) (by simp)).1 hn
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim (fun h ↦ m7 (h.trans n4.symm)) m5

end S11Nee
end SignedPermutationSnarks
end GraphPuzzles
