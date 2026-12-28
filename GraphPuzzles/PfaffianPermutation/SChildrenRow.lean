module

public import GraphPuzzles.PfaffianPermutation.SearchStatements
public import GraphPuzzles.PfaffianPermutation.FifteenBasic

@[expose] public section

/-!
# One row of a state: gaps, and the insertion of a label (formula (4.1))
-/

namespace GraphPuzzles
namespace PfaffianPermutation
namespace SChildren

open BergeFulkersonPermutation Search

variable {n : ℕ}

/-! ### Rows of increasing positions -/

theorem rowFits_congr {F F' : ℕ → ℕ} : ∀ {l : List Gap}, (∀ v ∈ l, F v.lab = F' v.lab) →
    RowFits n F l → RowFits n F' l
  | [], _, _ => trivial
  | [x], h, h1 => by
    simp only [RowFits] at h1 ⊢
    rw [← h x (by simp)]; exact h1
  | x :: y :: l, h, h1 => by
    simp only [RowFits] at h1 ⊢
    rw [← h x (by simp), ← h y (by simp)]
    exact ⟨h1.1, h1.2.1, rowFits_congr (fun v hv ↦ h v (List.mem_cons_of_mem _ hv)) h1.2.2⟩

theorem rowFits_tail {F : ℕ → ℕ} {x : Gap} : ∀ {l : List Gap}, RowFits n F (x :: l) → RowFits n F l
  | [], _ => trivial
  | _ :: _, h => h.2.2

theorem rowFits_lt {F : ℕ → ℕ} : ∀ {l : List Gap} {x : Gap}, RowFits n F (x :: l) →
    ∀ v ∈ l, F x.lab < F v.lab
  | [], _, _, v, hv => by simp at hv
  | y :: l, x, h, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1
    · exact lt_trans h.1 (rowFits_lt h.2.2 v hv)

/-- The number `m` of slots of the gap `u`: the gap ends at the next label or at `n`. -/
theorem gap_size {F : ℕ → ℕ} : ∀ {l : List Gap}, RowFits n F l → (∀ v ∈ l, F v.lab < n) →
    ∀ u ∈ l, ∃ m, u.w = cls m ∧ (∀ v ∈ l, F u.lab < F v.lab → F u.lab + 1 + m ≤ F v.lab) ∧
      (F u.lab + 1 + m = n ∨ F u.lab + 1 + m < n ∧ ∃ v ∈ l, F v.lab = F u.lab + 1 + m)
  | [], _, _, u, hu => by simp at hu
  | [x], h, hn, u, hu => by
    obtain rfl := List.mem_singleton.1 hu
    have := hn u hu
    refine ⟨n - F u.lab - 1, h, ?_, Or.inl (by omega)⟩
    intro v hv hlt
    obtain rfl := List.mem_singleton.1 hv
    omega
  | x :: y :: l, h, hn, u, hu => by
    have hy := hn y (by simp)
    have h1 := h.1
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨F y.lab - F u.lab - 1, h.2.1, ?_, Or.inr ⟨by omega, y, by simp, by omega⟩⟩
      intro v hv hlt
      rcases List.mem_cons.1 hv with rfl | hv
      · omega
      · rcases List.mem_cons.1 hv with rfl | hv
        · omega
        · have := rowFits_lt h.2.2 v hv
          omega
    · obtain ⟨m, h2, h3, h4⟩ := gap_size h.2.2 (fun v hv ↦ hn v (List.mem_cons_of_mem _ hv)) u hu
      refine ⟨m, h2, ?_, h4.imp_right fun ⟨a, v, hv, e⟩ ↦ ⟨a, v, List.mem_cons_of_mem _ hv, e⟩⟩
      intro v hv hlt
      rcases List.mem_cons.1 hv with e | hv
      · have := rowFits_lt h u hu
        rw [e] at hlt
        omega
      · exact h3 v hv hlt

/-! ### The division of a width -/

theorem mem_splits (a b : ℕ) : (cls a, cls b) ∈ splits (cls (a + 1 + b)) ((a + 1) % 2) := by
  have hc : ∀ m, cls m < 4 := by intro m; unfold cls; split_ifs <;> omega
  have hm : ∀ {m}, m < 4 → m ∈ [0, 1, 2, 3] := by
    intro m h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [splits, List.mem_filter, List.mem_flatMap, List.mem_map]
  refine ⟨⟨_, hm (hc a), _, hm (hc b), rfl⟩, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Nat.ble_eq]
  unfold cls
  split_ifs <;> omega

theorem insert_head (l x g : ℕ) (t : ℕ × ℕ) (y : Gap) (r : List Gap) :
    ∃ z r', insertGap l x g t (y :: r) = z :: r' ∧ z.lab = y.lab := by
  unfold insertGap
  split_ifs with h
  · exact ⟨_, _, rfl, (beq_iff_eq.1 h).symm⟩
  · exact ⟨_, _, rfl, rfl⟩

theorem insert_fits {F : ℕ → ℕ} {k g : ℕ} {u : Gap} (hX : F k < n) (huX : F u.lab < F k) :
    ∀ {l : List Gap}, RowFits n F l → u ∈ l → (∀ v ∈ l, F v.lab ≠ F k) →
      (∀ v ∈ l, F v.lab < F k → F v.lab ≤ F u.lab) →
      ∃ t ∈ splits u.w ((F k - F u.lab) % 2), RowFits n F (insertGap u.lab k g t l)
  | [], _, hu, _, _ => by simp at hu
  | [x], h, hu, _, _ => by
    obtain rfl := List.mem_singleton.1 hu
    have h' : u.w = cls (n - F u.lab - 1) := h
    refine ⟨(cls (F k - F u.lab - 1), cls (n - F k - 1)), ?_, ?_⟩
    · have := mem_splits (F k - F u.lab - 1) (n - F k - 1)
      rw [h']
      convert this using 2 <;> congr 1 <;> omega
    · simp only [insertGap, beq_self_eq_true, ↓reduceIte, RowFits]
      exact ⟨huX, trivial, trivial⟩
  | x :: y :: l, h, hu, hne, hle => by
    rcases List.mem_cons.1 hu with rfl | hu
    · have h1 := h.1
      have hy : F k < F y.lab := by
        have := hne y (by simp)
        have := hle y (by simp)
        omega
      refine ⟨(cls (F k - F u.lab - 1), cls (F y.lab - F k - 1)), ?_, ?_⟩
      · have := mem_splits (F k - F u.lab - 1) (F y.lab - F k - 1)
        rw [h.2.1]
        convert this using 2 <;> congr 1 <;> omega
      · simp only [insertGap, beq_self_eq_true, ↓reduceIte, RowFits]
        exact ⟨huX, trivial, hy, trivial, h.2.2⟩
    · obtain ⟨t, ht, hf⟩ := insert_fits (g := g) hX huX h.2.2 hu
        (fun v hv ↦ hne v (List.mem_cons_of_mem _ hv))
        (fun v hv ↦ hle v (List.mem_cons_of_mem _ hv))
      refine ⟨t, ht, ?_⟩
      have hlt := rowFits_lt h u hu
      have hxl : (x.lab == u.lab) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        rw [e] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨z, r', e, hz⟩ := insert_head u.lab k g t y l
      rw [insertGap, hxl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [e] at hf ⊢
      simp only [RowFits]
      rw [hz]
      exact ⟨h.1, h.2.1, hf⟩

theorem mem_insert {l x g : ℕ} {t : ℕ × ℕ} {v : Gap} : ∀ {r : List Gap}, (r.map Gap.lab).Nodup →
    v ∈ insertGap l x g t r → v = ⟨l, t.1, g⟩ ∨ v = ⟨x, t.2, g⟩ ∨ (v ∈ r ∧ v.lab ≠ l)
  | [], _, h => by simp [insertGap] at h
  | y :: r, hd, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    unfold insertGap at h
    split_ifs at h with hy
    · rw [beq_iff_eq] at hy
      rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ⟨List.mem_cons_of_mem _ h, fun e ↦ hd.1 ?_⟩)
          rw [hy, ← e]
          exact List.mem_map_of_mem h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (Or.inr ⟨by simp, by simpa using hy⟩)
      · exact (mem_insert hd.2 h).imp_right (Or.imp_right fun h ↦ ⟨List.mem_cons_of_mem _ h.1, h.2⟩)

theorem insert_perm {l x g : ℕ} {t : ℕ × ℕ} : ∀ {r : List Gap}, l ∈ r.map Gap.lab →
    ((insertGap l x g t r).map Gap.lab).Perm (x :: r.map Gap.lab)
  | [], h => by simp at h
  | y :: r, h => by
    unfold insertGap
    split_ifs with hy
    · rw [beq_iff_eq] at hy
      simp only [List.map_cons, hy]
      exact List.Perm.swap _ _ _
    · have hne : l ≠ y.lab := fun e ↦ hy (by simp [e])
      have h' : l ∈ r.map Gap.lab := by
        rw [List.map_cons, List.mem_cons] at h
        exact h.resolve_left hne
      rw [List.map_cons, List.map_cons]
      exact ((insert_perm h').cons _).trans (List.Perm.swap _ _ _)

/-! ### The row of a state -/

section Core

variable {f : Fin n → ℕ} {p : ℕ → Fin n} {k : ℕ} {l : List Gap}

theorem core_nodup (h : RowCore f p k l) : (l.map Gap.lab).Nodup :=
  h.2.1.nodup_iff.2 List.nodup_range

theorem core_lt (h : RowCore f p k l) {v : Gap} (hv : v ∈ l) : v.lab < k :=
  List.mem_range.1 (h.2.1.mem_iff.1 (List.mem_map_of_mem hv))

theorem core_mem (h : RowCore f p k l) {i : ℕ} (hi : i < k) : ∃ v ∈ l, v.lab = i :=
  List.mem_map.1 (h.2.1.mem_iff.2 (List.mem_range.2 hi))

theorem core_eq (h : RowCore f p k l) {u v : Gap} (hu : u ∈ l) (hv : v ∈ l) (e : u.lab = v.lab) :
    u = v := List.inj_on_of_nodup_map (core_nodup h) hu hv e

theorem core_pos (h : RowCore f p k l) : 0 < k := by
  obtain ⟨h1, h2, -⟩ := h
  cases l with
  | nil => simp at h1
  | cons a l =>
    have := h2.length_eq
    simp only [List.map_cons, List.length_cons, List.length_range] at this
    omega

theorem core_length (h : RowCore f p k l) : l.length = k := by
  simpa using h.2.1.length_eq

/-- An unplaced label lies in a gap. -/
theorem exists_gap (hf : Function.Injective f) (h0 : f (p 0) = 0) (h : RowCore f p k l) {z : Fin n}
    (hz : Unplaced p k z) : ∃ u, InGap f p l u z := by
  classical
  have hk := core_pos h
  obtain ⟨u0, hu0, e0⟩ := core_mem h hk
  have hpos : f (p u0.lab) < f z := by
    rw [e0, h0]
    refine Nat.pos_of_ne_zero fun e ↦ hz 0 hk (hf (by rw [h0, e]))
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (l.toFinset.filter fun v ↦ f (p v.lab) < f z)
    (fun v ↦ f (p v.lab)) ⟨u0, by simp [hu0, hpos]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at hu hmax
  exact ⟨u, hu.1, hu.2, fun v hv hlt ↦ hmax v ⟨hv, hlt⟩⟩

/-- The gap of an unplaced label is unique. -/
theorem gap_unique (hf : Function.Injective f) (hp : ∀ i < k, ∀ j < k, p i = p j → i = j)
    (h : RowCore f p k l) {u v : Gap} {z : Fin n} (hu : InGap f p l u z) (hv : InGap f p l v z) :
    u = v := by
  refine core_eq h hu.1 hv.1 (hp _ (core_lt h hu.1) _ (core_lt h hv.1) (hf ?_))
  exact le_antisymm (hv.2.2 u hu.1 hu.2.1) (hu.2.2 v hv.1 hv.2.1)

theorem unplaced_ne (hf : Function.Injective f) (h : RowCore f p k l) {z : Fin n}
    (hz : Unplaced p k z) {v : Gap} (hv : v ∈ l) : f (p v.lab) ≠ f z :=
  fun e ↦ hz _ (core_lt h hv) (hf e)

/-- The slots of a gap: the gap `u` has `m` slots, and the unplaced labels at the positions of
these slots are the labels in the gap. -/
theorem gap_slots (hf : Function.Injective f) (hn : ∀ x, f x < n) (h : RowCore f p k l) {u : Gap}
    (hu : u ∈ l) : ∃ m, u.w = cls m ∧ f (p u.lab) + 1 + m ≤ n ∧
      (∀ z, Unplaced p k z → InGap f p l u z → f z < f (p u.lab) + 1 + m) ∧
      ∀ z, f (p u.lab) < f z → f z < f (p u.lab) + 1 + m → Unplaced p k z ∧ InGap f p l u z := by
  obtain ⟨m, h1, h2, h3⟩ := gap_size h.2.2 (fun v _ ↦ hn _) u hu
  refine ⟨m, h1, by omega, ?_, ?_⟩
  · intro z hz hg
    rcases h3 with h3 | ⟨-, v, hv, h3⟩
    · rw [h3]; exact hn z
    · by_contra hcon
      have := unplaced_ne hf h hz hv
      have := hg.2.2 v hv (by omega)
      omega
  · intro z hz hz'
    refine ⟨?_, hu, hz, ?_⟩
    · intro i hi e
      obtain ⟨v, hv, rfl⟩ := core_mem h hi
      have := h2 v hv (by rw [e]; exact hz)
      rw [e] at this
      omega
    · intro v hv hlt
      by_contra hcon
      have := h2 v hv (by omega)
      omega

end Core

/-! ### Formula (4.1) -/

/-- **Formula (4.1)**, for one row. -/
theorem insertStatement : InsertStatement := by
  intro n f p k l hf hn h0 hp h x u γ' g hx hu hγ
  have hk := core_pos h
  have hold : ∀ i < k, Function.update p k x i = p i := fun i hi ↦
    Function.update_of_ne (by omega) _ _
  have hnew : Function.update p k x k = x := Function.update_self _ _ _
  have hf1 : RowFits n (fun i ↦ f (Function.update p k x i)) l :=
    rowFits_congr (fun v hv ↦ by simp only [hold _ (core_lt h hv)]) h.2.2
  obtain ⟨t, ht, hfit⟩ := insert_fits (n := n) (F := fun i ↦ f (Function.update p k x i)) (k := k)
    (g := g) (u := u) (by simp only [hnew]; exact hn x)
    (by simp only [hnew, hold _ (core_lt h hu.1)]; exact hu.2.1) hf1 hu.1
    (fun v hv ↦ by simp only [hnew, hold _ (core_lt h hv)]; exact unplaced_ne hf h hx hv)
    (fun v hv ↦ by
      simp only [hnew, hold _ (core_lt h hv), hold _ (core_lt h hu.1)]; exact hu.2.2 v hv)
  simp only [hnew, hold _ (core_lt h hu.1)] at ht
  have hperm : ((insertGap u.lab k g t l).map Gap.lab).Perm (List.range (k + 1)) := by
    refine (insert_perm (List.mem_map_of_mem hu.1)).trans ?_
    rw [List.range_succ]
    exact (h.2.1.cons k).trans (List.perm_append_singleton _ _).symm
  refine ⟨t, ht, ⟨?_, hperm, hfit⟩, ?_⟩
  · have h1 := h.1
    cases l with
    | nil => simp at h1
    | cons y r =>
      obtain ⟨z, r', e, hz⟩ := insert_head u.lab k g t y r
      rw [e]
      simpa [hz] using h1
  · intro z hz v hv
    have hzk : Unplaced p k z := fun i hi e ↦ hz i (by omega) (by rw [hold i hi, e])
    have hzx : z ≠ x := fun e ↦ hz k (by omega) (by rw [hnew, e])
    have hmem : ∀ w ∈ l, ∃ w' ∈ insertGap u.lab k g t l, w'.lab = w.lab := fun w hw ↦
      List.mem_map.1 (hperm.mem_iff.2 (List.mem_range.2 (by have := core_lt h hw; omega)))
    have hle : ∀ w ∈ l, f (p w.lab) < f z → f (p w.lab) ≤ f (Function.update p k x v.lab) := by
      intro w hw hlt
      obtain ⟨w', hw', e⟩ := hmem w hw
      have := hv.2.2 w' hw' (by rw [e, hold _ (core_lt h hw)]; exact hlt)
      rwa [e, hold _ (core_lt h hw)] at this
    have h2 := hv.2.1
    rcases mem_insert (core_nodup h) hv.1 with e | e | ⟨hvl, hne⟩
    · subst e
      simp only [hold _ (core_lt h hu.1)] at h2 hle
      simpa using hγ z hzk hzx u ⟨hu.1, h2, hle⟩
    · subst e
      simp only [hnew] at h2 hle
      refine (hγ z hzk hzx u ⟨hu.1, lt_trans hu.2.1 h2, fun w hw hlt ↦ ?_⟩).trans (by simp)
      have := hle w hw hlt
      have := unplaced_ne hf h hx hw
      exact hu.2.2 w hw (by omega)
    · rw [hold _ (core_lt h hvl)] at h2 hle
      have := hγ z hzk hzx v ⟨hvl, h2, hle⟩
      simpa [hne] using this

end SChildren
end PfaffianPermutation
end GraphPuzzles
