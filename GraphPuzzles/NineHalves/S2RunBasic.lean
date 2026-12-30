module

public import GraphPuzzles.NineHalves.S2DistBasic

@[expose] public section

/-!
# Frames: intervals, exits and maximal intervals of a set of labels

Single facts for all later lanes. `arc F c a m` is the set of the `m` labels from `a` on in the
forward direction of the rim `c`; for `m ≤ n` a label `v` is in it if and only if
`dist a v < m` (`mem_arc`). The intervals of the rim are the arcs with `0 < m < n`. The maximal
intervals of a set `K ≠ univ` are the arcs in `K` for which the label before the first and the
label after the last one are not in `K` (`isMaxInterval_iff`).
-/

namespace GraphPuzzles
namespace NineHalves
namespace S2Run

open S2Dist

variable {n : ℕ} [NeZero n] (F : Frame n) (c : Bool)

/-! ### Arcs and intervals -/

/-- The `m` labels from `a` on in the forward direction of the rim `c`. -/
def arc (a : Fin n) (m : ℕ) : Finset (Fin n) := (Finset.range m).image (F.fwd c a)

theorem mem_arc {a v : Fin n} {m : ℕ} (hm : m ≤ n) : v ∈ arc F c a m ↔ F.dist c a v < m := by
  simp only [arc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rwa [dist_fwd F c a (by omega)]
  · exact fun h ↦ ⟨_, h, fwd_dist F c a v⟩

theorem isInterval_iff_arc {K : Finset (Fin n)} :
    F.IsInterval c K ↔ ∃ a m, 0 < m ∧ m < n ∧ K = arc F c a m := Iff.rfl

theorem isInterval_arc (a : Fin n) {m : ℕ} (h0 : 0 < m) (hm : m < n) :
    F.IsInterval c (arc F c a m) := ⟨a, m, h0, hm, rfl⟩

theorem card_arc (a : Fin n) {m : ℕ} (hm : m ≤ n) : (arc F c a m).card = m := by
  rw [arc, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  exact (fwd_inj F c a (by omega) (by omega)).1 h

theorem dist_pred_self (hn : 2 ≤ n) (a : Fin n) : F.dist c (F.pred c a) a = 1 := by
  have h := dist_self_succ F c hn (F.pred c a)
  rwa [succ_pred] at h

theorem first_mem_arc (a : Fin n) {m : ℕ} (h0 : 0 < m) (hm : m ≤ n) : a ∈ arc F c a m := by
  rwa [mem_arc F c hm, dist_self]

theorem last_mem_arc (a : Fin n) {m : ℕ} (h0 : 0 < m) (hm : m ≤ n) :
    F.fwd c a (m - 1) ∈ arc F c a m := by
  rw [mem_arc F c hm, dist_fwd F c a (by omega)]
  omega

theorem fwd_notMem_arc (a : Fin n) {m : ℕ} (hm : m < n) : F.fwd c a m ∉ arc F c a m := by
  rw [mem_arc F c hm.le, dist_fwd F c a hm]
  omega

theorem pred_notMem_arc (a : Fin n) {m : ℕ} (hm : m < n) : F.pred c a ∉ arc F c a m := by
  rw [mem_arc F c hm.le, ← fwd_pred, dist_fwd F c a (by omega)]
  omega

/-- Only the first label of an arc has its predecessor outside. -/
theorem eq_first {a v : Fin n} {m : ℕ} (hm : m ≤ n) (hv : v ∈ arc F c a m)
    (h : F.pred c v ∉ arc F c a m) : v = a := by
  rw [mem_arc F c hm] at hv h
  by_contra hne
  have := dist_pred F c hne
  omega

/-- Only the last label of an arc has its successor outside. -/
theorem eq_last {a v : Fin n} {m : ℕ} (hm : m ≤ n) (hv : v ∈ arc F c a m)
    (h : F.succ c v ∉ arc F c a m) : v = F.fwd c a (m - 1) := by
  rw [mem_arc F c hm] at hv h
  have h1 : F.succ c v ≠ a := fun h1 ↦ h (by rw [h1, dist_self]; omega)
  have h2 := dist_succ F c h1
  rw [← (dist_eq_iff F c a v (i := m - 1) (by omega)).1 (by omega)]

theorem succ_last (a : Fin n) {m : ℕ} (h0 : 0 < m) :
    F.succ c (F.fwd c a (m - 1)) = F.fwd c a m := by
  rw [succ_fwd, Nat.sub_add_cancel h0]

/-! ### Exits on one rim -/

/-- As many labels enter `K` as leave it. -/
theorem card_enter (K : Finset (Fin n)) :
    (Finset.univ.filter fun u ↦ u ∉ K ∧ F.succ c u ∈ K).card = F.runs c K := by
  have h1 : (Finset.univ.filter fun u ↦ F.succ c u ∈ K).card = K.card := by
    refine Finset.card_bij (fun u _ ↦ F.succ c u) (fun u hu ↦ (Finset.mem_filter.1 hu).2)
      (fun u _ v _ h ↦ succ_injective F c h) fun v hv ↦ ⟨F.pred c v, ?_, succ_pred F c v⟩
    simpa [succ_pred] using hv
  have h2 := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun u ↦ F.succ c u ∈ K) K
  have h3 := Finset.card_sdiff_add_card_inter K (Finset.univ.filter fun u ↦ F.succ c u ∈ K)
  have h4 : (Finset.univ.filter fun u ↦ u ∉ K ∧ F.succ c u ∈ K) =
      (Finset.univ.filter fun u ↦ F.succ c u ∈ K) \ K := by
    ext u; simp [and_comm]
  have h5 : (Finset.univ.filter fun u ↦ u ∈ K ∧ F.succ c u ∉ K) =
      K \ (Finset.univ.filter fun u ↦ F.succ c u ∈ K) := by
    ext u; simp
  rw [Finset.inter_comm] at h3
  rw [Frame.runs, h4, h5]
  omega

/-- The number of labels of `K` whose predecessor is not in `K`. -/
theorem card_start (K : Finset (Fin n)) :
    (Finset.univ.filter fun u ↦ u ∈ K ∧ F.pred c u ∉ K).card = F.runs c K := by
  rw [← card_enter]
  refine Finset.card_bij (fun u _ ↦ F.pred c u) (fun u hu ↦ ?_)
    (fun u _ v _ h ↦ pred_injective F c h) fun v hv ↦ ⟨F.succ c v, ?_, pred_succ F c v⟩
  · simpa [succ_pred, and_comm] using hu
  · simpa [pred_succ, and_comm] using hv

theorem runs_compl (K : Finset (Fin n)) : F.runs c Kᶜ = F.runs c K := by
  rw [← card_enter F c K, Frame.runs]
  simp

theorem runs_univ : F.runs c Finset.univ = 0 := by simp [Frame.runs]

/-- An interval has one label whose successor is outside. -/
theorem runs_of_isInterval {K : Finset (Fin n)} (h : F.IsInterval c K) : F.runs c K = 1 := by
  obtain ⟨a, m, h0, hm, rfl⟩ := (isInterval_iff_arc F c).1 h
  rw [Frame.runs, Finset.card_eq_one]
  refine ⟨F.fwd c a (m - 1), ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · exact fun h ↦ eq_last F c hm.le h.1 h.2
  · rintro rfl
    exact ⟨last_mem_arc F c a h0 hm.le, by rw [succ_last F c a h0]; exact fwd_notMem_arc F c a hm⟩

/-! ### Maximal intervals -/

/-- The maximal intervals of a proper set are the arcs in it that cannot be prolonged. -/
theorem isMaxInterval_iff {K J : Finset (Fin n)} (hK : K ≠ Finset.univ) :
    F.IsMaxInterval c K J ↔ ∃ a m, 0 < m ∧ m < n ∧ J = arc F c a m ∧ J ⊆ K ∧
      F.pred c a ∉ K ∧ F.fwd c a m ∉ K := by
  constructor
  · rintro ⟨hJ, hJK, hmax⟩
    obtain ⟨a, m, h0, hm, rfl⟩ := (isInterval_iff_arc F c).1 hJ
    -- an arc in `K` with `m + 1` labels that contains `J` is impossible
    have key : ∀ b, arc F c a m ⊆ arc F c b (m + 1) → arc F c b (m + 1) ⊆ K → False := by
      intro b h1 h2
      rcases Nat.lt_or_ge (m + 1) n with h3 | h3
      · have h4 := hmax _ (isInterval_arc F c b (Nat.succ_pos m) h3) h1 h2
        have h6 := card_arc F c b h3.le
        rw [h4, card_arc F c a hm.le] at h6
        omega
      · refine hK (Finset.eq_univ_iff_forall.2 fun v ↦ h2 ?_)
        rw [mem_arc F c (by omega)]
        exact (dist_lt F c b v).trans_le h3
    refine ⟨a, m, h0, hm, rfl, hJK, fun h ↦ key (F.pred c a) ?_ ?_, fun h ↦ key a ?_ ?_⟩
    all_goals intro v hv; rw [mem_arc F c (by omega)] at hv
    · rw [mem_arc F c (by omega)]
      have := dist_add_cases F c (F.pred c a) a v
      have := dist_pred_self F c (by omega) a
      have := dist_lt F c (F.pred c a) v
      omega
    · by_cases hva : v = F.pred c a
      · rwa [hva]
      · refine hJK ((mem_arc F c hm.le).2 ?_)
        have := dist_add_cases F c (F.pred c a) a v
        have := dist_pred_self F c (by omega) a
        have := dist_pos F c (Ne.symm hva)
        have := dist_lt F c a v
        omega
    · rw [mem_arc F c (by omega)]
      omega
    · by_cases hva : F.dist c a v = m
      · rwa [← (dist_eq_iff F c a v hm).1 hva]
      · exact hJK ((mem_arc F c hm.le).2 (by omega))
  · rintro ⟨a, m, h0, hm, rfl, hJK, h1, h2⟩
    refine ⟨isInterval_arc F c a h0 hm, hJK, fun J' hJ' hJJ' hJ'K ↦ ?_⟩
    obtain ⟨b, k, h3, hk, rfl⟩ := (isInterval_iff_arc F c).1 hJ'
    obtain rfl := eq_first F c hk.le (hJJ' (first_mem_arc F c a h0 hm.le)) fun h ↦ h1 (hJ'K h)
    have h4 := eq_last F c hk.le (hJJ' (last_mem_arc F c a h0 hm.le)) fun h ↦ h2 (by
      rw [succ_last F c a h0] at h; exact hJ'K h)
    rw [fwd_inj F c a (by omega) (by omega)] at h4
    rw [show k = m by omega]

/-- Every label of a proper set `K` lies in a maximal interval of `K`. -/
theorem exists_isMaxInterval {K : Finset (Fin n)} (hK : K ≠ Finset.univ) {u : Fin n}
    (hu : u ∈ K) : ∃ J, F.IsMaxInterval c K J ∧ u ∈ J := by
  have hne : Kᶜ.Nonempty := by
    rwa [← Finset.ne_empty_iff_nonempty, Ne, Finset.compl_eq_empty_iff]
  -- the last label outside `K` before `u`, and the first one after `u`
  obtain ⟨v, hv, hvmin⟩ := Finset.exists_min_image Kᶜ (fun v ↦ F.dist c v u) hne
  obtain ⟨w, hw, hwmin⟩ := Finset.exists_min_image Kᶜ (fun w ↦ F.dist c u w) hne
  rw [Finset.mem_compl] at hv hw
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
  have hn := dist_lt F c u v
  have h1 := dist_pos F c huv
  have h2 := dist_pos F c huw
  have h3 := dist_add_dist F c huv
  have h4 := hwmin v (Finset.mem_compl.2 hv)
  have h5 := dist_self_succ F c (by omega) v
  have h6 := dist_add_cases F c v (F.succ c v) u
  have h7 := dist_add_cases F c (F.succ c v) u w
  have h8 := dist_lt F c (F.succ c v) w
  have h9 := dist_lt F c (F.succ c v) u
  have h10 := dist_pos F c huv.symm
  have hsub : arc F c (F.succ c v) (F.dist c (F.succ c v) w) ⊆ K := by
    intro x hx
    rw [mem_arc F c h8.le] at hx
    by_contra hxK
    have hux : u ≠ x := fun h ↦ hxK (h ▸ hu)
    have h11 := hvmin x (Finset.mem_compl.2 hxK)
    have h12 := hwmin x (Finset.mem_compl.2 hxK)
    have h13 := dist_add_dist F c hux
    have h14 := dist_add_cases F c (F.succ c v) u x
    omega
  refine ⟨_, (isMaxInterval_iff F c hK).2 ⟨F.succ c v, F.dist c (F.succ c v) w, by omega, h8, rfl,
    hsub, by rwa [pred_succ], by rwa [fwd_dist]⟩, ?_⟩
  rw [mem_arc F c h8.le]
  omega

/-- From a label of an arc one meets the first label of the arc before any label outside. -/
theorem dist_first_lt {a u w : Fin n} {m : ℕ} (hm : m ≤ n) (hu : u ∈ arc F c a m)
    (hw : w ∉ arc F c a m) : F.dist c a u < F.dist c w u := by
  rw [mem_arc F c hm] at hu hw
  have := dist_add_cases F c a w u
  have := dist_lt F c a w
  omega

/-- Different maximal intervals of a proper set are disjoint. -/
theorem isMaxInterval_unique {K J J' : Finset (Fin n)} (hK : K ≠ Finset.univ) {u : Fin n}
    (hJ : F.IsMaxInterval c K J) (hJ' : F.IsMaxInterval c K J') (hu : u ∈ J) (hu' : u ∈ J') :
    J = J' := by
  obtain ⟨a, m, h0, hm, rfl, hs, h1, h2⟩ := (isMaxInterval_iff F c hK).1 hJ
  obtain ⟨b, k, g0, hk, rfl, gs, g1, g2⟩ := (isMaxInterval_iff F c hK).1 hJ'
  have h3 := dist_first_lt F c hm.le hu fun h ↦ g1 (hs h)
  have g3 := dist_first_lt F c hk.le hu' fun h ↦ h1 (gs h)
  have h4 := dist_add_cases F c (F.pred c a) a u
  have g4 := dist_add_cases F c (F.pred c b) b u
  have h5 := dist_pred_self F c (by omega) a
  have g5 := dist_pred_self F c (by omega) b
  have h6 := dist_add_cases F c a b u
  have h7 := dist_lt F c a b
  have h8 := dist_lt F c a u
  have g8 := dist_lt F c b u
  obtain rfl : a = b := (dist_eq_zero F c a b).1 (by omega)
  have h9 : ¬ m < k := fun h ↦ h2 (gs ((mem_arc F c hk.le).2 (by rwa [dist_fwd F c a hm])))
  have g9 : ¬ k < m := fun h ↦ g2 (hs ((mem_arc F c hm.le).2 (by rwa [dist_fwd F c a hk])))
  rw [show m = k by omega]

/-- The number of maximal intervals. -/
theorem ncard_isMaxInterval {K : Finset (Fin n)} (hK : K ≠ Finset.univ) :
    {J | F.IsMaxInterval c K J}.ncard = F.runs c K := by
  rw [← card_start, ← Set.ncard_coe_finset]
  symm
  have hmem : ∀ a, a ∈ (↑(Finset.univ.filter fun u ↦ u ∈ K ∧ F.pred c u ∉ K) : Set (Fin n)) →
      a ∈ K ∧ F.pred c a ∉ K := fun a ha ↦ (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
  refine Set.ncard_congr (fun a ha ↦ (exists_isMaxInterval F c hK (hmem a ha).1).choose)
    (fun a ha ↦ (exists_isMaxInterval F c hK (hmem a ha).1).choose_spec.1) ?_ ?_
  · intro a b ha hb hab
    have h1 := (exists_isMaxInterval F c hK (hmem a ha).1).choose_spec
    have h2 := (exists_isMaxInterval F c hK (hmem b hb).1).choose_spec
    rw [← hab] at h2
    obtain ⟨d, m, h0, hm, h3, hs, -, -⟩ := (isMaxInterval_iff F c hK).1 h1.1
    rw [h3] at h1 h2 hs
    rw [eq_first F c hm.le h1.2 fun h ↦ (hmem a ha).2 (hs h),
      eq_first F c hm.le h2.2 fun h ↦ (hmem b hb).2 (hs h)]
  · intro J hJ
    obtain ⟨a, m, h0, hm, h3, hs, h1, -⟩ := (isMaxInterval_iff F c hK).1 hJ
    have haJ : a ∈ J := h3 ▸ first_mem_arc F c a h0 hm.le
    have ha : a ∈ (↑(Finset.univ.filter fun u ↦ u ∈ K ∧ F.pred c u ∉ K) : Set (Fin n)) := by
      simpa using ⟨hs haJ, h1⟩
    have h2 := (exists_isMaxInterval F c hK (hmem a ha).1).choose_spec
    exact ⟨a, ha, isMaxInterval_unique F c hK h2.1 hJ h2.2 haJ⟩

/-- A set with one run is an interval. -/
theorem isInterval_of_runs {K : Finset (Fin n)} (h : F.runs c K = 1) : F.IsInterval c K := by
  have hK : K ≠ Finset.univ := by
    rintro rfl
    rw [runs_univ] at h
    omega
  rw [← ncard_isMaxInterval F c hK, Set.ncard_eq_one] at h
  obtain ⟨J, hJ⟩ := h
  have hJ1 : F.IsMaxInterval c K J := by
    have : J ∈ {J | F.IsMaxInterval c K J} := hJ ▸ rfl
    exact this
  have h1 : K = J := by
    refine Finset.Subset.antisymm (fun u hu ↦ ?_) hJ1.2.1
    obtain ⟨J', hJ', hu'⟩ := exists_isMaxInterval F c hK hu
    have h2 : J' ∈ {J | F.IsMaxInterval c K J} := hJ'
    rw [hJ, Set.mem_singleton_iff] at h2
    rwa [← h2]
  rw [h1]
  exact hJ1.1

theorem isInterval_iff_runs {K : Finset (Fin n)} : F.IsInterval c K ↔ F.runs c K = 1 :=
  ⟨runs_of_isInterval F c, isInterval_of_runs F c⟩

/-- The complement of an interval is an interval. -/
theorem isInterval_compl {K : Finset (Fin n)} : F.IsInterval c Kᶜ ↔ F.IsInterval c K := by
  rw [isInterval_iff_runs, isInterval_iff_runs, runs_compl]

end S2Run
end NineHalves
end GraphPuzzles
