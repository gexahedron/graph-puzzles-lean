module

public import GraphPuzzles.NineHalves.S2BasMain
public import GraphPuzzles.NineHalves.S6RegBasic
public import GraphPuzzles.NineHalves.S7EspMain

@[expose] public section

/-! # Normalization of the step parities -/

namespace GraphPuzzles
namespace NineHalves
namespace S6Ina

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### Steps under the reversal of a rim -/

/-- For `n` odd, the forward distances in the two directions have different parities. -/
theorem odd_dist_comm (hodd : Odd n) (c : Bool) {u v : Fin n} (h : u ≠ v) :
    Odd (F.dist c u v) ↔ ¬ Odd (F.dist c v u) := by
  have h1 := S2Dist.dist_add_dist F c h
  simp only [Nat.odd_iff] at hodd ⊢
  omega

/-- The edge of the reversed rim that starts at `u` is the old edge that ends at `u`, and its parity is
changed. -/
theorem isOddStep_reverse_self (hodd : Odd n) (hn : 2 ≤ n) (d : Bool) (u : Fin n) :
    (F.reverse d).IsOddStep (d, u) ↔ ¬ F.IsOddStep (d, F.pred d u) := by
  have h : (!d) ≠ d := Bool.not_ne_self d
  simp only [Frame.IsOddStep, Frame.head]
  rw [S2Sym.reverse_succ, S2Sym.reverse_dist_of_ne F h, S2Dist.succ_pred]
  exact odd_dist_comm F hodd _ (S2Dist.pred_ne F d hn u).symm

/-- The edges of the other rim are the same, and their parity is changed. -/
theorem isOddStep_reverse_other (hodd : Odd n) (hn : 2 ≤ n) (d : Bool) (u : Fin n) :
    (F.reverse d).IsOddStep (!d, u) ↔ ¬ F.IsOddStep (!d, u) := by
  have h : (!d) ≠ d := Bool.not_ne_self d
  simp only [Frame.IsOddStep, Frame.head, Bool.not_not]
  rw [S2Sym.reverse_succ_of_ne F h, S2Sym.reverse_dist]
  exact odd_dist_comm F hodd _ (S2Dist.succ_ne F (!d) hn u)

theorem edgeMeets_reverse_self (K : Finset (Fin n)) (d : Bool) (u : Fin n) :
    (F.reverse d).EdgeMeets K (d, u) ↔ F.EdgeMeets K (d, F.pred d u) := by
  simp only [Frame.EdgeMeets, Frame.head]
  rw [S2Sym.reverse_succ, S2Dist.succ_pred, or_comm]

theorem edgeMeets_reverse_other (K : Finset (Fin n)) (d : Bool) (u : Fin n) :
    (F.reverse d).EdgeMeets K (!d, u) ↔ F.EdgeMeets K (!d, u) := by
  simp only [Frame.EdgeMeets, Frame.head]
  rw [S2Sym.reverse_succ_of_ne F (Bool.not_ne_self d)]

/-- `OddSteps`, one rim after the other. -/
theorem oddSteps_iff (d p : Bool) (K : Finset (Fin n)) : F.OddSteps p K ↔
    (∀ u, F.EdgeMeets K (d, u) → (F.IsOddStep (d, u) ↔ d = p)) ∧
    ∀ u, F.EdgeMeets K (!d, u) → (F.IsOddStep (!d, u) ↔ (!d) = p) := by
  refine ⟨fun h ↦ ⟨fun u ↦ h (d, u), fun u ↦ h (!d, u)⟩, ?_⟩
  rintro ⟨h1, h2⟩ ⟨c, u⟩
  rcases Bool.eq_or_eq_not c d with rfl | rfl
  · exact h1 u
  · exact h2 u

/-- The reversal of one rim exchanges the two normalizations. -/
theorem oddSteps_reverse (hodd : Odd n) (hn : 2 ≤ n) (d p : Bool) (K : Finset (Fin n)) :
    (F.reverse d).OddSteps p K ↔ F.OddSteps (!p) K := by
  have hb (q c : Bool) (P : Prop) : (¬ P ↔ c = q) ↔ (P ↔ c = !q) := by
    by_cases hP : P <;> cases c <;> cases q <;> simp [hP]
  rw [oddSteps_iff _ d, oddSteps_iff F d]
  refine and_congr ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩ (forall_congr' fun u ↦ ?_)
  · have h1 := h (F.succ d u)
    rw [edgeMeets_reverse_self, isOddStep_reverse_self F hodd hn, S2Dist.pred_succ, hb] at h1
    exact h1
  · rw [edgeMeets_reverse_self, isOddStep_reverse_self F hodd hn, hb]
    exact h (F.pred d u)
  · rw [edgeMeets_reverse_other, isOddStep_reverse_other F hodd hn, hb]

/-! ### Sets of inactive labels -/

/-- The rim whose edges at the label `u` are the odd steps, if `u` is inactive. -/
def oddRim (u : Fin n) : Bool := decide (F.IsOddStep (true, u))

/-- At an inactive label the odd steps are the two edges of one rim. -/
theorem isOddStep_iff_oddRim (hn : 3 ≤ n) (hodd : Odd n) {u : Fin n} (hu : ¬ F.IsActive u)
    (c : Bool) : (F.IsOddStep (c, u) ↔ c = oddRim F u) ∧
      (F.IsOddStep (c, F.pred c u) ↔ c = oddRim F u) := by
  have h1 : F.IsOddStep (c, u) ↔ c = oddRim F u := by
    obtain ⟨-, -, h3⟩ := (S4Par.not_isActive_iff F hn hodd u).1 hu
    have h4 : ¬ (F.IsOddStep (true, u) ↔ F.IsOddStep (false, u)) := by
      simp only [Frame.IsOddStep, Frame.head, Bool.not_true, Bool.not_false, Nat.odd_iff]
      omega
    unfold oddRim
    cases c
    · rw [eq_comm, decide_eq_false_iff_not]
      tauto
    · rw [eq_comm, decide_eq_true_iff]
  exact ⟨h1, (S7Esp.isOddStep_pred_iff F hn hodd hu c).trans h1⟩

/-- Consecutive inactive labels have the same rim of odd steps. -/
theorem oddRim_succ (hn : 3 ≤ n) (hodd : Odd n) (c : Bool) {u : Fin n} (hu : ¬ F.IsActive u)
    (hu' : ¬ F.IsActive (F.succ c u)) : oddRim F (F.succ c u) = oddRim F u := by
  have h1 := (isOddStep_iff_oddRim F hn hodd hu c).1
  have h2 := (isOddStep_iff_oddRim F hn hodd hu' c).2
  rw [S2Dist.pred_succ, h1] at h2
  generalize oddRim F (F.succ c u) = a at h2 ⊢
  generalize oddRim F u = b at h2 ⊢
  revert h2
  cases a <;> cases b <;> cases c <;> decide

/-- The rim of odd steps is constant along a path of inactive labels. -/
theorem oddRim_fwd (hn : 3 ≤ n) (hodd : Odd n) (c : Bool) (u : Fin n) (m : ℕ)
    (h : ∀ i < m, ¬ F.IsActive (F.fwd c u i)) : ∀ i < m, oddRim F (F.fwd c u i) = oddRim F u := by
  intro i
  induction i with
  | zero => intro _; rw [S2Dist.fwd_zero]
  | succ i ih =>
    intro hi
    have h1 := h (i + 1) hi
    rw [← S2Dist.succ_fwd] at h1 ⊢
    rw [oddRim_succ F hn hodd c (h i (by omega)) h1, ih (by omega)]

/-- If the inactive labels of `K` have the same rim `p` of odd steps, then `K` has the normalization `p`. -/
theorem oddSteps_of_oddRim (hn : 3 ≤ n) (hodd : Odd n) {K : Finset (Fin n)} {p : Bool}
    (hK : ∀ u ∈ K, ¬ F.IsActive u) (hp : ∀ u ∈ K, oddRim F u = p) : F.OddSteps p K := by
  rintro ⟨c, u⟩ (hu | hu)
  · rw [← hp u hu]
    exact (isOddStep_iff_oddRim F hn hodd (hK u hu) c).1
  · have h := (isOddStep_iff_oddRim F hn hodd (hK _ hu) c).2
    rw [hp _ hu] at h
    simp only [Frame.head, S2Dist.pred_succ] at h
    exact h

/-- The connectedness argument for all frames with an odd number `n ≥ 3` of labels. -/
theorem exists_oddSteps (hn : 3 ≤ n) (hodd : Odd n) {K : Finset (Fin n)}
    (hI : K = Finset.univ ∨ ∃ c, F.IsInterval c K) (hK : ∀ u ∈ K, ¬ F.IsActive u) :
    ∃ p, F.OddSteps p K := by
  -- in both cases `K` consists of the first `m` labels from some label `u` on some rim
  obtain ⟨c, u, m, h⟩ : ∃ c u m, ∀ v, v ∈ K ↔ ∃ i < m, F.fwd c u i = v := by
    rcases hI with rfl | ⟨c, u, m, -, -, rfl⟩
    · exact ⟨false, 0, n, fun v ↦ iff_of_true (Finset.mem_univ v)
        ⟨_, S2Dist.dist_lt F false 0 v, S2Dist.fwd_dist F false 0 v⟩⟩
    · refine ⟨c, u, m, fun v ↦ ?_⟩
      simp only [Finset.mem_image, Finset.mem_range, Frame.fwd]
  refine ⟨oddRim F u, oddSteps_of_oddRim F hn hodd hK fun v hv ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (h v).1 hv
  exact oddRim_fwd F hn hodd c u m (fun j hj ↦ hK _ ((h _).2 ⟨j, hj, rfl⟩)) i hi

/-! ### The region -/

variable {F} in
/-- The region is the set of all labels or an interval of one rim. -/
theorem isRegion_interval {X : Finset (Frame.Vertex n)} {I : Finset (Fin n)} (h : F.IsRegion X I) :
    I = Finset.univ ∨ ∃ c, F.IsInterval c I := by
  rcases h.cases with ⟨hX, -⟩ | ⟨-, hX⟩
  · obtain ⟨-, c, t, -, -, -, -, -, h1, -⟩ :=
      S6Reg.IsSubstantial.shape hX h.counter.cyc h.counter.seven
    rw [← h.full] at h1
    exact .inr ⟨!c, h1⟩
  · exact .inl (S6Reg.IsRegion.eq_univ h hX)

/-- **v1 Lemma 6.4** (`loc:inactive`). -/
theorem locInactiveStatement (hLabel : LocLabelStatement) : LocInactiveStatement := by
  intro n _ F X I h
  have hn := h.counter.seven
  have hodd := h.counter.odd
  have h1 : ∀ u ∈ I, ¬ F.IsActive u := fun u hu hact ↦ by
    obtain ⟨Z, hZ, hsplit⟩ := S7Esp.exists_substantial_of_isActive F h.counter hact
    exact (hLabel n F X I h Z hZ).1 u hu hsplit
  have h2 := exists_oddSteps F (by omega) hodd (isRegion_interval h) h1
  have h3 := fun d p ↦ oddSteps_reverse F hodd (by omega) d p I
  refine ⟨h1, h2, h3, fun d p ↦ ?_⟩
  obtain ⟨q, hq⟩ := h2
  rcases Bool.eq_or_eq_not q p with rfl | rfl
  · exact .inl hq
  · exact .inr ((h3 d p).2 hq)

end S6Ina
end NineHalves
end GraphPuzzles
