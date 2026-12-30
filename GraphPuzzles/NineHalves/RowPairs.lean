module

public import GraphPuzzles.NineHalves.Rows
public import GraphPuzzles.NineHalves.SlideStep

@[expose] public section

/-! # Consecutive pairs on the two sides of an omitted position -/

namespace GraphPuzzles.NineHalves.Row

variable {α : Type*} (R : Row α) {j i : ℕ}

/-- The edge from i to i+1, in the pairing rooted at j. In particular
pick n 0 pairs the interior on a row of even length. -/
def pick (n j i : ℕ) := i+1 < n ∧ (i < j ∧ i % 2 = 0 ∨ j < i ∧ i % 2 = 1)

instance (n j i : ℕ) : Decidable (pick n j i) := by unfold pick; infer_instance

theorem picked (j : ℕ) : R.Pairs (pick R.n j) := by
  constructor
  · intro i h; exact h.1
  · unfold pick; intros; omega

variable [DecidableEq α]

noncomputable abbrev along (j : ℕ) := (R.picked j).pairing

theorem root_free (hn : R.n % 2 = 1) (hj : j < R.n) (he : j % 2 = 0) (hi : i < R.n) :
    R.along j (R.get i) = R.get i ↔ i = j := by
  rw [(R.picked j).free hi]
  unfold prev pick
  omega

theorem root_end (hn : R.n % 2 = 1) (hj : j < R.n) (he : j % 2 = 0) :
    (R.along j).ends R.set = {R.get j} := by
  apply Pairing.ends_singleton_iff.mpr
  refine ⟨R.mem _ hj,(R.root_free hn hj he hj).mpr rfl,?_⟩
  intro u hu h
  have hk := R.lt u hu
  rw [← R.get_idx u hu] at h ⊢
  exact congrArg R.get ((R.root_free hn hj he hk).mp h)

theorem inner_free (hn : R.n % 2 = 0) (hi : i < R.n) :
    R.along 0 (R.get i) = R.get i ↔ i = 0 ∨ i = R.n-1 := by
  rw [(R.picked 0).free hi]
  unfold prev pick
  omega

theorem inner_end (hn : R.n % 2 = 0) (h : 0 < R.n) :
    (R.along 0).ends R.set = {R.tip false, R.tip true} := by
  ext u
  by_cases hu : u ∈ R.set
  · have hi := R.lt u hu
    rw [Pairing.mem_ends, and_iff_right hu, ← R.get_idx u hu, R.inner_free hn hi]
    change _ ↔ R.get (R.idx u) ∈ ({R.get 0,R.get (R.n-1)} : Finset _)
    rw [Finset.mem_insert, Finset.mem_singleton,R.eq hi h,R.eq hi (by omega)]
  · have hne (e) : u ≠ R.tip e := fun he ↦ hu (he.symm ▸ R.tip_mem h e)
    simp [hu,hne]

omit [DecidableEq α] in
theorem pick_agrees {n : ℕ} (he : j % 2 = 0) (h : i ≠ j) (h' : i ≠ j+1) :
    pick n j i ↔ pick n (j+2) i := by
  unfold pick
  omega

theorem slide (hj : j+2 < R.n) (he : j % 2 = 0) :
    (R.along j).Slide (R.along (j+2)) (R.get j) (R.get (j+1)) (R.get (j+2)) := by
  refine ⟨(R.picked j).edge (i:=j+1) (by unfold pick; omega),
    (R.picked (j+2)).edge' (i:=j) (by unfold pick; omega), ?_,?_,?_⟩
  · rw [Ne,R.eq (by omega) (by omega)]; omega
  · rw [Ne,R.eq (by omega) hj]; omega
  intro v ha hb hc
  by_cases hv : v ∈ R.set
  · obtain ⟨i,hi,rfl⟩ : ∃ i, i < R.n ∧ R.get i = v := ⟨_,R.lt _ hv,R.get_idx _ hv⟩
    rw [Ne, R.eq hi (by omega)] at ha hb hc
    have h1 := pick_agrees (n:=R.n) he ha hb
    have h2 : prev (pick R.n j) i ↔ prev (pick R.n (j+2)) i := by
      unfold prev
      by_cases h : 0 < i
      · rw [pick_agrees he (show i-1 ≠ j by omega) (show i-1 ≠ j+1 by omega)]
      · simp [h]
    change Pairs.move R _ (R.get i) = Pairs.move R _ (R.get i)
    rw [Pairs.formula hi,Pairs.formula hi]
    split_ifs <;> first | rfl | tauto
  · exact ((R.picked j).outside hv).trans ((R.picked (j+2)).outside hv).symm

/-- An invariant set containing any entry and closed under the first and
last pairing contains the entire row. -/
theorem connected (hn : R.n % 2 = 1) {S : Finset α} (ha : (R.along 0).Stable S)
    (hb : (R.along (R.n-1)).Stable S) {u : α} (hu : u ∈ R.set) (h : u ∈ S) :
    R.set ⊆ S := by
  have hstep (i : ℕ) (hi : i+1 < R.n) : R.get (i+1) ∈ S ↔ R.get i ∈ S := by
    by_cases h0 : i % 2 = 0
    · rw [← (R.picked (R.n-1)).edge (show pick R.n (R.n-1) i by unfold pick; omega)]
      exact hb.mem
    · rw [← (R.picked 0).edge (show pick R.n 0 i by unfold pick; omega)]
      exact ha.mem
  have all (i : ℕ) (hi : i < R.n) : R.get i ∈ S ↔ R.get 0 ∈ S := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hstep i hi).trans (ih (by omega))
  intro v hv
  rw [← R.get_idx v hv, all _ (R.lt _ hv), ← all _ (R.lt _ hu),R.get_idx _ hu]
  exact h

end GraphPuzzles.NineHalves.Row
