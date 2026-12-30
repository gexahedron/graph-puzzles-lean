module

public import GraphPuzzles.NineHalves.S2DistBasic
public import GraphPuzzles.NineHalves.S2GenMain

@[expose] public section

/-!
# Frames: cuts and boundaries

Single facts on the edges of `F.graph` in the cut of a vertex set, on the numbers `F.rimCut`,
`F.spokeCut`, `F.runs`, `F.bdry`, and on the exits of a set of labels.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S2Cut

open LoopMultigraph SixFlow FiveFlowOddness

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### Membership -/

omit [NeZero n] in
@[simp] theorem mem_onRim {c : Bool} {X : Finset (Frame.Vertex n)} {u : Fin n} :
    u ∈ Frame.onRim c X ↔ (c, u) ∈ X := by
  simp [Frame.onRim]

omit [NeZero n] in
@[simp] theorem mem_fullLabels {X : Finset (Frame.Vertex n)} {u : Fin n} :
    u ∈ Frame.fullLabels X ↔ (false, u) ∈ X ∧ (true, u) ∈ X := by
  simp [Frame.fullLabels]

omit [NeZero n] in
@[simp] theorem mem_lift {K : Finset (Fin n)} {v : Frame.Vertex n} :
    v ∈ Frame.lift K ↔ v.2 ∈ K := by
  simp [Frame.lift]

@[simp] theorem mem_exits {K : Finset (Fin n)} {e : Bool × Fin n} :
    e ∈ F.exits K ↔ ¬ (e.2 ∈ K ↔ F.succ e.1 e.2 ∈ K) := by
  simp [Frame.exits]

/-- The rim edge from `u` to its successor is in the cut of `X`. -/
theorem crosses_inl {X : Finset (Frame.Vertex n)} {c : Bool} {u : Fin n} :
    Crosses F.graph X (.inl (c, u)) ↔ ¬ ((c, u) ∈ X ↔ (c, F.succ c u) ∈ X) := by
  change ((c, u) ∈ X ∧ (c, F.succ c u) ∉ X) ∨ ((c, u) ∉ X ∧ (c, F.succ c u) ∈ X) ↔ _
  tauto

/-- The spoke of `u` is in the cut of `X`. -/
theorem crosses_inr {X : Finset (Frame.Vertex n)} {u : Fin n} :
    Crosses F.graph X (.inr u) ↔ ¬ ((false, u) ∈ X ↔ (true, u) ∈ X) := by
  change ((false, u) ∈ X ∧ (true, u) ∉ X) ∨ ((false, u) ∉ X ∧ (true, u) ∈ X) ↔ _
  tauto

theorem crosses_inr_iff_isSplit {X : Finset (Frame.Vertex n)} {u : Fin n} :
    Crosses F.graph X (.inr u) ↔ Frame.IsSplit X u := crosses_inr F

/-! ### Set operations -/

omit [NeZero n] in
@[simp] theorem onRim_lift (c : Bool) (K : Finset (Fin n)) :
    Frame.onRim c (Frame.lift K) = K := by
  ext u; simp

omit [NeZero n] in
theorem onRim_compl (c : Bool) (X : Finset (Frame.Vertex n)) :
    Frame.onRim c Xᶜ = (Frame.onRim c X)ᶜ := by
  ext u; simp

/-! ### The labels entering and leaving a set on a rim -/

/-- As many rim edges enter a set of labels as leave it. -/
theorem card_enter (c : Bool) (K : Finset (Fin n)) :
    (Finset.univ.filter fun u ↦ u ∉ K ∧ F.succ c u ∈ K).card = F.runs c K := by
  have hinj := S2Dist.succ_injective F c
  have h : (Finset.univ.filter fun u ↦ F.succ c u ∈ K).card = K.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    congr 1
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu, e⟩ ↦ e ▸ hu,
      fun hv ↦ ⟨F.pred c v, by rwa [S2Dist.succ_pred], S2Dist.succ_pred F c v⟩⟩
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun u ↦ F.succ c u ∈ K) (fun u ↦ u ∈ K)
  have h2 := Finset.card_filter_add_card_filter_not (s := K) (fun u ↦ F.succ c u ∈ K)
  have e1 : ((Finset.univ.filter fun u ↦ F.succ c u ∈ K).filter fun u ↦ u ∈ K) =
      K.filter fun u ↦ F.succ c u ∈ K := by
    ext u; simp [and_comm]
  have e2 : ((Finset.univ.filter fun u ↦ F.succ c u ∈ K).filter fun u ↦ u ∉ K) =
      Finset.univ.filter fun u ↦ u ∉ K ∧ F.succ c u ∈ K := by
    ext u; simp [and_comm]
  have e3 : (K.filter fun u ↦ F.succ c u ∉ K) =
      Finset.univ.filter fun u ↦ u ∈ K ∧ F.succ c u ∉ K := by
    ext u; simp
  rw [e1, e2] at h1
  rw [e3] at h2
  unfold Frame.runs
  omega

/-- A set of labels without an exit on the rim `c` is empty or contains all labels. -/
theorem eq_empty_or_univ (c : Bool) {K : Finset (Fin n)}
    (h : ∀ u ∈ K, F.succ c u ∈ K) : K = ∅ ∨ K = Finset.univ := by
  rcases K.eq_empty_or_nonempty with h0 | ⟨u, hu⟩
  · exact .inl h0
  · refine .inr (Finset.eq_univ_iff_forall.2 fun v ↦ ?_)
    have key : ∀ i, F.fwd c u i ∈ K := fun i ↦ by
      induction i with
      | zero => rwa [S2Dist.fwd_zero]
      | succ i ih => rw [← S2Dist.succ_fwd]; exact h _ ih
    rw [← S2Dist.fwd_dist F c u v]
    exact key _

theorem runs_eq_zero (c : Bool) (K : Finset (Fin n)) :
    F.runs c K = 0 ↔ K = ∅ ∨ K = Finset.univ := by
  rw [Frame.runs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    exact eq_empty_or_univ F c fun u hu ↦ by_contra fun h1 ↦ h (Finset.mem_univ u) ⟨hu, h1⟩
  · rintro (rfl | rfl) <;> simp

/-! ### The numbers of rim edges and spokes in a cut -/

theorem rimCut_eq_runs (c : Bool) (X : Finset (Frame.Vertex n)) :
    F.rimCut c X = 2 * F.runs c (Frame.onRim c X) := by
  have h := card_enter F c (Frame.onRim c X)
  have h1 : F.rimCut c X = (Finset.univ.filter fun u ↦
      (u ∈ Frame.onRim c X ∧ F.succ c u ∉ Frame.onRim c X) ∨
      (u ∉ Frame.onRim c X ∧ F.succ c u ∈ Frame.onRim c X)).card := by
    unfold Frame.rimCut
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, crosses_inl, mem_onRim]
    tauto
  rw [h1, Finset.filter_or, Finset.card_union_of_disjoint, h, ← Frame.runs, two_mul]
  exact Finset.disjoint_filter.2 fun u _ h2 h3 ↦ h3.1 h2.1

theorem even_rimCut (c : Bool) (X : Finset (Frame.Vertex n)) : Even (F.rimCut c X) := by
  rw [rimCut_eq_runs]; exact even_two_mul _

theorem rimCut_eq_zero (c : Bool) (X : Finset (Frame.Vertex n)) :
    F.rimCut c X = 0 ↔ Frame.onRim c X = ∅ ∨ Frame.onRim c X = Finset.univ := by
  rw [rimCut_eq_runs, ← runs_eq_zero F c]
  omega

theorem spokeCut_eq_card_split (X : Finset (Frame.Vertex n)) :
    F.spokeCut X = (Finset.univ.filter fun u ↦ Frame.IsSplit X u).card := by
  unfold Frame.spokeCut
  simp only [crosses_inr_iff_isSplit]

/-- The cut of `X` consists of its rim edges and its spokes. -/
theorem cutCard_eq (X : Finset (Frame.Vertex n)) :
    cutCard F.graph X = F.rimCut false X + F.rimCut true X + F.spokeCut X := by
  unfold Frame.rimCut Frame.spokeCut
  rw [S2Gen.cutCard_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Finset.card_filter]
  omega

end S2Cut
end NineHalves
end GraphPuzzles
