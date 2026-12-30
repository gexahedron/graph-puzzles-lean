module

public import GraphPuzzles.NineHalves.S3Defs
public import GraphPuzzles.NineHalves.S2DistBasic
public import GraphPuzzles.NineHalves.S2SymBasic

@[expose] public section

/-!
# The matchings with a root: single facts

Facts on `F.rootMatching c x` (the matching `Q_C(x)`), on the edge set `F.rootEdges x y` of the
graph `Q`, on the signings `F.IsRootSign x y σ` of the labels and on `Frame.rootSigning σ`.

The label joined to `u` by `Q_C(x)` is `rootMate F c x u`; the root `x` is its own mate. For odd `n`
the map `rootMate F c x` is an involution whose only fixed label is `x`.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S3Root

variable {n : ℕ} [NeZero n] (F : Frame n)

/-! ### The matching `Q_C(x)` -/

omit [NeZero n] in
theorem mem_rootMatching {c : Bool} {x : Fin n} {e : Bool × Fin n} :
    e ∈ F.rootMatching c x ↔ e.1 = c ∧ Odd (F.dist c x e.2) := by
  simp [Frame.rootMatching]

omit [NeZero n] in
theorem mk_mem_rootMatching {c : Bool} {x u : Fin n} :
    (c, u) ∈ F.rootMatching c x ↔ Odd (F.dist c x u) := by
  simp [mem_rootMatching]

theorem fwd_mem_rootMatching (c : Bool) (x : Fin n) {i : ℕ} (hi : i < n) :
    (c, F.fwd c x i) ∈ F.rootMatching c x ↔ Odd i := by
  rw [mk_mem_rootMatching, S2Dist.dist_fwd F c x hi]

/-- No edge of the matching starts at the root. -/
theorem root_notMem (c : Bool) (x : Fin n) : (c, x) ∉ F.rootMatching c x := by
  simp [mk_mem_rootMatching, S2Dist.dist_self]

/-- No edge of the matching ends at the root. -/
theorem pred_root_notMem (hn : Odd n) (c : Bool) (x : Fin n) :
    (c, F.pred c x) ∉ F.rootMatching c x := by
  rw [← S2Dist.fwd_pred, fwd_mem_rootMatching F c x (Nat.sub_lt (NeZero.pos n) one_pos)]
  rw [Nat.odd_iff] at *
  omega

/-- At a label other than the root exactly one of the two rim edges is in the matching. -/
theorem pred_mem_iff {c : Bool} {x u : Fin n} (h : u ≠ x) :
    (c, F.pred c u) ∈ F.rootMatching c x ↔ (c, u) ∉ F.rootMatching c x := by
  rw [mk_mem_rootMatching, mk_mem_rootMatching, ← S2Dist.dist_pred F c h, Nat.odd_iff, Nat.odd_iff]
  omega

theorem succ_mem_iff {c : Bool} {x u : Fin n} (h : F.succ c u ≠ x) :
    (c, F.succ c u) ∈ F.rootMatching c x ↔ (c, u) ∉ F.rootMatching c x := by
  have h1 := pred_mem_iff F (c := c) h
  rw [S2Dist.pred_succ] at h1
  exact iff_not_comm.1 h1

/-- The ends of an edge of the matching are not the root. -/
theorem ne_root_of_mem (hn : Odd n) {c : Bool} {x u : Fin n} (h : (c, u) ∈ F.rootMatching c x) :
    u ≠ x ∧ F.succ c u ≠ x := by
  constructor
  · rintro rfl
    exact root_notMem F c u h
  · rintro rfl
    exact pred_root_notMem F hn c _ (by rwa [S2Dist.pred_succ])

/-! ### The mate of a label -/

/-- The label joined to `u` by the matching `Q_C(x)`; the root is its own mate. -/
def rootMate (c : Bool) (x u : Fin n) : Fin n :=
  if u = x then x else if Odd (F.dist c x u) then F.succ c u else F.pred c u

theorem rootMate_root (c : Bool) (x : Fin n) : rootMate F c x x = x := by simp [rootMate]

theorem rootMate_of_mem {c : Bool} {x u : Fin n} (h : (c, u) ∈ F.rootMatching c x) :
    rootMate F c x u = F.succ c u := by
  have h1 : u ≠ x := by
    rintro rfl
    exact root_notMem F c u h
  simp [rootMate, h1, (mk_mem_rootMatching F).1 h]

theorem rootMate_of_notMem {c : Bool} {x u : Fin n} (hu : u ≠ x)
    (h : (c, u) ∉ F.rootMatching c x) : rootMate F c x u = F.pred c u := by
  rw [mk_mem_rootMatching] at h
  simp [rootMate, hu, h]

theorem rootMate_succ (hn : Odd n) {c : Bool} {x u : Fin n} (h : (c, u) ∈ F.rootMatching c x) :
    rootMate F c x (F.succ c u) = u := by
  have h1 := (ne_root_of_mem F hn h).2
  rw [rootMate_of_notMem F h1 fun h2 ↦ (succ_mem_iff F h1).1 h2 h, S2Dist.pred_succ]

/-- A label other than the root is joined to its mate by an edge of the matching. -/
theorem exists_edge_rootMate {c : Bool} {x u : Fin n} (hu : u ≠ x) :
    ∃ v, (c, v) ∈ F.rootMatching c x ∧ ((v = u ∧ F.succ c v = rootMate F c x u) ∨
      (v = rootMate F c x u ∧ F.succ c v = u)) := by
  by_cases h : (c, u) ∈ F.rootMatching c x
  · exact ⟨u, h, .inl ⟨rfl, (rootMate_of_mem F h).symm⟩⟩
  · exact ⟨F.pred c u, (pred_mem_iff F hu).2 h,
      .inr ⟨(rootMate_of_notMem F hu h).symm, S2Dist.succ_pred F c u⟩⟩

theorem rootMate_rootMate (hn : Odd n) (c : Bool) (x u : Fin n) :
    rootMate F c x (rootMate F c x u) = u := by
  by_cases hu : u = x
  · rw [hu, rootMate_root, rootMate_root]
  · obtain ⟨v, h, ⟨rfl, h2⟩ | ⟨h1, h2⟩⟩ := exists_edge_rootMate F (c := c) hu
    · rw [← h2, rootMate_succ F hn h]
    · rw [← h1, rootMate_of_mem F h, h2]

theorem rootMate_involutive (hn : Odd n) (c : Bool) (x : Fin n) :
    Function.Involutive (rootMate F c x) := rootMate_rootMate F hn c x

/-- The root is the only label that is its own mate. -/
theorem rootMate_eq_self_iff (h2 : 2 ≤ n) {c : Bool} {x u : Fin n} :
    rootMate F c x u = u ↔ u = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, rootMate_root]⟩
  by_contra hu
  obtain ⟨v, -, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := exists_edge_rootMate F (c := c) hu <;>
    exact S2Dist.succ_ne F c h2 v (by rw [h4, h3, h])

/-! ### The graph `Q` -/

omit [NeZero n] in
theorem mem_rootEdges {x y : Fin n} {e : Bool × Fin n} :
    e ∈ F.rootEdges x y ↔ e ∈ F.rootMatching false x ∨ e ∈ F.rootMatching true y :=
  Finset.mem_union

omit [NeZero n] in
theorem false_mem_rootEdges {x y u : Fin n} :
    (false, u) ∈ F.rootEdges x y ↔ (false, u) ∈ F.rootMatching false x := by
  simp [mem_rootEdges, mem_rootMatching]

omit [NeZero n] in
theorem true_mem_rootEdges {x y u : Fin n} :
    (true, u) ∈ F.rootEdges x y ↔ (true, u) ∈ F.rootMatching true y := by
  simp [mem_rootEdges, mem_rootMatching]

omit [NeZero n] in
theorem forall_rootEdges {x y : Fin n} {p : Bool × Fin n → Prop} :
    (∀ e ∈ F.rootEdges x y, p e) ↔ (∀ u, (false, u) ∈ F.rootMatching false x → p (false, u)) ∧
      ∀ u, (true, u) ∈ F.rootMatching true y → p (true, u) := by
  simp only [Prod.forall, Bool.forall_bool, false_mem_rootEdges, true_mem_rootEdges]

/-! ### Signings of the labels -/

/-- A root signing in terms of the mates. -/
theorem isRootSign_iff (hn : Odd n) {x y : Fin n} {σ : Fin n → ℤ} :
    F.IsRootSign x y σ ↔ IsSigning σ ∧ σ x = 1 ∧ σ y = 1 ∧
      (∀ u, u ≠ x → σ (rootMate F false x u) = -σ u) ∧
      ∀ u, u ≠ y → σ (rootMate F true y u) = -σ u := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (forall_rootEdges F).1 h.alt
    refine ⟨h.sign, h.left, h.right, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · obtain ⟨v, h3, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ := exists_edge_rootMate F (c := false) hu <;>
        · have h6 := h1 v h3
          simp only [h5] at h6
          rw [h4] at h6
          omega
    · obtain ⟨v, h3, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ := exists_edge_rootMate F (c := true) hu <;>
        · have h6 := h2 v h3
          simp only [h5] at h6
          rw [h4] at h6
          omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, (forall_rootEdges F).2 ⟨fun u h ↦ ?_, fun u h ↦ ?_⟩⟩
    · have h6 := h4 u (ne_root_of_mem F hn h).1
      rw [rootMate_of_mem F h] at h6
      simp only [h6, neg_neg]
    · have h6 := h5 u (ne_root_of_mem F hn h).1
      rw [rootMate_of_mem F h] at h6
      simp only [h6, neg_neg]

variable {F} in
/-- The signs of a root signing can be reversed on a union of components of `Q` that contains
neither root. -/
theorem IsRootSign.flip {x y : Fin n} {σ : Fin n → ℤ} (h : F.IsRootSign x y σ)
    {S : Finset (Fin n)} (hS : F.RootClosed x y S) (hx : x ∉ S) (hy : y ∉ S) :
    F.IsRootSign x y fun u ↦ if u ∈ S then -σ u else σ u where
  sign u := by
    have h1 := h.sign u
    dsimp only
    split_ifs <;> omega
  left := by simp [hx, h.left]
  right := by simp [hy, h.right]
  alt e he := by
    have h1 := hS e he
    have h2 := h.alt e he
    by_cases h3 : e.2 ∈ S
    · simp [h3, h1.1 h3, h2]
    · have h4 : F.succ e.1 e.2 ∉ S := fun h4 ↦ h3 (h1.2 h4)
      simp only [h3, h4, ↓reduceIte, h2]

/-! ### The signing of the graph -/

omit [NeZero n] in
theorem rootSigning_false (σ : Fin n → ℤ) (u : Fin n) :
    Frame.rootSigning σ (false, u) = σ u := rfl

omit [NeZero n] in
theorem rootSigning_true (σ : Fin n → ℤ) (u : Fin n) :
    Frame.rootSigning σ (true, u) = -σ u := rfl

omit [NeZero n] in
theorem isSigning_rootSigning {σ : Fin n → ℤ} (h : IsSigning σ) :
    IsSigning (Frame.rootSigning σ) := by
  rintro ⟨_ | _, u⟩
  · exact h u
  · rw [rootSigning_true]
    have := h u
    omega

omit [NeZero n] in
/-- The sum over a vertex set: the labels on the rim `A` minus the labels on the rim `B`. -/
theorem sum_rootSigning (σ : Fin n → ℤ) (U : Finset (Frame.Vertex n)) :
    ∑ v ∈ U, Frame.rootSigning σ v =
      ∑ u ∈ Frame.onRim false U, σ u - ∑ u ∈ Frame.onRim true U, σ u := by
  have h1 : ∑ v ∈ U, Frame.rootSigning σ v =
      ∑ v : Bool × Fin n, if v ∈ U then Frame.rootSigning σ v else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [rootSigning_false, rootSigning_true, Frame.onRim, Finset.sum_filter]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> simp

omit [NeZero n] in
theorem sum_univ_rootSigning (σ : Fin n → ℤ) :
    ∑ v : Frame.Vertex n, Frame.rootSigning σ v = 0 := by
  rw [sum_rootSigning]
  simp [Frame.onRim]

end S3Root
end NineHalves
end GraphPuzzles
