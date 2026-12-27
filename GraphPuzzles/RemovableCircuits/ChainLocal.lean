module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.WeightedBasic

@[expose] public section

/-!
# The model display near a vertex

Neighbours on a rim, degrees in the model display, the colours of the rim edges at a vertex, and
the layer cover given by the two colours.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Chain

open LoopMultigraph

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n)

/-- The next vertex of the rim. -/
def nxt (x : Bool × Fin n) : Bool × Fin n := (x.1, finRotate n x.2)

/-- The previous vertex of the rim. -/
def prv (x : Bool × Fin n) : Bool × Fin n := (x.1, (finRotate n).symm x.2)

@[simp] theorem nxt_prv (x : Bool × Fin n) : nxt (prv x) = x :=
  Prod.ext rfl (Equiv.apply_symm_apply _ _)

@[simp] theorem prv_nxt (x : Bool × Fin n) : prv (nxt x) = x :=
  Prod.ext rfl (Equiv.symm_apply_apply _ _)

theorem rot_one : rot n 1 = finRotate n := zpow_one _

theorem rot_neg_one : rot n (-1) = (finRotate n).symm := zpow_neg_one _

theorem rimNext_pos {c : Bool} {x : Bool × Fin n} (h : phase π s x = c) :
    rimNext π s c x = nxt x := by
  simp only [rimNext, h, ite_true, rot_one, nxt]

theorem rimNext_neg {c : Bool} {x : Bool × Fin n} (h : phase π s x ≠ c) :
    rimNext π s c x = prv x := by
  simp only [rimNext, h, ite_false, rot_neg_one, prv]

theorem isRoot_iff (x : Bool × Fin n) : IsRoot π s x ↔ lab π x = s := by
  obtain ⟨b, i⟩ := x
  cases b
  · simp [IsRoot, lab, rootPos]
  · simp [IsRoot, lab, rootPos, Equiv.symm_apply_eq]

@[simp] theorem lab_across (x : Bool × Fin n) : lab π (across π x) = lab π x := by
  obtain ⟨b, i⟩ := x
  cases b <;> simp [lab, across]

@[simp] theorem across_across (x : Bool × Fin n) : across π (across π x) = x := by
  obtain ⟨b, i⟩ := x
  cases b <;> simp [across]

theorem layerAdj_symm (c : Bool) {x y : Bool × Fin n} (h : LayerAdj π s c x y) :
    LayerAdj π s c y x := by
  rcases h with ⟨h, rfl⟩ | h | h
  · exact Or.inl ⟨by simpa using h, by simp⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- The numbered end of the spoke at a vertex. -/
def side (x : Bool × Fin n) : Fin 2 := if x.1 then 1 else 0

theorem end_iff (h : PermEdge n × Fin 2) (x : Bool × Fin n) :
    (permGraph π).endAt h.1 h.2 = x ↔
      h = (Sum.inl x, 0) ∨ h = (Sum.inl (prv x), 1) ∨ h = (Sum.inr (lab π x), side x) := by
  obtain ⟨e | j, i⟩ := h
  · obtain ⟨b, a⟩ := e
    obtain ⟨b', a'⟩ := x
    fin_cases i
    · simp [permGraph]
    · have : a = (finRotate n).symm a' ↔ finRotate n a = a' := Equiv.eq_symm_apply _
      simp only [permGraph, prv, Fin.mk_one, Matrix.cons_val_one, Prod.mk.injEq, Sum.inl.injEq,
        and_true, this, reduceCtorEq, false_and, or_false]
      simp
  · obtain ⟨b', a'⟩ := x
    fin_cases i <;> cases b' <;> simp [permGraph, lab, side, Equiv.eq_symm_apply]

/-- The degree of a vertex counts its two rim edges and its spoke. -/
theorem degree_eq (S : Finset (PermEdge n)) (x : Bool × Fin n) :
    (permGraph π).degreeIn S x = (if Sum.inl x ∈ S then 1 else 0) +
      (if Sum.inl (prv x) ∈ S then 1 else 0) + (if Sum.inr (lab π x) ∈ S then 1 else 0) := by
  have h : (S ×ˢ (Finset.univ : Finset (Fin 2))).filter
        (fun h ↦ (permGraph π).endAt h.1 h.2 = x) =
      ({(Sum.inl x, 0), (Sum.inl (prv x), 1), (Sum.inr (lab π x), side x)} :
        Finset (PermEdge n × Fin 2)).filter fun h ↦ h.1 ∈ S := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, end_iff,
      Finset.mem_insert, Finset.mem_singleton]
    exact and_comm
  unfold LoopMultigraph.degreeIn
  rw [h, Finset.card_filter, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, add_assoc]

theorem mem_support_iff (S : Finset (PermEdge n)) (x : Bool × Fin n) :
    x ∈ (permGraph π).edgeSupport S ↔
      Sum.inl x ∈ S ∨ Sum.inl (prv x) ∈ S ∨ Sum.inr (lab π x) ∈ S := by
  rw [LoopMultigraph.mem_edgeSupport_iff]
  constructor
  · rintro ⟨e, he, i, h⟩
    rcases (end_iff π (e, i) x).mp h with h | h | h <;> obtain ⟨rfl, -⟩ := Prod.mk.inj h
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · rintro (h | h | h)
    · exact ⟨_, h, 0, (end_iff π (_, _) x).mpr (Or.inl rfl)⟩
    · exact ⟨_, h, 1, (end_iff π (_, _) x).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨_, h, side x, (end_iff π (_, _) x).mpr (Or.inr (Or.inr rfl))⟩

/-! ### Colours -/

theorem offset_self (r : Fin n) : offset r r = 0 := by
  unfold offset
  rw [show r.val + (n - r.val) = n by omega, Nat.mod_self]

theorem offset_eq_zero {r i : Fin n} (h : offset r i = 0) : i = r := by
  unfold offset at h
  have hi := i.isLt
  have hr := r.isLt
  apply Fin.ext
  by_cases hir : i.val < r.val
  · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [show i.val + (n - r.val) = (i.val - r.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem offset_next (r i : Fin n) : offset r (finRotate n i) = (offset r i + 1) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hv : (finRotate (m + 1) i).val = (i.val + 1) % (m + 1) := by
    rw [coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have h1 : i.val ≠ m := fun h' ↦ h (Fin.ext h')
      have h2 := i.isLt
      exact (Nat.mod_eq_of_lt (by omega)).symm
  unfold offset
  rw [hv, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

theorem phase_eq (x : Bool × Fin n) :
    phase π s x = decide (offset (rootPos π s x.1) x.2 % 2 = 1) := rfl

theorem phase_root {x : Bool × Fin n} (h : IsRoot π s x) : phase π s x = false := by
  rw [phase_eq, show x.2 = rootPos π s x.1 from h, offset_self]
  rfl

theorem offset_step (hn : n % 2 = 1) (x : Bool × Fin n) :
    (IsRoot π s x ∧ offset (rootPos π s x.1) (prv x).2 % 2 = 0) ∨
      (¬ IsRoot π s x ∧
        offset (rootPos π s x.1) x.2 = offset (rootPos π s x.1) (prv x).2 + 1) := by
  have h := offset_next (rootPos π s x.1) (prv x).2
  have hx : finRotate n (prv x).2 = x.2 := Equiv.apply_symm_apply _ _
  rw [hx] at h
  have hlt : offset (rootPos π s x.1) (prv x).2 < n :=
    Nat.mod_lt _ (by have := x.2.isLt; omega)
  by_cases hr : IsRoot π s x
  · left
    refine ⟨hr, ?_⟩
    have h0 : offset (rootPos π s x.1) x.2 = 0 := by
      rw [show x.2 = rootPos π s x.1 from hr, offset_self]
    rw [h0] at h
    by_cases hl : offset (rootPos π s x.1) (prv x).2 + 1 < n
    · rw [Nat.mod_eq_of_lt hl] at h; omega
    · omega
  · right
    refine ⟨hr, ?_⟩
    have h0 : offset (rootPos π s x.1) x.2 ≠ 0 := fun h0 ↦ hr (offset_eq_zero h0)
    by_cases hl : offset (rootPos π s x.1) (prv x).2 + 1 < n
    · rwa [Nat.mod_eq_of_lt hl] at h
    · rw [show offset (rootPos π s x.1) (prv x).2 + 1 = n by omega, Nat.mod_self] at h
      exact absurd h h0

/-- The rim edge before an end of `s` has colour `false`. -/
theorem phase_prv_root (hn : n % 2 = 1) {x : Bool × Fin n} (h : IsRoot π s x) :
    phase π s (prv x) = false := by
  rcases offset_step π s hn x with ⟨-, h'⟩ | ⟨h', -⟩
  · rw [phase_eq]
    change decide (offset (rootPos π s x.1) (prv x).2 % 2 = 1) = false
    rw [h']; rfl
  · exact absurd h h'

/-- The two rim edges at any other vertex have different colours. -/
theorem phase_prv (hn : n % 2 = 1) {x : Bool × Fin n} (h : ¬ IsRoot π s x) :
    phase π s (prv x) = !phase π s x := by
  rcases offset_step π s hn x with ⟨h', -⟩ | ⟨-, h'⟩
  · exact absurd h' h
  · rw [phase_eq, phase_eq]
    change decide (offset (rootPos π s x.1) (prv x).2 % 2 = 1) = _
    rw [h', ← decide_not, decide_eq_decide]
    omega

/-! ### The layers -/

@[simp] theorem inl_mem {c : Bool} {x : Bool × Fin n} :
    Sum.inl x ∈ phaseLayer π s c ↔ phase π s x = c := by simp [phaseLayer]

@[simp] theorem inr_mem {c : Bool} {j : Fin n} :
    Sum.inr j ∈ phaseLayer π s c ↔ j ≠ s := by simp [phaseLayer]

theorem layerCover (hn : n % 2 = 1) :
    IsLayerCover π (some s) [phaseLayer π s false, phaseLayer π s true] where
  regular := by
    intro H hH v
    obtain ⟨c, rfl⟩ : ∃ c, H = phaseLayer π s c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    rw [degree_eq]
    simp only [inl_mem, inr_mem]
    by_cases hv : IsRoot π s v
    · rw [phase_root π s hv, phase_prv_root π s hn hv, (isRoot_iff π s v).mp hv]
      cases c <;> simp
    · rw [phase_prv π s hn hv]
      have := mt (isRoot_iff π s v).mpr hv
      cases c <;> cases phase π s v <;> simp [this]
  rim := by
    intro x
    cases h : phase π s x <;> simp [h]
  spoke := by
    intro j
    by_cases h : j = s <;> simp [h]

/-- The ends of an edge of a layer are adjacent. -/
theorem layerAdj_ends {c : Bool} {e : PermEdge n} (h : e ∈ phaseLayer π s c) :
    LayerAdj π s c ((permGraph π).endAt e 0) ((permGraph π).endAt e 1) := by
  rcases e with x | j
  · exact Or.inr (Or.inl ⟨(inl_mem π s).mp h, rfl⟩)
  · exact Or.inl ⟨(inr_mem π s).mp h, rfl⟩

end Chain
end RemovableCircuits
end GraphPuzzles
