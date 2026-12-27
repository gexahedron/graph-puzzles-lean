module

public import GraphPuzzles.RemovableCircuits.LongRot

@[expose] public section

/-!
# Long chains: the rim neighbours in the two phases

Every vertex is `(b, rot n k (rootPos π s b))` with `0 ≤ k < n`; it is a root exactly for `k = 0`,
and the parity of `k` is its phase.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Long

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n}

theorem offset_rot (r : Fin n) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < n) :
    (offset r (rot n k r) : ℤ) = k := by
  have hr := r.2
  unfold offset
  push_cast [Nat.cast_sub hr.le]
  rw [rot_val, Int.emod_add_emod, show (r.val : ℤ) + k + (n - r.val) = k + n by ring,
    Int.add_emod_right, Int.emod_eq_of_lt h0 h1]

theorem phase_rot (b : Bool) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < n) :
    phase π s (b, rot n k (rootPos π s b)) = decide (k % 2 = 1) := by
  have h := offset_rot (rootPos π s b) h0 h1
  unfold phase
  rw [decide_eq_decide]
  change offset (rootPos π s b) (rot n k (rootPos π s b)) % 2 = 1 ↔ _
  omega

theorem isRoot_rot (b : Bool) {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ n) :
    IsRoot π s (b, rot n k (rootPos π s b)) ↔ k = 0 ∨ k = n := by
  change rot n k (rootPos π s b) = rootPos π s b ↔ _
  constructor
  · intro h
    by_contra hk
    have := rot_inj (h.trans (rot_zero _).symm) (by omega) (by omega)
    omega
  · rintro (rfl | rfl)
    · exact rot_zero _
    · simpa [rot_zero] using rot_period 0 (rootPos π s b)

/-- The coordinate of a vertex that is not a root. -/
theorem exists_coord {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    ∃ k : ℤ, 1 ≤ k ∧ k < n ∧ x = (x.1, rot n k (rootPos π s x.1)) := by
  obtain ⟨k, h1, h2, h3⟩ := exists_rot 0 (rootPos π s x.1) x.2
  refine ⟨k, ?_, by omega, Prod.ext rfl h3.symm⟩
  by_contra hk
  have h0 : k = 0 := by omega
  subst h0
  exact hx (h3.symm.trans (rot_zero _))

/-- The step along colour `c` from the coordinate `k`. -/
def step (c : Bool) (k : ℤ) : ℤ := if decide (k % 2 = 1) = c then 1 else -1

theorem next_rot (c b : Bool) {k : ℤ} (h0 : 0 ≤ k) (h1 : k < n) :
    rimNext π s c (b, rot n k (rootPos π s b)) = (b, rot n (k + step c k) (rootPos π s b)) := by
  unfold rimNext step
  rw [phase_rot b h0 h1]
  simp only [rot_rot]
  rw [add_comm]

theorem next_true_ne (hn : n % 2 = 1) {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    ¬ IsRoot π s (rimNext π s true x) := by
  obtain ⟨k, h1, h2, h3⟩ := exists_coord hx
  rw [h3, next_rot _ _ (by omega) h2]
  by_cases hk : k % 2 = 1
  · have hs : step true k = 1 := by simp [step, hk]
    rw [hs, isRoot_rot _ (by omega) (by omega)]
    omega
  · have hs : step true k = -1 := by simp [step, hk]
    rw [hs, isRoot_rot _ (by omega) (by omega)]
    omega

/-- The step along the same colour leads back. -/
theorem next_next {c : Bool} {x : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (hy : ¬ IsRoot π s (rimNext π s c x)) : rimNext π s c (rimNext π s c x) = x := by
  obtain ⟨k, h1, h2, h3⟩ := exists_coord hx
  rw [h3, next_rot _ _ (by omega) h2] at hy ⊢
  have hs : (step c k = 1 ∧ step c (k + 1) = -1) ∨ (step c k = -1 ∧ step c (k + -1) = 1) := by
    unfold step
    cases c <;> rcases Int.emod_two_eq_zero_or_one k with hk | hk <;>
      simp [hk, Int.add_emod]
  rcases hs with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [h4, isRoot_rot _ (by omega) (by omega)] at hy
    rw [h4, next_rot _ _ (by omega) (by omega), h5]
    simp
  · rw [h4, isRoot_rot _ (by omega) (by omega)] at hy
    rw [h4, next_rot _ _ (by omega) (by omega), h5]
    simp

theorem next_ne {c : Bool} {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    rimNext π s c x ≠ x := by
  obtain ⟨k, h1, h2, h3⟩ := exists_coord hx
  rw [h3, next_rot _ _ (by omega) h2]
  intro h
  have h4 := (Prod.mk.inj h).2
  have hs : step c k = 1 ∨ step c k = -1 := by unfold step; split_ifs <;> simp
  have := rot_inj h4 (by omega) (by omega)
  omega

/-- The step leads to a root only from the two rim neighbours of the root. -/
theorem next_root {c : Bool} {x : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (hy : IsRoot π s (rimNext π s c x)) :
    x.2 = rot n 1 (rootPos π s x.1) ∨ x.2 = rot n (-1) (rootPos π s x.1) := by
  obtain ⟨k, h1, h2, h3⟩ := exists_coord hx
  rw [h3, next_rot _ _ (by omega) h2] at hy
  have hs : step c k = 1 ∨ step c k = -1 := by unfold step; split_ifs <;> simp
  rw [isRoot_rot _ (by omega) (by omega)] at hy
  rw [h3]
  have h4 : k = 1 ∨ k = -1 + n := by omega
  rcases h4 with rfl | rfl
  · exact .inl rfl
  · exact .inr (rot_period _ _)

theorem isRoot_across {x : Bool × Fin n} : IsRoot π s (across π x) ↔ IsRoot π s x := by
  obtain ⟨b, i⟩ := x
  cases b <;> simp [IsRoot, across, rootPos, Equiv.symm_apply_eq]

theorem lab_across (x : Bool × Fin n) : lab π (across π x) = lab π x := by
  obtain ⟨b, i⟩ := x
  cases b <;> simp [lab, across]

theorem across_across (x : Bool × Fin n) : across π (across π x) = x := by
  obtain ⟨b, i⟩ := x
  cases b <;> simp [across]

theorem layerAdj_cases {c : Bool} {x y : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (h : LayerAdj π s c x y) : y = across π x ∨ y = rimNext π s c x := by
  rcases h with ⟨-, h⟩ | ⟨h, rfl⟩ | ⟨h, h'⟩
  · exact .inl h
  · right
    simp [rimNext, h, rot]
  · right
    obtain ⟨k, h1, h2, h3⟩ := exists_coord hx
    have hb : x.1 = y.1 := by rw [h']
    have hy : y = (x.1, rot n (k - 1) (rootPos π s x.1)) := by
      refine Prod.ext hb.symm ((finRotate n).injective ?_)
      rw [rotate_rot, sub_add_cancel]
      exact (congrArg Prod.snd h').symm.trans (congrArg Prod.snd h3)
    rw [hy, phase_rot _ (by omega) (by omega)] at h
    rw [hy]
    conv_rhs => rw [h3]
    rw [next_rot _ _ (by omega) h2]
    have hs : step c k = -1 := by
      unfold step
      rw [← h]
      rcases Int.emod_two_eq_zero_or_one k with hk | hk
      · simp [hk, Int.sub_emod]
      · simp [hk, Int.sub_emod]
    rw [hs]
    rfl

/-- If the rim edges of colour `c` at the two ends of a spoke lead to the two ends of another
spoke, then these two spokes and rim edges form a whole circuit of the layer. -/
theorem loop {c : Bool} {x y : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (hx' : ¬ IsRoot π s (rimNext π s c x))
    (h : rimNext π s c (across π x) = across π (rimNext π s c x))
    (hy : Relation.ReflTransGen (LayerAdj π s c) x y) :
    lab π y = lab π x ∨ lab π y = lab π (rimNext π s c x) := by
  have key : y = x ∨ y = rimNext π s c x ∨ y = across π x ∨ y = across π (rimNext π s c x) := by
    induction hy with
    | refl => exact .inl rfl
    | tail _ hab ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · rcases layerAdj_cases hx hab with rfl | rfl <;> simp
      · rcases layerAdj_cases hx' hab with rfl | rfl
        · simp
        · simp [next_next hx hx']
      · rcases layerAdj_cases (isRoot_across.not.2 hx) hab with rfl | rfl
        · simp [across_across]
        · simp [h]
      · rcases layerAdj_cases (isRoot_across.not.2 hx') hab with rfl | rfl
        · simp [across_across]
        · rw [← h, next_next (isRoot_across.not.2 hx) (h ▸ isRoot_across.not.2 hx')]
          simp
  rcases key with rfl | rfl | rfl | rfl <;> simp [lab_across]

end Long
end RemovableCircuits
end GraphPuzzles
