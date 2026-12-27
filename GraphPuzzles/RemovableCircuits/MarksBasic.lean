module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.ChordMain

@[expose] public section

/-!
# Marks: rims, phases and the suppression of the ends of the deleted spoke

Elementary facts about `phase`, `rimNext`, `rimS`, `across` and `circ` for odd `n`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Marks

variable {n : ℕ}

theorem val_succ (y : Fin n) : (finRotate n y).val = if y.val + 1 = n then 0 else y.val + 1 :=
  Chord.rotate_val n y

theorem succ_ne (h2 : 2 ≤ n) (y : Fin n) : finRotate n y ≠ y := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_succ] at h'
  have := y.2
  split at h' <;> omega

theorem succ_succ_ne (h3 : 3 ≤ n) (y : Fin n) : finRotate n (finRotate n y) ≠ y := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_succ, val_succ] at h'
  have := y.2
  split_ifs at h' <;> omega

theorem rot_one (y : Fin n) : rot n 1 y = finRotate n y := by simp [rot]

theorem rot_neg_one (y : Fin n) : rot n (-1) y = (finRotate n).symm y := by
  simp only [rot, zpow_neg, zpow_one]; rfl

theorem rot_two (y : Fin n) : rot n 2 y = finRotate n (finRotate n y) := by
  have : (2 : ℤ) = 1 + 1 := rfl
  simp only [rot, this, zpow_add, zpow_one]; rfl

theorem rot_neg_two (y : Fin n) : rot n (-2) y = (finRotate n).symm ((finRotate n).symm y) := by
  have : (-2 : ℤ) = -1 + -1 := rfl
  simp only [rot, this, zpow_add, zpow_neg, zpow_one]; rfl

variable (π : Equiv.Perm (Fin n)) (s : Fin n)

/-- The next vertex of the rim. -/
def nxt (x : Bool × Fin n) : Bool × Fin n := (x.1, finRotate n x.2)

/-- The previous vertex of the rim. -/
def prv (x : Bool × Fin n) : Bool × Fin n := (x.1, (finRotate n).symm x.2)

@[simp] theorem nxt_prv (x : Bool × Fin n) : nxt (prv x) = x :=
  Prod.ext rfl ((finRotate n).apply_symm_apply x.2)

@[simp] theorem prv_nxt (x : Bool × Fin n) : prv (nxt x) = x :=
  Prod.ext rfl ((finRotate n).symm_apply_apply x.2)

theorem nxt_ne (h2 : 2 ≤ n) (x : Bool × Fin n) : nxt x ≠ x := fun h ↦
  succ_ne h2 x.2 (congrArg Prod.snd h)

theorem nxt_nxt_ne (h3 : 3 ≤ n) (x : Bool × Fin n) : nxt (nxt x) ≠ x := fun h ↦
  succ_succ_ne h3 x.2 (congrArg Prod.snd h)

theorem root_unique {x y : Bool × Fin n} (hx : IsRoot π s x) (hy : IsRoot π s y)
    (h : x.1 = y.1) : x = y := by
  unfold IsRoot at hx hy
  exact Prod.ext h (by rw [hx, hy, h])

theorem nxt_not_root (h2 : 2 ≤ n) {x : Bool × Fin n} (hx : IsRoot π s x) :
    ¬ IsRoot π s (nxt x) := fun h ↦ nxt_ne h2 x (root_unique π s h hx rfl)

theorem not_root_of_nxt (h2 : 2 ≤ n) {x : Bool × Fin n} (hx : IsRoot π s (nxt x)) :
    ¬ IsRoot π s x := fun h ↦ nxt_not_root π s h2 h hx

theorem root_iff (x : Bool × Fin n) : IsRoot π s x ↔ lab π x = s := by
  obtain ⟨b, i⟩ := x
  cases b
  · simp [IsRoot, rootPos, lab]
  · simp [IsRoot, rootPos, lab, Equiv.symm_apply_eq]

@[simp] theorem across_across (x : Bool × Fin n) : across π (across π x) = x := by
  obtain ⟨b, i⟩ := x; cases b <;> simp [across]

@[simp] theorem lab_across (x : Bool × Fin n) : lab π (across π x) = lab π x := by
  obtain ⟨b, i⟩ := x; cases b <;> simp [across, lab]

theorem across_root (x : Bool × Fin n) : IsRoot π s (across π x) ↔ IsRoot π s x := by
  rw [root_iff, root_iff, lab_across]

theorem across_fst (x : Bool × Fin n) : (across π x).1 = !x.1 := by
  obtain ⟨b, i⟩ := x; cases b <;> simp [across]

/-! ### Phases -/

theorem offset_succ (r y : Fin n) :
    offset r (finRotate n y) = if offset r y + 1 = n then 0 else offset r y + 1 := by
  have hn : 0 < n := y.pos
  have hr := r.2
  have hy := y.2
  unfold offset
  rw [val_succ]
  rcases Nat.lt_or_ge (y.val + (n - r.val)) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · rw [show y.val + 1 + (n - r.val) = n by omega, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have e : (y.val + (n - r.val)) % n = y.val - r.val := by
      rw [show y.val + (n - r.val) = (y.val - r.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e]
    split_ifs with h1 h2 h2
    · have : r.val = 0 := by omega
      rw [this]; simp
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · omega
    · rw [show y.val + 1 + (n - r.val) = (y.val + 1 - r.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

theorem offset_zero (r y : Fin n) : offset r y = 0 ↔ y = r := by
  have hr := r.2
  have hy := y.2
  unfold offset
  constructor
  · intro h
    apply Fin.ext
    rcases Nat.lt_or_ge (y.val + (n - r.val)) n with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h; omega
    · rw [show y.val + (n - r.val) = (y.val - r.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl
    rw [show y.val + (n - y.val) = n by omega, Nat.mod_self]

theorem phase_root {x : Bool × Fin n} (hx : IsRoot π s x) : phase π s x = false := by
  have := (offset_zero (rootPos π s x.1) x.2).2 hx
  simp [phase, this]

theorem phase_before (hn : n % 2 = 1) {x : Bool × Fin n} (hx : IsRoot π s (nxt x)) :
    phase π s x = false := by
  have h0 := (offset_zero (rootPos π s x.1) (finRotate n x.2)).2 hx
  rw [offset_succ] at h0
  have : offset (rootPos π s x.1) x.2 + 1 = n := by
    by_contra h; rw [ite_eq_right h] at h0; omega
  simp only [phase, decide_eq_false_iff_not]; omega

theorem phase_nxt {x : Bool × Fin n} (hx : ¬ IsRoot π s (nxt x)) :
    phase π s (nxt x) = !phase π s x := by
  have h0 : ¬ offset (rootPos π s x.1) (finRotate n x.2) = 0 := fun h ↦
    hx ((offset_zero (rootPos π s x.1) (finRotate n x.2)).1 h)
  have h1 := offset_succ (rootPos π s x.1) x.2
  have h2 : offset (rootPos π s x.1) (finRotate n x.2) = offset (rootPos π s x.1) x.2 + 1 := by
    split_ifs at h1 with h
    · exact absurd h1 h0
    · exact h1
  simp only [phase, nxt, h2, ← decide_not]
  exact decide_eq_decide.2 (by omega)

theorem phase_prv {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    phase π s (prv x) = !phase π s x := by
  have := phase_nxt π s (x := prv x) (by simpa using hx)
  rw [nxt_prv] at this
  rw [this, Bool.not_not]

/-! ### Rim neighbours -/

theorem rimNext_eq (c : Bool) (x : Bool × Fin n) :
    rimNext π s c x = if phase π s x = c then nxt x else prv x := by
  unfold rimNext
  split_ifs
  · rw [rot_one]; rfl
  · rw [rot_neg_one]; rfl

theorem rimS_eq (c : Bool) (x : Bool × Fin n) :
    rimS π s c x = if IsRoot π s (rimNext π s c x) then
      (if phase π s x = c then nxt (nxt x) else prv (prv x)) else rimNext π s c x := by
  unfold rimS
  split_ifs
  · rw [rot_two]; rfl
  · rw [rot_neg_two]; rfl
  · rfl

theorem rimNext_fst (c : Bool) (x : Bool × Fin n) : (rimNext π s c x).1 = x.1 := rfl

theorem rimNext_invol {c : Bool} {x : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (hy : ¬ IsRoot π s (rimNext π s c x)) : rimNext π s c (rimNext π s c x) = x := by
  rw [rimNext_eq π s c x] at hy ⊢
  split_ifs at hy ⊢ with h
  · rw [rimNext_eq, phase_nxt π s hy, h, ite_eq_right (by simp), prv_nxt]
  · rw [rimNext_eq, phase_prv π s hx, ite_eq_left (by cases c <;> simpa using h), nxt_prv]

/-- Two vertices with a common rim neighbour that is an end of the deleted spoke. -/
theorem rimS_common {c : Bool} {x y : Bool × Fin n}
    (hr : IsRoot π s (rimNext π s c x)) (h : rimNext π s c y = rimNext π s c x) :
    y = x ∨ y = rimS π s c x := by
  rw [rimS_eq, ite_eq_left hr]
  rw [rimNext_eq, rimNext_eq] at h
  split_ifs at h ⊢ with h1 h2
  · left; rw [← prv_nxt y, h, prv_nxt]
  · right; rw [← nxt_prv y, h]
  · right; rw [← prv_nxt y, h]
  · left; rw [← nxt_prv y, h, nxt_prv]

theorem rimS_facts (hn : n % 2 = 1) (h3 : 3 ≤ n) {c : Bool} {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) : ¬ IsRoot π s (rimS π s c x) ∧ rimS π s c (rimS π s c x) = x := by
  by_cases hr : IsRoot π s (rimNext π s c x)
  · have e := rimS_eq π s c x
    rw [ite_eq_left hr] at e
    rw [rimNext_eq] at hr
    split_ifs at hr e with h
    · have hc : c = false := by rw [← h]; exact phase_before π s hn hr
      have h2 := nxt_not_root π s (by omega) hr
      rw [e]
      refine ⟨h2, ?_⟩
      have hp : phase π s (nxt (nxt x)) = true := by
        rw [phase_nxt π s h2, phase_root π s hr]; rfl
      have e2 : rimNext π s c (nxt (nxt x)) = nxt x := by
        rw [rimNext_eq, hp, hc, ite_eq_right (by simp), prv_nxt]
      rw [rimS_eq, e2, ite_eq_left hr, hp, hc, ite_eq_right (by simp), prv_nxt, prv_nxt]
    · have hc : c = false := by
        have h1 := phase_prv π s hx
        rw [phase_root π s hr] at h1
        cases c
        · rfl
        · exact absurd (by simpa using h1.symm) h
      have hr' : IsRoot π s (nxt (prv (prv x))) := by simpa using hr
      have h2 := not_root_of_nxt π s (by omega) hr'
      rw [e]
      refine ⟨h2, ?_⟩
      have hp := phase_before π s hn hr'
      have e2 : rimNext π s c (prv (prv x)) = prv x := by
        rw [rimNext_eq, hp, hc, ite_eq_left rfl, nxt_prv]
      rw [rimS_eq, e2, ite_eq_left hr, hp, hc, ite_eq_left rfl, nxt_prv, nxt_prv]
  · have e := rimS_eq π s c x
    rw [ite_eq_right hr] at e
    rw [e]
    refine ⟨hr, ?_⟩
    have := rimNext_invol π s hx hr
    rw [rimS_eq, this, ite_eq_right hx]

/-! ### Adjacency in a layer -/

theorem layer_symm {c : Bool} {x y : Bool × Fin n} (h : LayerAdj π s c x y) :
    LayerAdj π s c y x := by
  rcases h with ⟨h, rfl⟩ | h | h
  · exact Or.inl ⟨by simpa using h, by simp⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem layer_step {c : Bool} {x y : Bool × Fin n} (hx : ¬ IsRoot π s x)
    (h : LayerAdj π s c x y) : y = across π x ∨ y = rimNext π s c x := by
  rcases h with ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl h
  · right; rw [rimNext_eq, ite_eq_left h]; exact h'
  · right
    have e : x = nxt y := h'
    have e' : prv x = y := by rw [e, prv_nxt]
    have := phase_prv π s hx
    rw [e', h] at this
    rw [rimNext_eq, e', ite_eq_right]
    intro h2; rw [h2] at this; cases c <;> simp at this

theorem layer_root_root (h2 : 2 ≤ n) {c : Bool} {x y : Bool × Fin n} (hx : IsRoot π s x)
    (hy : IsRoot π s y) (h : LayerAdj π s c x y) : False := by
  rcases h with ⟨h, -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
  · exact h ((root_iff π s x).1 hx)
  · exact nxt_not_root π s h2 hx (by have e : y = nxt x := h'; rwa [← e])
  · exact nxt_not_root π s h2 hy (by have e : x = nxt y := h'; rwa [← e])

/-! ### Indices of circuits -/

theorem circ_cases (c : Bool) (l : ℕ) :
    (circ c l = l ∧ c = decide (l % 2 = 0)) ∨ (circ c l = l + 1 ∧ c = decide (l % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> cases c <;> simp [circ, h]

theorem circ_eq_low {c : Bool} {l : ℕ} (h : circ c l = l) : c = linkColour l 0 := by
  rcases circ_cases c l with ⟨-, h'⟩ | ⟨h', -⟩
  · rw [h']; simp [linkColour]
  · omega

theorem circ_eq_high {c : Bool} {l : ℕ} (h : circ c l = l + 1) : c = linkColour l 1 := by
  rcases circ_cases c l with ⟨h', -⟩ | ⟨-, h'⟩
  · omega
  · rw [h']; rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [linkColour, h]

theorem linkColour_mod (i m : ℕ) : linkColour i m = linkColour i (m % 2) := by
  simp [linkColour]

theorem circ_link_zero (l : ℕ) : circ (linkColour l 0) l = l := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [linkColour, circ, h]

theorem circ_link_one (l : ℕ) : circ (linkColour l 1) l = l + 1 := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [linkColour, circ, h]

end Marks
end RemovableCircuits
end GraphPuzzles
