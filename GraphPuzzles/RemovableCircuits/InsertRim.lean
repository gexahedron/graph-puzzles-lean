module

public import GraphPuzzles.RemovableCircuits.ChainDefs
public import GraphPuzzles.RemovableCircuits.ChordMain

@[expose] public section

/-!
# Rims with a deleted spoke

Successor and predecessor on a rim, the phases, and the involution `rimS`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Insert

variable {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Fin n)

/-- The next vertex of the rim. -/
def nxt (x : Bool × Fin n) : Bool × Fin n := (x.1, finRotate n x.2)

/-- The previous vertex of the rim. -/
def prv (x : Bool × Fin n) : Bool × Fin n := (x.1, (finRotate n).symm x.2)

@[simp] theorem nxt_prv (x : Bool × Fin n) : nxt (prv x) = x :=
  Prod.ext rfl ((finRotate n).apply_symm_apply x.2)
@[simp] theorem prv_nxt (x : Bool × Fin n) : prv (nxt x) = x :=
  Prod.ext rfl ((finRotate n).symm_apply_apply x.2)

theorem nxt_inj {x y : Bool × Fin n} (h : nxt x = nxt y) : x = y := by
  rw [← prv_nxt x, h, prv_nxt]

theorem nxt_eq_iff {x y : Bool × Fin n} : nxt x = y ↔ x = prv y :=
  ⟨fun h ↦ by rw [← h, prv_nxt], fun h ↦ by rw [h, nxt_prv]⟩

theorem nxt_ne (hn : 5 ≤ n) (x : Bool × Fin n) : nxt x ≠ x := by
  intro h
  have := congrArg (fun z ↦ z.2.1) h
  simp only [nxt, Chord.rotate_val] at this
  split at this <;> omega

theorem prv_ne (hn : 5 ≤ n) (x : Bool × Fin n) : prv x ≠ x := by
  intro h
  exact nxt_ne hn x (nxt_eq_iff.2 h.symm)

theorem offset_eq (r i : Fin n) : offset r i = if r.1 ≤ i.1 then i.1 - r.1 else i.1 + n - r.1 := by
  have h1 := r.2
  have h2 := i.2
  unfold offset
  split
  · rw [show i.1 + (n - r.1) = (i.1 - r.1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem offset_rotate (r i : Fin n) :
    offset r (finRotate n i) = if offset r i + 1 = n then 0 else offset r i + 1 := by
  have h1 := r.2
  have h2 := i.2
  rw [offset_eq, offset_eq, Chord.rotate_val]
  split_ifs <;> omega

theorem offset_zero (r i : Fin n) : offset r i = 0 ↔ i = r := by
  have h1 := r.2
  have h2 := i.2
  rw [offset_eq, Fin.ext_iff]
  split_ifs <;> omega

theorem phase_nxt {x : Bool × Fin n} (hx : ¬ IsRoot π s (nxt x)) :
    phase π s (nxt x) = !phase π s x := by
  have h1 : offset (rootPos π s x.1) (finRotate n x.2) ≠ 0 := fun h ↦ hx ((offset_zero _ _).1 h)
  have h2 := offset_rotate (rootPos π s x.1) x.2
  rw [ite_eq_right (fun h ↦ h1 (by rw [h2, ite_eq_left h]))] at h2
  unfold phase
  simp only [nxt, h2]
  rcases Nat.mod_two_eq_zero_or_one (offset (rootPos π s x.1) x.2) with h | h
  · have : (offset (rootPos π s x.1) x.2 + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (offset (rootPos π s x.1) x.2 + 1) % 2 = 0 := by omega
    simp [h, this]

theorem phase_root {x : Bool × Fin n} (hx : IsRoot π s x) : phase π s x = false := by
  have h := (offset_zero (rootPos π s x.1) x.2).2 hx
  simp [phase, h]

theorem phase_of_nxt_root (hodd : n % 2 = 1) {x : Bool × Fin n} (hx : IsRoot π s (nxt x)) :
    phase π s x = false := by
  have h1 : offset (rootPos π s x.1) (finRotate n x.2) = 0 := (offset_zero _ _).2 hx
  have h2 := offset_rotate (rootPos π s x.1) x.2
  have h3 : offset (rootPos π s x.1) x.2 + 1 = n := by
    by_contra h
    rw [ite_eq_right h] at h2
    omega
  have : ¬ offset (rootPos π s x.1) x.2 % 2 = 1 := by omega
  simp [phase, this]

theorem phase_prv {x : Bool × Fin n} (hx : ¬ IsRoot π s x) :
    phase π s (prv x) = !phase π s x := by
  have := phase_nxt π s (x := prv x) (by rwa [nxt_prv])
  rw [nxt_prv] at this
  rw [this, Bool.not_not]

theorem root_ext {x y : Bool × Fin n} (hx : IsRoot π s x) (hy : IsRoot π s y) (h : x.1 = y.1) :
    x = y := by
  unfold IsRoot at *
  exact Prod.ext h (by rw [hx, hy, h])

theorem nxt_root (hn : 5 ≤ n) {x : Bool × Fin n} (hx : IsRoot π s x) : ¬ IsRoot π s (nxt x) :=
  fun h ↦ nxt_ne hn x (root_ext π s h hx rfl)

theorem prv_root (hn : 5 ≤ n) {x : Bool × Fin n} (hx : IsRoot π s x) : ¬ IsRoot π s (prv x) :=
  fun h ↦ prv_ne hn x (root_ext π s h hx rfl)

theorem rimNext_pos {c : Bool} {x : Bool × Fin n} (h : phase π s x = c) :
    rimNext π s c x = nxt x := by
  simp [rimNext, h, rot, nxt]

theorem rimNext_neg {c : Bool} {x : Bool × Fin n} (h : phase π s x ≠ c) :
    rimNext π s c x = prv x := by
  simp only [rimNext, ite_eq_right h, rot, prv, zpow_neg, zpow_one]
  rfl

theorem rimS_pos {c : Bool} {x : Bool × Fin n} (h : phase π s x = c) :
    rimS π s c x = if IsRoot π s (nxt x) then nxt (nxt x) else nxt x := by
  rw [rimS, rimNext_pos π s h]
  simp only [ite_eq_left h]
  rfl

theorem rimS_neg {c : Bool} {x : Bool × Fin n} (h : phase π s x ≠ c) :
    rimS π s c x = if IsRoot π s (prv x) then prv (prv x) else prv x := by
  rw [rimS, rimNext_neg π s h]
  simp only [ite_eq_right h]
  rfl

theorem rimS_nonroot (hn : 5 ≤ n) (c : Bool) (x : Bool × Fin n) : ¬ IsRoot π s (rimS π s c x) := by
  by_cases h : phase π s x = c
  · rw [rimS_pos π s h]
    split
    · exact nxt_root π s hn ‹_›
    · assumption
  · rw [rimS_neg π s h]
    split
    · exact prv_root π s hn ‹_›
    · assumption

theorem rimS_invol (hodd : n % 2 = 1) (hn : 5 ≤ n) (c : Bool) {x : Bool × Fin n}
    (hx : ¬ IsRoot π s x) : rimS π s c (rimS π s c x) = x := by
  by_cases h : phase π s x = c
  · rw [rimS_pos π s h]
    split
    · rename_i hr
      have h1 := phase_of_nxt_root π s hodd hr
      have h2 := nxt_root π s hn hr
      have h3 := phase_nxt π s h2
      rw [phase_root π s hr] at h3
      rw [rimS_neg π s (by rw [h3, ← h, h1]; decide), prv_nxt, ite_eq_left hr, prv_nxt]
    · rename_i hr
      have h3 := phase_nxt π s hr
      rw [rimS_neg π s (by rw [h3, h]; cases c <;> decide), prv_nxt, ite_eq_right hx]
  · have h0 := phase_prv π s hx
    have h' : phase π s (prv x) = c := by
      rw [h0]; revert h; cases phase π s x <;> cases c <;> decide
    rw [rimS_neg π s h]
    split
    · rename_i hr
      have h1 := phase_root π s hr
      have h3 := phase_of_nxt_root π s hodd (x := prv (prv x)) (by rwa [nxt_prv])
      rw [rimS_pos π s (by rw [h3, ← h', h1]), nxt_prv, ite_eq_left hr, nxt_prv]
    · rw [rimS_pos π s h', nxt_prv, ite_eq_right hx]

/-! ## Spokes -/

theorem across_invol (x : Bool × Fin n) : across π (across π x) = x := by
  rcases x with ⟨b, i⟩; cases b <;> simp [across]

theorem lab_across (x : Bool × Fin n) : lab π (across π x) = lab π x := by
  rcases x with ⟨b, i⟩; cases b <;> simp [across, lab]

theorem isRoot_iff (x : Bool × Fin n) : IsRoot π s x ↔ lab π x = s := by
  rcases x with ⟨b, i⟩
  cases b
  · simp [IsRoot, lab, rootPos]
  · simp [IsRoot, lab, rootPos, Equiv.symm_apply_eq]

theorem across_nonroot {x : Bool × Fin n} (h : ¬ IsRoot π s x) : ¬ IsRoot π s (across π x) := by
  rwa [isRoot_iff, lab_across, ← isRoot_iff]

/-! ## The rim edge of a given colour -/

/-- The rim edge of colour `c` at a vertex. -/
def re (c : Bool) (z : Bool × Fin n) : Bool × Fin n := if phase π s z = c then z else prv z

theorem phase_re (c : Bool) {z : Bool × Fin n} (hz : ¬ IsRoot π s z) :
    phase π s (re π s c z) = c := by
  unfold re
  split
  · assumption
  · rename_i h
    rw [phase_prv π s hz]
    revert h; cases phase π s z <;> cases c <;> decide

theorem re_resp {f : Bool × Fin n → Bool} {c : Bool} {z : Bool × Fin n}
    (h : f (re π s c z) = f (nxt (re π s c z))) : f (rimNext π s c z) = f z := by
  unfold re at h
  split at h
  · rename_i hc
    rw [rimNext_pos π s hc, h]
  · rename_i hc
    rw [nxt_prv] at h
    rw [rimNext_neg π s hc, h]

theorem re_eq {c c' : Bool} {z z' : Bool × Fin n} (hz : ¬ IsRoot π s z)
    (hz' : ¬ IsRoot π s z') (h : re π s c z = re π s c' z') :
    c = c' ∧ (z' = z ∨ z' = rimNext π s c z) := by
  have hc : c = c' := by rw [← phase_re π s c hz, h, phase_re π s c' hz']
  subst hc
  refine ⟨rfl, ?_⟩
  unfold re at h
  split at h <;> split at h
  · exact .inl h.symm
  · rename_i h1 _
    right; rw [rimNext_pos π s h1, h, nxt_prv]
  · rename_i h1 _
    right; rw [rimNext_neg π s h1, h]
  · left; rw [← nxt_prv z, h, nxt_prv]

end Insert
end RemovableCircuits
end GraphPuzzles
