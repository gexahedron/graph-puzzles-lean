module

public import GraphPuzzles.RemovableCircuits.ShortArith
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

/-!
# A chain with three circuits

Along the first rim, starting after the end of `s`, the levels are `1, 2, 2, 1` repeated, and
along the second rim they are `2, 1, 1, 2` repeated.  This is the sign identity at `s`; with
`Short.arith_aux` the identity at all spokes gives `n = 5`.
-/

namespace GraphPuzzles
namespace RemovableCircuits
namespace Short

/-- The position `r` steps after `i`. -/
def step {n : ℕ} (i : Fin n) (r : ℕ) : Fin n :=
  ⟨(i.val + r) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem rot_one {n : ℕ} (i : Fin n) : rot n 1 i = step i 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  ext
  simp [rot, step, Fin.val_add]

theorem step_step {n : ℕ} (i : Fin n) (a b : ℕ) : step (step i a) b = step i (a + b) := by
  ext; simp [step, add_assoc]

theorem step_self {n : ℕ} (i : Fin n) : step i n = i := by
  ext; simp [step, Nat.mod_eq_of_lt i.isLt]

theorem rot_neg_one {n : ℕ} (i : Fin n) : rot n (-1) i = step i (n - 1) := by
  have hi := i.isLt
  have h : rot n 1 (step i (n - 1)) = i := by
    rw [rot_one, step_step, show n - 1 + 1 = n by omega, step_self]
  have h' : rot n (-1) (rot n 1 (step i (n - 1))) = step i (n - 1) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]
    rfl
  rwa [h] at h'

theorem offset_step {n : ℕ} (i : Fin n) {r : ℕ} (hr : r < n) : offset i (step i r) = r := by
  have hi := i.isLt
  have h := offset_cases i (step i r)
  have hv : (step i r).val = (i.val + r) % n := rfl
  by_cases h' : i.val + r < n
  · rw [Nat.mod_eq_of_lt h'] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem step_offset {n : ℕ} (i j : Fin n) : step i (offset i j) = j := by
  have hi := i.isLt
  have hj := j.isLt
  ext
  change (i.val + offset i j) % n = j.val
  rcases offset_cases i j with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · rw [e, show i.val + (j.val + n - i.val) = j.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

section Rim

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {s : Fin n} {lev : Fin n → ℕ}

/-- The level of the vertex at offset `r` from the end of `s` on the rim `b`. -/
def lv (π : Equiv.Perm (Fin n)) (s : Fin n) (lev : Fin n → ℕ) (b : Bool) (r : ℕ) : ℕ :=
  lev (lab π (b, step (rootPos π s b) r))

theorem not_root (b : Bool) {r : ℕ} (h0 : r ≠ 0) (hr : r < n) :
    ¬ IsRoot π s (b, step (rootPos π s b) r) := by
  intro h
  have h : step (rootPos π s b) r = rootPos π s b := h
  have h1 := offset_step (rootPos π s b) hr
  rw [h] at h1
  have h2 := offset_cases (rootPos π s b) (rootPos π s b)
  omega

theorem lab_ne {x : Bool × Fin n} (h : ¬ IsRoot π s x) : lab π x ≠ s := by
  obtain ⟨b, i⟩ := x
  cases b
  · exact h
  · intro h'
    apply h
    have h' : π.symm i = s := h'
    change i = π s
    rw [← h', Equiv.apply_symm_apply]

theorem lv_range (hc : IsChain π s 3 lev) (b : Bool) {r : ℕ} (h0 : r ≠ 0) (hr : r < n) :
    lv π s lev b r = 1 ∨ lv π s lev b r = 2 := by
  have := hc.range _ (lab_ne (not_root (π := π) (s := s) b h0 hr))
  unfold lv
  omega

/-- The rim edge from offset `r` to offset `r + 1` joins equal levels exactly for even `r`. -/
theorem lv_succ (hc : IsChain π s 3 lev) (hm : Marks π s 3 lev) (b : Bool) {r : ℕ}
    (h0 : r ≠ 0) (hr : r + 1 < n) :
    lv π s lev b (r + 1) = lv π s lev b r ↔ r % 2 = 0 := by
  have hx := not_root (π := π) (s := s) b h0 (by omega : r < n)
  have hy := not_root (π := π) (s := s) b (by omega : r + 1 ≠ 0) hr
  have hp : phase π s (b, step (rootPos π s b) r) = decide (r % 2 = 1) := by
    unfold phase
    rw [offset_step _ (by omega : r < n)]
  have hn : rimNext π s (decide (r % 2 = 1)) (b, step (rootPos π s b) r) =
      (b, step (rootPos π s b) (r + 1)) := by
    unfold rimNext
    rw [ite_eq_left hp, rot_one, step_step]
  have h1 := hc.rim (decide (r % 2 = 1)) _ hx (by rw [hn]; exact hy)
  have h2 := hm.2 (decide (r % 2 = 1)) _ hx (by rw [hn]; exact hy)
  rw [hn] at h1 h2
  have hl := lv_range hc b h0 (by omega : r < n)
  have hl' := lv_range hc b (by omega : r + 1 ≠ 0) hr
  change circ _ (lv π s lev b (r + 1)) = circ _ (lv π s lev b r) at h1
  change lv π s lev b (r + 1) = lv π s lev b r →
    circ _ (lv π s lev b r) = 1 ∨ circ _ (lv π s lev b r) = 3 at h2
  by_cases h : r % 2 = 0
  · have hd : decide (r % 2 = 1) = false := by simp [h]
    rw [hd] at h1
    refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    rcases hl with hl | hl <;> rcases hl' with hl' | hl' <;> rw [hl, hl'] at h1 ⊢ <;>
      simp [circ] at h1
  · have hd : decide (r % 2 = 1) = true := by simp; omega
    rw [hd] at h2
    refine ⟨fun e ↦ ?_, fun h' ↦ absurd h' h⟩
    have h3 := h2 e
    rcases hl with hl | hl <;> rw [hl] at h3 <;> simp [circ] at h3

/-- The levels along a rim have period four. -/
theorem lv_pattern (hc : IsChain π s 3 lev) (hm : Marks π s 3 lev) (b : Bool) (r : ℕ)
    (hr : r + 1 < n) :
    lv π s lev b (r + 1) = lv π s lev b 1 ↔ (r + 1) % 4 < 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := ih (by omega)
    have h2 := lv_succ hc hm b (by omega : r + 1 ≠ 0) hr
    have h3 := lv_range hc b (by omega : r + 1 + 1 ≠ 0) hr
    have h4 := lv_range hc b (by omega : r + 1 ≠ 0) (by omega : r + 1 < n)
    have h5 := lv_range hc b (by omega : 1 ≠ 0) (by omega : 1 < n)
    omega

theorem chi_eq (hc : IsChain π s 3 lev) (hm : Marks π s 3 lev) (b : Bool) {r : ℕ}
    (h0 : r ≠ 0) (hr : r < n) :
    chi r = if lv π s lev b r = lv π s lev b 1 then 1 else -1 := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have h := lv_pattern hc hm b q hr
  by_cases h' : (q + 1) % 4 < 2
  · rw [ite_eq_left (h.2 h'), chi_pos h0 h']
  · rw [ite_eq_right fun e ↦ h' (h.1 e), chi_neg h']

end Rim

/-- A chain with three circuits gives the sign identity at the deleted spoke. -/
theorem shortStatement : ShortStatement := by
  intro n π s t lev hodd h5 hc hm ht
  subst ht
  have hA : lv π s lev false 1 = 1 := by
    have := hc.first.1
    rwa [rot_one] at this
  have hA' : lv π s lev false (n - 1) = 1 := by
    have := hc.first.2
    rwa [rot_neg_one] at this
  have hB : lv π s lev true 1 = 2 := by
    have := hc.last.1
    rwa [rot_one] at this
  constructor
  · have h := lv_pattern hc hm false (n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega, hA, hA'] at h
    have := h.1 rfl
    omega
  · intro j
    by_cases hj : j = s
    · subst hj
      have h1 := offset_cases j j
      have h2 := offset_cases (π j) (π j)
      rw [show offset j j = 0 by omega, show offset (π j) (π j) = 0 by omega, chi_zero]
      rfl
    · have h1 : offset s j ≠ 0 := by
        intro h
        have h1 := offset_cases s j
        have := j.isLt
        exact hj (Fin.ext (by omega))
      have h2 : offset (π s) (π j) ≠ 0 := by
        intro h
        have h1 := offset_cases (π s) (π j)
        have := (π j).isLt
        have := (π s).isLt
        exact hj (π.injective (Fin.ext (by omega)))
      have e1 : lv π s lev false (offset s j) = lev j := by
        change lev (step s (offset s j)) = lev j
        rw [step_offset]
      have e2 : lv π s lev true (offset (π s) (π j)) = lev j := by
        change lev (π.symm (step (π s) (offset (π s) (π j)))) = lev j
        rw [step_offset, Equiv.symm_apply_apply]
      rw [chi_eq hc hm true h2 (offset_lt _ _), chi_eq hc hm false h1 (offset_lt _ _), e1, e2,
        hA, hB]
      have := hc.range j hj
      rcases (by omega : lev j = 1 ∨ lev j = 2) with h | h <;> rw [h] <;> norm_num

/-- The sign identity at every spoke forces rims of length five. -/
theorem arithStatement : ArithStatement := arith_aux

end Short
end RemovableCircuits
end GraphPuzzles
