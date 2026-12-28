module

public import GraphPuzzles.BergeFulkersonPermutation.Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

/-!
# Lane Trav: one rim read from a base point in a direction

`pt fwd a k` is the position with local number `k` on a rim read from the position `a` in the
direction `fwd`, `co fwd a q` the local number of the position `q`, `eix fwd a p` the local number
`k` of the rim edge `p → p + 1`, which joins the local positions `k` and `k + 1`, and
`eg fwd a k` the edge with local number `k`. If the selected odd arc has the ends `0` and `d`,
the edge with local number `k` has multiplicity `val d k`.
-/

namespace GraphPuzzles
namespace BergeFulkersonPermutation
namespace Trav

variable {n : ℕ}

/-- The position with local number `k`. -/
def pt (fwd : Bool) (a : Fin n) (k : ℕ) : Fin n := if fwd then sh a k else sh a (n - k % n)

/-- The local number of a position. -/
def co (fwd : Bool) (a q : Fin n) : ℕ := if fwd then off a q else off q a

/-- The local number of the edge from `p` to `p + 1`. -/
def eix (fwd : Bool) (a p : Fin n) : ℕ := if fwd then off a p else off (sh p 1) a

/-- The edge with local number `k`. -/
def eg (fwd : Bool) (a : Fin n) (k : ℕ) : Fin n := if fwd then pt fwd a k else pt fwd a (k + 1)

/-- The multiplicity of the edge with local number `k` if the selected odd arc has the ends
`0` and `d`. -/
def val (d k : ℕ) : ℕ :=
  if (k < d ↔ d % 2 = 1) then (if k % 2 = 0 then 2 else 0) else 1

theorem off_eq (i j : Fin n) :
    off i j = if i.val ≤ j.val then j.val - i.val else j.val + n - i.val := by
  have hi := i.isLt
  have hj := j.isLt
  unfold off
  split_ifs with h
  · rw [show j.val + (n - i.val) = (j.val - i.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem sh_val (i : Fin n) {k : ℕ} (hk : k ≤ n) :
    (sh i k).val = if i.val + k < n then i.val + k else i.val + k - n := by
  have hi := i.isLt
  simp only [sh]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pt_true (a : Fin n) {k : ℕ} (hk : k ≤ n) :
    (pt true a k).val = if a.val + k < n then a.val + k else a.val + k - n := by
  simp only [pt, ↓reduceIte, sh_val a hk]

theorem pt_false (a : Fin n) {k : ℕ} (hk : k ≤ n) :
    (pt false a k).val = if k ≤ a.val then a.val - k else a.val + n - k := by
  have ha := a.isLt
  simp only [pt, Bool.false_eq_true, ↓reduceIte, sh_val a (Nat.sub_le n (k % n))]
  rcases Nat.lt_or_ge k n with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · obtain rfl : k = n := le_antisymm hk h
    rw [Nat.mod_self]
    split_ifs <;> omega

theorem co_lt (fwd : Bool) (a q : Fin n) : co fwd a q < n := by
  have ha := a.isLt
  have hq := q.isLt
  cases fwd <;> simp only [co, Bool.false_eq_true, ↓reduceIte, off_eq] <;> split_ifs <;> omega

theorem eix_lt (fwd : Bool) (a p : Fin n) : eix fwd a p < n := by
  cases fwd
  · exact co_lt false a (sh p 1)
  · exact co_lt true a p

theorem pt_co (fwd : Bool) (a q : Fin n) : pt fwd a (co fwd a q) = q := by
  have ha := a.isLt
  have hq := q.isLt
  have h := co_lt fwd a q
  apply Fin.ext
  cases fwd
  · rw [pt_false a h.le]
    simp only [co, Bool.false_eq_true, ↓reduceIte, off_eq]
    split_ifs <;> omega
  · rw [pt_true a h.le]
    simp only [co, ↓reduceIte, off_eq]
    split_ifs <;> omega

theorem co_pt (fwd : Bool) (a : Fin n) {k : ℕ} (hk : k < n) : co fwd a (pt fwd a k) = k := by
  have ha := a.isLt
  cases fwd
  · simp only [co, Bool.false_eq_true, ↓reduceIte, off_eq, pt_false a hk.le]
    split_ifs <;> omega
  · simp only [co, ↓reduceIte, off_eq, pt_true a hk.le]
    split_ifs <;> omega

theorem pt_zero (fwd : Bool) (a : Fin n) : pt fwd a 0 = a := by
  have ha := a.isLt
  apply Fin.ext
  cases fwd
  · rw [pt_false a (Nat.zero_le n)]; simp
  · rw [pt_true a (Nat.zero_le n)]; simp

theorem pt_n (fwd : Bool) (a : Fin n) : pt fwd a n = a := by
  have ha := a.isLt
  apply Fin.ext
  cases fwd
  · rw [pt_false a le_rfl]; split_ifs <;> omega
  · rw [pt_true a le_rfl]; split_ifs <;> omega

theorem pt_inj (fwd : Bool) (a : Fin n) {j k : ℕ} (hj : j < n) (hk : k < n)
    (h : pt fwd a j = pt fwd a k) : j = k := by
  rw [← co_pt fwd a hj, h, co_pt fwd a hk]

theorem co_eq_iff (fwd : Bool) (a q : Fin n) {k : ℕ} (hk : k < n) :
    co fwd a q = k ↔ q = pt fwd a k := by
  constructor
  · intro h; rw [← h, pt_co]
  · intro h; rw [h, co_pt fwd a hk]

theorem eix_eg (fwd : Bool) (a : Fin n) {k : ℕ} (hk : k < n) : eix fwd a (eg fwd a k) = k := by
  have ha := a.isLt
  cases fwd
  · simp only [eix, eg, Bool.false_eq_true, ↓reduceIte, off_eq,
      sh_val _ (show 1 ≤ n by omega), pt_false a (show k + 1 ≤ n by omega)]
    split_ifs <;> omega
  · simp only [eix, eg, ↓reduceIte]
    exact co_pt true a hk

theorem eg_eix (fwd : Bool) (a p : Fin n) : eg fwd a (eix fwd a p) = p := by
  have ha := a.isLt
  have hp := p.isLt
  cases fwd
  · have h := eix_lt false a p
    apply Fin.ext
    simp only [eg, Bool.false_eq_true, ↓reduceIte, pt_false a (show eix false a p + 1 ≤ n by omega)]
    simp only [eix, Bool.false_eq_true, ↓reduceIte, off_eq, sh_val _ (show 1 ≤ n by omega)]
    split_ifs <;> omega
  · exact pt_co true a p

/-- The edge after the local edge `k`: the ends of the edge with local number `k`. -/
theorem eg_ends (fwd : Bool) (a : Fin n) {k : ℕ} (hk : k < n) :
    (eg fwd a k = pt fwd a k ∧ sh (eg fwd a k) 1 = pt fwd a (k + 1)) ∨
      (eg fwd a k = pt fwd a (k + 1) ∧ sh (eg fwd a k) 1 = pt fwd a k) := by
  have ha := a.isLt
  cases fwd
  · right
    refine ⟨rfl, Fin.ext ?_⟩
    simp only [eg, Bool.false_eq_true, ↓reduceIte, sh_val _ (show 1 ≤ n by omega),
      pt_false a (show k + 1 ≤ n by omega), pt_false a hk.le]
    split_ifs <;> omega
  · left
    refine ⟨rfl, Fin.ext ?_⟩
    simp only [eg, ↓reduceIte, sh_val _ (show 1 ≤ n by omega),
      pt_true a (show k + 1 ≤ n by omega), pt_true a hk.le]
    split_ifs <;> omega

/-- The local numbers of the edge leaving and the edge arriving at the local position `k`. -/
theorem eix_pair (fwd : Bool) (a q : Fin n) :
    (eix fwd a q = co fwd a q ∧
        eix fwd a (sh q (n - 1)) = if co fwd a q = 0 then n - 1 else co fwd a q - 1) ∨
      (eix fwd a (sh q (n - 1)) = co fwd a q ∧
        eix fwd a q = if co fwd a q = 0 then n - 1 else co fwd a q - 1) := by
  have ha := a.isLt
  have hq := q.isLt
  cases fwd
  · right
    simp only [eix, co, Bool.false_eq_true, ↓reduceIte, off_eq, sh_val _ (show 1 ≤ n by omega),
      sh_val _ (show n - 1 ≤ n by omega)]
    constructor <;> split_ifs <;> omega
  · left
    simp only [eix, co, ↓reduceIte, off_eq, sh_val _ (show n - 1 ≤ n by omega)]
    constructor
    · trivial
    · split_ifs <;> omega

theorem val_le (d k : ℕ) : val d k ≤ 2 := by
  unfold val; split_ifs <;> omega

theorem val_one (d k : ℕ) : val d k = 1 ↔ ¬ (k < d ↔ d % 2 = 1) := by
  unfold val; split_ifs <;> simp_all

/-- The sum of the multiplicities of the two rim edges at the local position `k`. -/
theorem val_sum {d k : ℕ} (hn : n % 2 = 1) (h0 : 0 < d) (hd : d < n) :
    val d k + val d (if k = 0 then n - 1 else k - 1) = if k = 0 ∨ k = d then 3 else 2 := by
  unfold val
  split_ifs <;> omega

/-- The multiplicities on a rim whose selected arc is given by its global start. -/
theorem arcMult_pt (fwd : Bool) (a p : Fin n) {d : ℕ} (hd : d < n) (hodd : d % 2 = 1) :
    arcMult (if fwd then a else pt fwd a d) d p = val d (eix fwd a p) := by
  have ha := a.isLt
  have hp := p.isLt
  cases fwd
  · simp only [arcMult, val, eix, Bool.false_eq_true, ↓reduceIte, off_eq, pt_false a hd.le,
      sh_val _ (show 1 ≤ n by omega), hodd, iff_true]
    split_ifs <;> omega
  · simp only [arcMult, val, eix, ↓reduceIte, hodd, iff_true]

theorem oddArc_comm (a b : Fin n) (hn : n % 2 = 1) (h : a ≠ b) : oddArc a b = oddArc b a := by
  have ha := a.isLt
  have hb := b.isLt
  have h' : a.val ≠ b.val := fun e ↦ h (Fin.ext e)
  have key : off a b + off b a = n := by
    simp only [off_eq]; split_ifs <;> omega
  unfold oddArc
  split_ifs <;> first | rfl | omega

/-- The multiplicities on a rim whose selected arc is the odd arc between two positions. -/
theorem arcMult_oddArc (fwd : Bool) (a p : Fin n) {d : ℕ} (hn : n % 2 = 1) (h0 : 0 < d)
    (hd : d < n) :
    arcMult (oddArc a (pt fwd a d)).1 (oddArc a (pt fwd a d)).2 p = val d (eix fwd a p) := by
  have ha := a.isLt
  have hp := p.isLt
  have hq := (pt fwd a d).isLt
  cases fwd
  · have e := pt_false a hd.le
    have e1 : off a (pt false a d) = n - d := by
      simp only [off_eq, e]; split_ifs <;> omega
    have e2 : off (pt false a d) a = d := co_pt false a hd
    simp only [oddArc, e1, e2]
    by_cases h : d % 2 = 1
    · have h' : ¬ (n - d) % 2 = 1 := by omega
      simp only [h', ↓reduceIte]
      exact arcMult_pt false a p hd h
    · have h' : (n - d) % 2 = 1 := by omega
      simp only [h', ↓reduceIte, arcMult, val, h, iff_false, eix, Bool.false_eq_true, off_eq,
        sh_val _ (show 1 ≤ n by omega)]
      split_ifs <;> omega
  · have e := pt_true a hd.le
    have e1 : off a (pt true a d) = d := co_pt true a hd
    have e2 : off (pt true a d) a = n - d := by
      simp only [off_eq, e]; split_ifs <;> omega
    simp only [oddArc, e1, e2]
    by_cases h : d % 2 = 1
    · simp only [h, ↓reduceIte]
      exact arcMult_pt true a p hd h
    · simp only [h, ↓reduceIte, arcMult, val, iff_false, eix, off_eq, e]
      split_ifs <;> omega

theorem finRotate_val {m : ℕ} (i : Fin m) : (finRotate m i).val = (i.val + 1) % m := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    split_ifs with h
    · simp [h]
    · have : i.val ≠ m := fun e ↦ h (Fin.ext e)
      rw [Nat.mod_eq_of_lt (by omega)]

theorem finRotate_eq_sh (i : Fin n) : finRotate n i = sh i 1 := Fin.ext (finRotate_val i)

end Trav
end BergeFulkersonPermutation
end GraphPuzzles
