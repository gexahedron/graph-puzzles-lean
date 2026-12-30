module

public import GraphPuzzles.NineHalves.S13Statements
public import GraphPuzzles.Core.Tactics
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The recurrence for the words of the two shores

A flow along a path is a solution of the recurrence (eq:fc-rec). `mem_DSet_iff` describes the set
`D(π)` by two sequences `U`, `V` that satisfy the recurrence. `mem_DSet_of_flow` treats the first
`m` positions of both rims of any model display on which the spokes induce a permutation `τ`; it is
used for the odd shore and for the three closures. The even shore runs against the reference
direction and is treated separately.
-/

namespace GraphPuzzles
namespace NineHalves
namespace S13Rec

open LoopMultigraph SixFlow RemovableCircuits Frank FiveFlowOddness

/-! ### The set `S` and the divergence of a model display -/

theorem neg_mem_S9 : ∀ {x : ZMod 9}, x ∈ S9 → -x ∈ S9 := by decide

theorem three_mem_S9 : (3 : ZMod 9) ∈ S9 := by decide

theorem rot_succ {n k : ℕ} (h : k + 1 < n) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, h⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact finRotate_of_lt (by omega)

theorem rot_last {n : ℕ} (h : 0 < n) : finRotate n ⟨n - 1, by omega⟩ = ⟨0, h⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  exact finRotate_last'

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {φ : PermE n → ZMod 9}

/-- The divergence at the position `i` of the first rim; `k` is the preceding position. -/
theorem div_false {i k : Fin n} (hk : finRotate n k = i) :
    div (permGraph π) φ (false, i) = φ (.inl (false, i)) + φ (.inr i) - φ (.inl (false, k)) := by
  subst hk
  simp [div, permGraph, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- The divergence at the position `i` of the second rim; `k` is the preceding position and `s` is
the position of the other end of the spoke. -/
theorem div_true {i k s : Fin n} (hk : finRotate n k = i) (hs : π s = i) :
    div (permGraph π) φ (true, i) =
      φ (.inl (true, i)) - (φ (.inl (true, k)) + φ (.inr s)) := by
  subst hk
  have h (j : Fin n) : (π j = finRotate n k) = (j = s) := by rw [← hs]; simp
  simp [div, permGraph, Fintype.sum_sum_type, Fintype.sum_prod_type, h, -finRotate_apply]

/-! ### The set `D(π)` -/

section DSet

variable {m : ℕ} {τ : Equiv.Perm (Fin m)}

/-- The sequences `U`, `V` and the spoke values `x` solve the recurrence with all values in
`S`. -/
structure IsSol (τ : Equiv.Perm (Fin m)) (U V : ℕ → ZMod 9) (x : Fin m → ZMod 9) : Prop where
  spoke : ∀ i, x i ∈ S9
  memU : ∀ i ≤ m, U i ∈ S9
  memV : ∀ i ≤ m, V i ∈ S9
  stepU : ∀ i : Fin m, U (i + 1) = U i - x i
  stepV : ∀ j : Fin m, V (j + 1) = V j + x (τ.symm j)

theorem rowSeq_eq {U : ℕ → ZMod 9} {d : Fin m → ZMod 9} (h : ∀ i : Fin m, U (i + 1) = U i + d i) :
    ∀ i ≤ m, rowSeq (U 0) d i = U i
  | 0, _ => rfl
  | i + 1, hi => by
    have h1 : i < m := hi
    have h2 := h ⟨i, h1⟩
    simp only [rowSeq, h1, ↓reduceDIte, rowSeq_eq h i h1.le]
    exact h2.symm

theorem mem_DSet_of_sol {U V : ℕ → ZMod 9} {x : Fin m → ZMod 9} (h : IsSol τ U V x) :
    ![-U 0, U m, -V 0, V m] ∈ DSet τ := by
  have hu : ∀ i ≤ m, uSeq (-U 0) x i = U i := by
    intro i hi
    rw [uSeq, neg_neg]
    exact rowSeq_eq (fun i ↦ by rw [h.stepU, sub_eq_add_neg]) i hi
  have hv : ∀ i ≤ m, vSeq τ (-V 0) x i = V i := by
    intro i hi
    rw [vSeq, neg_neg]
    exact rowSeq_eq h.stepV i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, x, h.spoke, fun i ↦ ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact neg_mem_S9 (h.memU 0 m.zero_le)
    · exact h.memU m le_rfl
    · exact neg_mem_S9 (h.memV 0 m.zero_le)
    · exact h.memV m le_rfl
  · have hi : i.val ≤ m := by omega
    exact ⟨by simpa using (hu i hi).symm ▸ h.memU i hi, by simpa using (hv i hi).symm ▸ h.memV i hi⟩
  · simpa using (hu m le_rfl).symm
  · simpa using (hv m le_rfl).symm

theorem exists_sol {w : Word} (h : w ∈ DSet τ) :
    ∃ U V x, IsSol τ U V x ∧ w = ![-U 0, U m, -V 0, V m] := by
  obtain ⟨-, -, x, hx, hs, h1, h3⟩ := Finset.mem_filter.mp h
  refine ⟨uSeq (w 0) x, vSeq τ (w 2) x, x, ⟨hx, fun i hi ↦ (hs ⟨i, by omega⟩).1,
    fun i hi ↦ (hs ⟨i, by omega⟩).2, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp [uSeq, rowSeq, sub_eq_add_neg]
  · simp [vSeq, rowSeq]
  · funext i
    fin_cases i
    · simp [uSeq, rowSeq]
    · exact h1
    · simp [vSeq, rowSeq]
    · exact h3

/-- The entries of a word of `D(π)` belong to `S` and have the sum zero. -/
theorem sum_eq_zero {w : Word} (h : w ∈ DSet τ) :
    (∀ i, w i ∈ S9) ∧ w 0 + w 1 + w 2 + w 3 = 0 := by
  refine ⟨(Finset.mem_filter.mp h).2.1, ?_⟩
  obtain ⟨U, V, x, hs, rfl⟩ := exists_sol h
  have hU : U m - U 0 = -∑ i, x i := by
    rw [← Finset.sum_range_sub, Finset.sum_range, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs.stepU]; abel
  have hV : V m - V 0 = ∑ i, x i := by
    rw [← Finset.sum_range_sub, Finset.sum_range, ← Equiv.sum_comp τ.symm x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hs.stepV]; abel
  change -U 0 + U m + -V 0 + V m = 0
  linear_combination hU + hV

/-- A flow on the first `m` positions of the two rims. The spokes at these positions induce the
permutation `τ`. -/
theorem mem_DSet_of_flow (hm : 0 < m) (hmn : m ≤ n)
    (hτ : ∀ i : Fin m, π ⟨i, by omega⟩ = ⟨τ i, by omega⟩)
    (hrim : ∀ b, φ (.inl (b, ⟨n - 1, by omega⟩)) ∈ S9 ∧
      ∀ i : Fin m, φ (.inl (b, ⟨i, by omega⟩)) ∈ S9)
    (hsp : ∀ i : Fin m, φ (.inr ⟨i, by omega⟩) ∈ S9)
    (hdiv : ∀ b, ∀ i : Fin m, div (permGraph π) φ (b, ⟨i, by omega⟩) = 0) :
    ![-φ (.inl (false, ⟨n - 1, by omega⟩)), φ (.inl (false, ⟨m - 1, by omega⟩)),
      -φ (.inl (true, ⟨n - 1, by omega⟩)), φ (.inl (true, ⟨m - 1, by omega⟩))] ∈ DSet τ := by
  let W : Bool → ℕ → ZMod 9 := fun b i ↦
    if h : i - 1 < n then φ (.inl (b, if i = 0 then ⟨n - 1, by omega⟩ else ⟨i - 1, h⟩)) else 0
  have W0 (b) : W b 0 = φ (.inl (b, ⟨n - 1, by omega⟩)) := by
    have : 0 < n := by omega
    simp [W, this]
  have W1 (b) (i : ℕ) (h : i < n) : W b (i + 1) = φ (.inl (b, ⟨i, h⟩)) := by
    simp [W, h]
  have hW (b) : ∀ i ≤ m, W b i ∈ S9 := by
    rintro (_ | i) hi
    · rw [W0]; exact (hrim b).1
    · rw [W1 b i (by omega)]; exact (hrim b).2 ⟨i, hi⟩
  have pred (i : Fin m) : ∃ k : Fin n, finRotate n k = ⟨i, by omega⟩ ∧
      ∀ b, W b i = φ (.inl (b, k)) := by
    obtain ⟨_ | i, hi⟩ := i
    · exact ⟨_, rot_last (by omega), W0⟩
    · exact ⟨_, rot_succ (by omega), fun b ↦ W1 b i (by omega)⟩
  have hs : IsSol τ (W false) (W true) fun i ↦ φ (.inr ⟨i, by omega⟩) := by
    refine ⟨hsp, hW false, hW true, fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨k, hk, hk'⟩ := pred i
      have h := hdiv false i
      rw [div_false hk] at h
      rw [W1 _ _ (by omega), hk']
      linear_combination h
    · obtain ⟨k, hk, hk'⟩ := pred j
      have h := hdiv true j
      rw [div_true hk ((hτ (τ.symm j)).trans (by simp))] at h
      rw [W1 _ _ (by omega), hk']
      linear_combination h
  have h := mem_DSet_of_sol hs
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rwa [W0, W0, W1 _ _ (by omega), W1 _ _ (by omega)] at h

/-- A modular flow on `permGraph τ` gives a word `(-x, x, -y, y)`. -/
theorem loopWord_mem (hm : 0 < m) {φ : PermE m → ZMod 9} (hφ : IsFlow (permGraph τ) φ)
    (hS : ∀ e, φ e ∈ S9) :
    loopWord (φ (closing hm false)) (φ (closing hm true)) ∈ DSet τ :=
  mem_DSet_of_flow hm le_rfl (fun _ ↦ rfl) (fun _ ↦ ⟨hS _, fun _ ↦ hS _⟩) (fun _ ↦ hS _)
    fun _ _ ↦ hφ _

end DSet

/-! ### The two shores -/

section Shores

variable {p q : ℕ} {σ : Equiv.Perm (Fin p)} {ρ : Equiv.Perm (Fin q)}

theorem join_odd (i : Fin p) :
    joinPerm σ ρ ⟨i, by omega⟩ = ⟨σ i, by omega⟩ := by
  have h (j : Fin p) : (⟨j, by omega⟩ : Fin (p + q)) = shorePos p q (.inl j) := by
    ext; simp [shorePos]
  rw [h, h]
  simp [joinPerm]

theorem join_even (i : Fin q) :
    joinPerm σ ρ ⟨p + q - 1 - i, by omega⟩ = ⟨p + q - 1 - ρ i, by omega⟩ := by
  have h (j : Fin q) : (⟨p + q - 1 - j, by omega⟩ : Fin (p + q)) = shorePos p q (.inr j) := by
    ext; simp [shorePos, Fin.val_rev]; omega
  rw [h, h]
  simp [joinPerm]

theorem cap_val (i : Fin q) : capPerm ρ ⟨i, by omega⟩ = ⟨ρ i, by omega⟩ := by
  have h (j : Fin q) : (⟨j, by omega⟩ : Fin (q + 1)) = finSumFinEquiv (.inl j) := by
    ext; simp
  rw [h, h]
  simp [capPerm]

theorem odd_sub (hp : 0 < p) {w : Word} (h : w ∈ wordsOdd σ ρ hp) : w ∈ DSet σ := by
  obtain ⟨φ, ⟨hS, hd⟩, rfl⟩ := h
  have hX (b) (i : ℕ) (hi : i < p) : (b, (⟨i, by omega⟩ : Fin (p + q))) ∈ oddShore p q := by
    simpa [oddShore] using hi
  refine mem_DSet_of_flow hp (Nat.le_add_right p q) join_odd (fun b ↦ ⟨hS _ (.inr ?_), fun i ↦
    hS _ (.inl (hX b i i.2))⟩) (fun i ↦ hS _ (.inl (hX false i i.2))) fun b i ↦ hd _ (hX b i i.2)
  change (b, finRotate (p + q) ⟨p + q - 1, by omega⟩) ∈ _
  rw [rot_last (by omega)]
  exact hX b 0 hp

theorem odd_sup (hp : 0 < p) (hq : 0 < q) {w : Word} (h : w ∈ DSet σ) : w ∈ wordsOdd σ ρ hp := by
  obtain ⟨U, V, x, hs, rfl⟩ := exists_sol h
  let W : Bool → ℕ → ZMod 9 := fun b ↦ if b then V else U
  have hW (b) (i : ℕ) (hi : i ≤ p) : W b i ∈ S9 := by
    cases b
    · exact hs.memU i hi
    · exact hs.memV i hi
  let φ : PermE (p + q) → ZMod 9 := Sum.elim
    (fun z ↦ W z.1 (if z.2.val < p then z.2.val + 1 else 0))
    (fun i ↦ if h : i.val < p then x ⟨i, h⟩ else 3)
  have φ1 (b) (i : ℕ) (hi : i < p) : φ (.inl (b, ⟨i, by omega⟩)) = W b (i + 1) := by
    simp [φ, hi]
  have φ0 (b) : φ (.inl (b, ⟨p + q - 1, by omega⟩)) = W b 0 := by
    have : ¬ p + q - 1 < p := by omega
    simp [φ, this]
  have φs (i : Fin p) : φ (.inr ⟨i, by omega⟩) = x i := by simp [φ]
  have pred (i : Fin p) : ∃ k : Fin (p + q), finRotate (p + q) k = ⟨i, by omega⟩ ∧
      ∀ b, φ (.inl (b, k)) = W b i := by
    obtain ⟨_ | i, hi⟩ := i
    · exact ⟨_, rot_last (by omega), φ0⟩
    · exact ⟨_, rot_succ (by omega), fun b ↦ φ1 b i (by omega)⟩
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨b, i⟩ | i) -
    · exact hW _ _ (by split_ifs <;> omega)
    · change (if h : i.val < p then x ⟨i, h⟩ else 3) ∈ S9
      split_ifs
      · exact hs.spoke _
      · exact three_mem_S9
  · rintro ⟨b, i, hi⟩ hv
    replace hv : i < p := by simpa [oddShore] using hv
    obtain ⟨k, hk, hk'⟩ := pred ⟨i, hv⟩
    cases b
    · have h1 := hs.stepU ⟨i, hv⟩
      rw [div_false hk, φ1 _ _ hv, hk', φs ⟨i, hv⟩]
      change U (i + 1) + _ - U i = 0
      linear_combination h1
    · have h1 := hs.stepV ⟨i, hv⟩
      rw [div_true hk ((join_odd (σ.symm ⟨i, hv⟩)).trans (by simp)), φ1 _ _ hv, hk', φs]
      change V (i + 1) - (V i + _) = 0
      linear_combination h1
  · have h1 (b) : φ (lastCut hp b) = W b p := by
      rw [lastCut, φ1 b (p - 1) (by omega), Nat.sub_add_cancel hp]
    have h0 (b) : φ (firstCut hp b) = W b 0 := φ0 b
    rw [outWord, h0, h0, h1, h1]
    rfl

theorem even_sub (hp : 0 < p) (hq : 0 < q) {w : Word} (h : w ∈ wordsEven σ ρ hp) : w ∈ DSet ρ := by
  obtain ⟨φ, ⟨hS, hd⟩, rfl⟩ := h
  have hY (b) (i : ℕ) (hi : i < q) :
      (b, (⟨p + q - 1 - i, by omega⟩ : Fin (p + q))) ∈ evenShore p q := by
    simp only [evenShore, Finset.mem_filter_univ]; omega
  let W : Bool → ℕ → ZMod 9 := fun b i ↦ -φ (.inl (b, ⟨p + q - 1 - i, by omega⟩))
  have rot (i : ℕ) (hi : i < q) : finRotate (p + q) ⟨p + q - 1 - (i + 1), by omega⟩ =
      ⟨p + q - 1 - i, by omega⟩ := by
    rw [rot_succ (by omega)]; ext; simp only; omega
  have hW (b) : ∀ i ≤ q, W b i ∈ S9 := by
    intro i hi
    refine neg_mem_S9 (hS _ ?_)
    rcases Nat.lt_or_ge i q with h | h
    · exact .inl (hY b i h)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      right
      change (b, finRotate (p + q) ⟨p + q - 1 - (j + 1), _⟩) ∈ _
      rw [rot j (by omega)]
      exact hY b j (by omega)
  have hs : IsSol ρ (W false) (W true) fun i ↦ φ (.inr ⟨p + q - 1 - i, by omega⟩) := by
    refine ⟨fun i ↦ hS _ (.inl (hY false i i.2)), hW false, hW true, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h := hd _ (hY false i i.2)
      rw [div_false (rot i i.2)] at h
      linear_combination h
    · have h := hd _ (hY true j j.2)
      rw [div_true (rot j j.2) ((join_even (ρ.symm j)).trans (by simp))] at h
      linear_combination h
  have h := mem_DSet_of_sol hs
  have e : p + q - 1 - q = p - 1 := by omega
  convert h using 1
  funext i
  fin_cases i <;> simp [outWord, W, firstCut, lastCut, e]

theorem even_sup (hp : 0 < p) {w : Word} (h : w ∈ DSet ρ) : w ∈ wordsEven σ ρ hp := by
  obtain ⟨U, V, x, hs, rfl⟩ := exists_sol h
  let W : Bool → ℕ → ZMod 9 := fun b ↦ if b then V else U
  have hW (b) (i : ℕ) (hi : i ≤ q) : W b i ∈ S9 := by
    cases b
    · exact hs.memU i hi
    · exact hs.memV i hi
  let φ : PermE (p + q) → ZMod 9 := Sum.elim
    (fun z ↦ -W z.1 (min (p + q - 1 - z.2.val) q))
    (fun i ↦ if h : p ≤ i.val then x ⟨p + q - 1 - i, by omega⟩ else 3)
  have φ1 (b) (i : ℕ) (hi : i ≤ q) : φ (.inl (b, ⟨p + q - 1 - i, by omega⟩)) = -W b i := by
    have : min (p + q - 1 - (p + q - 1 - i)) q = i := by omega
    simp [φ, this]
  have φs (i : Fin q) : φ (.inr ⟨p + q - 1 - i, by omega⟩) = x i := by
    have h1 : p ≤ p + q - 1 - i := by omega
    have h2 : p + q - 1 - (p + q - 1 - i) = i := by omega
    simp [φ, h1, h2]
  have rot (i : ℕ) (hi : i < q) : finRotate (p + q) ⟨p + q - 1 - (i + 1), by omega⟩ =
      ⟨p + q - 1 - i, by omega⟩ := by
    rw [rot_succ (by omega)]; ext; simp only; omega
  refine ⟨φ, ⟨?_, ?_⟩, ?_⟩
  · rintro (⟨b, i⟩ | i) -
    · exact neg_mem_S9 (hW _ _ (min_le_right _ _))
    · change (if h : p ≤ i.val then x ⟨p + q - 1 - i, by omega⟩ else 3) ∈ S9
      split_ifs
      · exact hs.spoke _
      · exact three_mem_S9
  · rintro ⟨b, k, hk⟩ hv
    replace hv : p ≤ k := by simpa [evenShore] using hv
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < q ∧ k = p + q - 1 - i := ⟨p + q - 1 - k, by omega, by omega⟩
    cases b
    · have h1 := hs.stepU ⟨i, hi⟩
      rw [div_false (rot i hi), φ1 _ _ hi.le, φ1 _ _ hi, φs ⟨i, hi⟩]
      change -U i + _ - -U (i + 1) = 0
      linear_combination h1
    · have h1 := hs.stepV ⟨i, hi⟩
      rw [div_true (rot i hi) ((join_even (ρ.symm ⟨i, hi⟩)).trans (by simp)), φ1 _ _ hi.le,
        φ1 _ _ hi, φs]
      change -V i - (-V (i + 1) + _) = 0
      linear_combination h1
  · have h0 (b) : φ (firstCut hp b) = -W b 0 := φ1 b 0 q.zero_le
    have h1 (b) : φ (lastCut hp b) = -W b q := by
      have h := φ1 b q le_rfl
      simp only [show p + q - 1 - q = p - 1 by omega] at h
      exact h
    rw [outWord, h0, h0, h1, h1]
    funext i
    fin_cases i <;> simp [W]

end Shores

/-! ### The contract theorems -/

/-- **Recurrence**. -/
theorem fcRecurrenceStatement : FcRecurrenceStatement := by
  intro p q σ ρ h
  constructor
  · have H (w : Word) : w ∈ wordsOdd σ ρ h.pos ↔ w ∈ DSet σ :=
      ⟨odd_sub h.pos, odd_sup h.pos h.pos'⟩
    ext w
    rw [H, Set.mem_ofPred_eq]
  · have H (w : Word) : w ∈ wordsEven σ ρ h.pos ↔ w ∈ DSet ρ :=
      ⟨even_sub h.pos h.pos', even_sup h.pos⟩
    ext w
    rw [H, Set.mem_ofPred_eq]

/-- The entries of a word belong to `S` and have the sum zero. -/
theorem fcWordSumStatement : FcWordSumStatement := fun _ _ _ _ h _ hw ↦
  hw.elim (fun hw ↦ sum_eq_zero (odd_sub h.pos hw))
    fun hw ↦ sum_eq_zero (even_sub h.pos h.pos' hw)

/-- **Words** (i). -/
theorem fcWordsStatement1 : FcWordsStatement1 := fun _ _ _ _ h ⟨_, hφ, hS⟩ ↦
  ⟨_, hS _, _, hS _, odd_sup h.pos h.pos' (loopWord_mem h.pos hφ hS)⟩

/-- **Words** (ii). -/
theorem fcWordsStatement2 : FcWordsStatement2 := by
  intro p q σ ρ h ⟨φ, hφ, hS⟩
  have hq := h.pos'
  refine ⟨_, even_sup h.pos (mem_DSet_of_flow hq q.le_succ cap_val
    (fun _ ↦ ⟨hS _, fun _ ↦ hS _⟩) (fun _ ↦ hS _) fun _ _ ↦ hφ _), ?_⟩
  have hk : finRotate (q + 1) ⟨q - 1, by omega⟩ = ⟨q, by omega⟩ := by
    rw [rot_succ (by omega)]; ext; simp only; omega
  have h1 := hφ (false, ⟨q, by omega⟩)
  rw [div_false hk] at h1
  have h2 : -φ (.inl (false, ⟨q, by omega⟩)) + φ (.inl (false, ⟨q - 1, by omega⟩)) =
      φ (.inr ⟨q, by omega⟩) := by linear_combination -h1
  change -φ (.inl (false, ⟨q, by omega⟩)) + φ (.inl (false, ⟨q - 1, by omega⟩)) ∈ S9
  rw [h2]
  exact hS _

/-- Opening the even rim paths. -/
theorem fcEvenWordStatement : FcEvenWordStatement := fun _ _ _ _ h _ hφ hS ↦
  even_sup h.pos (loopWord_mem h.pos' hφ hS)

end S13Rec
end NineHalves
end GraphPuzzles
