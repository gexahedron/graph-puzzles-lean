module

public import GraphPuzzles.EvenCycles.AlgoCost

@[expose] public section

/-!
# Linear systems over `F₂` (Gaussian elimination), with a cost bound

Vectors of `F₂^w` are natural numbers read as bit vectors. Given columns `cols = [a₀, …]`
and a right-hand side `b`, `solveF2 cols b` returns `some c` with
`xorSel cols c = b` (the XOR of the `aⱼ` with bit `j` of `c` set) whenever such a `c`
exists, and `none` otherwise.

The algorithm builds an echelon basis of the column space: a list of triples
`(vector, pivot, combination)` with `vector = xorSel cols combination`, bit `pivot` of
`vector` set, and bit `pivot` of every later vector clear. A vector is reduced by the basis
from front to back; the reduced vector has all pivot bits clear, and it is zero exactly when
the vector lies in the span (`echelon_eq_zero`). Each column is reduced and, if nonzero,
appended. Cost: `O(k² (w + k))` for `k` columns of width `w`.
-/

-- Split on the simplified Boolean test, even when its decision procedure still
-- mentions the original computation in `Timed`.
set_option backward.split false

namespace GraphPuzzles.EvenCycles.Algo

open Timed

/-! ### Selection of columns -/

/-- The XOR of the entries `l[j]` for which bit `j` of `c` is set. -/
def xorSel : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, c => (if c.testBit 0 then a else 0) ^^^ xorSel l (c / 2)

@[simp] theorem xorSel_nil (c : ℕ) : xorSel [] c = 0 := rfl

theorem xorSel_cons (a : ℕ) (l : List ℕ) (c : ℕ) :
    xorSel (a :: l) c = (if c.testBit 0 then a else 0) ^^^ xorSel l (c / 2) := rfl

theorem xor_xor_comm4 (a b c d : ℕ) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

theorem xor_right_comm' (a b c : ℕ) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

theorem xor_cancel_right' (a b c : ℕ) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
  rw [xor_xor_comm4, Nat.xor_self, Nat.xor_zero]

theorem getD_lt_of_forall (l : List ℕ) (M j : ℕ) (hM : 0 < M) (h : ∀ a ∈ l, a < M) :
    l.getD j 0 < M := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => simpa using hM
  | some a => simpa using h a (List.mem_of_getElem? hj)

theorem xorSel_xor (l : List ℕ) (c d : ℕ) :
    xorSel l (c ^^^ d) = xorSel l c ^^^ xorSel l d := by
  induction l generalizing c d with
  | nil => simp
  | cons a l ih =>
    rw [xorSel_cons, xorSel_cons, xorSel_cons, Nat.xor_div_two, ih, Nat.testBit_xor,
      xor_xor_comm4]
    congr 1
    cases c.testBit 0 <;> cases d.testBit 0 <;> simp

@[simp] theorem xorSel_zero (l : List ℕ) : xorSel l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [xorSel_cons, ih]

theorem xorSel_two_pow (l : List ℕ) (j : ℕ) : xorSel l (2 ^ j) = l.getD j 0 := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    rw [xorSel_cons]
    cases j with
    | zero => simp
    | succ j =>
      have h1 : (2 ^ (j + 1)).testBit 0 = false := by
        rw [Nat.testBit_two_pow]; simp
      have h2 : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [Nat.pow_succ]; omega
      rw [h1, h2, ih]
      simp only [Bool.false_eq_true, ite_false, Nat.zero_xor, List.getD_cons_succ]

theorem xorSel_lt (l : List ℕ) (c w : ℕ) (h : ∀ a ∈ l, a < 2 ^ w) : xorSel l c < 2 ^ w := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    rw [xorSel_cons]
    apply Nat.xor_lt_two_pow
    · split
      · exact h a (by simp)
      · exact Nat.two_pow_pos w
    · exact ih _ (fun b hb => h b (by simp [hb]))

/-! ### Spans of lists of basis triples -/

/-- `y` is a XOR of a sub-collection of the vectors (first components) of `B`. -/
def Span : List (ℕ × ℕ × ℕ) → ℕ → Prop
  | [], y => y = 0
  | x :: B, y => Span B y ∨ Span B (y ^^^ x.1)

theorem span_zero (B : List (ℕ × ℕ × ℕ)) : Span B 0 := by
  induction B with
  | nil => rfl
  | cons x B ih => exact Or.inl ih

theorem span_xor {B : List (ℕ × ℕ × ℕ)} {y z : ℕ} (hy : Span B y) (hz : Span B z) :
    Span B (y ^^^ z) := by
  induction B generalizing y z with
  | nil =>
    change y = 0 at hy; change z = 0 at hz
    subst hy; subst hz; rfl
  | cons x B ih =>
    rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact Or.inl (ih hy hz)
    · right
      rw [Nat.xor_assoc]; exact ih hy hz
    · right
      rw [xor_right_comm']; exact ih hy hz
    · left
      rw [← xor_cancel_right' y z x.1]; exact ih hy hz

theorem span_mem {B : List (ℕ × ℕ × ℕ)} {x : ℕ × ℕ × ℕ} (hx : x ∈ B) : Span B x.1 := by
  induction B with
  | nil => simp at hx
  | cons y B ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · right; rw [Nat.xor_self]; exact span_zero B
    · exact Or.inl (ih hx)

theorem span_append {B : List (ℕ × ℕ × ℕ)} (C : List (ℕ × ℕ × ℕ)) {y : ℕ} (hy : Span B y) :
    Span (B ++ C) y := by
  induction B generalizing y with
  | nil =>
    change y = 0 at hy; subst hy; exact span_zero C
  | cons x B ih =>
    rcases hy with hy | hy
    · exact Or.inl (ih hy)
    · exact Or.inr (ih hy)

theorem span_testBit {B : List (ℕ × ℕ × ℕ)} {z p : ℕ} (hz : Span B z)
    (hB : ∀ x ∈ B, x.1.testBit p = false) : z.testBit p = false := by
  induction B generalizing z with
  | nil => change z = 0 at hz; subst hz; simp
  | cons x B ih =>
    have hB' : ∀ y ∈ B, y.1.testBit p = false := fun y hy => hB y (by simp [hy])
    rcases hz with hz | hz
    · exact ih hz hB'
    · have h1 := ih hz hB'
      have h2 := hB x (by simp)
      rw [Nat.testBit_xor, h2] at h1
      simpa using h1

/-- Pivot data of an echelon basis: bit `piv` of each vector is set, and is clear in every
later vector. -/
def Echelon (B : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ x ∈ B, x.1.testBit x.2.1 = true) ∧ B.Pairwise (fun x y => y.1.testBit x.2.1 = false)

/-- **A vector of the span with all pivot bits clear is zero.** -/
theorem echelon_eq_zero {B : List (ℕ × ℕ × ℕ)} (hB : Echelon B) {y : ℕ} (hy : Span B y)
    (hclr : ∀ x ∈ B, y.testBit x.2.1 = false) : y = 0 := by
  induction B generalizing y with
  | nil => exact hy
  | cons x B ih =>
    obtain ⟨hpiv, hpw⟩ := hB
    rw [List.pairwise_cons] at hpw
    have hB' : Echelon B := ⟨fun z hz => hpiv z (by simp [hz]), hpw.2⟩
    rcases hy with hy | hy
    · exact ih hB' hy (fun z hz => hclr z (by simp [hz]))
    · exfalso
      have h1 := span_testBit hy (p := x.2.1) (fun z hz => hpw.1 z hz)
      rw [Nat.testBit_xor, hclr x (by simp), hpiv x (by simp)] at h1
      simp at h1

/-! ### Reduction by a basis -/

/-- One reduction step (pure form). -/
def redStepV (vc : ℕ × ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  if vc.1.testBit x.2.1 then (vc.1 ^^^ x.1, vc.2 ^^^ x.2.2) else vc

/-- One reduction step: if the pivot bit of `x` is set in the vector, add `x` (and its
combination). -/
def redStep (vc : ℕ × ℕ) (x : ℕ × ℕ × ℕ) : Timed (ℕ × ℕ) := do
  let t ← ttest vc.1 x.2.1
  if t then
    let v ← txor vc.1 x.1
    let c ← txor vc.2 x.2.2
    pure (v, c)
  else pure vc

theorem val_redStep (vc : ℕ × ℕ) (x : ℕ × ℕ × ℕ) : (redStep vc x).val = redStepV vc x := by
  unfold redStep redStepV
  simp only [val_bind, val_ttest]
  split <;> rfl

theorem cost_redStep_le (vc : ℕ × ℕ) (x : ℕ × ℕ × ℕ) (W : ℕ) (hW : 1 ≤ W)
    (h1 : vc.1 < 2 ^ W) (h2 : vc.2 < 2 ^ W) (h3 : x.1 < 2 ^ W) (h4 : x.2.2 < 2 ^ W) :
    (redStep vc x).cost ≤ 5 * W := by
  have := bitLen_le_of_lt_two_pow h1 hW
  have := bitLen_le_of_lt_two_pow h2 hW
  have := bitLen_le_of_lt_two_pow h3 hW
  have := bitLen_le_of_lt_two_pow h4 hW
  unfold redStep
  simp only [cost_bind, cost_ttest, val_ttest]
  split <;> simp <;> omega

/-- Reduction of `(vector, combination)` by a basis. -/
def reduce (B : List (ℕ × ℕ × ℕ)) (vc : ℕ × ℕ) : Timed (ℕ × ℕ) := tfold redStep vc B

/-- The pure reduction. -/
def reduceV (B : List (ℕ × ℕ × ℕ)) (vc : ℕ × ℕ) : ℕ × ℕ := B.foldl redStepV vc

theorem val_reduce (B : List (ℕ × ℕ × ℕ)) (vc : ℕ × ℕ) : (reduce B vc).val = reduceV B vc := by
  unfold reduce reduceV
  rw [val_tfold]
  simp only [val_redStep]

theorem reduceV_cons (x : ℕ × ℕ × ℕ) (B : List (ℕ × ℕ × ℕ)) (vc : ℕ × ℕ) :
    reduceV (x :: B) vc = reduceV B (redStepV vc x) := rfl

/-- The reduced vector differs from the original one by an element of the span. -/
theorem reduceV_span (B : List (ℕ × ℕ × ℕ)) (vc : ℕ × ℕ) :
    Span B ((reduceV B vc).1 ^^^ vc.1) := by
  induction B generalizing vc with
  | nil => simp [reduceV]; rfl
  | cons x B ih =>
    rw [reduceV_cons]
    have h := ih (redStepV vc x)
    by_cases hb : vc.1.testBit x.2.1 = true
    · have hr : redStepV vc x = (vc.1 ^^^ x.1, vc.2 ^^^ x.2.2) := by simp [redStepV, hb]
      rw [hr] at h ⊢
      right
      rw [Nat.xor_assoc]; exact h
    · have hr : redStepV vc x = vc := by simp [redStepV, hb]
      rw [hr] at h ⊢
      exact Or.inl h

/-- The combination is tracked: `vector ⊕ xorSel cols combination` is invariant. -/
theorem reduceV_inv (cols : List ℕ) (B : List (ℕ × ℕ × ℕ))
    (hB : ∀ x ∈ B, x.1 = xorSel cols x.2.2) (vc : ℕ × ℕ) :
    (reduceV B vc).1 ^^^ xorSel cols (reduceV B vc).2 = vc.1 ^^^ xorSel cols vc.2 := by
  induction B generalizing vc with
  | nil => rfl
  | cons x B ih =>
    rw [reduceV_cons, ih (fun y hy => hB y (by simp [hy]))]
    unfold redStepV
    split
    · simp only
      rw [xorSel_xor, ← hB x (by simp), xor_xor_comm4, Nat.xor_self, Nat.xor_zero]
    · rfl

theorem reduceV_bit_of_clear (B : List (ℕ × ℕ × ℕ)) (p : ℕ)
    (hB : ∀ x ∈ B, x.1.testBit p = false) (vc : ℕ × ℕ) :
    (reduceV B vc).1.testBit p = vc.1.testBit p := by
  induction B generalizing vc with
  | nil => rfl
  | cons x B ih =>
    rw [reduceV_cons, ih (fun y hy => hB y (by simp [hy]))]
    unfold redStepV
    split
    · simp [Nat.testBit_xor, hB x (by simp)]
    · rfl

/-- After reduction by an echelon basis all pivot bits are clear. -/
theorem reduceV_clear (B : List (ℕ × ℕ × ℕ)) (hB : Echelon B) (vc : ℕ × ℕ) :
    ∀ x ∈ B, (reduceV B vc).1.testBit x.2.1 = false := by
  induction B generalizing vc with
  | nil => simp
  | cons x B ih =>
    obtain ⟨hpiv, hpw⟩ := hB
    rw [List.pairwise_cons] at hpw
    have hB' : Echelon B := ⟨fun z hz => hpiv z (by simp [hz]), hpw.2⟩
    intro y hy
    rw [reduceV_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [reduceV_bit_of_clear B y.2.1 (fun z hz => hpw.1 z hz)]
      unfold redStepV
      split
      · next h => simp [Nat.testBit_xor, h, hpiv y (by simp)]
      · next h => simpa using h
    · exact ih hB' _ y hy

theorem reduceV_lt (B : List (ℕ × ℕ × ℕ)) (W : ℕ) (hB : ∀ x ∈ B, x.1 < 2 ^ W ∧ x.2.2 < 2 ^ W)
    (vc : ℕ × ℕ) (h1 : vc.1 < 2 ^ W) (h2 : vc.2 < 2 ^ W) :
    (reduceV B vc).1 < 2 ^ W ∧ (reduceV B vc).2 < 2 ^ W := by
  induction B generalizing vc with
  | nil => exact ⟨h1, h2⟩
  | cons x B ih =>
    rw [reduceV_cons]
    have hx := hB x (by simp)
    apply ih (fun y hy => hB y (by simp [hy]))
    · unfold redStepV; split
      · exact Nat.xor_lt_two_pow h1 hx.1
      · exact h1
    · unfold redStepV; split
      · exact Nat.xor_lt_two_pow h2 hx.2
      · exact h2

theorem cost_reduce_le (B : List (ℕ × ℕ × ℕ)) (W : ℕ) (hW : 1 ≤ W)
    (hB : ∀ x ∈ B, x.1 < 2 ^ W ∧ x.2.2 < 2 ^ W) (vc : ℕ × ℕ) (h1 : vc.1 < 2 ^ W)
    (h2 : vc.2 < 2 ^ W) : (reduce B vc).cost ≤ B.length * (5 * W + 1) := by
  unfold reduce
  apply cost_tfold_le redStep (fun vc : ℕ × ℕ => vc.1 < 2 ^ W ∧ vc.2 < 2 ^ W)
  · intro vc hvc x hx
    rw [val_redStep]
    have := reduceV_lt [x] W (by simpa using hB x hx) vc hvc.1 hvc.2
    simpa [reduceV] using this
  · intro vc hvc x hx
    exact cost_redStep_le vc x W hW hvc.1 hvc.2 (hB x hx).1 (hB x hx).2
  · exact ⟨h1, h2⟩

/-! ### Building the basis -/

/-- Insert column `j` (pure form). -/
def insertColV (cols : List ℕ) (B : List (ℕ × ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ × ℕ) :=
  let rc := reduceV B (cols.getD j 0, 2 ^ j)
  if rc.1 == 0 then B else B ++ [(rc.1, rc.1.log2, rc.2)]

/-- Insert column `j` into the basis: reduce it, and append it if it is nonzero. -/
def insertCol (cols : List ℕ) (B : List (ℕ × ℕ × ℕ)) (j : ℕ) : Timed (List (ℕ × ℕ × ℕ)) := do
  let a ← tget cols j 0
  let e ← tsingle j
  let rc ← reduce B (a, e)
  let z ← tisZero rc.1
  if z then pure B
  else
    let p ← tlog2 rc.1
    tappend B [(rc.1, p, rc.2)]

theorem val_insertCol (cols : List ℕ) (B : List (ℕ × ℕ × ℕ)) (j : ℕ) :
    (insertCol cols B j).val = insertColV cols B j := by
  unfold insertCol insertColV
  simp only [val_bind, val_tget, val_tsingle, val_reduce, val_tisZero]
  split <;> rfl

/-- The basis after inserting the first `k` columns (pure form). -/
def basisV (cols : List ℕ) (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range k).foldl (insertColV cols) []

theorem basisV_succ (cols : List ℕ) (k : ℕ) :
    basisV cols (k + 1) = insertColV cols (basisV cols k) k := by
  unfold basisV
  rw [List.range_succ, List.foldl_append]
  rfl

/-- The invariant of the basis after `k` columns. -/
structure BasisInv (cols : List ℕ) (W k : ℕ) (B : List (ℕ × ℕ × ℕ)) : Prop where
  sound : ∀ x ∈ B, x.1 = xorSel cols x.2.2
  ech : Echelon B
  cover : ∀ i < k, Span B (cols.getD i 0)
  len : B.length ≤ k
  bnd : ∀ x ∈ B, x.1 < 2 ^ W ∧ x.2.2 < 2 ^ W

theorem basisInv (cols : List ℕ) (W : ℕ) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) : ∀ k ≤ cols.length, BasisInv cols W k (basisV cols k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [basisV], ⟨by simp [basisV], by simp [basisV]⟩, by simp, by simp [basisV],
      by simp [basisV]⟩
  | succ k ih =>
    intro hkl
    obtain ⟨hs, he, hc, hl, hb⟩ := ih (by omega)
    rw [basisV_succ]
    set B := basisV cols k
    have hgetlt : cols.getD k 0 < 2 ^ W := getD_lt_of_forall cols _ k (Nat.two_pow_pos W) hcols
    have hpow : 2 ^ k < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
    set rc := reduceV B (cols.getD k 0, 2 ^ k) with hrc
    have hspan : Span B (rc.1 ^^^ cols.getD k 0) := reduceV_span B _
    have hclr := reduceV_clear B he (cols.getD k 0, 2 ^ k)
    have hinv := reduceV_inv cols B hs (cols.getD k 0, 2 ^ k)
    rw [← hrc] at hclr hinv
    simp only [xorSel_two_pow, Nat.xor_self] at hinv
    have hrsound : rc.1 = xorSel cols rc.2 := by
      have := congrArg (· ^^^ xorSel cols rc.2) hinv
      simpa [Nat.xor_assoc] using this
    have hrlt := reduceV_lt B W hb (cols.getD k 0, 2 ^ k) hgetlt hpow
    rw [← hrc] at hrlt
    unfold insertColV
    simp only [← hrc]
    split
    · next hz =>
      have hz : rc.1 = 0 := by simpa using hz
      refine ⟨hs, he, ?_, by omega, hb⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hc i hi
      · rw [hz, Nat.zero_xor] at hspan; exact hspan
    · next hz =>
      have hz : rc.1 ≠ 0 := by simpa using hz
      refine ⟨?_, ⟨?_, ?_⟩, ?_, by simp; omega, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hs x hx
        · simp at hx; subst hx; exact hrsound
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact he.1 x hx
        · simp at hx; subst hx; exact Nat.testBit_log2 hz
      · rw [List.pairwise_append]
        refine ⟨he.2, by simp, ?_⟩
        intro x hx y hy
        simp at hy; subst hy
        exact hclr x hx
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact span_append _ (hc i hi)
        · have h1 : Span (B ++ [(rc.1, rc.1.log2, rc.2)]) rc.1 :=
            span_mem (x := (rc.1, rc.1.log2, rc.2)) (by simp)
          have h2 := span_append [(rc.1, rc.1.log2, rc.2)] hspan
          have := span_xor h1 h2
          rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hb x hx
        · simp at hx; subst hx; exact hrlt

/-- The echelon basis of the column space. -/
def basisOf (cols : List ℕ) : Timed (List (ℕ × ℕ × ℕ)) := do
  let k ← tlength cols
  let js ← trange k
  tfold (insertCol cols) [] js

theorem val_basisOf (cols : List ℕ) : (basisOf cols).val = basisV cols cols.length := by
  unfold basisOf basisV
  simp only [val_bind, val_tlength, val_trange, val_tfold, val_insertCol]

/-- **Gaussian elimination over `F₂`.** Returns a combination `c` with `xorSel cols c = b`,
if there is one. -/
def solveF2 (cols : List ℕ) (b : ℕ) : Timed (Option ℕ) := do
  let B ← basisOf cols
  let rc ← reduce B (b, 0)
  let z ← tisZero rc.1
  pure (if z then some rc.2 else none)

/-- The span of the columns: all `xorSel cols c` lie in the span of a basis covering them. -/
theorem span_xorSel (cols : List ℕ) (B : List (ℕ × ℕ × ℕ))
    (hcov : ∀ i < cols.length, Span B (cols.getD i 0)) (c : ℕ) : Span B (xorSel cols c) := by
  induction cols generalizing c with
  | nil => exact span_zero B
  | cons a l ih =>
    rw [xorSel_cons]
    apply span_xor
    · split
      · simpa using hcov 0 (by simp)
      · exact span_zero B
    · exact ih (fun i hi => by simpa using hcov (i + 1) (by simp; omega)) _

/-- Soundness. -/
theorem solveF2_sound (cols : List ℕ) (b c : ℕ) (W : ℕ) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) (h : (solveF2 cols b).val = some c) : xorSel cols c = b := by
  unfold solveF2 at h
  simp only [val_bind, val_basisOf, val_reduce, val_tisZero, val_pure] at h
  obtain ⟨hs, -, -, -, -⟩ := basisInv cols W hcols hk _ le_rfl
  split at h
  · next hz =>
    simp at h hz
    have := reduceV_inv cols _ hs (b, 0)
    rw [hz, h] at this
    simpa using this
  · simp at h

/-- Completeness. -/
theorem solveF2_complete (cols : List ℕ) (b c₀ : ℕ) (W : ℕ) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) (h : xorSel cols c₀ = b) : ∃ c, (solveF2 cols b).val = some c := by
  unfold solveF2
  simp only [val_bind, val_basisOf, val_reduce, val_tisZero, val_pure]
  obtain ⟨-, he, hcov, -, -⟩ := basisInv cols W hcols hk _ le_rfl
  have hb : Span (basisV cols cols.length) b := h ▸ span_xorSel cols _ hcov c₀
  have hr := span_xor (reduceV_span (basisV cols cols.length) (b, 0)) hb
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hr
  have h0 := echelon_eq_zero he hr (reduceV_clear _ he (b, 0))
  exact ⟨_, ite_eq_left (by simp [h0])⟩

/-- **Correctness of Gaussian elimination**: `solveF2` returns a solution if and only if one
exists, and every returned combination is a solution. -/
theorem solveF2_spec (cols : List ℕ) (b W : ℕ) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) :
    (∀ c, (solveF2 cols b).val = some c → xorSel cols c = b) ∧
      ((∃ c₀, xorSel cols c₀ = b) → ∃ c, (solveF2 cols b).val = some c) :=
  ⟨fun c h => solveF2_sound cols b c W hcols hk h,
    fun ⟨c₀, h⟩ => solveF2_complete cols b c₀ W hcols hk h⟩

/-- The combination returned is a bit vector of width at most `W`. -/
theorem solveF2_lt (cols : List ℕ) (b c W : ℕ) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) (hb : b < 2 ^ W) (h : (solveF2 cols b).val = some c) : c < 2 ^ W := by
  unfold solveF2 at h
  simp only [val_bind, val_basisOf, val_reduce, val_tisZero, val_pure] at h
  obtain ⟨-, -, -, -, hbd⟩ := basisInv cols W hcols hk _ le_rfl
  have hlt := reduceV_lt (basisV cols cols.length) W hbd (b, 0) hb (Nat.two_pow_pos W)
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h]; exact hlt.2
  · simp at h

/-! ### Cost -/

theorem cost_insertCol_le (cols : List ℕ) (W : ℕ) (hW : 1 ≤ W) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) (B : List (ℕ × ℕ × ℕ)) (j : ℕ) (hj : j < cols.length)
    (hB : ∀ x ∈ B, x.1 < 2 ^ W ∧ x.2.2 < 2 ^ W) (hBl : B.length ≤ W) :
    (insertCol cols B j).cost ≤ 8 * W * W + 8 * W := by
  have hgetlt : cols.getD j 0 < 2 ^ W := getD_lt_of_forall cols _ j (Nat.two_pow_pos W) hcols
  have hpow : 2 ^ j < 2 ^ W := Nat.pow_lt_pow_right (by omega) (by omega)
  have hred := cost_reduce_le B W hW hB (cols.getD j 0, 2 ^ j) hgetlt hpow
  have hlt := reduceV_lt B W hB (cols.getD j 0, 2 ^ j) hgetlt hpow
  have hb1 := bitLen_le_of_lt_two_pow hlt.1 hW
  unfold insertCol
  simp only [cost_bind, cost_tget, val_tget, cost_tsingle, val_tsingle, val_reduce,
    cost_tisZero, val_tisZero]
  have hmul : B.length * (5 * W + 1) ≤ W * (5 * W + 1) := Nat.mul_le_mul_right _ hBl
  split
  · simp only [cost_pure]; nlinarith
  · simp only [cost_bind, cost_tlog2, cost_tappend]
    nlinarith

theorem cost_basisOf_le (cols : List ℕ) (W : ℕ) (hW : 1 ≤ W) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) : (basisOf cols).cost ≤ 20 * W * W * W + 2 := by
  unfold basisOf
  simp only [cost_bind, cost_tlength, val_tlength, cost_trange, val_trange]
  -- the fold over the first `k` columns
  have key : ∀ k ≤ cols.length,
      (tfold (insertCol cols) [] (List.range k)).cost ≤ k * (8 * W * W + 8 * W + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hkl
      rw [List.range_succ]
      obtain ⟨hv, hc⟩ := tfold_append (insertCol cols) [] (List.range k) [k]
      rw [hc]
      obtain ⟨-, hc1⟩ := tfold_singleton (insertCol cols)
        (tfold (insertCol cols) [] (List.range k)).val k
      rw [hc1]
      have hval : (tfold (insertCol cols) [] (List.range k)).val = basisV cols k := by
        rw [val_tfold]; unfold basisV; simp only [val_insertCol]
      obtain ⟨-, -, -, hl, hb⟩ := basisInv cols W hcols hk k (by omega)
      have := cost_insertCol_le cols W hW hcols hk (basisV cols k) k (by omega) hb (by omega)
      rw [hval]
      have := ih (by omega)
      nlinarith
  have := key cols.length le_rfl
  have h2 : cols.length * (8 * W * W + 8 * W + 1) ≤ W * (8 * W * W + 8 * W + 1) :=
    Nat.mul_le_mul_right _ hk
  have hW2 : W ≤ W * W := Nat.le_mul_of_pos_right W (by omega)
  have hW3 : W * W ≤ W * W * W := Nat.le_mul_of_pos_right (W * W) (by omega)
  nlinarith

/-- **Cost of Gaussian elimination**: at most `30 W³ + 10` steps for at most `W` columns with
entries and right-hand side below `2 ^ W`. -/
theorem cost_solveF2_le (cols : List ℕ) (b W : ℕ) (hW : 1 ≤ W) (hcols : ∀ a ∈ cols, a < 2 ^ W)
    (hk : cols.length ≤ W) (hb : b < 2 ^ W) :
    (solveF2 cols b).cost ≤ 30 * W * W * W + 10 := by
  unfold solveF2
  simp only [cost_bind, val_basisOf, cost_pure, cost_tisZero, val_reduce]
  have h1 := cost_basisOf_le cols W hW hcols hk
  obtain ⟨-, -, -, hl, hbd⟩ := basisInv cols W hcols hk _ le_rfl
  have h2 := cost_reduce_le (basisV cols cols.length) W hW hbd (b, 0) hb
    (Nat.two_pow_pos W)
  have hlt := reduceV_lt (basisV cols cols.length) W hbd (b, 0) hb
    (Nat.two_pow_pos W)
  have h3 := bitLen_le_of_lt_two_pow hlt.1 hW
  have h4 : (basisV cols cols.length).length * (5 * W + 1) ≤ W * (5 * W + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hW2 : W ≤ W * W := Nat.le_mul_of_pos_right W (by omega)
  have hW3 : W * W ≤ W * W * W := Nat.le_mul_of_pos_right (W * W) (by omega)
  nlinarith

end GraphPuzzles.EvenCycles.Algo
