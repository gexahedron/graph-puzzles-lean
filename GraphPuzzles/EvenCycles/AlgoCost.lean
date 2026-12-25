module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The cost model of §7: computations with a step counter

`Timed α` is a value of type `α` together with the number of elementary steps spent to
compute it (the "time monad" of verified algorithm analysis). Programs of §7 are computable
Lean definitions in this monad; the theorems bound the `cost` component of their result.

**Charging discipline.** Data are
first-order (`ℕ`, `Bool`, pairs, lists); every list traversal is charged its length (the
combinators below); a natural number used as a bit vector is charged its bit length
(`bitLen a = Nat.log2 a + 1`) for each operation; arithmetic and comparisons of indices are charged one step;
between two charged operations only `O(1)` work on indices is done. Under this discipline a
program is a RAM program of running time `O(cost)`.
-/

namespace GraphPuzzles.EvenCycles.Algo

universe u v w

/-- A value together with the number of steps spent computing it. -/
structure Timed (α : Type u) where
  /-- The computed value. -/
  val : α
  /-- The number of elementary steps. -/
  cost : ℕ

namespace Timed

instance : Monad Timed where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

variable {α β γ : Type u}

@[simp] theorem val_pure (a : α) : (pure a : Timed α).val = a := rfl
@[simp] theorem cost_pure (a : α) : (pure a : Timed α).cost = 0 := rfl
@[simp] theorem val_bind (x : Timed α) (f : α → Timed β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem cost_bind (x : Timed α) (f : α → Timed β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] theorem val_map (f : α → β) (x : Timed α) : (f <$> x).val = f x.val := rfl
@[simp] theorem cost_map (f : α → β) (x : Timed α) : (f <$> x).cost = x.cost := rfl
@[simp] theorem val_mk (a : α) (c : ℕ) : (Timed.mk a c).val = a := rfl
@[simp] theorem cost_mk (a : α) (c : ℕ) : (Timed.mk a c).cost = c := rfl
@[simp] theorem val_seqRight (x : Timed α) (y : Timed β) : (x *> y).val = y.val := rfl
@[simp] theorem cost_seqRight (x : Timed α) (y : Timed β) : (x *> y).cost = x.cost + y.cost := rfl

instance : LawfulMonad Timed := LawfulMonad.mk'
  (id_map := fun x => rfl)
  (pure_bind := fun x f => by
    change Timed.mk (f x).val (0 + (f x).cost) = f x
    rw [Nat.zero_add])
  (bind_assoc := fun x f g => by
    change Timed.mk (g (f x.val).val).val ((x.cost + (f x.val).cost) + (g (f x.val).val).cost) =
      Timed.mk (g (f x.val).val).val (x.cost + ((f x.val).cost + (g (f x.val).val).cost))
    rw [Nat.add_assoc])
  (bind_pure_comp := fun f x => rfl)

end Timed

open Timed

/-- Spend `k` steps. -/
def tick (k : ℕ) : Timed PUnit := ⟨PUnit.unit, k⟩

@[simp] theorem val_tick (k : ℕ) : (tick k).val = PUnit.unit := rfl
@[simp] theorem cost_tick (k : ℕ) : (tick k).cost = k := rfl

/-- Return a value after spending `k` steps. -/
def charge {α : Type u} (k : ℕ) (a : α) : Timed α := ⟨a, k⟩

@[simp] theorem val_charge {α : Type u} (k : ℕ) (a : α) : (charge k a).val = a := rfl
@[simp] theorem cost_charge {α : Type u} (k : ℕ) (a : α) : (charge k a).cost = k := rfl

section Lists

variable {α : Type u} {β : Type v}

/-- Left fold with a charged step function; one extra step per element. -/
def tfold (f : β → α → Timed β) : β → List α → Timed β
  | b, [] => pure b
  | b, a :: l => ⟨(tfold f (f b a).val l).val, 1 + (f b a).cost + (tfold f (f b a).val l).cost⟩

@[simp] theorem tfold_nil (f : β → α → Timed β) (b : β) : tfold f b [] = pure b := rfl

theorem val_tfold (f : β → α → Timed β) (b : β) (l : List α) :
    (tfold f b l).val = l.foldl (fun b a => (f b a).val) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact ih _

theorem cost_tfold_cons (f : β → α → Timed β) (b : β) (a : α) (l : List α) :
    (tfold f b (a :: l)).cost = 1 + (f b a).cost + (tfold f (f b a).val l).cost := rfl

/-- A cost bound for `tfold` under an invariant `P` of the accumulator. -/
theorem cost_tfold_le (f : β → α → Timed β) (P : β → Prop) (c : ℕ) (l : List α)
    (hP : ∀ b, P b → ∀ a ∈ l, P (f b a).val) (hc : ∀ b, P b → ∀ a ∈ l, (f b a).cost ≤ c)
    (b : β) (hb : P b) : (tfold f b l).cost ≤ l.length * (c + 1) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [cost_tfold_cons]
    have h1 := hc b hb a (by simp)
    have h2 := ih (fun b hb a ha => hP b hb a (by simp [ha]))
      (fun b hb a ha => hc b hb a (by simp [ha])) _ (hP b hb a (by simp))
    simp only [List.length_cons]
    nlinarith

/-- An invariant is preserved by `tfold`. -/
theorem tfold_invariant (f : β → α → Timed β) (P : β → Prop) (l : List α)
    (hP : ∀ b, P b → ∀ a ∈ l, P (f b a).val) (b : β) (hb : P b) : P (tfold f b l).val := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih =>
    exact ih (fun b hb a ha => hP b hb a (by simp [ha])) _ (hP b hb a (by simp))

theorem tfold_append (f : β → α → Timed β) (b : β) (l l' : List α) :
    (tfold f b (l ++ l')).val = (tfold f (tfold f b l).val l').val ∧
      (tfold f b (l ++ l')).cost = (tfold f b l).cost + (tfold f (tfold f b l).val l').cost := by
  induction l generalizing b with
  | nil => simp [tfold]
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih ((f b a).val)
    refine ⟨h1, ?_⟩
    change 1 + (f b a).cost + (tfold f (f b a).val (l ++ l')).cost = _
    have hv : (tfold f b (a :: l)).val = (tfold f (f b a).val l).val := rfl
    rw [h2, cost_tfold_cons, hv]
    omega

theorem tfold_singleton (f : β → α → Timed β) (b : β) (a : α) :
    (tfold f b [a]).val = (f b a).val ∧ (tfold f b [a]).cost = 1 + (f b a).cost := by
  simp [tfold]

/-- Iterate a charged function `N` times; one extra step per iteration. -/
def titer (f : β → Timed β) : ℕ → β → Timed β
  | 0, b => pure b
  | N + 1, b => ⟨(titer f N (f b).val).val, 1 + (f b).cost + (titer f N (f b).val).cost⟩

theorem val_titer (f : β → Timed β) (N : ℕ) (b : β) :
    (titer f N b).val = (fun b => (f b).val)^[N] b := by
  induction N generalizing b with
  | zero => rfl
  | succ N ih => exact ih _

theorem cost_titer_le (f : β → Timed β) (P : β → Prop) (c : ℕ)
    (hP : ∀ b, P b → P (f b).val) (hc : ∀ b, P b → (f b).cost ≤ c) (N : ℕ) (b : β)
    (hb : P b) : (titer f N b).cost ≤ N * (c + 1) := by
  induction N generalizing b with
  | zero => simp [titer]
  | succ N ih =>
    change 1 + (f b).cost + (titer f N (f b).val).cost ≤ _
    have h1 := hc b hb
    have h2 := ih _ (hP b hb)
    rw [Nat.succ_mul]
    omega

/-- Map with a charged function; one extra step per element. -/
def tmap (f : α → Timed β) : List α → Timed (List β)
  | [] => pure []
  | a :: l => ⟨(f a).val :: (tmap f l).val, 1 + (f a).cost + (tmap f l).cost⟩

@[simp] theorem val_tmap (f : α → Timed β) (l : List α) :
    (tmap f l).val = l.map (fun a => (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [tmap, ih]

theorem cost_tmap_le (f : α → Timed β) (c : ℕ) (l : List α) (hc : ∀ a ∈ l, (f a).cost ≤ c) :
    (tmap f l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tmap]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    simp only [tmap, List.length_cons]
    nlinarith

/-- The list `[0, …, n-1]`, in `n + 1` steps. -/
def trange (n : ℕ) : Timed (List ℕ) := charge (n + 1) (List.range n)

@[simp] theorem val_trange (n : ℕ) : (trange n).val = List.range n := rfl
@[simp] theorem cost_trange (n : ℕ) : (trange n).cost = n + 1 := rfl

/-- Read position `i` of a list (default `d`), charged the length of the list. -/
def tget (l : List α) (i : ℕ) (d : α) : Timed α := charge (l.length + 1) (l.getD i d)

@[simp] theorem val_tget (l : List α) (i : ℕ) (d : α) : (tget l i d).val = l.getD i d := rfl
@[simp] theorem cost_tget (l : List α) (i : ℕ) (d : α) : (tget l i d).cost = l.length + 1 := rfl

/-- Overwrite position `i` of a list, charged the length of the list. -/
def tset (l : List α) (i : ℕ) (a : α) : Timed (List α) := charge (l.length + 1) (l.set i a)

@[simp] theorem val_tset (l : List α) (i : ℕ) (a : α) : (tset l i a).val = l.set i a := rfl
@[simp] theorem cost_tset (l : List α) (i : ℕ) (a : α) : (tset l i a).cost = l.length + 1 :=
  rfl

/-- The length of a list, charged its length. -/
def tlength (l : List α) : Timed ℕ := charge (l.length + 1) l.length

@[simp] theorem val_tlength (l : List α) : (tlength l).val = l.length := rfl
@[simp] theorem cost_tlength (l : List α) : (tlength l).cost = l.length + 1 := rfl

/-- Append two lists, charged the length of the first. -/
def tappend (l l' : List α) : Timed (List α) := charge (l.length + 1) (l ++ l')

@[simp] theorem val_tappend (l l' : List α) : (tappend l l').val = l ++ l' := rfl
@[simp] theorem cost_tappend (l l' : List α) : (tappend l l').cost = l.length + 1 := rfl

/-- Reverse a list, charged its length. -/
def treverse (l : List α) : Timed (List α) := charge (l.length + 1) l.reverse

@[simp] theorem val_treverse (l : List α) : (treverse l).val = l.reverse := rfl
@[simp] theorem cost_treverse (l : List α) : (treverse l).cost = l.length + 1 := rfl

/-- A list of `n` copies of `a`, charged `n`. -/
def treplicate (n : ℕ) (a : α) : Timed (List α) := charge (n + 1) (List.replicate n a)

@[simp] theorem val_treplicate (n : ℕ) (a : α) : (treplicate n a).val = List.replicate n a :=
  rfl
@[simp] theorem cost_treplicate (n : ℕ) (a : α) : (treplicate n a).cost = n + 1 := rfl

end Lists

section Bits

/-! Natural numbers as bit vectors. Each operation is charged the bit lengths of its
arguments (`bitLen`), so the charge is faithful whatever the values are. -/

/-- The bit length of `a` (one more than the position of the highest set bit; `1` for `0`). -/
def bitLen (a : ℕ) : ℕ := a.log2 + 1

theorem bitLen_le_of_lt_two_pow {a w : ℕ} (h : a < 2 ^ w) (hw : 1 ≤ w) : bitLen a ≤ w := by
  unfold bitLen
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp; omega
  · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.mp ha)).mpr h
    omega

/-- Bitwise exclusive or, charged the bit lengths. -/
def txor (a b : ℕ) : Timed ℕ := charge (bitLen a + bitLen b) (a ^^^ b)

@[simp] theorem val_txor (a b : ℕ) : (txor a b).val = a ^^^ b := rfl
@[simp] theorem cost_txor (a b : ℕ) : (txor a b).cost = bitLen a + bitLen b := rfl

/-- Bitwise or, charged the bit lengths. -/
def tor (a b : ℕ) : Timed ℕ := charge (bitLen a + bitLen b) (a ||| b)

@[simp] theorem val_tor (a b : ℕ) : (tor a b).val = a ||| b := rfl
@[simp] theorem cost_tor (a b : ℕ) : (tor a b).cost = bitLen a + bitLen b := rfl

/-- Bitwise and, charged the bit lengths. -/
def tand (a b : ℕ) : Timed ℕ := charge (bitLen a + bitLen b) (a &&& b)

@[simp] theorem val_tand (a b : ℕ) : (tand a b).val = a &&& b := rfl
@[simp] theorem cost_tand (a b : ℕ) : (tand a b).cost = bitLen a + bitLen b := rfl

/-- Shift left by `s`, charged the bit length of the result. -/
def tshl (a s : ℕ) : Timed ℕ := charge (bitLen a + s) (a <<< s)

@[simp] theorem val_tshl (a s : ℕ) : (tshl a s).val = a <<< s := rfl
@[simp] theorem cost_tshl (a s : ℕ) : (tshl a s).cost = bitLen a + s := rfl

/-- Shift right by `s`, charged the bit length. -/
def tshr (a s : ℕ) : Timed ℕ := charge (bitLen a) (a >>> s)

@[simp] theorem val_tshr (a s : ℕ) : (tshr a s).val = a >>> s := rfl
@[simp] theorem cost_tshr (a s : ℕ) : (tshr a s).cost = bitLen a := rfl

/-- Equality of bit vectors, charged the bit lengths. -/
def teqb (a b : ℕ) : Timed Bool := charge (bitLen a + bitLen b) (a == b)

@[simp] theorem val_teqb (a b : ℕ) : (teqb a b).val = (a == b) := rfl
@[simp] theorem cost_teqb (a b : ℕ) : (teqb a b).cost = bitLen a + bitLen b := rfl

/-- Test bit `i`, charged the bit length. -/
def ttest (a i : ℕ) : Timed Bool := charge (bitLen a) (a.testBit i)

@[simp] theorem val_ttest (a i : ℕ) : (ttest a i).val = a.testBit i := rfl
@[simp] theorem cost_ttest (a i : ℕ) : (ttest a i).cost = bitLen a := rfl

/-- The vector with the single bit `i`, charged `i + 1`. -/
def tsingle (i : ℕ) : Timed ℕ := charge (i + 1) (2 ^ i)

@[simp] theorem val_tsingle (i : ℕ) : (tsingle i).val = 2 ^ i := rfl
@[simp] theorem cost_tsingle (i : ℕ) : (tsingle i).cost = i + 1 := rfl

/-- Is the vector zero, charged the bit length. -/
def tisZero (a : ℕ) : Timed Bool := charge (bitLen a) (a == 0)

@[simp] theorem val_tisZero (a : ℕ) : (tisZero a).val = (a == 0) := rfl
@[simp] theorem cost_tisZero (a : ℕ) : (tisZero a).cost = bitLen a := rfl

/-- The highest set bit (`Nat.log2`), charged the bit length. -/
def tlog2 (a : ℕ) : Timed ℕ := charge (bitLen a) a.log2

@[simp] theorem val_tlog2 (a : ℕ) : (tlog2 a).val = a.log2 := rfl
@[simp] theorem cost_tlog2 (a : ℕ) : (tlog2 a).cost = bitLen a := rfl

theorem xor_lt_two_pow' {a b w : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : a ^^^ b < 2 ^ w :=
  Nat.xor_lt_two_pow ha hb

end Bits

end GraphPuzzles.EvenCycles.Algo
