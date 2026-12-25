module

public import GraphPuzzles.EvenCycles.AlgoCycle12

@[expose] public section

/-!
# Lemma 7.1, timed layer 1: charged combinators and reachability

The programs of `AlgoCycle1`–`AlgoCycle10` are rewritten in the `Timed` monad of `AlgoCost`.
Each list traversal is charged its length and each bit-vector operation its
bit length. Each timed program `fooT` has `val_fooT : (fooT …).val = fooV …` and a cost bound
in `W = n + 1`, under numeric hypotheses: bit vectors are `< 2 ^ (n + 1)`, indices `≤ n`,
lists of length `≤ n + 1` (`AdjB`).
-/

-- Use the simplified test when splitting on the result of a `Timed` computation.
set_option backward.split false

namespace GraphPuzzles.EvenCycles.Algo

open Timed

universe u

/-! ### Charged list combinators -/

section Comb

variable {α β : Type u}

/-- `List.filter` with a charged test. -/
def cyTfilter (p : α → Timed Bool) : List α → Timed (List α)
  | [] => pure []
  | a :: l => ⟨if (p a).val then a :: (cyTfilter p l).val else (cyTfilter p l).val,
      1 + (p a).cost + (cyTfilter p l).cost⟩

/-- `List.all` with a charged test. -/
def tall (p : α → Timed Bool) : List α → Timed Bool
  | [] => pure true
  | a :: l => ⟨(p a).val && (tall p l).val, 1 + (p a).cost + (tall p l).cost⟩

/-- `List.find?` with a charged test. -/
def tfind (p : α → Timed Bool) : List α → Timed (Option α)
  | [] => pure none
  | a :: l => if (p a).val then ⟨some a, 1 + (p a).cost⟩
      else ⟨(tfind p l).val, 1 + (p a).cost + (tfind p l).cost⟩

/-- `List.findIdx` with a charged test. -/
def tfindIdx (p : α → Timed Bool) : List α → Timed ℕ
  | [] => pure 0
  | a :: l => if (p a).val then ⟨0, 1 + (p a).cost⟩
      else ⟨(tfindIdx p l).val + 1, 1 + (p a).cost + (tfindIdx p l).cost⟩

/-- `List.findSome?` with a charged function. -/
def tfindSome (f : α → Timed (Option β)) : List α → Timed (Option β)
  | [] => pure none
  | a :: l => match (f a).val with
    | some b => ⟨some b, 1 + (f a).cost⟩
    | none => ⟨(tfindSome f l).val, 1 + (f a).cost + (tfindSome f l).cost⟩

/-- `List.filterMap` with a charged function. -/
def tfilterMap (f : α → Timed (Option β)) : List α → Timed (List β)
  | [] => pure []
  | a :: l => ⟨match (f a).val with
      | some b => b :: (tfilterMap f l).val
      | none => (tfilterMap f l).val, 1 + (f a).cost + (tfilterMap f l).cost⟩

/-- `List.flatMap` with a charged function; appending is charged the length of the piece. -/
def tflatMap (f : α → Timed (List β)) : List α → Timed (List β)
  | [] => pure []
  | a :: l => ⟨(f a).val ++ (tflatMap f l).val,
      1 + (f a).cost + (f a).val.length + (tflatMap f l).cost⟩

@[simp] theorem val_cyTfilter (p : α → Timed Bool) (l : List α) :
    (cyTfilter p l).val = l.filter fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cyTfilter, List.filter_cons, ih]

@[simp] theorem val_tall (p : α → Timed Bool) (l : List α) :
    (tall p l).val = l.all fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [tall, List.all_cons, ih]

@[simp] theorem val_tfind (p : α → Timed Bool) (l : List α) :
    (tfind p l).val = l.find? fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tfind
    by_cases h : (p a).val = true
    · rw [ite_eq_left h, List.find?_cons_of_pos (p := fun a => (p a).val) h]
    · rw [ite_eq_right h, List.find?_cons_of_neg (p := fun a => (p a).val) h]; exact ih

@[simp] theorem val_tfindIdx (p : α → Timed Bool) (l : List α) :
    (tfindIdx p l).val = l.findIdx fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tfindIdx
    rw [List.findIdx_cons]
    by_cases h : (p a).val = true <;> simp [h, ih]

@[simp] theorem val_tfindSome (f : α → Timed (Option β)) (l : List α) :
    (tfindSome f l).val = l.findSome? fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tfindSome
    rw [List.findSome?_cons]
    split <;> simp_all

@[simp] theorem val_tfilterMap (f : α → Timed (Option β)) (l : List α) :
    (tfilterMap f l).val = l.filterMap fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tfilterMap
    rw [List.filterMap_cons]
    split <;> simp_all

@[simp] theorem val_tflatMap (f : α → Timed (List β)) (l : List α) :
    (tflatMap f l).val = l.flatMap fun a => (f a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [tflatMap, List.flatMap_cons, ih]

theorem cost_cyTfilter_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (cyTfilter p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [cyTfilter]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    simp only [cyTfilter, List.length_cons]
    nlinarith

theorem cost_tall_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tall p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tall]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    simp only [tall, List.length_cons]
    nlinarith

theorem cost_tfind_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tfind p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tfind]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    unfold tfind
    split
    · simp only [List.length_cons]; nlinarith
    · simp only [List.length_cons]; nlinarith

theorem cost_tfindIdx_le (p : α → Timed Bool) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (p a).cost ≤ c) : (tfindIdx p l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tfindIdx]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    unfold tfindIdx
    split
    · simp only [List.length_cons]; nlinarith
    · simp only [List.length_cons]; nlinarith

theorem cost_tfindSome_le (f : α → Timed (Option β)) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (f a).cost ≤ c) : (tfindSome f l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tfindSome]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    unfold tfindSome
    split
    · simp only [List.length_cons]; nlinarith
    · simp only [List.length_cons]; nlinarith

theorem cost_tfilterMap_le (f : α → Timed (Option β)) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (f a).cost ≤ c) : (tfilterMap f l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tfilterMap]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    simp only [tfilterMap, List.length_cons]
    nlinarith

theorem cost_tflatMap_le (f : α → Timed (List β)) (c : ℕ) (l : List α)
    (hc : ∀ a ∈ l, (f a).cost + (f a).val.length ≤ c) :
    (tflatMap f l).cost ≤ l.length * (c + 1) := by
  induction l with
  | nil => simp [tflatMap]
  | cons a l ih =>
    have h1 := hc a (by simp)
    have h2 := ih (fun a ha => hc a (by simp [ha]))
    simp only [tflatMap, List.length_cons]
    nlinarith

/-- Drop, charged the length. -/
def tdrop (l : List α) (k : ℕ) : Timed (List α) := charge (l.length + 1) (l.drop k)
/-- Take, charged the length. -/
def ttake (l : List α) (k : ℕ) : Timed (List α) := charge (l.length + 1) (l.take k)

@[simp] theorem val_tdrop (l : List α) (k : ℕ) : (tdrop l k).val = l.drop k := rfl
@[simp] theorem cost_tdrop (l : List α) (k : ℕ) : (tdrop l k).cost = l.length + 1 := rfl
@[simp] theorem val_ttake (l : List α) (k : ℕ) : (ttake l k).val = l.take k := rfl
@[simp] theorem cost_ttake (l : List α) (k : ℕ) : (ttake l k).cost = l.length + 1 := rfl

end Comb

/-- The position of an index in a list (index comparisons), charged the length. -/
def tidxOf (l : List ℕ) (a : ℕ) : Timed ℕ := charge (l.length + 1) (l.idxOf a)
/-- Membership of an index in a list, charged the length. -/
def telem (a : ℕ) (l : List ℕ) : Timed Bool := charge (l.length + 1) (decide (a ∈ l))

@[simp] theorem val_tidxOf (l : List ℕ) (a : ℕ) : (tidxOf l a).val = l.idxOf a := rfl
@[simp] theorem cost_tidxOf (l : List ℕ) (a : ℕ) : (tidxOf l a).cost = l.length + 1 := rfl
@[simp] theorem val_telem (a : ℕ) (l : List ℕ) : (telem a l).val = decide (a ∈ l) := rfl
@[simp] theorem cost_telem (a : ℕ) (l : List ℕ) : (telem a l).cost = l.length + 1 := rfl

/-! ### Size arithmetic -/

theorem bitLen_le {n a : ℕ} (h : a < 2 ^ (n + 1)) : bitLen a ≤ n + 1 :=
  bitLen_le_of_lt_two_pow h (by omega)

theorem log2_le {n a : ℕ} (h : a < 2 ^ (n + 1)) : a.log2 ≤ n := by
  have := bitLen_le h; unfold bitLen at this; omega

theorem lt_up {n a : ℕ} (h : a < 2 ^ n) : a < 2 ^ (n + 1) :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))

theorem single_up {n k : ℕ} (h : k ≤ n) : 2 ^ k < 2 ^ (n + 1) :=
  Nat.pow_lt_pow_right (by omega) (by omega)

theorem pw_le {W i d : ℕ} (hW : 1 ≤ W) (h : i ≤ d) : W ^ i ≤ W ^ d := Nat.pow_le_pow_right hW h

theorem one_le_pw {W d : ℕ} (hW : 1 ≤ W) : 1 ≤ W ^ d := Nat.one_le_pow _ _ hW

/-- A loop of at most `W` rounds of cost `≤ K W^d`. -/
theorem loop_le {W L c K d : ℕ} (hW : 1 ≤ W) (hL : L ≤ W) (hc : c ≤ K * W ^ d) :
    L * (c + 1) ≤ (K + 1) * W ^ (d + 1) := by
  have h1 := one_le_pw (d := d) hW
  calc L * (c + 1) ≤ W * (K * W ^ d + W ^ d) := Nat.mul_le_mul hL (by omega)
    _ = (K + 1) * W ^ (d + 1) := by ring

/-- A loop of at most `a W` rounds of cost `≤ K W^d`. -/
theorem loop_le' {W L c K d a : ℕ} (hW : 1 ≤ W) (hL : L ≤ a * W) (hc : c ≤ K * W ^ d) :
    L * (c + 1) ≤ (a * (K + 1)) * W ^ (d + 1) := by
  have h1 := one_le_pw (d := d) hW
  calc L * (c + 1) ≤ (a * W) * (K * W ^ d + W ^ d) := Nat.mul_le_mul hL (by omega)
    _ = (a * (K + 1)) * W ^ (d + 1) := by ring

theorem up_deg {W K i d : ℕ} (hW : 1 ≤ W) (h : i ≤ d) : K * W ^ i ≤ K * W ^ d :=
  Nat.mul_le_mul_left _ (pw_le hW h)

/-! ### Numeric hypotheses on the adjacency -/

/-- The adjacency has length `n`, its vectors are `< 2^n`, and every vertex has at most three
neighbours. -/
structure AdjB (n : ℕ) (adj : List ℕ) : Prop where
  len : adj.length = n
  lt : ∀ k, nb adj k < 2 ^ n
  deg : ∀ k S, (bitsV n (nb adj k &&& S)).length ≤ 3

theorem AdjEnc.adjB {F : Frame ℕ} {n : ℕ} {adj : List ℕ} (he : AdjEnc F n adj) : AdjB n adj := by
  classical
  refine ⟨he.len, nb_lt he, fun k S => ?_⟩
  rw [length_bitsV]
  by_cases hk : k < n
  · calc (dec n (nb adj k &&& S)).card
        ≤ (Finset.univ.image fun i : Fin 3 => (F.mate (k, i)).1).card := by
          apply Finset.card_le_card
          intro l hl
          rw [dec_and, Finset.mem_inter, mem_dec_nb he hk] at hl
          obtain ⟨i, hi⟩ := hl.1
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      _ ≤ 3 := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
            (f := fun i : Fin 3 => (F.mate (k, i)).1)
          simpa using this
  · have : nb adj k = 0 := by
      unfold nb
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [he.len]; omega)]
      rfl
    rw [this, Nat.zero_and, dec_zero]; simp

/-! ### Bit-vector helpers -/

/-- `nb adj k`, charged the length of `adj`. -/
def tnb (adj : List ℕ) (k : ℕ) : Timed ℕ := tget adj k 0

/-- Set difference of bit vectors. -/
def tsd (S T : ℕ) : Timed ℕ := do
  let x ← tand S T
  txor S x

@[simp] theorem val_tnb (adj : List ℕ) (k : ℕ) : (tnb adj k).val = nb adj k := rfl
@[simp] theorem cost_tnb (adj : List ℕ) (k : ℕ) : (tnb adj k).cost = adj.length + 1 := rfl
@[simp] theorem val_tsd (S T : ℕ) : (tsd S T).val = sd S T := rfl

theorem sd_le (S T : ℕ) : sd S T ≤ S := by
  apply Nat.le_of_testBit
  intro i h
  rw [testBit_sd] at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem and_le_left (S T : ℕ) : S &&& T ≤ S := Nat.and_le_left

theorem sd_up {n S T : ℕ} (h : S < 2 ^ (n + 1)) : sd S T < 2 ^ (n + 1) :=
  lt_of_le_of_lt (sd_le S T) h

theorem and_up {n S T : ℕ} (h : S < 2 ^ (n + 1)) : S &&& T < 2 ^ (n + 1) :=
  lt_of_le_of_lt (and_le_left S T) h

theorem or_up {n S T : ℕ} (h : S < 2 ^ (n + 1)) (h' : T < 2 ^ (n + 1)) : S ||| T < 2 ^ (n + 1) :=
  Nat.or_lt_two_pow h h'

theorem cost_tsd {n S T : ℕ} (hS : S < 2 ^ (n + 1)) (hT : T < 2 ^ (n + 1)) :
    (tsd S T).cost ≤ 4 * (n + 1) := by
  simp only [tsd, cost_bind, cost_tand, val_tand, cost_txor]
  have := bitLen_le hS; have := bitLen_le hT; have := bitLen_le (and_up (T := T) hS)
  omega

theorem full_up (n : ℕ) : 2 ^ n - 1 < 2 ^ (n + 1) := lt_up full_lt

theorem AdjB.nb_up {n : ℕ} {adj : List ℕ} (hb : AdjB n adj) (k : ℕ) : nb adj k < 2 ^ (n + 1) :=
  lt_up (hb.lt k)

theorem AdjB.cost_tnb {n : ℕ} {adj : List ℕ} (hb : AdjB n adj) (k : ℕ) :
    (tnb adj k).cost = n + 1 := by simp [hb.len]

/-! ### Reachability: `expandV`, `cyCompV` -/

/-- `nbEx`, timed. -/
def tnbEx (adj : List ℕ) (a b k : ℕ) : Timed ℕ :=
  if k = a then do
    let x ← tnb adj k
    let y ← tsingle b
    tsd x y
  else if k = b then do
    let x ← tnb adj k
    let y ← tsingle a
    tsd x y
  else tnb adj k

/-- `expStep`, timed. -/
def texpStep (adj : List ℕ) (A a b R acc k : ℕ) : Timed ℕ := do
  let t ← ttest R k
  if t then do
    let x ← tnbEx adj a b k
    let y ← tand x A
    tor acc y
  else pure acc

/-- `expandV`, timed. -/
def texpandT (n : ℕ) (adj : List ℕ) (A a b R : ℕ) : Timed ℕ := do
  let ks ← trange n
  tfold (texpStep adj A a b R) R ks

/-- `cyCompV`, timed. -/
def tcompT (n : ℕ) (adj : List ℕ) (A a b s : ℕ) : Timed ℕ := do
  let x ← tsingle s
  titer (texpandT n adj A a b) n x

@[simp] theorem val_tnbEx (adj : List ℕ) (a b k : ℕ) : (tnbEx adj a b k).val = nbEx adj a b k := by
  unfold tnbEx nbEx; split_ifs <;> rfl

@[simp] theorem val_texpStep (adj : List ℕ) (A a b R acc k : ℕ) :
    (texpStep adj A a b R acc k).val = expStep adj A a b R acc k := by
  unfold texpStep expStep
  simp only [val_bind, val_ttest]
  split <;> simp

@[simp] theorem val_texpandT (n : ℕ) (adj : List ℕ) (A a b R : ℕ) :
    (texpandT n adj A a b R).val = expandV n adj A a b R := by
  simp only [texpandT, val_bind, val_trange, val_tfold, val_texpStep, expandV]

@[simp] theorem val_tcompT (n : ℕ) (adj : List ℕ) (A a b s : ℕ) :
    (tcompT n adj A a b s).val = cyCompV n adj A a b s := by
  simp only [tcompT, val_bind, val_tsingle, val_titer, val_texpandT, cyCompV]

section Reach

variable {n : ℕ} {adj : List ℕ} (hb : AdjB n adj)
include hb

theorem nbEx_up (a b k : ℕ) : nbEx adj a b k < 2 ^ (n + 1) := by
  unfold nbEx; split_ifs
  · exact sd_up (hb.nb_up k)
  · exact sd_up (hb.nb_up k)
  · exact hb.nb_up k

theorem cost_tnbEx {a b k : ℕ} (ha : a ≤ n) (hbn : b ≤ n) : (tnbEx adj a b k).cost ≤ 6 * (n + 1) := by
  unfold tnbEx
  split_ifs
  · simp only [cost_bind, hb.cost_tnb, cost_tsingle, val_tnb, val_tsingle]
    have := cost_tsd (hb.nb_up k) (single_up hbn); omega
  · simp only [cost_bind, hb.cost_tnb, cost_tsingle, val_tnb, val_tsingle]
    have := cost_tsd (hb.nb_up k) (single_up ha); omega
  · rw [hb.cost_tnb]; omega

theorem expStep_up {A a b R acc : ℕ} (k : ℕ) (hacc : acc < 2 ^ (n + 1)) :
    expStep adj A a b R acc k < 2 ^ (n + 1) := by
  unfold expStep; split
  · exact or_up hacc (and_up (nbEx_up hb a b k))
  · exact hacc

theorem cost_texpStep {A a b R acc k : ℕ} (ha : a ≤ n) (hbn : b ≤ n) (hA : A < 2 ^ (n + 1))
    (hR : R < 2 ^ (n + 1)) (hacc : acc < 2 ^ (n + 1)) :
    (texpStep adj A a b R acc k).cost ≤ 11 * (n + 1) := by
  unfold texpStep
  simp only [cost_bind, cost_ttest, val_ttest]
  have h1 := bitLen_le hR
  split
  · simp only [cost_bind, cost_tand, val_tand, cost_tor, val_tnbEx]
    have h2 := cost_tnbEx hb (k := k) ha hbn
    have h3 := bitLen_le (nbEx_up hb a b k)
    have h4 := bitLen_le hacc
    have h5 := bitLen_le (and_up (T := A) (nbEx_up hb a b k))
    have h6 := bitLen_le hA
    omega
  · simp only [cost_pure]; omega

theorem expandV_up {A a b R : ℕ} (hR : R < 2 ^ (n + 1)) : expandV n adj A a b R < 2 ^ (n + 1) := by
  unfold expandV
  suffices ∀ (l : List ℕ) acc, acc < 2 ^ (n + 1) → l.foldl (expStep adj A a b R) acc < 2 ^ (n + 1)
    from this _ R hR
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons k l ih => intro acc h; rw [List.foldl_cons]; exact ih _ (expStep_up hb k h)

theorem cost_texpandT {A a b R : ℕ} (ha : a ≤ n) (hbn : b ≤ n) (hA : A < 2 ^ (n + 1))
    (hR : R < 2 ^ (n + 1)) : (texpandT n adj A a b R).cost ≤ 13 * (n + 1) ^ 2 := by
  unfold texpandT
  simp only [cost_bind, cost_trange, val_trange]
  have := cost_tfold_le (texpStep adj A a b R) (fun acc => acc < 2 ^ (n + 1)) (11 * (n + 1))
    (List.range n) (fun acc h k _ => by rw [val_texpStep]; exact expStep_up hb k h)
    (fun acc h k _ => cost_texpStep hb ha hbn hA hR h) R hR
  rw [List.length_range] at this
  nlinarith

theorem iter_up {A a b : ℕ} (k : ℕ) {R : ℕ} (hR : R < 2 ^ (n + 1)) :
    (expandV n adj A a b)^[k] R < 2 ^ (n + 1) := by
  induction k generalizing R with
  | zero => exact hR
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (expandV_up hb hR)

theorem compV_up {A a b s : ℕ} (hs : s ≤ n) : cyCompV n adj A a b s < 2 ^ (n + 1) :=
  iter_up hb n (single_up hs)

theorem cost_titer_expand {A a b R : ℕ} (k : ℕ) (hk : k ≤ n + 1) (ha : a ≤ n) (hbn : b ≤ n)
    (hA : A < 2 ^ (n + 1)) (hR : R < 2 ^ (n + 1)) :
    (titer (texpandT n adj A a b) k R).cost ≤ 14 * (n + 1) ^ 3 := by
  have := cost_titer_le (texpandT n adj A a b) (fun R => R < 2 ^ (n + 1)) (13 * (n + 1) ^ 2)
    (fun R h => by rw [val_texpandT]; exact expandV_up hb h)
    (fun R h => cost_texpandT hb ha hbn hA h) k R hR
  have h2 : k * (13 * (n + 1) ^ 2 + 1) ≤ 14 * (n + 1) ^ 3 := loop_le (by omega) hk le_rfl
  omega

theorem cost_tcompT {A a b s : ℕ} (ha : a ≤ n) (hbn : b ≤ n) (hs : s ≤ n)
    (hA : A < 2 ^ (n + 1)) : (tcompT n adj A a b s).cost ≤ 15 * (n + 1) ^ 3 := by
  unfold tcompT
  simp only [cost_bind, cost_tsingle, val_tsingle]
  have := cost_titer_expand hb n (by omega) ha hbn hA (single_up hs)
  have h1 := one_le_pw (W := n + 1) (d := 2) (by omega)
  have h2 : (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 := by ring
  nlinarith

end Reach

/-! ### Masks and bit lists -/

/-- `cmask`, timed. -/
def tcmaskT (c : List ℕ) : Timed ℕ :=
  tfold (fun acc k => do
    let x ← tsingle k
    tor acc x) 0 c

/-- `bitsV`, timed. -/
def tbitsT (n S : ℕ) : Timed (List ℕ) := do
  let ks ← trange n
  cyTfilter (fun k => ttest S k) ks

@[simp] theorem val_tcmaskT (c : List ℕ) : (tcmaskT c).val = cmask c := by
  simp only [tcmaskT, val_tfold, val_bind, val_tsingle, val_tor, cmask]

@[simp] theorem val_tbitsT (n S : ℕ) : (tbitsT n S).val = bitsV n S := by
  simp only [tbitsT, val_bind, val_trange, val_cyTfilter, val_ttest, bitsV]

theorem cmask_up {n : ℕ} {c : List ℕ} (hc : ∀ y ∈ c, y ≤ n) : cmask c < 2 ^ (n + 1) := by
  unfold cmask
  suffices ∀ acc, acc < 2 ^ (n + 1) → c.foldl (fun acc k => acc ||| 2 ^ k) acc < 2 ^ (n + 1) from
    this 0 (by positivity)
  induction c with
  | nil => intro acc h; exact h
  | cons k c ih =>
    intro acc h
    rw [List.foldl_cons]
    exact ih (fun y hy => hc y (by simp [hy])) _ (or_up h (single_up (hc k (by simp))))

theorem cost_tcmaskT {n : ℕ} {c : List ℕ} (hc : ∀ y ∈ c, y ≤ n) (hL : c.length ≤ n + 1) :
    (tcmaskT c).cost ≤ 4 * (n + 1) ^ 2 := by
  unfold tcmaskT
  have := cost_tfold_le (fun acc k => do
      let x ← tsingle k
      tor acc x) (fun acc => acc < 2 ^ (n + 1)) (3 * (n + 1)) c
    (fun acc h k hk => by simp only [val_bind, val_tsingle, val_tor]; exact or_up h (single_up (hc k hk)))
    (fun acc h k hk => by
      simp only [cost_bind, cost_tsingle, val_tsingle, cost_tor]
      have := bitLen_le h; have := bitLen_le (single_up (hc k hk)); have := hc k hk; omega)
    0 (by positivity)
  have h2 : c.length * (3 * (n + 1) + 1) ≤ 4 * (n + 1) ^ 2 :=
    loop_le (d := 1) (by omega) hL (by rw [pow_one])
  omega

theorem cost_tbitsT {n S : ℕ} (hS : S < 2 ^ (n + 1)) : (tbitsT n S).cost ≤ 3 * (n + 1) ^ 2 := by
  unfold tbitsT
  simp only [cost_bind, cost_trange, val_trange]
  have := cost_cyTfilter_le (fun k => ttest S k) (n + 1) (List.range n)
    (fun k _ => by rw [cost_ttest]; exact bitLen_le hS)
  rw [List.length_range] at this
  nlinarith

theorem length_bitsV_le (n S : ℕ) : (bitsV n S).length ≤ n := by
  rw [length_bitsV]; exact card_dec_le S

theorem mem_bitsV_lt {n S k : ℕ} (h : k ∈ bitsV n S) : k < n := by
  unfold bitsV at h; exact List.mem_range.mp (List.mem_filter.mp h).1

end GraphPuzzles.EvenCycles.Algo
