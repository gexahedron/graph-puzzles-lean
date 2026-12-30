module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Trial

@[expose] public section

/-!
# Comparing terminals on the circuit

Cut the exterior of the first rim at both ends of the window. Only within
the intervening piece can comparing two terminals need an order assertion.
-/

namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

namespace Terminal

/-- Slot e points to a neighbour beyond the window. -/
def outsideB (k r e : ℕ) : Bool :=
  decide (e / 2 < k) &&
    (List.range k).all (fun b ↦ decide (edge r (e / 2) b ≠ if e % 2 = 0 then 3 else 2))

/-- The non-initial terminals on the second rim are compared in the
orientation of the even arc. -/
def vLessB (r i j a b : ℕ) : Bool :=
  decide (a ≠ b) &&
    if edge r i j % 2 = 1 then betweenB r i b a else betweenB r i a b

/-- Accept starts and marks. Exterior tokens can only occur on the first rim. -/
def validB (k r i j t : ℕ) : Bool :=
  let a := t / 2
  if a < k then
    if a = i then true
    else if t % 2 = 0 then decide (j ≤ a ∨ a < i)
    else if a = j then true else vLessB r i j a j
  else decide (t % 2 = 0) && outsideB k r (a - k)

/-- In order, the pieces are the two initial vertices, the rest of the
even arc on the second rim, then three portions of the first rim. -/
def piece (k i t : ℕ) : ℕ :=
  if t / 2 = i then t % 2
  else if t % 2 ≠ 0 then 2
  else if k ≤ t / 2 then 4
  else if t / 2 < i then 5 else 3

def withinB (k r i j : ℕ) (R : List (ℕ × ℕ)) (s t q : ℕ) : Bool :=
  if q = 2 then vLessB r i j (s / 2) (t / 2)
  else if q = 4 then decide ((s / 2 - k, t / 2 - k) ∈ R)
  else decide (3 ≤ q ∧ s / 2 < t / 2)

end Terminal

open Terminal

/-- Check membership on the circuit, excluding all four starts. -/
def markB (k r i j t : ℕ) : Bool :=
  decide (t / 2 ≠ i ∧ t / 2 ≠ j) && validB k r i j t

/-- Strict order of two terminals using the assumed exterior comparisons R. -/
def beforeB (k r i j : ℕ) (R : List (ℕ × ℕ)) (s t : ℕ) : Bool :=
  validB k r i j s && validB k r i j t &&
    (if piece k i s = piece k i t then withinB k r i j R s t (piece k i s)
     else decide (piece k i s < piece k i t))

namespace Terminal

variable {n : ℕ}

/-- The length measured from the first terminal of the second rim, on
its even arc. Used only for labels different from the first. -/
def vStep (F : Frame n) (r i j a : ℕ) : ℕ :=
  if edge r i j % 2 = 1 then n - dis F i a else dis F i a

/-- Position p lies in piece q and is measured from that piece's origin.
The variable d is the length of the even arc of the second rim. -/
inductive Placed (F : Frame n) (k r i j d t : ℕ) : ℕ → ℕ → Prop
  | firstU : Placed F k r i j d t 0 0
  | firstV : Placed F k r i j d t 1 1
  | second (h : t / 2 < k) (hi : t / 2 ≠ i)
      (lo : 0 < vStep F r i j (t / 2)) (up : vStep F r i j (t / 2) ≤ d) :
      Placed F k r i j d t 2 (1 + vStep F r i j (t / 2))
  | late (h : j ≤ t / 2) (hk : t / 2 < k) :
      Placed F k r i j d t 3 (2 + d + (t / 2 - j))
  | outside (h : k ≤ rank F (t / 2 - k)) (hn : rank F (t / 2 - k) < n) :
      Placed F k r i j d t 4 (2 + d + (rank F (t / 2 - k) - j))
  | early : Placed F k r i j d t 5 (2 + d + (t / 2 + n - j))

variable {F : Frame n} {k r i j d s t u v p q : ℕ}

theorem Placed.ordered (hs : Placed F k r i j d s u p) (ht : Placed F k r i j d t v q)
    (h : u < v) (hjk : j < k) (hkn : k ≤ n) : p < q := by
  cases hs <;> cases ht <;> omega

theorem Placed.within (hs : Placed F k r i j d s u p) (ht : Placed F k r i j d t u q)
    {R : List (ℕ × ℕ)} (hr : ∀ e ∈ R, rank F e.1 < rank F e.2)
    (hv : ∀ {a b : ℕ}, a < k → b < k → a ≠ i → b ≠ i → vLessB r i j a b = true →
      vStep F r i j a < vStep F r i j b)
    (h : withinB k r i j R s t u = true) (hjk : j < k) (hkn : k ≤ n) : p < q := by
  cases hs <;> cases ht <;> simp [withinB] at h
  · apply Nat.add_lt_add_left
    apply hv <;> assumption
  · omega
  · have e := hr _ h
    simp only at e
    omega
  · omega

end Terminal
end GraphPuzzles.BergeFulkersonPermutation.Unsigned
