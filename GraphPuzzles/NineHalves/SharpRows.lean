module

public import GraphPuzzles.NineHalves.SharpGraph

@[expose] public section

/-! # Exhaustion of the two sign words on the sharp example

We discard monochromatic three-vertex paths within one rim first.
There are 78 choices on each rim. Check paths through spokes and
then the necessary inequalities on the listed cuts. -/

namespace GraphPuzzles.NineHalves.Sharp

abbrev Signs := Fin 9 → Bool

def quiet (x : Signs) := ∀ i, ¬(x (i-1) = x i ∧ x i = x (i+1))

instance (x : Signs) : Decidable (quiet x) := by unfold quiet; infer_instance

def across (t : V → Bool) :=
  ∀ b d i, ¬(t (!b,other b i) = t (b,i) ∧ t (b,i) = t (b,next d i))

instance (t : V → Bool) : Decidable (across t) := by unfold across; infer_instance

def respects (t : V → Bool) :=
  ∀ p ∈ cuts, let s := ∑ v ∈ p.2, S13Pet.val (t v)
              s = 0 ∨ 9 * |s| < 5 * (p.1 : ℤ)

instance (t : V → Bool) : Decidable (respects t) := by unfold respects; infer_instance

def groups : List (List ℕ) :=
  [[73,75,77,83,85,89],
   [91,101,105,107,109,146],
   [147,149,150,153,154,155],
   [165,166,169,170,171,173],
   [178,179,181,182,201,202],
   [203,205,210,211,213,214],
   [217,218,219,292,293,294],
   [297,298,300,301,306,308],
   [309,310,329,330,332,333],
   [338,340,341,342,345,346],
   [356,357,358,361,362,364],
   [365,402,404,406,410,420],
   [422,426,428,434,436,438]]

def rows : List ℕ := groups.flatten

def read (n : ℕ) (i : Fin 9) := n.testBit i.val

def write (a b c d e f g h i : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat +
    32*f.toNat + 64*g.toNat + 128*h.toNat + 256*i.toNat

set_option maxHeartbeats 1500000 in
theorem complete : ∀ a b c d e f g h i : Bool,
    quiet ![a,b,c,d,e,f,g,h,i] → write a b c d e f g h i ∈ rows ∧
    ∀ j, read (write a b c d e f g h i) j = ![a,b,c,d,e,f,g,h,i] j := by
  decide +kernel

theorem mem {x : Signs} (h : quiet x) : ∃ n ∈ rows, read n = x := by
  have he : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8] = x := by funext i; fin_cases i <;> rfl
  have hh := complete (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)
  rw [he] at hh
  exact ⟨_,(hh h).1,funext (hh h).2⟩

def combine (x y : Signs) (v : V) := if v.1 then y v.2 else x v.2

def exclude (l : List ℕ) :=
  ∀ m ∈ l, ∀ n ∈ rows, across (combine (read m) (read n)) → ¬respects (combine (read m) (read n))

instance (l : List ℕ) : Decidable (exclude l) := by unfold exclude; infer_instance

end GraphPuzzles.NineHalves.Sharp
