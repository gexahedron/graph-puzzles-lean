module

public import GraphPuzzles.SixPoles.Words

@[expose] public section

/-!
# Boundary words around a six-cycle

A six-cycle `v₀ … v₅` of a cubic graph has, at each vertex, one half-edge besides its two cycle
half-edges.  Either it leaves the cycle (a *spoke*), or it is a *chord* to another cycle vertex
(possibly parallel to a cycle edge).  The chords form an involution `mF` of the positions,
fixing exactly the spoke positions.  A boundary word `x` of the exterior pole has `x i = 0`
exactly at chord positions.

`capOK mF x` says that the cap (the cycle with its chords) admits a colouring matching `x`;
`isK x` says that `x` is the core word `aabbcc` (up to rotation).  For a cycle with at least one
chord, the finite check `chordOK_all` says that every parity-admissible word is accepted by the
cap, or becomes accepted after a single Kempe switch, whatever the Kempe pairing is.
-/

namespace GraphPuzzles
namespace SixPoles

/-- Colours of the six cycle edges `vᵢvᵢ₊₁`, given the third colours `y` at the vertices and
the colour `z` of the edge `v₅v₀`. -/
def pz (z : Color) (y : Word 6) : Word 6 :=
  ![z + y 0, z + y 0 + y 1, z + y 0 + y 1 + y 2, z + y 0 + y 1 + y 2 + y 3,
    z + y 0 + y 1 + y 2 + y 3 + y 4, z + y 0 + y 1 + y 2 + y 3 + y 4 + y 5]

/-- Sum of the six entries of a word. -/
def wsum (x : Word 6) : Color := x 0 + x 1 + x 2 + x 3 + x 4 + x 5

/-- The cycle-edge colouring determined by `y` and `z` is proper. -/
def capValid (y : Word 6) (z : Color) : Bool :=
  decide (wsum y = 0) && decide (z ≠ 0) &&
    (decide (y 0 ≠ 0) && decide (y 1 ≠ 0) && decide (y 2 ≠ 0) && decide (y 3 ≠ 0) &&
      decide (y 4 ≠ 0) && decide (y 5 ≠ 0)) &&
    (decide (pz z y 0 ≠ 0) && decide (pz z y 1 ≠ 0) && decide (pz z y 2 ≠ 0) &&
      decide (pz z y 3 ≠ 0) && decide (pz z y 4 ≠ 0) && decide (pz z y 5 ≠ 0))

/-- The index of the chord at position `i` among the chords, ordered by smaller end. -/
def chordIdx (mF : Fin 6 → Fin 6) (i : Fin 6) : Fin 3 :=
  ⟨min 2 ((List.finRange 6).countP fun j ↦ decide (j < min i (mF i) ∧ j < mF j)), by omega⟩

/-- Third colours at the cycle vertices: boundary colours at spokes, chord colours `u` at
chords. -/
def yOf (mF : Fin 6 → Fin 6) (x : Word 6) (u : Fin 3 → Color) : Word 6 :=
  fun i ↦ if mF i = i then x i else u (chordIdx mF i)

/-- The cap with chord involution `mF` accepts the boundary word `x`. -/
def capOK (mF : Fin 6 → Fin 6) (x : Word 6) : Bool :=
  if (List.finRange 6).all (fun i ↦ decide (mF i = i)) then
    [c₁, c₂, c₃].any (capValid x)
  else
    [c₁, c₂, c₃].any fun a ↦ [c₁, c₂, c₃].any fun b ↦ [c₁, c₂, c₃].any fun c ↦
      [c₁, c₂, c₃].any (capValid (yOf mF x ![a, b, c]))

/-- The core word `aabbcc` in one of its two phases. -/
def isK (x : Word 6) : Bool :=
  (decide (x 0 ≠ 0) && decide (x 2 ≠ 0) && decide (x 4 ≠ 0) &&
    decide (x 0 = x 1) && decide (x 2 = x 3) && decide (x 4 = x 5) &&
    decide (x 0 ≠ x 2) && decide (x 0 ≠ x 4) && decide (x 2 ≠ x 4)) ||
  (decide (x 5 ≠ 0) && decide (x 1 ≠ 0) && decide (x 3 ≠ 0) &&
    decide (x 5 = x 0) && decide (x 1 = x 2) && decide (x 3 = x 4) &&
    decide (x 5 ≠ x 1) && decide (x 5 ≠ x 3) && decide (x 1 ≠ x 3))

/-- The chord involution is the identity: the cycle is induced. -/
def isId (mF : Fin 6 → Fin 6) : Bool := (List.finRange 6).all fun i ↦ decide (mF i = i)

/-- Final words: accepted by the cap, or the core word of an induced cycle. -/
def good (mF : Fin 6 → Fin 6) (x : Word 6) : Bool := capOK mF x || (isId mF && isK x)

/-- The bit mask of the positions where `p` holds. -/
def mask (p : Fin 6 → Bool) : ℕ :=
  (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) +
    (if p 3 then 8 else 0) + (if p 4 then 16 else 0) + (if p 5 then 32 else 0)

theorem mask_congr {p q : Fin 6 → Bool} (h : ∀ i, p i = q i) : mask p = mask q := by
  rw [funext h]

/-- The positions moved by an involution. -/
def movedMask (m : Fin 6 → Fin 6) : ℕ := mask fun i ↦ decide (m i ≠ i)

/-- One Kempe switch reaches a final word, for every Kempe pairing of colour `γ`. -/
def switchGood (mF : Fin 6 → Fin 6) (x : Word 6) (γ : Color) : Bool :=
  invList.all fun m ↦ decide (movedMask m ≠ mask fun i ↦ decide (x i ≠ 0 ∧ x i ≠ γ)) ||
    (List.finRange 6).any fun t ↦ decide (m t ≠ t) && good mF (swapAt γ {t, m t} x)

/-- The check for a six-cycle with at least one chord: the cap accepts the word, or accepts it
after a single Kempe switch, whatever the Kempe pairing is. -/
def chordOK (x : Word 6) (mF : Fin 6 → Fin 6) : Bool :=
  capOK mF x || [c₁, c₂, c₃].any (switchGood mF x)

set_option maxHeartbeats 0 in
/-- **The finite check for six-cycles with chords** (Lemmas one-extra and inducedness), for
every parity-admissible word and every chord involution other than the identity with the
matching zero pattern. -/
theorem chordOK_all : ∀ a b c d e f : Color, wsum (w6 a b c d e f) = 0 →
    invList.all (fun mF ↦ isId mF ||
      decide (movedMask mF ≠ mask fun i ↦ decide (w6 a b c d e f i = 0)) ||
      chordOK (w6 a b c d e f) mF) = true := by
  -- Partition the finite certificate so each kernel check fits the memory budget.
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

/-- The cycle `6`-pole `H₆` (no chords) accepts `x`: some colour `z` of the edge `v₅v₀` makes
the partial sums `z, z + x₀, …` all nonzero. -/
def capInd (x : Word 6) : Bool := [c₁, c₂, c₃].any (capValid x)

end SixPoles
end GraphPuzzles
