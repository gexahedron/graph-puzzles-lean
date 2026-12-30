module

public import GraphPuzzles.NineHalves.Straight

@[expose] public section

/-! # The binary calculation for four retained stubs

Only the six indicated parities (including row and end bits) and
the order of the two holes enter the tests. -/

namespace GraphPuzzles.NineHalves

def phase (B c : Bool) : Bool := c && B

inductive Move where
  | plain
  | mate (forward : Bool)
  | split (forward : Bool)
  deriving DecidableEq, Repr

structure Trial where
  J : Bool
  p : Bool
  r : Bool
  g : Bool
  e : Bool
  h : Bool
  first : Bool
  deriving DecidableEq, Repr

namespace Trial

variable (T : Trial)

def tipFlip (c f : Bool) : Move → Bool
  | .plain => false
  | .mate _ => decide (c = !T.g) && f
  | .split _ => decide (c = T.J) && f

def mateFlip : Move → Bool
  | .plain => false
  | .mate d => !d
  | .split _ => decide (T.J = !T.g) && !T.first

def splitFlip : Move → Bool
  | .plain => false
  | .mate _ => decide (T.J = !T.g) && T.first
  | .split d => !d

def terminal (B : Bool) (m : Move) (c f : Bool) :=
  tipSign (phase B) c f ^^ T.tipFlip c f m

def mateSign (B : Bool) (m : Move) := phase B (!T.g) ^^ T.h ^^ T.mateFlip m

def splitSign (B : Bool) (m : Move) := phase B T.J ^^ T.p ^^ T.splitFlip m

def word (B : Bool) (m : Move) : Pattern :=
  ends5 (fun c f ↦ pin (T.terminal B m c f) (oneFlag T.g T.e c f)) (some (T.splitSign B m))

def newSpoke (B : Bool) : Move → Bool
  | .plain => true
  | .mate d => T.mateSign B (.mate d) !=
      (phase B T.g ^^ ((T.g && T.e) ^^ T.g ^^ decide (d = T.e)))
  | .split d => T.splitSign B (.split d) != (phase B (!T.J) ^^ (T.r ^^ (!T.J) ^^ d))

def pass (B : Bool) (m : Move) :=
  (T.terminal B m T.g T.e != T.mateSign B m) && T.newSpoke B m

theorem plain_word (B : Bool) :
    T.word B .plain = straight T.J T.p (phase B) (oneFlag T.g T.e) false := by
  simp [word,straight,terminal,tipFlip,splitSign,splitFlip,pin]

end Trial
end GraphPuzzles.NineHalves
