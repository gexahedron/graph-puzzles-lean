module

public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Code
public import GraphPuzzles.BergeFulkersonPermutation.Unsigned.Hyp

@[expose] public section
namespace GraphPuzzles.BergeFulkersonPermutation.Unsigned

variable {n : ℕ}

structure TrialData (F : Frame n) (k r i j : ℕ) : Prop where
  hyp : TwoHyp F
  kn : k ≤ n
  model : Models F k r
  ij : i < j
  jk : j < k
  len : j-i = 1 ∨ j-i = 3 ∨ j-i = 5 ∨ j-i = 7

def rank (F : Frame n) (e : ℕ) : ℕ :=
  if e % 2 = 0 then F.p (e/2) else F.m (e/2)

def label (F : Frame n) (k a : ℕ) : Fin n :=
  if a < k then F.lab a else F.lab (rank F (a-k))

def token (F : Frame n) (k t : ℕ) : Bool × Fin n :=
  if t % 2 = 0 then (false, label F k (t/2)) else (true, F.π (label F k (t/2)))

def startTok (i j a : ℕ) : ℕ :=
  if a = 0 then 2*i else if a = 1 then 2*i+1 else if a = 2 then 2*j+1 else 2*j

theorem TrialData.start {F : Frame n} {k r i j : ℕ} (T : TrialData F k r i j) (a : Fin 4) :
    token F k (startTok i j a.val) = (F.shift i).start (j-i) a := by
  have ik := T.ij.trans T.jk
  have jk := T.jk
  have ij := T.ij
  have di : i + (j-i) = j := by omega
  have r₁ (x : ℕ) : (2*x+1)/2=x := by omega
  have r₂ (x : ℕ) : (2*x+1)%2=1 := by omega
  fin_cases a <;> simp [startTok, token, label, Frame.start, Frame.uv, Frame.vv,
    Frame.shift_lab', di, ik, jk, r₁, r₂] <;> rfl

end GraphPuzzles.BergeFulkersonPermutation.Unsigned
